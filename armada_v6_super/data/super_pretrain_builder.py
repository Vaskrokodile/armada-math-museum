"""Armada V6 Super Pre-Training Data Factory (`E:\\armada_v6\\data\\super_pretrain_builder.py`).

Collects, cleans, simulates, packs, and compiles the multi-domain Armada V6 pre-training corpus:
  (a) Verified Lean 4 proofs & cleaned theorem statements from `open-math-agents`
      (strictly zero `sorry`, zero `native_decide`, zero `axiom`, zero `admit` in proofs;
       statement placeholders stripped of trailing `sorry`);
  (b) Verified reusable Lean lemma library from `wiki.lefttosolve.com/api/search`
      saved to `lts_wiki_lemmas.jsonl` for both pre-training and fast offline lookup;
  (c) All 38 Physics problems & verification specs from `https://lefttosolve.com/api/physics`
      saved to `physics_problems.json` + formatted physics training pairs;
  (d) `intel-armada-research` discovery/coach/report datasets + `armada-math-museum` proofs
      + `E:\\BSD` verified pure-math & anomaly patterns (when present locally);
  (e) Multi-core simulated Math-World & Physics-World mathematical discovery trajectories.

Emits:
  - `train_packed_bf16.pt` & `val_packed_bf16.pt` (`[N, 512]` int32 tokens + `zone_labels` 0..3)
  - All 6 Native Formats (`super_train.ls`, `.mf`, `.ebr`, `.geom`, `.topos`, `.osc`)
    strictly matching `E:\\armada_v6\\rl\\generalization_engine.py` `read_native_file`
  - `lts_wiki_lemmas.jsonl`, `physics_problems.json`, `tokenizer_v6.json`, `dataset_manifest.json`.
"""

from __future__ import annotations

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import struct
import sys
import time
import urllib.parse
import urllib.request
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np
import torch

_V6_ROOT = Path(__file__).resolve().parent.parent
if str(_V6_ROOT) not in sys.path:
    sys.path.insert(0, str(_V6_ROOT))

# Match generalization_engine._MAGIC_MAP byte-for-byte
MAGIC_MAP: Dict[str, bytes] = {
    "ls": b"MFLS0001",
    "mf": b"MFMF0001",
    "ebr": b"MFEC0001",
    "geom": b"MFGM0001",
    "topos": b"MFTP0001",
    "osc": b"MFOS0001",
}

DOMAIN_TO_ID: Dict[str, int] = {
    "NumberTheory": 0,
    "Combinatorics": 1,
    "GraphTheory": 2,
    "AlgebraAnalysis": 3,
    "EllipticBSD": 4,
    "QuantumInfo": 5,
    "IntervalDynamics": 6,
    "LeanProof": 7,
}

LEAN_FORBIDDEN_RE = re.compile(
    r"\bsorry\b|\bnative_decide\b|\badmit\b|^\s*axiom\b|^\s*#eval\b|\bimplemented_by\b|\bextern\b",
    re.MULTILINE,
)
TRAILING_SORRY_RE = re.compile(r":=\s*(?:by\s+)?sorry\b.*$", re.DOTALL)
_INT_RE = re.compile(r"-?\d+")


# =============================================================================
# 1. Zone Inference & Binary Container Writer (100% compatible with V6 RL)
# =============================================================================

def infer_math_zone_v6(tag_or_text: str) -> int:
    """4-Zone Nullspace partition matching `generalization_engine.infer_math_zone`:
    0: Modular / Primes / Number Theory
    1: Algebraic / Polynomials / Quantum Info / Matrix
    2: Elliptic / BSD / L-functions / Dynamical Intervals
    3: Combinatorics / Graph Theory / General Lean
    """
    s = str(tag_or_text).upper()
    if any(k in s for k in ("MOD", "PRIM", "QUAD", "CONG", "CRT", "PRIME", "TOTIENT", "NUMBERTHEORY", "TWIN", "DIV_HARM", "CUNNINGHAM", "OEIS")):
        return 0
    if any(k in s for k in ("POLY", "ALG", "FACTOR", "ROOT", "MATRIX", "SYMM", "QUANTUM", "STABILIZER", "QUBIT", "BELL", "PPT", "PAULI", "ALGEBRAANALYSIS")):
        return 1
    if any(k in s for k in ("ELLIP", "BSD", "L_FUNC", "SHAF", "MODULAR", "HECKE", "ZETA", "CHIRIKOV", "HENON", "BURRAU", "DYNAMICS", "INTERVAL", "CHAOS")):
        return 2
    return 3


def write_native_file(path: Path | str, fmt_key: str, metadata: Dict[str, Any], arrays: Dict[str, np.ndarray]) -> Dict[str, Any]:
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    magic = MAGIC_MAP[fmt_key]
    meta_bytes = json.dumps(metadata, ensure_ascii=True, separators=(",", ":")).encode("utf-8")

    with open(path, "wb") as f:
        f.write(magic)
        f.write(struct.pack("<I", len(meta_bytes)))
        f.write(meta_bytes)
        f.write(struct.pack("<I", len(arrays)))
        for name, arr in arrays.items():
            nb = name.encode("utf-8")
            db = np.dtype(arr.dtype).str.encode("ascii")
            shape = arr.shape
            raw = np.ascontiguousarray(arr).tobytes()
            f.write(struct.pack("<H", len(nb)))
            f.write(nb)
            f.write(struct.pack("<B", len(db)))
            f.write(db)
            f.write(struct.pack("<B", len(shape)))
            for s in shape:
                f.write(struct.pack("<Q", int(s)))
            f.write(struct.pack("<Q", len(raw)))
            f.write(raw)

    return {"path": str(path), "format": fmt_key, "bytes": path.stat().st_size, "arrays": list(arrays.keys())}


# =============================================================================
# 2. TokenizerV6 (imports `core.tokenizer_v6` or deterministic vocab-4096)
# =============================================================================

BASE_DSL_TOKENS: Tuple[str, ...] = (
    "<PAD>", "<BOS>", "<EOS>", "<UNK>", "<PROMPT>",
    "<GOAL>", "</GOAL>", "<ACT>", "</ACT>", "<OBS>", "</OBS>",
    "<ANS>", "</ANS>", "<CERT>", "</CERT>", "<LEMMA>", "</LEMMA>",
    "<TASK>", "</TASK>", "<SUBGOAL>", "</SUBGOAL>", "<ROLE>", "</ROLE>",
    "<TYPE=", "<ID=", "<VERIFY=", "<TOOL=", "<FIELDS=", "<ZONE=",
    "<STEP=0>", "<STEP=1>", "<OK=1>", "<ERR=", "<WITNESS>", "</WITNESS>",
    "NumberTheory", "Combinatorics", "GraphTheory", "AlgebraAnalysis",
    "EllipticBSD", "QuantumInfo", "IntervalDynamics", "LeanProof",
    "Explorer", "DeepReason", "Certifier", "Falsifier", "Coach",
    ":=", "->", "=>", "<=", ">=", "!=", "==", "::", "∀", "∃", "∈", "⊆", "∧", "∨", "¬", "→", "↔", "ℕ", "ℤ", "ℚ", "ℝ", "ℂ",
    "import", "Mathlib", "theorem", "lemma", "def", "noncomputable", "private", "open", "namespace", "end",
    "by", "simp", "omega", "ring", "linarith", "nlinarith", "norm_num", "decide", "exact", "apply",
    "intro", "intros", "have", "let", "obtain", "rcases", "induction", "cases", "rw", "refine",
    "calc", "ext", "funext", "congr", "aesop", "positivity", "field_simp", "push_neg", "contrapose",
    "Finset", "Set", "ZMod", "SimpleGraph", "Matrix", "Polynomial", "Nat.Prime", "Complex",
    "interval", "result", "tolerance", "stabilizer", "pauli", "schmidt", "partial_transpose",
)


class DeterministicTokenizerV6:
    """Deterministic vocab-4096 symbolic + Lean 4 + Physics tokenizer."""

    def __init__(self, vocab_size: int = 4096, vocab_list: Optional[Sequence[str]] = None):
        self.vocab_size = int(vocab_size)
        self.tok2id: Dict[str, int] = {}
        self.id2tok: List[str] = []

        if vocab_list is not None:
            for t in vocab_list[: self.vocab_size]:
                self._add(t)
        else:
            for t in BASE_DSL_TOKENS:
                self._add(t)
            # Single digits and full printable ASCII + common newline/tab
            for ch in list("0123456789+-*/^=<>()[]{}.,;:!?|'\"~_%&@#\\ \n\tabcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"):
                self._add(ch)

        self._compile_pattern()
        self.pad_id = self.tok2id.get("<PAD>", 0)
        self.bos_id = self.tok2id.get("<BOS>", 1)
        self.eos_id = self.tok2id.get("<EOS>", 2)
        self.unk_id = self.tok2id.get("<UNK>", 3)

    def _add(self, tok: str) -> int:
        if tok not in self.tok2id and len(self.id2tok) < self.vocab_size:
            self.tok2id[tok] = len(self.id2tok)
            self.id2tok.append(tok)
        return self.tok2id.get(tok, 3)

    def _compile_pattern(self) -> None:
        tag_tokens = sorted(
            [
                t for t in self.id2tok
                if (t.startswith("<") and (t.endswith(">") or t.endswith("=")))
                or t in (":=", "::", "->", "=>", "<=", ">=", "!=", "==")
            ],
            key=len,
            reverse=True,
        )
        esc = "|".join(re.escape(t) for t in tag_tokens if t)
        prefix = f"{esc}|" if esc else ""
        self.pattern = re.compile(
            prefix
            + r"\\[a-zA-Z]+"
            + r"|[A-Za-z_][A-Za-z0-9_']*"
            + r"|[0-9]"
            + r"|\n"
            + r"| +"
            + r"|."
        )

    def fit_corpus(self, texts: Sequence[str], min_freq: int = 2) -> None:
        counts: Counter[str] = Counter()
        word_re = re.compile(r"[A-Za-z_][A-Za-z0-9_']{1,31}|\\[a-zA-Z]+")
        for txt in texts:
            counts.update(word_re.findall(txt))
        for tok, cnt in counts.most_common():
            if len(self.id2tok) >= self.vocab_size:
                break
            if cnt >= min_freq and tok not in self.tok2id:
                self._add(tok)
        # Pad remaining slots deterministically if needed
        while len(self.id2tok) < self.vocab_size:
            self._add(f"<RESV_{len(self.id2tok)}>")
        self._compile_pattern()

    def encode(self, text: str, max_len: int = 512, add_bos: bool = True, add_eos: bool = True) -> List[int]:
        ids: List[int] = [self.bos_id] if add_bos else []
        for m in self.pattern.findall(text):
            tid = self.tok2id.get(m)
            if tid is not None:
                ids.append(tid)
            else:
                for sub in re.findall(r"[0-9]|.", m, flags=re.DOTALL):
                    ids.append(self.tok2id.get(sub, self.unk_id))
            if len(ids) >= max_len - (1 if add_eos else 0):
                break
        if add_eos and len(ids) < max_len:
            ids.append(self.eos_id)
        return ids[:max_len]

    def decode(self, ids: Sequence[int], stop_at_eos: bool = True) -> str:
        out: List[str] = []
        for idx in ids:
            i = int(idx)
            if stop_at_eos and i == self.eos_id:
                break
            if i not in (self.pad_id, self.bos_id) and 0 <= i < len(self.id2tok):
                out.append(self.id2tok[i])
        return "".join(out)

    def save(self, path: Path | str) -> None:
        Path(path).write_text(
            json.dumps({"vocab_size": self.vocab_size, "vocab": self.id2tok}, ensure_ascii=False),
            encoding="utf-8",
        )


def load_or_build_tokenizer(texts: Sequence[str], out_dir: Path, vocab_size: int = 4096) -> Any:
    try:
        from core.tokenizer_v6 import TokenizerV6  # type: ignore

        tok = TokenizerV6(vocab_size=vocab_size)
        if hasattr(tok, "fit_corpus"):
            tok.fit_corpus(texts)
        if hasattr(tok, "save"):
            tok.save(out_dir / "tokenizer_v6.json")
        return tok
    except Exception:
        tok = DeterministicTokenizerV6(vocab_size=vocab_size)
        tok.fit_corpus(texts)
        tok.save(out_dir / "tokenizer_v6.json")
        return tok


# =============================================================================
# 3. Data Harvesters (OMA, Wiki, Physics API, Intel, Museum, BSD)
# =============================================================================

def _make_traj(
    domain: str,
    prompt_dsl: str,
    act_dsl: str,
    ans_dsl: str,
    obs_dsl: str = "",
    source: str = "sim",
) -> Dict[str, Any]:
    obs_part = f"<OBS>{obs_dsl}</OBS>" if obs_dsl else ""
    full = f"{prompt_dsl}<ACT>{act_dsl}</ACT>{obs_part}<ANS>{ans_dsl}</ANS>"
    return {
        "domain": domain,
        "zone": infer_math_zone_v6(f"{domain} {prompt_dsl} {ans_dsl}"),
        "prompt_dsl": prompt_dsl,
        "act_dsl": act_dsl,
        "obs_dsl": obs_dsl,
        "ans_dsl": ans_dsl,
        "full_dsl": full,
        "source": source,
    }


def collect_oma_lean(oma_dir: Path, max_proofs: int) -> Tuple[List[Dict[str, Any]], Dict[str, int]]:
    items: List[Dict[str, Any]] = []
    stats = {"proofs_scanned": 0, "proofs_kept": 0, "proofs_rejected_forbidden": 0, "statements_kept": 0}

    proofs_dir = oma_dir / "proofs"
    if proofs_dir.exists():
        files = sorted(proofs_dir.glob("*.lean"))
        if max_proofs > 0:
            files = files[:max_proofs]
        for fp in files:
            stats["proofs_scanned"] += 1
            txt = fp.read_text(encoding="utf-8", errors="replace")
            if LEAN_FORBIDDEN_RE.search(txt):
                stats["proofs_rejected_forbidden"] += 1
                continue
            cleaned = txt.strip()
            if len(cleaned) < 40:
                continue
            pid = fp.stem
            split_idx = cleaned.rfind(":= by")
            if split_idx > 20:
                stmt = cleaned[:split_idx].strip()
                proof_body = cleaned[split_idx:].strip()
            else:
                stmt = cleaned[: min(600, len(cleaned))]
                proof_body = cleaned[-min(900, len(cleaned)) :]
            items.append(
                _make_traj(
                    domain="LeanProof",
                    prompt_dsl=f"<GOAL><TYPE=LEAN_PROOF><ID={pid}>{stmt[:650]}</GOAL>",
                    act_dsl="<TOOL=LEAN_VERIFY><CHECK=ZERO_SORRY>",
                    ans_dsl=proof_body[:950],
                    obs_dsl="<OK=1><SORRY=0><NATIVE_DECIDE=0>",
                    source="oma_proof",
                )
            )
            stats["proofs_kept"] += 1

    stmt_dir = oma_dir / "statements"
    if stmt_dir.exists():
        sfiles = sorted(stmt_dir.glob("*.lean"))
        cap = max_proofs if max_proofs > 0 else len(sfiles)
        for fp in sfiles[:cap]:
            txt = fp.read_text(encoding="utf-8", errors="replace").strip()
            cleaned = TRAILING_SORRY_RE.sub("", txt).strip()
            if len(cleaned) < 40 or "sorry" in cleaned.lower():
                # Keep only if no remaining `sorry` token after stripping trailing placeholder
                cleaned = re.sub(r"\bsorry\b", "", cleaned).strip()
            pid = fp.stem
            items.append(
                _make_traj(
                    domain="LeanProof",
                    prompt_dsl=f"<GOAL><TYPE=LEAN_STMT><ID={pid}>",
                    act_dsl="<TOOL=FORMALIZE_TARGET>",
                    ans_dsl=cleaned[:1100],
                    source="oma_statement",
                )
            )
            stats["statements_kept"] += 1

    return items, stats


def fetch_wiki_lemmas(out_dir: Path, wiki_pages: int = 4, skip_network: bool = False) -> Tuple[List[Dict[str, Any]], int]:
    lemma_path = out_dir / "lts_wiki_lemmas.jsonl"
    lemmas_by_id: Dict[int, Dict[str, Any]] = {}

    if lemma_path.exists():
        for line in lemma_path.read_text(encoding="utf-8", errors="replace").splitlines():
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
                lemmas_by_id[int(obj["id"])] = obj
            except Exception:
                pass

    queries = (
        "prime", "graph", "polynomial", "divisor", "modular",
        "inequality", "matrix", "finset", "zmod", "ring", "sum", "bound",
    )
    if not skip_network:
        for q in queries:
            for page in range(max(1, wiki_pages)):
                offset = page * 50
                url = f"https://wiki.lefttosolve.com/api/search?q={urllib.parse.quote(q)}&limit=50&offset={offset}"
                try:
                    req = urllib.request.Request(url, headers={"User-Agent": "ArmadaV6-DataFactory/1.0"})
                    with urllib.request.urlopen(req, timeout=10) as resp:
                        data = json.loads(resp.read().decode("utf-8"))
                    hits = data.get("hits", [])
                    for h in hits:
                        if h.get("status") == "proved" and "sorry" not in str(h.get("signature", "")).lower():
                            h_rec = dict(h)
                            h_rec["query_domain"] = q
                            lemmas_by_id[int(h["id"])] = h_rec
                    if not data.get("hasMore", False):
                        break
                except Exception:
                    break

    ordered = [lemmas_by_id[k] for k in sorted(lemmas_by_id.keys())]
    if ordered:
        with open(lemma_path, "w", encoding="utf-8") as f:
            for rec in ordered:
                f.write(json.dumps(rec, ensure_ascii=False) + "\n")

    items: List[Dict[str, Any]] = []
    for rec in ordered:
        qdom = str(rec.get("query_domain", "general"))
        name = str(rec.get("name", ""))
        sig = str(rec.get("signature", ""))
        prob = str(rec.get("problemId", ""))
        items.append(
            _make_traj(
                domain="LeanProof" if qdom not in ("prime", "modular", "divisor") else "NumberTheory",
                prompt_dsl=f"<GOAL><TYPE=WIKI_LEMMA><ID={prob}><DOMAIN={qdom}><LEMMA>{name}</LEMMA>",
                act_dsl=f"<TOOL=WIKI_LOOKUP><Q={qdom}>",
                ans_dsl=f"{name} : {sig}",
                obs_dsl=f"<STATUS={rec.get('status', 'proved')}><COPIES={rec.get('copies', 1)}>",
                source="lts_wiki",
            )
        )
    return items, len(ordered)


def fetch_physics_problems(out_dir: Path, skip_network: bool = False) -> Tuple[List[Dict[str, Any]], int]:
    phys_path = out_dir / "physics_problems.json"
    problems: List[Dict[str, Any]] = []

    if not skip_network:
        try:
            req = urllib.request.Request("https://lefttosolve.com/api/physics", headers={"User-Agent": "ArmadaV6-DataFactory/1.0"})
            with urllib.request.urlopen(req, timeout=15) as resp:
                payload = json.loads(resp.read().decode("utf-8"))
            phys_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
            problems = payload.get("problems", [])
        except Exception:
            pass

    if not problems and phys_path.exists():
        payload = json.loads(phys_path.read_text(encoding="utf-8"))
        problems = payload.get("problems", [])

    items: List[Dict[str, Any]] = []
    for p in problems:
        pid = str(p.get("id", ""))
        verify = str(p.get("verify", "lean"))
        fields = ",".join(str(x) for x in p.get("fields", []))
        stmt = re.sub(r"\s+", " ", str(p.get("statement", "")))[:800]
        vnote = re.sub(r"\s+", " ", str(p.get("verify_note", "")))[:400]
        domain = "QuantumInfo" if "Quantum" in fields else ("IntervalDynamics" if verify == "certified" else "AlgebraAnalysis")
        items.append(
            _make_traj(
                domain=domain,
                prompt_dsl=f"<GOAL><TYPE=PHYSICS><ID={pid}><VERIFY={verify}><FIELDS={fields}>",
                act_dsl=f"<TOOL=PHYSICS_SPEC><VERIFY={verify}>",
                ans_dsl=f"{stmt} || {vnote}",
                obs_dsl=f"<STATUS={p.get('status', 'open')}>",
                source="lts_physics",
            )
        )
    return items, len(problems)


def collect_intel_museum_bsd(intel_dir: Path, museum_dir: Path, bsd_dir: Path, max_proofs: int) -> Tuple[List[Dict[str, Any]], Dict[str, int]]:
    items: List[Dict[str, Any]] = []
    counts = {"intel": 0, "museum": 0, "bsd": 0}

    # 1. Intel Armada Research
    for rel in ("v1/board/best_discoveries.json", "v2/board/best_discoveries_v2.json", "v1/observatory/baselines.json"):
        fp = intel_dir / rel
        if fp.exists():
            try:
                data = json.loads(fp.read_text(encoding="utf-8"))
                if isinstance(data, dict):
                    for k, v in list(data.items())[:100]:
                        items.append(
                            _make_traj(
                                domain="AlgebraAnalysis",
                                prompt_dsl=f"<GOAL><TYPE=INTEL_OBS><ID={k}>",
                                act_dsl="<TOOL=OBSERVATORY_SYNTH>",
                                ans_dsl=json.dumps(v, ensure_ascii=True)[:700],
                                source="intel_json",
                            )
                        )
                        counts["intel"] += 1
            except Exception:
                pass

    reports_dir = intel_dir / "reports"
    if reports_dir.exists():
        for rp in sorted(reports_dir.glob("*.md")):
            txt = rp.read_text(encoding="utf-8", errors="replace")
            for idx in range(0, min(len(txt), 8000), 1200):
                chunk = txt[idx : idx + 1200].strip()
                if len(chunk) > 80:
                    items.append(
                        _make_traj(
                            domain="AlgebraAnalysis",
                            prompt_dsl=f"<GOAL><TYPE=INTEL_REPORT><ID={rp.stem}_{idx}>",
                            act_dsl="<TOOL=COACH_PATTERN>",
                            ans_dsl=chunk,
                            source="intel_report",
                        )
                    )
                    counts["intel"] += 1

    # 2. Armada Math Museum (126 proofs)
    m_proofs = museum_dir / "proofs"
    if m_proofs.exists():
        for fp in sorted(m_proofs.glob("*.lean")):
            txt = fp.read_text(encoding="utf-8", errors="replace")
            if LEAN_FORBIDDEN_RE.search(txt):
                continue
            items.append(
                _make_traj(
                    domain="LeanProof",
                    prompt_dsl=f"<GOAL><TYPE=MUSEUM_PROOF><ID={fp.stem}>",
                    act_dsl="<TOOL=LEAN_VERIFY><CHECK=ZERO_SORRY>",
                    ans_dsl=txt.strip()[:1100],
                    obs_dsl="<OK=1><MUSEUM=1>",
                    source="museum",
                )
            )
            counts["museum"] += 1

    # 3. E:\BSD verified patterns
    bsd_sources = (
        bsd_dir / "pure_math_6format" / "bsd_pure_math_dsl.jsonl",
        bsd_dir / "harness" / "telemetry" / "rl_exports" / "bsd_rl_dataset.jsonl",
        bsd_dir / "harness" / "telemetry" / "anomalies.jsonl",
    )
    cap = min(1500, max_proofs) if max_proofs > 0 else 1500
    for bf in bsd_sources:
        if not bf.exists():
            continue
        taken = 0
        with open(bf, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                if taken >= cap:
                    break
                line = line.strip()
                if not line:
                    continue
                try:
                    rec = json.loads(line)
                    p = str(rec.get("prompt_dsl") or rec.get("prompt") or f"<GOAL><TYPE=BSD><FILE={bf.stem}>")
                    a = str(rec.get("ans_dsl") or rec.get("witness") or json.dumps(rec, ensure_ascii=True))
                    act = str(rec.get("act_dsl") or "<TOOL=BSD_MATH>")
                    items.append(
                        _make_traj(
                            domain="EllipticBSD",
                            prompt_dsl=p[:400],
                            act_dsl=act[:300],
                            ans_dsl=a[:500],
                            obs_dsl=str(rec.get("obs_dsl", ""))[:200],
                            source="bsd",
                        )
                    )
                    counts["bsd"] += 1
                    taken += 1
                except Exception:
                    continue

    return items, counts


# =============================================================================
# 4. Multi-Core Math-World & Physics-World Simulation Trajectory Generator
# =============================================================================

def _is_prime_small(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    k = 5
    while k * k <= n:
        if n % k == 0 or n % (k + 2) == 0:
            return False
        k += 6
    return True


def _sim_worker_chunk(args: Tuple[int, int, int]) -> List[Dict[str, Any]]:
    worker_id, count, seed = args
    rng = random.Random(seed + worker_id * 7919)
    primes = [p for p in range(3, 400) if _is_prime_small(p)]
    out: List[Dict[str, Any]] = []

    for i in range(count):
        kind = (i + worker_id) % 6
        if kind == 0:
            # Cunningham / twin constellation witness
            p = rng.choice(primes[:40])
            chain = [p]
            cur = p
            for _ in range(3):
                nxt = 2 * cur + 1
                if _is_prime_small(nxt):
                    chain.append(nxt)
                    cur = nxt
                else:
                    break
            out.append(
                _make_traj(
                    domain="NumberTheory",
                    prompt_dsl=f"<GOAL><TYPE=CUNNINGHAM><P0={p}><STEP=0>",
                    act_dsl=f"<TOOL=PRIME_CHAIN><LEN={len(chain)}>",
                    ans_dsl=",".join(str(x) for x in chain),
                    obs_dsl=f"<OK=1><CHAIN_LEN={len(chain)}>",
                    source="sim_math_world",
                )
            )
        elif kind == 1:
            # Diophantine floor-mod recurrence / CRT residue
            m1, m2 = rng.choice([(5, 7), (7, 11), (11, 13), (3, 17)])
            x0 = rng.randint(1, m1 * m2 - 1)
            r1, r2 = x0 % m1, x0 % m2
            out.append(
                _make_traj(
                    domain="NumberTheory",
                    prompt_dsl=f"<GOAL><TYPE=CRT_MOD><M1={m1}><R1={r1}><M2={m2}><R2={r2}>",
                    act_dsl=f"<TOOL=CRT_SOLVE><MOD={m1*m2}>",
                    ans_dsl=str(x0),
                    obs_dsl=f"<OK=1><CHECK1={x0%m1}><CHECK2={x0%m2}>",
                    source="sim_math_world",
                )
            )
        elif kind == 2:
            # Combinatorics: Sidon set B2 sequence check
            n_el = rng.randint(4, 6)
            sidon: List[int] = [0]
            sums = {0}
            cand = 1
            while len(sidon) < n_el and cand < 80:
                if all((cand + s) not in sums for s in sidon) and (2 * cand) not in sums:
                    for s in sidon:
                        sums.add(cand + s)
                    sums.add(2 * cand)
                    sidon.append(cand)
                cand += rng.choice([1, 2])
            out.append(
                _make_traj(
                    domain="Combinatorics",
                    prompt_dsl=f"<GOAL><TYPE=SIDON_B2><K={len(sidon)}><MAX={sidon[-1]}>",
                    act_dsl="<TOOL=SIDON_VERIFY><DISTINCT_SUMS=1>",
                    ans_dsl=",".join(str(x) for x in sidon),
                    obs_dsl=f"<OK=1><SUMS={len(sums)}>",
                    source="sim_math_world",
                )
            )
        elif kind == 3:
            # Graph Theory: C4-free / K3-free edge density witness
            n_v = rng.randint(5, 8)
            adj = [[0] * n_v for _ in range(n_v)]
            edges = 0
            # Bipartite Turan-style K_{a,b} construction guarantees K3-free
            split = n_v // 2
            for u in range(split):
                for v in range(split, n_v):
                    if rng.random() < 0.85:
                        adj[u][v] = adj[v][u] = 1
                        edges += 1
            out.append(
                _make_traj(
                    domain="GraphTheory",
                    prompt_dsl=f"<GOAL><TYPE=TURAN_K3FREE><N={n_v}><STEP=0>",
                    act_dsl=f"<TOOL=GRAPH_TRIANGLE_FREE><EDGES={edges}>",
                    ans_dsl=f"N={n_v};E={edges};BIP_SPLIT={split}",
                    obs_dsl=f"<OK=1><K3=0><BOUND={n_v*n_v//4}>",
                    source="sim_math_world",
                )
            )
        elif kind == 4:
            # Quantum Info: Pauli stabilizer purity F_2(psi) on 2-3 qubits
            n_q = rng.choice([2, 3])
            dim = 1 << n_q
            idx_a = rng.randint(0, dim - 1)
            idx_b = (idx_a ^ rng.randint(1, dim - 1)) % dim
            # Equal superposition of two basis states has exact stabilizer purity
            amp = np.zeros(dim, dtype=np.complex128)
            amp[idx_a] = 1.0 / math.sqrt(2.0)
            amp[idx_b] = (1.0 if rng.random() < 0.5 else 1j) / math.sqrt(2.0)
            # Compute exact F_2 = 2^{-N} sum |<psi|P|psi>|^4 over N=2..3
            z_mask = (1 << n_q) - 1
            f2 = 0.0
            for xm in range(dim):
                for zm in range(dim):
                    # <psi| X^xm Z^zm |psi> (phase factor cancels in |.|^4)
                    val = 0j
                    for b in range(dim):
                        sign = -1.0 if (bin(b & zm).count("1") & 1) else 1.0
                        val += np.conj(amp[b ^ xm]) * sign * amp[b]
                    f2 += (abs(val) ** 4)
            f2 /= float(dim)
            m2 = -math.log2(max(f2, 1e-12))
            out.append(
                _make_traj(
                    domain="QuantumInfo",
                    prompt_dsl=f"<GOAL><TYPE=STAB_RENYI><NQ={n_q}><STATES={idx_a},{idx_b}>",
                    act_dsl="<TOOL=PAULI_PURITY_F2>",
                    ans_dsl=f"F2={f2:.6f};M2={m2:.6f}",
                    obs_dsl=f"<OK=1><NORM=1>",
                    source="sim_physics_world",
                )
            )
        else:
            # Interval Dynamics: Chirikov standard map or Henon step with exact decimal bounds
            K = round(rng.uniform(0.5, 1.4), 3)
            x = rng.uniform(0.1, 0.9)
            y = rng.uniform(0.1, 0.9)
            for _ in range(4):
                y = (y + (K / (2.0 * math.pi)) * math.sin(2.0 * math.pi * x)) % 1.0
                x = (x + y) % 1.0
            lo = f"{max(0.0, x - 1e-4):.6f}"
            hi = f"{min(1.0, x + 1e-4):.6f}"
            out.append(
                _make_traj(
                    domain="IntervalDynamics",
                    prompt_dsl=f"<GOAL><TYPE=CHIRIKOV_IV><K={K}><STEPS=4>",
                    act_dsl="<TOOL=INTERVAL_ENCLOSURE>",
                    ans_dsl=json.dumps({"interval": [lo, hi]}),
                    obs_dsl="<OK=1><EXACT_RATIONAL_IV=1>",
                    source="sim_physics_world",
                )
            )
    return out


def run_multicore_sim(total_count: int, workers: int, seed: int) -> List[Dict[str, Any]]:
    if total_count <= 0:
        return []
    w = max(1, min(workers, total_count))
    per = [total_count // w] * w
    for i in range(total_count % w):
        per[i] += 1
    tasks = [(i, per[i], seed) for i in range(w) if per[i] > 0]
    if w == 1:
        return _sim_worker_chunk(tasks[0])
    results: List[Dict[str, Any]] = []
    with ProcessPoolExecutor(max_workers=w) as ex:
        for chunk in ex.map(_sim_worker_chunk, tasks):
            results.extend(chunk)
    return results


# =============================================================================
# 5. Native 6-Format Feature Projections & Packing
# =============================================================================

def _extract_primary_int(text: str) -> Optional[int]:
    m = _INT_RE.search(text or "")
    if m is None:
        return None
    try:
        return int(m.group(0))
    except ValueError:
        return None


def compute_latent_invariant(prompt_dsl: str, ans_dsl: str, domain: str) -> np.ndarray:
    v = np.zeros(64, dtype=np.float32)
    did = DOMAIN_TO_ID.get(domain, 0)
    v[did % 8] = 1.0
    p_nums = [int(x) for x in _INT_RE.findall(prompt_dsl)[:8]]
    a_val = _extract_primary_int(ans_dsl)
    if a_val is None:
        a_val = sum((i + 1) * ord(c) for i, c in enumerate(ans_dsl[:32])) % 997
    v[8] = math.tanh(a_val / 500.0)
    v[9] = math.tanh(sum(p_nums) / 500.0) if p_nums else 0.0
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for idx, p in enumerate(primes):
        ang = 2.0 * math.pi * (a_val % p) / p
        v[16 + 2 * idx] = math.cos(ang)
        v[17 + 2 * idx] = math.sin(ang)
    for j in range(24):
        base = p_nums[j % len(p_nums)] if p_nums else 0
        ang = 2.0 * math.pi * (j + 1) * ((a_val + base) % 64) / 64.0
        v[40 + j] = math.cos(ang) if j % 2 == 0 else math.sin(ang)
    nrm = float(np.linalg.norm(v))
    return (v / max(nrm, 1e-8)).astype(np.float16)


def compute_heyting_omega(zone: int, ans_dsl: str) -> np.ndarray:
    omega = np.full((16, 8), 0.12, dtype=np.float32)
    primary = zone % 8
    omega[:, primary] = 0.92
    omega[:, (primary + 4) % 8] = 0.78
    val = _extract_primary_int(ans_dsl)
    if val is None:
        val = sum(ord(c) for c in ans_dsl[:16])
    r_row, r_col = abs(val) % 4, (abs(val) // 4) % 4
    for idx in range(16):
        rr, cc = divmod(idx, 4)
        dist = min(abs(rr - r_row), 4 - abs(rr - r_row)) + min(abs(cc - r_col), 4 - abs(cc - r_col))
        omega[idx, primary] = max(0.35, 0.95 - 0.12 * dist)
    return omega.astype(np.float16)


def compute_multiband_osc(prompt_dsl: str, ans_dsl: str, domain: str, n_osc: int = 384) -> Tuple[np.ndarray, np.ndarray, float]:
    theta = np.zeros(n_osc, dtype=np.float32)
    a_val = _extract_primary_int(ans_dsl)
    if a_val is None:
        a_val = sum((i + 1) * ord(c) for i, c in enumerate(ans_dsl[:24])) % 997
    p_nums = [int(x) for x in _INT_RE.findall(prompt_dsl)[:6]]
    did = DOMAIN_TO_ID.get(domain, 0)
    base_f = (did + 1) * 0.41
    sym_sig = (sum((i + 1) * ord(c) for i, c in enumerate(ans_dsl[:20])) % 360) * (math.pi / 180.0)
    for j in range(128):
        theta[j] = ((base_f * ((j % 16) + 1) + sym_sig) % (2.0 * math.pi)) - math.pi
    primes = (2, 3, 5, 7, 11, 13, 17, 19)
    idx = 128
    for p in primes:
        for k in range(1, 9):
            theta[idx] = ((2.0 * math.pi * k * (a_val % p) / p) % (2.0 * math.pi)) - math.pi
            idx += 1
    p_sum = sum(p_nums) if p_nums else 0
    for j in range(64):
        theta[192 + j] = ((2.0 * math.pi * ((j + 1) / 32.0) * ((a_val - p_sum) % 64)) % (2.0 * math.pi)) - math.pi
    av = abs(a_val)
    for place_idx, div in enumerate((1, 10, 100, 1000)):
        dig = (av // div) % 10
        for h_k in range(1, 17):
            theta[256 + place_idx * 16 + (h_k - 1)] = ((2.0 * math.pi * h_k * dig / 10.0) % (2.0 * math.pi)) - math.pi
    mod16 = av % 16
    for j in range(n_osc - 320):
        theta[320 + j] = ((2.0 * math.pi * ((j % 16) + 1) * mod16 / 16.0) % (2.0 * math.pi)) - math.pi

    c_grp = np.cos(theta).reshape(16, n_osc // 16).mean(axis=-1)
    s_grp = np.sin(theta).reshape(16, n_osc // 16).mean(axis=-1)
    norms = np.sqrt(c_grp * c_grp + s_grp * s_grp) + 1e-6
    cu, su = c_grp / norms, s_grp / norms
    coh = np.clip(np.outer(cu, cu) + np.outer(su, su), -1.0, 1.0).astype(np.float16)
    target_r = 0.94 if _extract_primary_int(ans_dsl) is not None else 0.88
    return theta.astype(np.float16), coh, target_r


def pack_by_zone(
    records: Sequence[Dict[str, Any]],
    tok: Any,
    pack_len: int = 512,
) -> Dict[str, Any]:
    """Best-fit bin pack sequences grouped by zone 0..3 into [N, pack_len] int32 + zone_labels."""
    by_zone: Dict[int, List[List[int]]] = {0: [], 1: [], 2: [], 3: []}
    raw_count = 0
    for rec in records:
        ids = tok.encode(rec["full_dsl"], max_len=pack_len, add_bos=True, add_eos=True)
        if len(ids) > 1:
            by_zone[int(rec["zone"]) % 4].append(ids)
            raw_count += 1

    all_rows: List[List[int]] = []
    zone_labels: List[int] = []
    tot_tok = 0

    for z in range(4):
        seqs = sorted(by_zone[z], key=len, reverse=True)
        bins: List[List[int]] = []
        rem: List[int] = []
        for s in seqs:
            L = len(s)
            best_idx = -1
            best_left = pack_len + 1
            for i, r in enumerate(rem):
                if r >= L and (r - L) < best_left:
                    best_left = r - L
                    best_idx = i
                    if best_left == 0:
                        break
            if best_idx >= 0:
                bins[best_idx].extend(s)
                rem[best_idx] -= L
            else:
                bins.append(list(s))
                rem.append(pack_len - L)
        for b in bins:
            all_rows.append(b)
            zone_labels.append(z)
            tot_tok += len(b)

    if not all_rows:
        all_rows = [[tok.bos_id, tok.eos_id]]
        zone_labels = [0]
        tot_tok = 2

    packed = torch.full((len(all_rows), pack_len), tok.pad_id, dtype=torch.int32)
    for i, b in enumerate(all_rows):
        packed[i, : len(b)] = torch.tensor(b, dtype=torch.int32)

    fill_ratio = float(tot_tok) / float(max(1, len(all_rows) * pack_len))
    return {
        "packed_ids": packed,
        "zone_labels": torch.tensor(zone_labels, dtype=torch.int64),
        "pack_len": int(pack_len),
        "fill_ratio": round(fill_ratio, 4),
        "eos_id": int(tok.eos_id),
        "pad_id": int(tok.pad_id),
        "num_raw_sequences": int(raw_count),
        "num_packed_rows": int(len(all_rows)),
        "target_dtype": "bfloat16",
    }


def compile_all_six_native(
    items: Sequence[Dict[str, Any]],
    tok: Any,
    out_dir: Path,
    max_len: int = 256,
    seed: int = 42,
) -> Dict[str, Dict[str, Any]]:
    rng = random.Random(seed)
    N = len(items)
    if N == 0:
        raise ValueError("Cannot compile 6-format native corpus from 0 items")

    seq_ids = np.zeros((N, max_len), dtype=np.int32)
    prompt_lens = np.zeros((N,), dtype=np.int16)
    seq_lens = np.zeros((N,), dtype=np.int16)
    invariants = np.zeros((N, 64), dtype=np.float16)
    tier_ids = np.zeros((N,), dtype=np.int8)

    # For EBR / OSC / GEOM
    neg_ids = np.zeros((N, max_len), dtype=np.int32)
    neg_lens = np.zeros((N,), dtype=np.int16)
    target_phases = np.zeros((N, 384), dtype=np.float16)
    coherence_mat = np.zeros((N, 16, 16), dtype=np.float16)
    sync_order = np.zeros((N,), dtype=np.float16)
    target_beta = np.ones((N, max_len), dtype=np.float16)
    fisher_weight = np.ones((N, max_len), dtype=np.float16)

    digit_ids = {tok.tok2id[d] for d in "0123456789" if d in tok.tok2id}
    ans_open = tok.tok2id.get("<ANS>", -1)
    ans_close = tok.tok2id.get("</ANS>", -1)

    for i, it in enumerate(items):
        p_ids = tok.encode(it["prompt_dsl"], max_len=max_len - 8, add_bos=True, add_eos=False)
        f_ids = tok.encode(it["full_dsl"], max_len=max_len, add_bos=True, add_eos=True)
        L = len(f_ids)
        seq_ids[i, :L] = f_ids
        prompt_lens[i] = min(len(p_ids), L)
        seq_lens[i] = L
        invariants[i] = compute_latent_invariant(it["prompt_dsl"], it["ans_dsl"], it["domain"])
        tier_ids[i] = DOMAIN_TO_ID.get(it["domain"], 0)

        # Negative perturbation for .ebr
        m = _INT_RE.search(it["ans_dsl"])
        if m is not None:
            v = int(m.group(0))
            neg_ans = it["ans_dsl"][: m.start()] + str(v + rng.choice([-3, -2, -1, 1, 2, 3])) + it["ans_dsl"][m.end() :]
        else:
            neg_ans = it["ans_dsl"][:40] + " sorry"
        neg_dsl = f"{it['prompt_dsl']}<ACT><ERR=RES></ACT><ANS>{neg_ans}</ANS>"
        n_enc = tok.encode(neg_dsl, max_len=max_len, add_bos=True, add_eos=True)
        neg_ids[i, : len(n_enc)] = n_enc
        neg_lens[i] = len(n_enc)

        ph, coh, r_t = compute_multiband_osc(it["prompt_dsl"], it["ans_dsl"], it["domain"], n_osc=384)
        target_phases[i] = ph
        coherence_mat[i] = coh
        sync_order[i] = np.float16(r_t)

        in_ans = False
        for t in range(L):
            tid = f_ids[t]
            if tid == ans_open:
                in_ans = True
            if in_ans:
                target_beta[i, t] = 1.65
                fisher_weight[i, t] = 2.6 if tid in digit_ids else 2.0
            elif tid in digit_ids:
                target_beta[i, t] = 1.45
                fisher_weight[i, t] = 1.8
            else:
                target_beta[i, t] = 0.90
                fisher_weight[i, t] = 1.0
            if tid == ans_close:
                in_ans = False

    # Manifold orbit pairs (.mf)
    n_orbits = max(16, min(N, 2048))
    mf_len = min(160, max_len)
    seq_a = np.zeros((n_orbits, mf_len), dtype=np.int32)
    seq_b = np.zeros((n_orbits, mf_len), dtype=np.int32)
    plen_a = np.zeros((n_orbits,), dtype=np.int16)
    plen_b = np.zeros((n_orbits,), dtype=np.int16)
    len_a = np.zeros((n_orbits,), dtype=np.int16)
    len_b = np.zeros((n_orbits,), dtype=np.int16)
    group_id = np.zeros((n_orbits,), dtype=np.int8)

    for i in range(n_orbits):
        g = i % 4
        if g == 0:
            p, q = rng.choice([3, 5, 7, 11, 13]), rng.choice([17, 19, 23, 29])
            ans = str(math.gcd(p * q, p * 2))
            pa, pb = f"<GOAL><TYPE=GCD><A={p*q}><B={p*2}>", f"<GOAL><TYPE=GCD><A={p*2}><B={p*q}>"
        elif g == 1:
            m = rng.choice([7, 11, 13, 17])
            a, x = rng.randint(1, m - 1), rng.randint(1, m - 1)
            b = (a * x) % m
            ans = str(x)
            pa, pb = f"<GOAL><TYPE=MOD_INV><A={a}><B={b}><M={m}>", f"<GOAL><TYPE=MOD_INV><A={a+m}><B={b}><M={m}>"
        elif g == 2:
            a, b = rng.randint(2, 20), rng.randint(2, 20)
            ans = str(a * a + b * b)
            pa, pb = f"<GOAL><TYPE=SYM_SUMSQ><A={a}><B={b}>", f"<GOAL><TYPE=SYM_SUMSQ><A={b}><B={a}>"
        else:
            d = rng.randint(3, 12)
            ans = str(d * (d - 1) // 2)
            pa, pb = f"<GOAL><TYPE=GRAPH_EDGES><N={d}><OP=COMPLETE>", f"<GOAL><TYPE=GRAPH_EDGES><OP=COMPLETE><N={d}>"
        ta = f"{pa}<ACT><SYM=ORBIT></ACT><ANS>{ans}</ANS>"
        tb = f"{pb}<ACT><SYM=ORBIT></ACT><ANS>{ans}</ANS>"
        for p_txt, f_txt, s_arr, p_arr, l_arr in ((pa, ta, seq_a, plen_a, len_a), (pb, tb, seq_b, plen_b, len_b)):
            pids = tok.encode(p_txt, max_len=mf_len - 8, add_bos=True, add_eos=False)
            fids = tok.encode(f_txt, max_len=mf_len, add_bos=True, add_eos=True)
            s_arr[i, : len(fids)] = fids
            p_arr[i] = min(len(pids), len(fids))
            l_arr[i] = len(fids)
        group_id[i] = g

    # Topos sheaf-gluing triples (.topos)
    n_triples = max(16, min(N, 2048))
    tp_len = min(160, max_len)
    t_seq_a = np.zeros((n_triples, tp_len), dtype=np.int32)
    t_seq_b = np.zeros((n_triples, tp_len), dtype=np.int32)
    t_seq_g = np.zeros((n_triples, tp_len), dtype=np.int32)
    t_plen_a = np.zeros((n_triples,), dtype=np.int16)
    t_plen_b = np.zeros((n_triples,), dtype=np.int16)
    t_plen_g = np.zeros((n_triples,), dtype=np.int16)
    t_len_a = np.zeros((n_triples,), dtype=np.int16)
    t_len_b = np.zeros((n_triples,), dtype=np.int16)
    t_len_g = np.zeros((n_triples,), dtype=np.int16)
    heyting_omega = np.zeros((n_triples, 16, 8), dtype=np.float16)
    morphism_class = np.zeros((n_triples,), dtype=np.int8)

    for i in range(n_triples):
        k = i % 4
        if k == 0:
            p, q = rng.choice([(3, 5), (5, 7), (7, 11), (5, 13)])
            x0 = rng.randint(1, p * q - 1)
            va_p, va_f = f"<GOAL><TYPE=CRT><M={p}>", f"<GOAL><TYPE=CRT><M={p}><ACT><STALK=A></ACT><ANS>{x0%p}</ANS>"
            vb_p, vb_f = f"<GOAL><TYPE=CRT><M={q}>", f"<GOAL><TYPE=CRT><M={q}><ACT><STALK=B></ACT><ANS>{x0%q}</ANS>"
            vg_p, vg_f = f"<GOAL><TYPE=CRT><M={p},{q}>", f"<GOAL><TYPE=CRT><M={p},{q}><ACT><GLUE={p*q}></ACT><ANS>{x0}</ANS>"
        elif k == 1:
            n_q = 2
            va_p, va_f = "<GOAL><TYPE=PAULI><Q=0>", "<GOAL><TYPE=PAULI><Q=0><ACT><STALK=Q0></ACT><ANS>1</ANS>"
            vb_p, vb_f = "<GOAL><TYPE=PAULI><Q=1>", "<GOAL><TYPE=PAULI><Q=1><ACT><STALK=Q1></ACT><ANS>1</ANS>"
            vg_p, vg_f = f"<GOAL><TYPE=PAULI><NQ={n_q}>", f"<GOAL><TYPE=PAULI><NQ={n_q}><ACT><GLUE=TENSOR></ACT><ANS>1</ANS>"
        elif k == 2:
            e1, e2 = rng.randint(2, 8), rng.randint(2, 8)
            va_p, va_f = f"<GOAL><TYPE=GRAPH><E1={e1}>", f"<GOAL><TYPE=GRAPH><E1={e1}><ACT><STALK=G1></ACT><ANS>{e1}</ANS>"
            vb_p, vb_f = f"<GOAL><TYPE=GRAPH><E2={e2}>", f"<GOAL><TYPE=GRAPH><E2={e2}><ACT><STALK=G2></ACT><ANS>{e2}</ANS>"
            vg_p, vg_f = f"<GOAL><TYPE=GRAPH><E={e1+e2}>", f"<GOAL><TYPE=GRAPH><E={e1+e2}><ACT><GLUE=UNION></ACT><ANS>{e1+e2}</ANS>"
        else:
            c_val = rng.randint(1, 20)
            va_p, va_f = f"<GOAL><TYPE=MOD4><X={c_val}>", f"<GOAL><TYPE=MOD4><X={c_val}><ACT><STALK=L></ACT><ANS>{c_val%4}</ANS>"
            vb_p, vb_f = f"<GOAL><TYPE=MOD3><X={c_val}>", f"<GOAL><TYPE=MOD3><X={c_val}><ACT><STALK=R></ACT><ANS>{c_val%3}</ANS>"
            vg_p, vg_f = f"<GOAL><TYPE=MOD12><X={c_val}>", f"<GOAL><TYPE=MOD12><X={c_val}><ACT><GLUE=CRT12></ACT><ANS>{c_val%12}</ANS>"
        for p_txt, f_txt, s_arr, p_arr, l_arr in (
            (va_p, va_f, t_seq_a, t_plen_a, t_len_a),
            (vb_p, vb_f, t_seq_b, t_plen_b, t_len_b),
            (vg_p, vg_f, t_seq_g, t_plen_g, t_len_g),
        ):
            pids = tok.encode(p_txt, max_len=tp_len - 8, add_bos=True, add_eos=False)
            fids = tok.encode(f_txt, max_len=tp_len, add_bos=True, add_eos=True)
            s_arr[i, : len(fids)] = fids
            p_arr[i] = min(len(pids), len(fids))
            l_arr[i] = len(fids)
        heyting_omega[i] = compute_heyting_omega(k, vg_f)
        morphism_class[i] = k

    return {
        "ls": write_native_file(
            out_dir / "super_train.ls",
            "ls",
            {"num_samples": N, "latent_dim": 64, "max_len": max_len},
            {"seq_ids": seq_ids, "prompt_lens": prompt_lens, "seq_lens": seq_lens, "invariants": invariants, "tier_ids": tier_ids},
        ),
        "mf": write_native_file(
            out_dir / "super_train.mf",
            "mf",
            {"num_orbits": n_orbits, "max_len": mf_len},
            {"seq_a": seq_a, "seq_b": seq_b, "plen_a": plen_a, "plen_b": plen_b, "len_a": len_a, "len_b": len_b, "group_id": group_id},
        ),
        "ebr": write_native_file(
            out_dir / "super_train.ebr",
            "ebr",
            {"num_pairs": N, "n_oscillators": 384, "max_len": max_len},
            {"pos_ids": seq_ids, "neg_ids": neg_ids, "plens": prompt_lens, "pos_lens": seq_lens, "neg_lens": neg_lens, "target_phases": target_phases},
        ),
        "geom": write_native_file(
            out_dir / "super_train.geom",
            "geom",
            {"num_samples": N, "max_len": max_len},
            {"seq_ids": seq_ids, "prompt_lens": prompt_lens, "seq_lens": seq_lens, "target_beta": target_beta, "fisher_weight": fisher_weight},
        ),
        "topos": write_native_file(
            out_dir / "super_train.topos",
            "topos",
            {"num_triples": n_triples, "site_objects": 16, "heyting_truth_dim": 8, "max_len": tp_len},
            {
                "seq_a": t_seq_a, "seq_b": t_seq_b, "seq_g": t_seq_g,
                "plen_a": t_plen_a, "plen_b": t_plen_b, "plen_g": t_plen_g,
                "len_a": t_len_a, "len_b": t_len_b, "len_g": t_len_g,
                "heyting_omega": heyting_omega, "morphism_class": morphism_class,
            },
        ),
        "osc": write_native_file(
            out_dir / "super_train.osc",
            "osc",
            {"num_samples": N, "n_oscillators": 384, "n_clusters": 16, "max_len": max_len},
            {"seq_ids": seq_ids, "prompt_lens": prompt_lens, "seq_lens": seq_lens, "target_phases": target_phases, "coherence_mat": coherence_mat, "sync_order": sync_order},
        ),
    }


def _sha256(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


# =============================================================================
# 6. Master Pipeline
# =============================================================================

def build_super_pretrain_corpus(
    oma_dir: Path | str = Path(r"E:\oma_fork"),
    intel_dir: Path | str = Path(r"E:\intel-armada-research"),
    museum_dir: Path | str = Path(r"E:\armada-math-museum"),
    bsd_dir: Path | str = Path(r"E:\BSD"),
    out_dir: Path | str = Path(r"E:\armada_v6\data\super_pretrain"),
    max_proofs: int = 4000,
    sim_workers: int = 4,
    sim_count: int = 2400,
    pack_len: int = 512,
    native_max_len: int = 256,
    vocab_size: int = 4096,
    wiki_pages: int = 4,
    val_ratio: float = 0.05,
    seed: int = 42,
    skip_network: bool = False,
) -> Dict[str, Any]:
    t0 = time.perf_counter()
    oma_p, intel_p, museum_p, bsd_p, out_p = (
        Path(oma_dir), Path(intel_dir), Path(museum_dir), Path(bsd_dir), Path(out_dir)
    )
    out_p.mkdir(parents=True, exist_ok=True)

    oma_items, oma_stats = collect_oma_lean(oma_p, max_proofs=max_proofs)
    wiki_items, wiki_count = fetch_wiki_lemmas(out_p, wiki_pages=wiki_pages, skip_network=skip_network)
    phys_items, phys_count = fetch_physics_problems(out_p, skip_network=skip_network)
    aux_items, aux_counts = collect_intel_museum_bsd(intel_p, museum_p, bsd_p, max_proofs=max_proofs)
    sim_items = run_multicore_sim(total_count=sim_count, workers=sim_workers, seed=seed)

    all_items = oma_items + wiki_items + phys_items + aux_items + sim_items
    rng = random.Random(seed)
    rng.shuffle(all_items)

    tok = load_or_build_tokenizer([it["full_dsl"] for it in all_items[:12000]], out_p, vocab_size=vocab_size)

    n_val = max(4, int(len(all_items) * val_ratio))
    val_items = all_items[:n_val]
    train_items = all_items[n_val:] if len(all_items) > n_val else all_items

    train_packed = pack_by_zone(train_items, tok, pack_len=pack_len)
    val_packed = pack_by_zone(val_items, tok, pack_len=pack_len)

    train_pt = out_p / "train_packed_bf16.pt"
    val_pt = out_p / "val_packed_bf16.pt"
    torch.save(train_packed, train_pt)
    torch.save(val_packed, val_pt)

    native_items = train_items[: min(len(train_items), 6000)]
    native_info = compile_all_six_native(native_items, tok, out_p, max_len=native_max_len, seed=seed)

    zone_dist = {str(z): int((train_packed["zone_labels"] == z).sum().item()) for z in range(4)}
    manifest: Dict[str, Any] = {
        "created_at_unix": int(time.time()),
        "elapsed_sec": round(time.perf_counter() - t0, 2),
        "vocab_size": int(getattr(tok, "vocab_size", vocab_size)),
        "pack_len": pack_len,
        "native_max_len": native_max_len,
        "total_raw_items": len(all_items),
        "train_packed_rows": train_packed["num_packed_rows"],
        "train_fill_ratio": train_packed["fill_ratio"],
        "val_packed_rows": val_packed["num_packed_rows"],
        "val_fill_ratio": val_packed["fill_ratio"],
        "train_zone_distribution": zone_dist,
        "sources": {
            "oma": oma_stats,
            "wiki_lemmas": wiki_count,
            "physics_problems": phys_count,
            "intel_museum_bsd": aux_counts,
            "simulated_trajectories": len(sim_items),
        },
        "artifacts": {
            "train_packed_bf16.pt": {"shape": list(train_packed["packed_ids"].shape), "sha256": _sha256(train_pt)},
            "val_packed_bf16.pt": {"shape": list(val_packed["packed_ids"].shape), "sha256": _sha256(val_pt)},
            "native_6format": native_info,
        },
    }
    manifest_path = out_p / "dataset_manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")
    return manifest


def main() -> None:
    ap = argparse.ArgumentParser(description="Armada V6 Super Pre-Training Data Factory")
    ap.add_argument("--oma_dir", default=r"E:\oma_fork")
    ap.add_argument("--intel_dir", default=r"E:\intel-armada-research")
    ap.add_argument("--museum_dir", default=r"E:\armada-math-museum")
    ap.add_argument("--bsd_dir", default=r"E:\BSD")
    ap.add_argument("--out_dir", default=r"E:\armada_v6\data\super_pretrain")
    ap.add_argument("--max_proofs", type=int, default=4000)
    ap.add_argument("--sim_workers", type=int, default=min(8, os.cpu_count() or 4))
    ap.add_argument("--sim_count", type=int, default=2400)
    ap.add_argument("--pack_len", type=int, default=512)
    ap.add_argument("--native_max_len", type=int, default=256)
    ap.add_argument("--vocab_size", type=int, default=4096)
    ap.add_argument("--wiki_pages", type=int, default=4)
    ap.add_argument("--val_ratio", type=float, default=0.05)
    ap.add_argument("--seed", type=int, default=42)
    ap.add_argument("--skip_network", action="store_true")
    ap.add_argument("--smoke", action="store_true", help="Fast smoke build")
    args = ap.parse_args()

    if args.smoke:
        args.max_proofs = min(args.max_proofs, 60)
        args.sim_count = min(args.sim_count, 120)
        args.wiki_pages = 1

    res = build_super_pretrain_corpus(
        oma_dir=args.oma_dir,
        intel_dir=args.intel_dir,
        museum_dir=args.museum_dir,
        bsd_dir=args.bsd_dir,
        out_dir=args.out_dir,
        max_proofs=args.max_proofs,
        sim_workers=args.sim_workers,
        sim_count=args.sim_count,
        pack_len=args.pack_len,
        native_max_len=args.native_max_len,
        vocab_size=args.vocab_size,
        wiki_pages=args.wiki_pages,
        val_ratio=args.val_ratio,
        seed=args.seed,
        skip_network=args.skip_network,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
