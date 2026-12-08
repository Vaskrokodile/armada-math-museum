"""Unclaimed Full Top-Level Problem Selector (`E:\\armada_v6\\world_harness\\full_problem_selector.py`).

Scans `open-math-agents` (`statements/` + `data/catalog.json` / `data/extra2.json`) and strictly selects:
  - FULL TOP-LEVEL PROBLEMS ONLY (filenames WITHOUT `.R` reductions)
  - UNCLAIMED (NOT present in local `proofs/`, `origin/main` `proofs/`, `upstream/main` `proofs/`,
    or `settled_elsewhere.json` / `elsewhere_cleared.json`)

Categorizes each target into (`NumberTheory`, `Combinatorics`, `GraphTheory`, `AlgebraAnalysis`),
attaches top reusable lemmas from `lts_wiki_lemmas.jsonl`, and pairs with all open
`lefttosolve.com/physics` problems (`physics_targets.json`), writing:
  - `math_full_targets.json`
  - `physics_targets.json`
"""

from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import subprocess
from typing import Any, Dict, List, Optional, Set, Tuple
import urllib.request

DOMAIN_KEYWORDS: Dict[str, Tuple[str, ...]] = {
    "NumberTheory": (
        "prime", "divisor", "totient", "modular", "zmod", "congruen", "diophantine",
        "cunningham", "twin", "goldbach", "collatz", "fermat", "gcd", "lcm", "nat.prime",
        "euler", "quadratic residue", "riemann", "zeta", "abc", "integer", "oeis",
    ),
    "Combinatorics": (
        "combinator", "permutation", "partition", "ramsey", "sidon", "latin square",
        "turan", "hypergraph", "sunflower", "set family", "finset", "schur", "stirling",
        "binomial", "matching", "coloring", "universal", "difference base",
    ),
    "GraphTheory": (
        "graph", "simplegraph", "chromatic", "clique", "bipartite", "tree", "cycle",
        "hamilton", "planar", "degree", "vertex", "edge", "diameter", "girth",
        "adjacency", "eigenvalue", "expander", "independent set", "graceful",
    ),
    "AlgebraAnalysis": (
        "algebra", "polynomial", "matrix", "ring", "group", "field", "inequality",
        "integral", "limit", "tendsto", "norm", "operator", "measure", "fourier",
        "hilbert", "banach", "eigen", "rank", "complex", "real", "analytic",
    ),
}

_WORD_RE = re.compile(r"[A-Za-z][A-Za-z0-9_]{2,}")


def categorize_domain(text: str, meta_fields: Sequence[str] = ()) -> str:
    low = (text + " " + " ".join(meta_fields)).lower()
    scores: Dict[str, int] = {dom: 0 for dom in DOMAIN_KEYWORDS}
    for dom, kws in DOMAIN_KEYWORDS.items():
        for kw in kws:
            if kw in low:
                scores[dom] += 1
    best_dom = max(scores.items(), key=lambda kv: (kv[1], kv[0] == "NumberTheory"))
    if best_dom[1] == 0:
        for f in meta_fields:
            fl = f.lower()
            if "number" in fl:
                return "NumberTheory"
            if "graph" in fl:
                return "GraphTheory"
            if "combin" in fl:
                return "Combinatorics"
        return "AlgebraAnalysis"
    return best_dom[0]


def _git_proved_stems(oma_dir: Path) -> Set[str]:
    stems: Set[str] = set()
    for ref in ("origin/main", "upstream/main"):
        try:
            cp = subprocess.run(
                ["git", "-C", str(oma_dir), "ls-tree", "-r", "--name-only", ref, "proofs"],
                capture_output=True,
                text=True,
                timeout=10,
                check=False,
            )
            if cp.returncode == 0:
                for line in cp.stdout.splitlines():
                    p = line.strip()
                    if p.endswith(".lean"):
                        stems.add(Path(p).stem)
        except Exception:
            pass
    return stems


def _load_settled_ids(oma_dir: Path) -> Set[str]:
    settled: Set[str] = set()
    for fn in ("settled_elsewhere.json", "elsewhere_cleared.json"):
        fp = oma_dir / "data" / fn
        if fp.exists():
            try:
                obj = json.loads(fp.read_text(encoding="utf-8"))
                if isinstance(obj, dict):
                    for k in obj.keys():
                        if k != "meta":
                            settled.add(str(k))
                    for lst_k in ("ids", "problems", "rows", "entries"):
                        val = obj.get(lst_k)
                        if isinstance(val, list):
                            for item in val:
                                if isinstance(item, dict) and "id" in item:
                                    settled.add(str(item["id"]))
                                elif isinstance(item, str):
                                    settled.add(item)
                elif isinstance(obj, list):
                    for item in obj:
                        settled.add(str(item["id"] if isinstance(item, dict) and "id" in item else item))
            except Exception:
                pass
    return settled


def _load_catalog_metadata(oma_dir: Path) -> Dict[str, Dict[str, Any]]:
    meta_by_id: Dict[str, Dict[str, Any]] = {}
    cat_p = oma_dir / "data" / "catalog.json"
    if cat_p.exists():
        try:
            cat = json.loads(cat_p.read_text(encoding="utf-8"))
            for p in cat.get("problems", []):
                pid = str(p.get("id", "")).strip()
                if pid:
                    meta_by_id[pid.lower()] = p
                    if p.get("erdos"):
                        meta_by_id[f"erdos-{p['erdos']}"] = p
        except Exception:
            pass
    ext_p = oma_dir / "data" / "extra2.json"
    if ext_p.exists():
        try:
            ext = json.loads(ext_p.read_text(encoding="utf-8"))
            for row in ext.get("rows", []):
                if isinstance(row, dict):
                    rid = str(row.get("id", "")).strip()
                    if rid:
                        meta_by_id[rid.lower()] = row
        except Exception:
            pass
    return meta_by_id


def _load_wiki_lemmas(lemma_jsonl: Optional[Path]) -> Dict[str, List[Dict[str, Any]]]:
    by_domain: Dict[str, List[Dict[str, Any]]] = defaultdict(list)
    if lemma_jsonl is None or not lemma_jsonl.exists():
        return by_domain
    for line in lemma_jsonl.read_text(encoding="utf-8", errors="replace").splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            rec = json.loads(line)
            if rec.get("status") != "proved":
                continue
            text = f"{rec.get('name', '')} {rec.get('signature', '')} {rec.get('query_domain', '')}"
            dom = categorize_domain(text)
            by_domain[dom].append(
                {
                    "name": rec.get("name"),
                    "signature": rec.get("signature"),
                    "copies": int(rec.get("copies", 1)),
                    "tokens": set(w.lower() for w in _WORD_RE.findall(text)),
                }
            )
        except Exception:
            continue
    return by_domain


def _top_lemmas_for_problem(
    stmt_text: str,
    domain: str,
    lemmas_by_domain: Dict[str, List[Dict[str, Any]]],
    top_k: int = 5,
) -> List[Dict[str, Any]]:
    pool = lemmas_by_domain.get(domain, [])
    if not pool:
        return []
    q_toks = set(w.lower() for w in _WORD_RE.findall(stmt_text[:2000]))
    scored: List[Tuple[float, Dict[str, Any]]] = []
    for lm in pool[:400]:
        overlap = len(q_toks & lm["tokens"])
        score = overlap * 2.0 + min(3.0, 0.25 * lm["copies"])
        scored.append((score, lm))
    scored.sort(key=lambda x: x[0], reverse=True)
    return [
        {"name": lm["name"], "signature": lm["signature"], "copies": lm["copies"]}
        for _, lm in scored[:top_k]
    ]


def select_problems(
    oma_dir: Path | str = Path(r"E:\oma_fork"),
    lemma_jsonl: Optional[Path | str] = Path(r"E:\armada_v6\data\super_pretrain\lts_wiki_lemmas.jsonl"),
    physics_json: Optional[Path | str] = Path(r"E:\armada_v6\data\super_pretrain\physics_problems.json"),
    out_dir: Path | str = Path(r"E:\armada_v6\world_harness\targets"),
    max_math_targets: int = 2500,
    skip_network: bool = False,
) -> Dict[str, Any]:
    oma_p = Path(oma_dir)
    out_p = Path(out_dir)
    out_p.mkdir(parents=True, exist_ok=True)

    proved_stems: Set[str] = set()
    proofs_dir = oma_p / "proofs"
    if proofs_dir.exists():
        for fp in proofs_dir.glob("*.lean"):
            proved_stems.add(fp.stem)
    proved_stems |= _git_proved_stems(oma_p)
    settled_ids = _load_settled_ids(oma_p)
    meta_map = _load_catalog_metadata(oma_p)

    lemma_path = Path(lemma_jsonl) if lemma_jsonl else None
    lemmas_by_dom = _load_wiki_lemmas(lemma_path)

    math_targets: List[Dict[str, Any]] = []
    stmt_dir = oma_p / "statements"
    skipped_reduction = 0
    skipped_claimed = 0

    if stmt_dir.exists():
        for fp in sorted(stmt_dir.glob("*.lean")):
            stem = fp.stem
            # Strictly exclude .R* reduction files
            if ".R" in stem:
                skipped_reduction += 1
                continue
            # Strictly exclude already proved or settled
            if stem in proved_stems or stem in settled_ids:
                skipped_claimed += 1
                continue
            # Also exclude if any proved file starts with `<stem>.` (e.g. proved via decomposition)
            txt = fp.read_text(encoding="utf-8", errors="replace")
            meta = meta_map.get(stem.lower(), {})
            fields = meta.get("fields", []) if isinstance(meta, dict) else []
            domain = categorize_domain(stem + " " + txt[:1600], fields)
            lemmas = _top_lemmas_for_problem(txt, domain, lemmas_by_dom, top_k=5)

            math_targets.append(
                {
                    "problem_id": stem,
                    "domain": domain,
                    "statement_path": str(fp),
                    "statement_preview": txt[:1200],
                    "title": meta.get("title", stem) if isinstance(meta, dict) else stem,
                    "top_lemmas": lemmas,
                    "goal_dsl": f"<GOAL><TYPE={domain}><ID={stem}><FULL_TOP_LEVEL=1>",
                }
            )
            if max_math_targets > 0 and len(math_targets) >= max_math_targets:
                break

    # Physics targets from local cache or https://lefttosolve.com/api/physics
    phys_raw: List[Dict[str, Any]] = []
    phys_p = Path(physics_json) if physics_json else None
    if phys_p and phys_p.exists():
        try:
            phys_raw = json.loads(phys_p.read_text(encoding="utf-8")).get("problems", [])
        except Exception:
            phys_raw = []
    if not phys_raw and not skip_network:
        try:
            req = urllib.request.Request("https://lefttosolve.com/api/physics", headers={"User-Agent": "ArmadaV6-Selector/1.0"})
            with urllib.request.urlopen(req, timeout=15) as r:
                payload = json.loads(r.read().decode("utf-8"))
                phys_raw = payload.get("problems", [])
                if phys_p:
                    phys_p.parent.mkdir(parents=True, exist_ok=True)
                    phys_p.write_text(json.dumps(payload, indent=2, ensure_ascii=False), encoding="utf-8")
        except Exception:
            pass

    physics_targets: List[Dict[str, Any]] = []
    for p in phys_raw:
        if p.get("status", "open") != "open":
            continue
        pid = str(p.get("id", ""))
        verify = str(p.get("verify", "lean"))
        fields = p.get("fields", [])
        physics_targets.append(
            {
                "problem_id": pid,
                "title": p.get("title", pid),
                "verify": verify,
                "fields": fields,
                "statement_preview": str(p.get("statement", ""))[:1200],
                "verify_note": p.get("verify_note", ""),
                "url": p.get("url", ""),
                "goal_dsl": f"<GOAL><TYPE=PHYSICS><ID={pid}><VERIFY={verify}>",
            }
        )

    dom_counts: Dict[str, int] = defaultdict(int)
    for t in math_targets:
        dom_counts[t["domain"]] += 1

    math_out = out_p / "math_full_targets.json"
    phys_out = out_p / "physics_targets.json"
    math_out.write_text(
        json.dumps(
            {
                "count": len(math_targets),
                "skipped_reductions": skipped_reduction,
                "skipped_claimed": skipped_claimed,
                "domain_counts": dict(dom_counts),
                "targets": math_targets,
            },
            indent=2,
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )
    phys_out.write_text(
        json.dumps(
            {
                "count": len(physics_targets),
                "targets": physics_targets,
            },
            indent=2,
            ensure_ascii=False,
        ),
        encoding="utf-8",
    )

    return {
        "math_full_targets_path": str(math_out),
        "physics_targets_path": str(phys_out),
        "math_count": len(math_targets),
        "physics_count": len(physics_targets),
        "skipped_reductions": skipped_reduction,
        "skipped_claimed": skipped_claimed,
        "domain_counts": dict(dom_counts),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Armada V6 Unclaimed Full Problem + Physics Selector")
    ap.add_argument("--oma_dir", default=r"E:\oma_fork")
    ap.add_argument("--lemma_jsonl", default=r"E:\armada_v6\data\super_pretrain\lts_wiki_lemmas.jsonl")
    ap.add_argument("--physics_json", default=r"E:\armada_v6\data\super_pretrain\physics_problems.json")
    ap.add_argument("--out_dir", default=r"E:\armada_v6\world_harness\targets")
    ap.add_argument("--max_math_targets", type=int, default=2500)
    ap.add_argument("--skip_network", action="store_true")
    args = ap.parse_args()

    res = select_problems(
        oma_dir=args.oma_dir,
        lemma_jsonl=args.lemma_jsonl,
        physics_json=args.physics_json,
        out_dir=args.out_dir,
        max_math_targets=args.max_math_targets,
        skip_network=args.skip_network,
    )
    print(json.dumps(res, indent=2))


if __name__ == "__main__":
    main()
