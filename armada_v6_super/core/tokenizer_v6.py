"""Deterministic Byte-Safe Math + Physics + Lean 4 + DSL BPE Tokenizer for Armada V6.

Features:
  - Fixed Special Tokens (IDs 0..11):
      <PAD>, <BOS>, <EOS>, <PROB>, <MATH_WORLD>, <PHYSICS>, <WIKI>,
      <WITNESS>, <OBSTRUCTION>, <LEAN>, <PROOF>, <H1_CHECK>
  - Lossless UTF-8 Byte Fallback Alphabet (IDs 12..267) -> zero <UNK>, exact round-trip for all Unicode.
  - Fast heap-accelerated inverted-index `train_bpe(...)` from corpus files/dirs/strings.
  - Instant JSON save/load and built-in Math/Physics/Lean 4/DSL seed vocabulary when used standalone.
"""

from __future__ import annotations

from collections import Counter, defaultdict
import heapq
import json
from pathlib import Path
import re
from typing import Dict, Iterable, List, Optional, Sequence, Tuple, Union


SPECIAL_TOKENS: Tuple[str, ...] = (
    "<PAD>",
    "<BOS>",
    "<EOS>",
    "<PROB>",
    "<MATH_WORLD>",
    "<PHYSICS>",
    "<WIKI>",
    "<WITNESS>",
    "<OBSTRUCTION>",
    "<LEAN>",
    "<PROOF>",
    "<H1_CHECK>",
)

PAD_ID = 0
BOS_ID = 1
EOS_ID = 2
BYTE_OFFSET = len(SPECIAL_TOKENS)  # 12
NUM_BYTE_TOKENS = 256
BASE_VOCAB_END = BYTE_OFFSET + NUM_BYTE_TOKENS  # 268

# Curated Math + Physics + Lean 4 + DSL seed tokens (merged as deterministic byte chains when seeding)
DOMAIN_SEED_TOKENS: Tuple[str, ...] = (
    # Lean 4 keywords & tactics
    "theorem", "lemma", "def", "example", "structure", "class", "instance", "inductive",
    "where", "by", "have", "let", "show", "from", "fun", "match", "with", "if", "then", "else",
    "forall", "exists", "Prop", "Type", "Sort", "Nat", "Int", "Rat", "Real", "Complex",
    "Fin", "ZMod", "List", "Set", "Finset", "Multiset", "Polynomial", "Matrix", "Vector",
    "Group", "Ring", "CommRing", "Field", "Module", "TopSpace", "MetricSpace", "Sheaf",
    "simp", "ring", "linarith", "nlinarith", "omega", "norm_num", "positivity", "ring_nf",
    "exact", "apply", "intro", "intros", "rcases", "obtain", "cases", "induction", "rw",
    "calc", "refine", "constructor", "ext", "funext", "congr", "aesop", "decide", "tauto",
    "contradiction", "exfalso", "trivial", "assumption", "aesop_cat", "abel", "group",
    "import", "open", "namespace", "section", "end", "variable", "noncomputable", "private",
    "Mathlib", "Std", "Lean", ":= ", " -> ", " => ", " <-> ", " |- ", " <= ", " >= ", " != ",
    "/\\", "\\/", "::", "++", "==", "**", "//",
    # Math & Number Theory / Algebra / Topology / Graph Theory
    "mod", "gcd", "lcm", "prime", "primes", "totient", "phi", "zeta", "elliptic", "curve",
    "modular", "congruence", "residue", "quadratic", "legendre", "jacobi", "discriminant",
    "determinant", "eigenvalue", "eigenvector", "trace", "rank", "kernel", "image", "quotient",
    "isomorphism", "homomorphism", "functor", "natural", "adjoint", "limit", "colimit",
    "sheaf", "stalk", "presheaf", "cohomology", "coboundary", "obstruction", "heyting",
    "topos", "manifold", "hyperbolic", "lorentz", "hypersphere", "stiefel", "cayley",
    "symplectic", "hamiltonian", "lagrangian", "geodesic", "curvature", "metric", "tensor",
    "graph", "vertex", "vertices", "edge", "edges", "cycle", "cycles", "tree", "forest",
    "bipartite", "planar", "chromatic", "clique", "matching", "degree", "connected",
    "bijection", "permutation", "combination", "binomial", "generating", "recurrence",
    # Physics & Dynamical Systems
    "energy", "momentum", "angular", "kinetic", "potential", "entropy", "free_energy",
    "hamilton", "poisson", "kuramoto", "oscillator", "phase", "frequency", "resonance",
    "lyapunov", "attractor", "equilibrium", "stability", "bifurcation", "wave", "carrier",
    "quantum", "operator", "commutator", "hermitian", "unitary", "orthogonal", "eigenstate",
    "field", "gauge", "flux", "divergence", "curl", "gradient", "laplacian", "boltzmann",
    "partition", "temperature", "inverse_temp", "fisher", "kl_div", "action", "noether",
    # LaTeX & DSL syntax
    "\\frac", "\\sum", "\\prod", "\\int", "\\partial", "\\nabla", "\\equiv", "\\pmod",
    "\\sqrt", "\\left", "\\right", "\\forall", "\\exists", "\\implies", "\\iff", "\\in",
    "\\notin", "\\subset", "\\subseteq", "\\cup", "\\cap", "\\cdot", "\\times", "\\otimes",
    "\\mathbb{N}", "\\mathbb{Z}", "\\mathbb{Q}", "\\mathbb{R}", "\\mathbb{C}",
    "\\alpha", "\\beta", "\\gamma", "\\delta", "\\epsilon", "\\theta", "\\lambda", "\\mu",
    "\\sigma", "\\omega", "\\phi", "\\psi", "\\kappa", "\\rho", "\\tau", "\\chi",
    # Common prose / reasoning connectors (space-prefixed for BPE efficiency)
    " the", " and", " for", " that", " with", " from", " this", " where", " since", " thus",
    " hence", " therefore", " because", " prove", " proof", " witness", " counterexample",
    " modulo", " implies", " equals", " bound", " bounded", " exists", " unique", " every",
    " all", " sum", " product", " matrix", " vector", " space", " ring", " group", " field",
    " function", " sequence", " series", " limit", " converge", " theorem", " lemma",
    "  ", "    ", "\n\n", " = ", " + ", " - ", " * ", " / ", " ^ ", ", ", ". ", ": ", "; ",
    " (", " )", " [", " ]", " {", " }",
)

_PRETOK_PATTERN = re.compile(
    r":=|->|=>|<->|\|-|<=|>=|!=|==|::|/\\|\\/"
    r"|\?\:[a-zA-Z0-9_]+"
    r"| ?[A-Za-z_\u0370-\u03FF\u2100-\u214F\u2200-\u22FF\u27E8\u27E9']+"
    r"|\d"
    r"| +|\r?\n|\t+"
    r"|.",
    flags=re.DOTALL,
)


def _iter_corpus_texts(sources: Union[str, Path, Sequence[Union[str, Path]]]) -> Iterable[str]:
    items = [sources] if isinstance(sources, (str, Path)) else list(sources)
    for item in items:
        if isinstance(item, Path) or (isinstance(item, str) and len(item) < 512 and Path(item).exists()):
            p = Path(item)
            if p.is_dir():
                for fp in sorted(p.rglob("*")):
                    if fp.is_file() and fp.suffix.lower() in (".txt", ".md", ".lean", ".py", ".jsonl", ".json"):
                        yield from _read_text_file(fp)
            elif p.is_file():
                yield from _read_text_file(p)
        else:
            yield str(item)


def _read_text_file(path: Path) -> Iterable[str]:
    if path.suffix.lower() == ".jsonl":
        with open(path, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                s = line.strip()
                if not s:
                    continue
                try:
                    obj = json.loads(s)
                    if isinstance(obj, dict):
                        for k in ("text", "content", "prompt", "solution", "proof", "code", "problem"):
                            if k in obj and isinstance(obj[k], str):
                                yield obj[k]
                    elif isinstance(obj, str):
                        yield obj
                except json.JSONDecodeError:
                    yield s
    else:
        yield path.read_text(encoding="utf-8", errors="replace")


class ArmadaV6Tokenizer:
    """Deterministic Math + Physics + Lean 4 + DSL BPE Tokenizer with 100% Byte Fallback."""

    def __init__(
        self,
        vocab_size: int = 4096,
        special_tokens: Sequence[str] = SPECIAL_TOKENS,
        merges: Optional[List[Tuple[int, int]]] = None,
        seed_domain: bool = True,
    ):
        self.target_vocab_size = int(vocab_size)
        self.special_tokens: Tuple[str, ...] = tuple(special_tokens)
        assert self.target_vocab_size >= len(self.special_tokens) + NUM_BYTE_TOKENS, (
            f"vocab_size must be >= {len(self.special_tokens) + NUM_BYTE_TOKENS}"
        )

        self.special_to_id: Dict[str, int] = {tok: i for i, tok in enumerate(self.special_tokens)}
        self.id_to_special: Dict[int, str] = {i: tok for i, tok in enumerate(self.special_tokens)}
        self.byte_offset: int = len(self.special_tokens)

        escaped = sorted((re.escape(t) for t in self.special_tokens), key=len, reverse=True)
        self._special_re = re.compile("(" + "|".join(escaped) + ")")

        self.merges: List[Tuple[int, int]] = []
        self.merge_ranks: Dict[Tuple[int, int], int] = {}
        self.merge_to_id: Dict[Tuple[int, int], int] = {}
        self.token_bytes: List[bytes] = [b"" for _ in range(self.byte_offset)] + [
            bytes([b]) for b in range(NUM_BYTE_TOKENS)
        ]
        self.bytes_to_id: Dict[bytes, int] = {
            bytes([b]): self.byte_offset + b for b in range(NUM_BYTE_TOKENS)
        }

        if merges is not None:
            for pair in merges:
                self._register_merge(int(pair[0]), int(pair[1]))
        elif seed_domain:
            self._seed_domain_merges()

        self._piece_cache: Dict[str, List[int]] = {}

    def _register_merge(self, a: int, b: int) -> int:
        pair = (a, b)
        if pair in self.merge_to_id:
            return self.merge_to_id[pair]
        new_id = len(self.token_bytes)
        merged_bytes = self.token_bytes[a] + self.token_bytes[b]
        self.merges.append(pair)
        self.merge_ranks[pair] = len(self.merges) - 1
        self.merge_to_id[pair] = new_id
        self.token_bytes.append(merged_bytes)
        if merged_bytes not in self.bytes_to_id:
            self.bytes_to_id[merged_bytes] = new_id
        return new_id

    def _seed_domain_merges(self) -> None:
        """Deterministically register byte-pair merges for Math/Physics/Lean/DSL seed tokens."""
        for tok_str in DOMAIN_SEED_TOKENS:
            if len(self.token_bytes) >= self.target_vocab_size:
                break
            raw = tok_str.encode("utf-8")
            if len(raw) < 2:
                continue
            ids = [self.byte_offset + b for b in raw]
            while len(ids) > 1:
                if len(self.token_bytes) >= self.target_vocab_size:
                    break
                # Apply already-registered merges greedily first
                best_idx = -1
                best_rank = 1 << 30
                for idx in range(len(ids) - 1):
                    r = self.merge_ranks.get((ids[idx], ids[idx + 1]))
                    if r is not None and r < best_rank:
                        best_rank = r
                        best_idx = idx
                if best_idx >= 0:
                    nid = self.merge_to_id[(ids[best_idx], ids[best_idx + 1])]
                    ids = ids[:best_idx] + [nid] + ids[best_idx + 2 :]
                else:
                    # Register leftmost unmerged pair deterministically
                    nid = self._register_merge(ids[0], ids[1])
                    ids = [nid] + ids[2:]

    @property
    def vocab_size(self) -> int:
        return len(self.token_bytes)

    @property
    def pad_id(self) -> int:
        return self.special_to_id.get("<PAD>", 0)

    @property
    def bos_id(self) -> int:
        return self.special_to_id.get("<BOS>", 1)

    @property
    def eos_id(self) -> int:
        return self.special_to_id.get("<EOS>", 2)

    def token_id(self, token: str) -> Optional[int]:
        if token in self.special_to_id:
            return self.special_to_id[token]
        return self.bytes_to_id.get(token.encode("utf-8"))

    def id_to_token_str(self, idx: int) -> str:
        if idx in self.id_to_special:
            return self.id_to_special[idx]
        if 0 <= idx < len(self.token_bytes):
            return self.token_bytes[idx].decode("utf-8", errors="replace")
        return ""

    def _bpe_encode_piece(self, piece: str) -> List[int]:
        cached = self._piece_cache.get(piece)
        if cached is not None:
            return cached
        raw = piece.encode("utf-8")
        if not raw:
            return []
        ids = [self.byte_offset + b for b in raw]
        if len(ids) >= 2 and self.merge_ranks:
            while len(ids) >= 2:
                best_pair: Optional[Tuple[int, int]] = None
                best_rank = 1 << 30
                for i in range(len(ids) - 1):
                    pair = (ids[i], ids[i + 1])
                    rk = self.merge_ranks.get(pair)
                    if rk is not None and rk < best_rank:
                        best_rank = rk
                        best_pair = pair
                if best_pair is None:
                    break
                new_id = self.merge_to_id[best_pair]
                a, b = best_pair
                merged: List[int] = []
                i = 0
                n = len(ids)
                while i < n:
                    if i + 1 < n and ids[i] == a and ids[i + 1] == b:
                        merged.append(new_id)
                        i += 2
                    else:
                        merged.append(ids[i])
                        i += 1
                ids = merged
        if len(self._piece_cache) < 65536:
            self._piece_cache[piece] = ids
        return ids

    def encode(
        self,
        text: str,
        add_bos: bool = False,
        add_eos: bool = False,
    ) -> List[int]:
        out: List[int] = [self.bos_id] if add_bos else []
        if text:
            for chunk in self._special_re.split(text):
                if not chunk:
                    continue
                sp = self.special_to_id.get(chunk)
                if sp is not None:
                    out.append(sp)
                else:
                    for m in _PRETOK_PATTERN.finditer(chunk):
                        out.extend(self._bpe_encode_piece(m.group(0)))
        if add_eos:
            out.append(self.eos_id)
        return out

    def encode_batch(
        self,
        texts: Sequence[str],
        add_bos: bool = False,
        add_eos: bool = False,
    ) -> List[List[int]]:
        return [self.encode(t, add_bos=add_bos, add_eos=add_eos) for t in texts]

    def decode(self, ids: Sequence[int], skip_special_tokens: bool = False) -> str:
        parts: List[str] = []
        buf = bytearray()
        for tid in ids:
            idx = int(tid)
            if idx in self.id_to_special:
                if buf:
                    parts.append(buf.decode("utf-8", errors="replace"))
                    buf.clear()
                if not skip_special_tokens:
                    parts.append(self.id_to_special[idx])
            elif 0 <= idx < len(self.token_bytes):
                buf.extend(self.token_bytes[idx])
        if buf:
            parts.append(buf.decode("utf-8", errors="replace"))
        return "".join(parts)

    def train_bpe(
        self,
        sources: Union[str, Path, Sequence[Union[str, Path]]],
        vocab_size: Optional[int] = None,
        min_freq: int = 2,
        seed_domain: bool = True,
        max_chars: Optional[int] = None,
    ) -> "ArmadaV6Tokenizer":
        """Train deterministic byte-level BPE merges from files, directories, or strings."""
        target_v = int(vocab_size if vocab_size is not None else self.target_vocab_size)
        self.target_vocab_size = target_v

        # Reset merges & optionally seed domain tokens first (or after corpus merges)
        self.merges = []
        self.merge_ranks = {}
        self.merge_to_id = {}
        self.token_bytes = [b"" for _ in range(self.byte_offset)] + [
            bytes([b]) for b in range(NUM_BYTE_TOKENS)
        ]
        self.bytes_to_id = {bytes([b]): self.byte_offset + b for b in range(NUM_BYTE_TOKENS)}
        self._piece_cache.clear()

        if seed_domain:
            # Reserve at least half of learned budget for corpus BPE when training on real data
            saved_target = self.target_vocab_size
            self.target_vocab_size = min(saved_target, self.byte_offset + NUM_BYTE_TOKENS + 512)
            self._seed_domain_merges()
            self.target_vocab_size = saved_target

        # Collect pre-token frequency table
        piece_counts: Counter[str] = Counter()
        total_chars = 0
        for txt in _iter_corpus_texts(sources):
            if max_chars is not None and total_chars >= max_chars:
                break
            if max_chars is not None and total_chars + len(txt) > max_chars:
                txt = txt[: max_chars - total_chars]
            total_chars += len(txt)
            for chunk in self._special_re.split(txt):
                if not chunk or chunk in self.special_to_id:
                    continue
                for m in _PRETOK_PATTERN.finditer(chunk):
                    p = m.group(0)
                    if len(p.encode("utf-8")) >= 2:
                        piece_counts[p] += 1

        # Apply any existing seeded merges to initial word representations
        words: List[List[int]] = []
        freqs: List[int] = []
        for piece, cnt in sorted(piece_counts.items()):
            seq = self._bpe_encode_piece(piece)
            if len(seq) >= 2:
                words.append(seq)
                freqs.append(cnt)

        pair_counts: Counter[Tuple[int, int]] = Counter()
        pair_words: Dict[Tuple[int, int], set[int]] = defaultdict(set)
        for wid, (w, f) in enumerate(zip(words, freqs)):
            for i in range(len(w) - 1):
                pr = (w[i], w[i + 1])
                pair_counts[pr] += f
                pair_words[pr].add(wid)

        heap: List[Tuple[int, int, int]] = [(-c, pr[0], pr[1]) for pr, c in pair_counts.items() if c >= min_freq]
        heapq.heapify(heap)

        while len(self.token_bytes) < target_v and heap:
            neg_c, a, b = heapq.heappop(heap)
            best_pair = (a, b)
            cur_c = pair_counts.get(best_pair, 0)
            if cur_c < min_freq or cur_c != -neg_c:
                continue

            new_id = self._register_merge(a, b)
            affected = list(pair_words.pop(best_pair, ()))
            pair_counts.pop(best_pair, None)
            touched_pairs: set[Tuple[int, int]] = set()

            for wid in affected:
                w = words[wid]
                f = freqs[wid]
                if len(w) < 2:
                    continue
                # Decrement old pairs in w
                for i in range(len(w) - 1):
                    old_pr = (w[i], w[i + 1])
                    if old_pr != best_pair:
                        pair_counts[old_pr] -= f
                        pair_words[old_pr].discard(wid)
                        touched_pairs.add(old_pr)

                # Merge (a, b) -> new_id in w
                nw: List[int] = []
                i = 0
                n = len(w)
                while i < n:
                    if i + 1 < n and w[i] == a and w[i + 1] == b:
                        nw.append(new_id)
                        i += 2
                    else:
                        nw.append(w[i])
                        i += 1
                words[wid] = nw

                # Increment new pairs in nw
                for i in range(len(nw) - 1):
                    new_pr = (nw[i], nw[i + 1])
                    pair_counts[new_pr] += f
                    pair_words[new_pr].add(wid)
                    touched_pairs.add(new_pr)

            for pr in touched_pairs:
                c = pair_counts.get(pr, 0)
                if c >= min_freq:
                    heapq.heappush(heap, (-c, pr[0], pr[1]))

        self._piece_cache.clear()
        return self

    @classmethod
    def from_corpus(
        cls,
        sources: Union[str, Path, Sequence[Union[str, Path]]],
        vocab_size: int = 4096,
        min_freq: int = 2,
        seed_domain: bool = True,
        max_chars: Optional[int] = None,
    ) -> "ArmadaV6Tokenizer":
        tok = cls(vocab_size=vocab_size, seed_domain=False)
        return tok.train_bpe(
            sources, vocab_size=vocab_size, min_freq=min_freq, seed_domain=seed_domain, max_chars=max_chars
        )

    def save(self, path: Union[str, Path]) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "format": "armada_v6_bpe",
            "version": 1,
            "target_vocab_size": self.target_vocab_size,
            "vocab_size": self.vocab_size,
            "special_tokens": list(self.special_tokens),
            "merges": [[int(a), int(b)] for (a, b) in self.merges],
        }
        p.write_text(json.dumps(payload, ensure_ascii=True, separators=(",", ":")), encoding="utf-8")
        return p

    @classmethod
    def load(cls, path: Union[str, Path]) -> "ArmadaV6Tokenizer":
        p = Path(path)
        data = json.loads(p.read_text(encoding="utf-8"))
        return cls(
            vocab_size=int(data.get("target_vocab_size", 4096)),
            special_tokens=tuple(data.get("special_tokens", SPECIAL_TOKENS)),
            merges=[tuple(pair) for pair in data.get("merges", [])],
            seed_domain=False,
        )
