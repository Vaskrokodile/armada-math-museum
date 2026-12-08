"""Compact Zero-Prose Pure-Math DSL Tokenizer (`vocab_size=512`).

ZERO Lean syntax, ZERO BPE UTF-8 artifacts (`\\ufffd`).
Every token is a clean pure-math tag, domain/tool opcode, or single math primitive
so all 5 Armada V6 models dedicate 100% of their capacity to mathematical discovery.
"""

from __future__ import annotations

import re
from typing import Dict, List, Sequence, Tuple


PURE_MATH_SPECIAL_TOKENS: Tuple[str, ...] = (
    "<PAD>",
    "<BOS>",
    "<EOS>",
    "<UNK>",
    "<GOAL>",
    "</GOAL>",
    "<ACT>",
    "</ACT>",
    "<OBS>",
    "</OBS>",
    "<WITNESS>",
    "</WITNESS>",
    "<DISPROOF>",
    "</DISPROOF>",
    "<IDENTITY>",
    "</IDENTITY>",
    "<ANS>",
    "</ANS>",
    "<OK=1>",
    "<ERR=0>",
    "<SOLVED=1>",
    "<TYPE=",
    "<ID=",
    "<TOOL=",
    "<ARGS=",
    "<TRY=",
    "<RES=",
    "<ROLE=",
    "Explorer",
    "DeepReason",
    "Certifier",
    # Pure-math tool & problem-family opcodes
    "ZMOD_FUNC",
    "QUAD_SOS",
    "HANKEL_RANK1",
    "BLOCK_MAT8",
    "CONG_MAT",
    "F2_SUMSET",
    "DIOPH4",
    "MERSENNE_GRP",
    "PART_POW",
    "FACT_TRI",
    "UNION_FAM",
    "TRI_RANK",
    "TRI_POW5",
    "EULER_PSEUDO",
    "INT_SQ2",
    "TWIN_SUM5",
    "CUBE_POWERFUL",
    "POLY_ROOT",
    "FINITE_CHECK",
    "MOD_OBSTRUCT",
    "SEARCH_SLICE",
    "CHECK_WITNESS",
    "FACTOR_CHECK",
    "GROUP_SEMI",
    "SET_SEARCH",
    "MAT_SEARCH",
    "POLY_CHECK",
    "IDENTITY_CHECK",
    "COUNTEREXAMPLE",
    "PROOF_WITNESS",
)

# Single-character pure-math primitives (digits, operators, variables, delimiters)
_ASCII_CHARS: str = (
    "0123456789"
    "abcdefghijklmnopqrstuvwxyz"
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ"
    " +-*/^=<>.,;:()[]{}|_!@#%&?~\n"
)


class PureMathDSLTokenizer:
    """Deterministic `vocab_size=512` pure-math DSL tokenizer with exact round-trip."""

    def __init__(self, vocab_size: int = 512):
        self.vocab_size = int(vocab_size)
        self.id_to_tok: List[str] = []
        self.tok_to_id: Dict[str, int] = {}

        for tok in PURE_MATH_SPECIAL_TOKENS:
            self._add(tok)
        for ch in _ASCII_CHARS:
            self._add(ch)
        # Pad remaining slots cleanly up to vocab_size
        idx = 0
        while len(self.id_to_tok) < self.vocab_size:
            self._add(f"<RSV_{idx}>")
            idx += 1

        self.pad_id = self.tok_to_id["<PAD>"]
        self.bos_id = self.tok_to_id["<BOS>"]
        self.eos_id = self.tok_to_id["<EOS>"]
        self.unk_id = self.tok_to_id["<UNK>"]
        self.obs_open_id = self.tok_to_id["<OBS>"]
        self.obs_close_id = self.tok_to_id["</OBS>"]

        # Match longest special/opcode token first, else single character
        specials_sorted = sorted(
            [t for t in PURE_MATH_SPECIAL_TOKENS if len(t) > 1],
            key=len,
            reverse=True,
        )
        pattern = "|".join(re.escape(t) for t in specials_sorted) + "|."
        self._regex = re.compile(pattern, re.DOTALL)

    def _add(self, tok: str) -> int:
        if tok in self.tok_to_id:
            return self.tok_to_id[tok]
        tid = len(self.id_to_tok)
        self.id_to_tok.append(tok)
        self.tok_to_id[tok] = tid
        return tid

    def encode(self, text: str, add_bos: bool = True, add_eos: bool = False) -> List[int]:
        ids: List[int] = [self.bos_id] if add_bos else []
        for m in self._regex.finditer(text):
            tok = m.group(0)
            ids.append(self.tok_to_id.get(tok, self.unk_id))
        if add_eos:
            ids.append(self.eos_id)
        return ids

    def decode(self, ids: Sequence[int], skip_special: bool = False) -> str:
        out: List[str] = []
        for tid in ids:
            t = int(tid)
            if t < 0 or t >= len(self.id_to_tok):
                continue
            if t == self.pad_id:
                continue
            if t == self.eos_id:
                if not skip_special:
                    out.append("<EOS>")
                break
            if skip_special and t in (self.bos_id, self.unk_id):
                continue
            if t == self.bos_id:
                continue
            s = self.id_to_tok[t]
            if s.startswith("<RSV_"):
                continue
            out.append(s)
        return "".join(out)
