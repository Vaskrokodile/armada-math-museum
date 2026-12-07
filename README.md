# Armada Mathematical Museum

Interactive Three.js mathematical museum and archival repository containing **all 126 sorry-free Lean 4 proofs** (merged, open PR, claimed elsewhere upstream, and local archive) produced across our `open-math-agents` sprints.

---

## Collection Overview

Every exhibit in this repository compiles without `sorry`, `admit`, or `native_decide`:

| Status | Count | Meaning |
|---|---:|---|
| **Merged & Credited** | 19 | Accepted and merged into `lefttosolve2/open-math-agents` `main` |
| **Open PR** | 7 | Clean single-file PRs open and eligible in the upstream queue |
| **Claimed Elsewhere** | 97 | Valid solutions proved locally (38 open superseded PRs + 59 local proofs including **Yang-Mills `R1.H1`**) whose upstream slots were merged first by other contributors |
| **Unclaimed Archive** | 3 | Valid locally solved proofs not yet present on upstream `main` |
| **Total Solved Exhibits** | **126** | Full collection archived across `proofs/`, `statements/`, and `reductions/` |

### Six Curatorial Wings

- **Millennium & Physics (4):** Yang-Mills Existence & Mass Gap (`R1.H1`), Zauner SIC-POVM (`R1.H1`), Bochner-Riesz Multiplier (`R1.H2.R1.H1`), 3D Euler Regularity (`R1.H1`)
- **Combinatorics & Geometry (17):** Weighing Matrix Conjecture (`R2.H1`), Erdős 101 Pappus & Incidence (`R34.H1`, `R38.H1`), 25 Social Golfers (`mse-69325`), Kusner L1 Conjecture (`R2.H1`), Kakeya Set Conjecture, Toeplitz Inscribed Square, Latin Square Imbalance `1 mod 3`, Polyomino & Square Tilings
- **Number Theory & OEIS (80):** Borelian Algebraic Normality, Cunningham Chains (`Jones`), Agrawal AKS Primality, Odd Perfect Number Conjecture, Lebesgue-Nagell, Erdős 396/1109/1206/233/287/342/359, `oeis-a131012`, and 60 OEIS sequence theorems
- **Graph Theory & Ramsey (8):** Berge-Fulkerson 6 Perfect Matchings, Erdős 60 $C_4$ Supersaturation, Behzad-Vizing Total Coloring, Diagonal Ramsey Exponential Bounds, Graceful Path Labeling (`mse-3089560`)
- **Analysis & Algebra (12):** Optimal Komlós Vector-Balancing Constant (`R1.H3`), Furstenberg $\times 2 \times 3$ Measure Rigidity, arXiv 2020–2026 algebraic geometry & stability conjectures
- **Complexity & Logic (5):** Log-Rank Conjecture (`R1.H1`), OMv Conjecture (`R1.H1`), Polynomial Discrete Logarithm (`R1.H1`), Busy Beaver State Extension (`mse-4932367`)

---

## Repository Structure

```text
armada-math-museum/
├── proofs/                 # All 126 verified Lean 4 proof artifacts (.lean)
├── statements/             # 95 formal Lean 4 statement definitions
├── reductions/             # 131 reduction dependency files imported by proofs
├── public/
│   ├── exhibits/           # 126 rendered 800x600 WebP sculpture plates
│   └── proofs/             # Served Lean 4 proof files for in-browser reading
├── scripts/
│   ├── build_collection.py # Catalog extractor, KaTeX validator & proof archiver
│   ├── capture_exhibits.py # Headless WebGL batch photographer for all 126 plates
│   └── qa_verify.py        # End-to-end Playwright UI & KaTeX verification
└── src/
    ├── components/         # Gallery grid, Hero showcase, KaTeX plaques & Detail room
    ├── data/exhibits.json  # Curated structured metadata for all 126 exhibits
    └── three/              # 16-family Three.js PBR mathematical sculpture engine
```

---

## Running the Museum Website Locally

```bash
npm install
npm run dev
```

To rebuild static production assets into `dist/`:

```bash
npm run build
```
