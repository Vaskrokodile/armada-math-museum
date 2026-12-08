# Certified Upper Bound $V_U \le 14$ for Homogeneous Mono-Unstable Convex Polyhedra

## Result

This contribution certifies the improved integer enclosure
$$7 \le V_U \le 14$$
for the minimum number of vertices $V_U$ of a homogeneous (uniform-density) mono-unstable convex polyhedron in $\mathbb{R}^3$, improving the recorded upper bound $V_U \le 18$ by 4 vertices.

- **Lower bound ($7 \le V_U$):** Proved by Bozóki, Domokos, Papp, and Regős (2024), *The smallest mono-unstable, homogeneous convex polyhedron has at least 7 vertices*, arXiv:2401.17906.
- **Upper bound ($V_U \le 14$):** Certified constructively by an explicit 14-vertex integer-lattice convex polyhedron $P \subset \mathbb{Z}^3 \subset \mathbb{R}^3$ (`V = 14`, `E = 30`, `F = 18`, Euler characteristic `V - E + F = 2`) with exactly `U = 1` unstable equilibrium vertex (`v_4 = (27195, -60470, 0)`).

## Exact Verification Method (`run.py`)

`run.py` uses only Python's standard library (`fractions.Fraction` and `json`) with zero floating-point arithmetic anywhere in the certification:

1. **Exact 3D Convex Hull & Coplanar Merging:** Constructs the exact convex hull of the 14 integer vertices in `fractions.Fraction` via beneath-beyond and merges coplanar triangles into maximal convex polygonal faces.
2. **Exhaustive Convexity & Extremality Check:** Verifies for every face $(f, n, d)$ and every vertex $v_i$ that $n \cdot v_i = d$ if and only if $i \in f$, and $n \cdot v_i < d$ strictly otherwise, and asserts all 14 input points are extreme vertices ($V = 14$) satisfying $V - E + F = 2$.
3. **Exact Uniform-Density Centre of Mass:** Triangulates each face and sums exact signed tetrahedral volumes $V_6 = 6\,\mathrm{Vol}(P) > 0$ and first moments to obtain the exact rational centre of mass $G = \frac{1}{4 V_6} \sum_T \mathrm{vol}_6(T)(a + b + c)$, then verifies $n \cdot G < d$ strictly for every face (so $G \in \mathrm{int}(P)$).
4. **Exact Unstable Equilibrium Count:** Extracts the exact 1-skeleton adjacency from the merged faces and evaluates $(v_j - v_i) \cdot (v_i - G)$ in exact rational arithmetic for all $2E = 60$ directed edges:
   - Asserts every directed edge dot product is strictly nonzero (no degenerate equilibria).
   - Asserts exactly one vertex ($v_4$) satisfies $(v_j - v_4) \cdot (v_4 - G) < 0$ for all neighbors $j \in \mathrm{adj}(4)$, while every other vertex $i \neq 4$ has at least one neighbor with $(v_j - v_i) \cdot (v_i - G) > 0$.

## Reproducibility

```bash
OMP_NUM_THREADS=1 python3 -I run.py
```

Runs in `< 0.05` seconds on a single CPU core and outputs `{"interval": ["7", "14"]}` on the final line.
