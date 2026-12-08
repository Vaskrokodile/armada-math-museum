# Certified Upper Bound on the Growth Constant of Polyiamonds ($\lambda_T \le 3.366$)

## Result
We prove the rigorous enclosure
$$\lambda_T \in [2.85,\; 3.366],$$
where the upper bound $\lambda_T \le 3.366$ improves the previous best proved upper bound $\lambda_T \le 1 + 2z + 3z^2 = 3.6107186\ldots$ ($2z^3 + z^2 = 1$, V. Bui, arXiv:2510.06806, Oct 2025; and $3.6108$ of Barequet, Rote and Shalah 2019) by $0.2447$, and the lower endpoint $2.85$ is the refereed Bui (2023) bound.

## Proof Method (2-Level Sibling-Blocking DFS Recurrence)
1. **Canonical DFS Encoding of Fixed Polyiamonds:**
   Represent the honeycomb lattice (dual of the triangular tiling) as bipartite vertices $(q, r, t) \in \mathbb{Z}^2 \times \{0, 1\}$, where $t=0$ (up-triangle) has neighbours $(q,r,1), (q-1,r,1), (q,r-1,1)$ and $t=1$ (down-triangle) has neighbours $(q,r,0), (q+1,r,0), (q,r+1,0)$. Every fixed polyiamond $A$ has a unique lexicographically smallest site $r_0 = \min A$ under $(r, q, t)$. By point inversion $(q, r, t) \mapsto (-q, -r, 1-t)$ (an exact automorphism of the honeycomb lattice swapping $t=0 \leftrightarrow t=1$), the number of polyiamonds with a down-triangle minimum equals the number with an up-triangle maximum, so $T(n) \le 2 T_{\text{up}}(n)$ and the exponential growth rate $\lambda_T$ is bounded by that of up-rooted polyiamonds.
   Starting from $r_0 = (0,0,0)$ with `BLOCKED` $= \{v : (v_r, v_q, v_t) \le (0,0,0)\}$, run deterministic DFS `EXPAND(u)`: select children $C(u) = (N(u) \setminus \text{BLOCKED}) \cap A$, add $N(u)$ to `BLOCKED`, and recursively expand $c_1, \dots, c_m$.

2. **Monotone Local-Window Relaxation & 2-Level Sibling Blocking:**
   Fix the $D_3$-symmetric radius-5 ball $W = \{p : d_{\text{hc}}((0,0,0), p) \le 5\}$ ($|W| = 46$). Moving to a child $c$ switches parity $t=0 \leftrightarrow t=1$ via the exact point inversion $p \mapsto c - p$ back to the $t=0$ reference frame.
   - Before `EXPAND(c_j)` starts ($j \ge 2$), `EXPAND(c_1), ..., EXPAND(c_{j-1})` have completed, so $c_i$ and $N(c_i)$ are guaranteed to be in `BLOCKED` for all $i < j$.
   - Partitioning $c_1$'s subtree by its immediate child set $S_1$, every $d \in S_1$ is also expanded before `EXPAND(c_2)` starts, so $\bigcup_{d \in S_1} (\{d\} \cup N(d))$ is also guaranteed to be in `BLOCKED` before `EXPAND(c_2), ..., EXPAND(c_m)` begin.
   - Canonicalizing modulo the 6-element dihedral group $D_3$ yields a finite closed system of 978 canonical states whose generating function dominates $T_{\text{up}}(n)$ term by term: $T_{\text{up}}(n) \le [x^n] F_0(x)$ for all $n \ge 1$.

3. **Exact Integer Supersolution Certificate:**
   Let $x_0 = 1/\mu = 1000/3366$. Strict positive rationals $y_{s,C} = N_{s,C}/D > 0$ ($D = 10^{12}$) satisfying $x_0 \cdot \text{RHS}_{s,C}(y) \le y_{s,C}$ for every reachable $(s, C)$ imply $F_0(x_0) \le \sum_C y_{0,C} < \infty$ by induction on the power-series degree, proving $\lambda_T \le 3.366$.

## Verification
`run.py` constructs the 978-state 2-level transition system from scratch in pure Python and verifies every supersolution inequality in exact arbitrary-precision integer arithmetic with zero floating-point trust.
