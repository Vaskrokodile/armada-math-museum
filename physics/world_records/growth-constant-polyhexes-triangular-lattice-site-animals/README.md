# Certified Upper Bound on the Growth Constant of Polyhexes ($\lambda_H \le 5.7175$)

## Result
We prove the rigorous enclosure
$$\lambda_H \in [4.80,\; 5.7175],$$
where the upper bound $\lambda_H \le 5.7175$ improves the previous best proved upper bound $\lambda_H \le 5.9047$ of Vöge and Guttmann (2003) by $0.1872$, and the lower endpoint $4.80$ is the refereed Vöge–Guttmann (2003) bound.

## Proof Method (2-Level Sibling-Blocking DFS Recurrence)
1. **Canonical DFS Encoding of Fixed Polyhexes:**
   Represent the triangular lattice in axial coordinates $(q, r) \in \mathbb{Z}^2$ with the 6 nearest-neighbour offsets $\Delta = \{(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1)\}$. Translate every fixed polyhex $A$ so that its lexicographically smallest site (ordered by $(r, q)$) is $(0, 0)$. Initialize `BLOCKED` $= \{v : (v_r, v_q) \le (0, 0)\}$ and execute the following deterministic Depth-First Search `EXPAND(u)`:
   - Let $U(u) = N(u) \setminus \text{BLOCKED}$ be the unblocked neighbours of $u$, and let $C(u) = U(u) \cap A = (c_1, \dots, c_m)$ in the local canonical direction order.
   - Update $\text{BLOCKED} \leftarrow \text{BLOCKED} \cup N(u)$. (Every neighbour of $u$ is now decided as either in $C(u)$ or outside $A$; in neither case can it ever be selected as a child of a subsequent vertex.)
   - Recursively execute `EXPAND(c_1)`, then `EXPAND(c_2)`, ..., then `EXPAND(c_m)`.
   Since $A$ is connected, `EXPAND(0,0)` visits every vertex of $A$ exactly once and produces a rooted ordered tree that uniquely determines $A$.

2. **Monotone Local-Window Relaxation & 2-Level Sibling Blocking:**
   Fix the $D_6$-symmetric radius-3 window $W = \{p : d_{\text{tri}}(0, p) \le 3\}$ ($|W| = 37$). At any node $u$, maintain a subset $B \subseteq W$ of known-blocked relative offsets (invariant: $u + g(B) \subseteq \text{BLOCKED}$ for the node's local $D_6$ symmetry frame $g$).
   - When `EXPAND(u)` selects children $C = (c_1, \dots, c_m)$, all of $B_0 = B \cup \{0\} \cup N(0)$ is blocked.
   - Before `EXPAND(c_j)` starts ($j \ge 2$), `EXPAND(c_1)`, ..., `EXPAND(c_{j-1})` have already completed, so for every $i < j$ both $c_i$ and $N(c_i)$ are guaranteed to be in `BLOCKED`.
   - Furthermore, for $m \ge 2$, partition $c_1$'s subtree by its immediate child set $S_1 \subseteq N(c_1) \setminus B_1$. Since `EXPAND(d)` executes for every $d \in S_1$ before `EXPAND(c_1)` returns, every vertex in $\bigcup_{d \in S_1} (\{d\} \cup N(d))$ is also guaranteed to be in `BLOCKED` before `EXPAND(c_2), ..., EXPAND(c_m)` begin.
   - Canonicalizing each child's local blocked mask modulo the 12-element dihedral group $D_6$ (an exact graph automorphism of the triangular lattice) yields a finite closed system of 1,189 canonical states with generating functions $F_s(x) = \sum_{C} T_{s,C}(x)$ whose power series coefficients dominate $H(n)$ term by term: $H(n) \le [x^n] F_0(x)$ for all $n \ge 1$.

3. **Exact Integer Supersolution Certificate:**
   Let $x_0 = 1/\mu = 10000/57175$. If strictly positive rationals $y_{s,C} = N_{s,C}/D > 0$ satisfy the finite polynomial inequalities $x_0 \cdot \text{RHS}_{s,C}(y) \le y_{s,C}$ for every reachable $(s, C)$, then by induction on the degree $n$ of the partial sums of $F_s(x)$ (all coefficients are non-negative), $F_0(x_0) \le \sum_C y_{0,C} < \infty$. Hence the radius of convergence of $\sum_{n \ge 1} H(n) x^n$ is at least $x_0 = 1/5.7175$, proving $\lambda_H \le 5.7175$.

## Verification
`run.py` constructs the 1,189-state 2-level transition system from scratch in pure Python, computes candidate values, rounds them to exact integers $N_{s,C}$ with $D = 10^{12}$, and verifies every supersolution inequality in exact arbitrary-precision integer arithmetic with zero floating-point trust.
