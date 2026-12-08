# Certified Upper Bound on the Growth Constant of Polycubes ($\lambda_3 \le 9.0781$)

## Result
We prove the rigorous enclosure
$$\lambda_3 \in [6.3795,\; 9.0781],$$
where the upper bound $\lambda_3 \le 9.0781$ improves the previous best proved upper bound $\lambda_3 \le 9.3835$ of Barequet and Shalah (Algorithmica 84, 2022) by $0.3054$, and the lower endpoint $6.3795$ is the refereed Barequet–Shalah lower bound from Klarner's identity $(3 A_3(19))^{1/19} \approx 6.3795$.

## Proof Method (2-Level Sibling-Blocking DFS Recurrence on $\mathbb{Z}^3$)
1. **Canonical DFS Encoding of Fixed Polycubes:**
   Translate every fixed polycube $A \subset \mathbb{Z}^3$ so that its lexicographically smallest cell (ordered by $(z, y, x)$) is $(0, 0, 0)$. Initialize $\text{BLOCKED} = \{v \in \mathbb{Z}^3 : (v_z, v_y, v_x) \le (0, 0, 0)\}$ and execute the deterministic Depth-First Search `EXPAND(u)`:
   - Let $U(u) = N(u) \setminus \text{BLOCKED}$ be the unblocked face-adjacent neighbours of $u$, and let $C(u) = U(u) \cap A = (c_1, \dots, c_m)$ in the node's canonical direction order.
   - Update $\text{BLOCKED} \leftarrow \text{BLOCKED} \cup N(u)$ (every neighbour of $u$ is either chosen in $C(u)$ or excluded from $A$; in neither case can it be chosen again later).
   - Recursively execute `EXPAND(c_1)`, then `EXPAND(c_2)`, ..., then `EXPAND(c_m)`.
   Because $A$ is connected, `EXPAND(0,0,0)` visits every cell of $A$ exactly once and produces a rooted ordered tree that uniquely determines $A$.

2. **Monotone Local-Window Relaxation & 2-Level Sibling Blocking:**
   Fix the $O_h$-symmetric $3 \times 3 \times 3$ cube window $W = \{p \in \mathbb{Z}^3 : \|p\|_\infty \le 1\}$ ($|W| = 27$). At each node $u$ with local symmetry frame $g \in O_h$ (order 48), maintain a subset $B \subseteq W$ satisfying the invariant $u + g(B) \subseteq \text{BLOCKED}$:
   - When `EXPAND(u)` selects children $C = (c_1, \dots, c_m)$, all of $B_0 = B \cup \{0\} \cup N(0)$ is blocked.
   - Before `EXPAND(c_j)` begins ($j \ge 2$), `EXPAND(c_1), ..., EXPAND(c_{j-1})` have completed, so for every $i < j$ both $c_i$ and $N(c_i)$ are guaranteed to be in $\text{BLOCKED}$.
   - Furthermore, for $m \ge 2$, partition $c_1$'s subtree by its immediate child subset $S_1 \subseteq N(c_1) \setminus B_1$. Because `EXPAND(d)` completes for every $d \in S_1$ before `EXPAND(c_1)` returns, every cell in $\bigcup_{d \in S_1} (\{d\} \cup N(d))$ is also guaranteed to be in $\text{BLOCKED}$ before `EXPAND(c_2), ..., EXPAND(c_m)` start.
   - Canonicalizing each child's local blocked bitmask modulo the 48-element octahedral group $O_h$ (an exact graph automorphism of $\mathbb{Z}^3$) yields a finite closed system of 61 canonical states with generating functions $F_s(x) = \sum_{C} F_{s,C}(x)$ whose non-negative power series coefficients dominate $A_3(n)$ term by term: $A_3(n) \le [x^n] F_0(x)$ for all $n \ge 1$.

3. **Exact Integer Supersolution Certificate:**
   Let $x_0 = 1/\mu = 10000/90781$. If strictly positive rationals $y_{s,C} = N_{s,C}/D > 0$ (with $D = 10^{12}$) satisfy the finite polynomial inequalities $x_0 \cdot \text{RHS}_{s,C}(y) \le y_{s,C}$ for every reachable $(s, C)$, then by induction on the degree $n$ of the partial sums of $F_s(x)$ (all coefficients are non-negative), $F_0(x_0) \le \sum_C y_{0,C} < \infty$. Hence the radius of convergence of $\sum_{n \ge 1} A_3(n) x^n$ is at least $x_0 = 1/9.0781$, proving $\lambda_3 \le 9.0781$.

## Verification
`run.py` constructs the 61-state 2-level transition system from scratch in pure Python (standard library only), computes candidate fixed-point values, lifts them to exact positive integers $N_{s,C}$ with denominator $D = 10^{12}$, and verifies every supersolution inequality in exact arbitrary-precision integer arithmetic with zero floating-point trust.
