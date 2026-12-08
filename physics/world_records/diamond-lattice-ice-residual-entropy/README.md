# Certified Upper Bound on the Residual Entropy of Cubic Ice ($w \le 1.51835$)

## Result
We prove the rigorous enclosure
$$w \in \left[\frac{3}{2},\; 1.51835\right],$$
where the upper bound $w \le 1.51835$ improves the previous best proved upper bound $w \le 1.52769873835$ of Chen and Ran (arXiv 2608.07613, 2026) by $0.009348$, cutting nearly half of the remaining upper gap to Kolafa's Monte Carlo estimate $w \approx 1.507466$. The lower endpoint $3/2$ is the classical refereed Pauling–Lieb–Wu–Schrijver bound.

## Proof Method (Reflected-Torus Matrix Trace Inequality + Exact Integer Collatz–Wielandt Certificate)
1. **Diamond Lattice Coordinates:**
   In FCC primitive coordinates $(n_1, n_2, n_3) \in \mathbb{Z}^3$ with bipartite sublattices $A, B$, each $A(n_1, n_2, n_3)$ is adjacent to the four $B$-sites $B(n_1, n_2, n_3)$, $B(n_1-1, n_2, n_3)$, $B(n_1, n_2-1, n_3)$, and $B(n_1, n_2, n_3-1)$. On a periodic box $D(L_1, L_2, L_3)$ with $N = 2 L_1 L_2 L_3$ vertices, let $E(D(L_1, L_2, L_3))$ denote the number of Eulerian orientations (in-degree = out-degree = 2 at every vertex).

2. **Elementary Trace-Inequality Reduction (Zero Reflection-Positivity Assumptions):**
   For any real matrix $A$ and any integer $k \ge 1$, Weyl's inequality and monotonicity of Schatten norms yield
   $$|\mathrm{Tr}(A^{2k})| \le \sum_i |\lambda_i(A)|^{2k} \le \sum_i \sigma_i(A)^{2k} \le \left(\sum_i \sigma_i(A)^2\right)^k = \left(\mathrm{Tr}(A^\top A)\right)^k.$$
   Let $L_1 = 2 k_1 m_1$ and $L_2 = 2 k_2 m_2$ with $m_1 = m_2 = 2$:
   - **Along $n_1$:** Writing $E(D(2 k_1 m_1, L_2, L_3)) = \mathrm{Tr}(A^{2 k_1})$ where $A = T_1^{m_1}$ is the transfer matrix across $m_1 = 2$ slices along $n_1$, we obtain $E(D(2 k_1 m_1, L_2, L_3)) \le (\mathrm{Tr}(A^\top A))^{k_1}$. Here $\mathrm{Tr}(A^\top A) = \sum_{x, y} A_{x,y}^2$ counts pairs of valid Eulerian orientations on two copies of the $m_1$-slab agreeing on both boundaries; reversing all arrows in the second copy (an exact bijection) turns this into $E(G_{\text{ref1}}(4, L_2, L_3))$, the Eulerian orientation count of the 4-regular seam-glued graph of width $2 m_1 = 4$ along $n_1$.
   - **Along $n_2$:** Because $G_{\text{ref1}}(4, L_2, L_3)$ remains translation-invariant along $n_2$, applying the exact same inequality to $B = T_2^{m_2}$ ($m_2 = 2$) gives
     $$E(D(4 k_1, 4 k_2, L_3)) \le \left(E(G_{\text{ref,ref}}(4, 4, L_3))\right)^{k_1 k_2}.$$
   - **Along $n_3$:** Each $n_3$-slice of $G_{\text{ref,ref}}(4, 4, L_3)$ contains $2 M = 32$ vertices ($16$ $A$-sites and $16$ $B$-sites) and $M = 16$ vertical bonds connecting slice $n_3$ to slice $n_3 + 1$. Letting $T \in \mathbb{Z}_{\ge 0}^{2^{16} \times 2^{16}}$ be the exact integer transfer matrix along $n_3$, we have $E(G_{\text{ref,ref}}(4, 4, L_3)) = \mathrm{Tr}(T^{L_3})$.

3. **Exact Integer Collatz–Wielandt Certificate:**
   If a strictly positive integer vector $V \in \mathbb{Z}_{>0}^{2^{16}}$ satisfies $(T V)_u \le \Lambda V_u$ for every $u \in \{0, \dots, 2^{16}-1\}$ with $\Lambda = (151835 / 100000)^{32}$, then by induction $(T^{L_3} V)_u \le \Lambda^{L_3} V_u$ for all $L_3 \ge 1$. Since $T \ge 0$ and $V > 0$, every diagonal entry satisfies $(T^{L_3})_{u,u} \le (T^{L_3} V)_u / V_u \le \Lambda^{L_3}$, so $\mathrm{Tr}(T^{L_3}) \le 2^{16} \Lambda^{L_3}$ (without requiring irreducibility of $T$). Taking the $(2 \cdot 4 k_1 \cdot 4 k_2 \cdot L_3)$-th root and letting $k_1, k_2, L_3 \to \infty$ proves
   $$w \le \Lambda^{1/32} = 1.51835.$$

## Verification
`run.py` builds the exact 4-cell strip count tensor $M$ from scratch, computes a candidate positive vector $V \in \{1, \dots, 10^8\}^{65536}$, evaluates $T V$ via exact 64-bit integer sparse tensor contractions (`scipy.sparse.csr_matrix` with `int64` and explicit overflow assertions $< 10^{16} \ll 2^{63}-1$ at every intermediate stage), and checks $(T V)_u \cdot 100000^{32} \le 151835^{32} \cdot V_u$ for all $65{,}536$ states in exact arbitrary-precision Python integer arithmetic.
