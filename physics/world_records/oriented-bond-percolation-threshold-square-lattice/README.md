# Certified Lower Bound $p_c \ge 6389/10000 = 0.6389$ for 2D Oriented Bond Percolation

This contribution certifies the rigorous lower bound

$$p_c \ge \frac{6389}{10000} = 0.6389$$

for the critical probability $p_c$ of oriented bond percolation on $\mathbb{Z}^2$, strictly improving upon the previously published rigorous lower bounds of Dhar (1982, $0.6298$), Belitsky & Ritchie (2006, $0.63328$), and Couronné (2023 preprint, arXiv:2308.11259, $0.636893$).

## Finite Criterion and Proof

1. **Right-edge speed criterion (Durrett 1984):**
   In the rotated $(1+1)$-dimensional diagonal square lattice with vertices $\{(x, t) \in \mathbb{Z} \times \mathbb{Z}_{\ge 0} : x + t \text{ even}\}$ and directed edges $(x, t) \to (x \pm 1, t + 1)$ open independently with probability $p$, consider the process $A_t$ started from the half-line $A_0 = \{0, -2, -4, \dots\}$ and its rightmost occupied site $r_t = \max A_t$. By Durrett (1984, *Ann. Probab.* 12, 999–1040, Section 3), the asymptotic right-edge speed $\alpha(p) = \lim_{t \to \infty} r_t / t$ exists almost surely, and $\alpha(p) < 0 \implies \theta(p) = 0 \implies p \le p_c$.

2. **Finite-window dominating Markov chain (Belitsky & Ritchie 2006):**
   Fix $L = 22$. Define the dominating process $\tilde{A}_t$ with right edge $\tilde{r}_t = \max \tilde{A}_t$ by evolving one step of independent bond percolation from $\tilde{A}_t$ to obtain $B_{t+1}$, setting $\tilde{r}_{t+1} = \max B_{t+1}$, and filling all sites to the left of $\tilde{r}_{t+1} - 2(L-1)$:
   $$\tilde{A}_{t+1} = B_{t+1} \cup \{\tilde{r}_{t+1} - 2k : k \ge L\}.$$
   By monotonicity of oriented percolation under the identity coupling, $A_t \subseteq \tilde{A}_t$ and $r_t \le \tilde{r}_t$ for all $t \ge 0$. Relative to $\tilde{r}_t$, site $0$ and all sites $-2k$ ($k \ge L$) are always occupied, so the configuration is an irreducible finite-state Markov chain $X_t \in \{0, 1\}^{L-1}$ on $N = 2^{L-1} = 2{,}097{,}152$ states with transition matrix $P$, one-step expected drift $d(s) = \mathbb{E}[\tilde{r}_{t+1} - \tilde{r}_t \mid X_t = s]$, and unique stationary distribution $\pi$ satisfying $\pi^T P = \pi^T$, $\pi \ge 0$, $\sum_s \pi(s) = 1$. Its stationary drift satisfies
   $$\alpha(p) \le \alpha_L(p) = \sum_{s=0}^{N-1} \pi(s)\, d(s).$$
   For $L = 10$ ($N = 512$), this criterion reproduces Belitsky & Ritchie's (2006) bound $0.633281$.

3. **Foster–Lyapunov / Potential Certificate:**
   For any finite vector $h \in \mathbb{R}^N$,
   $$\alpha_L(p) = \pi^T d = \pi^T (d + P h - h) \le \max_{0 \le s < N} \big(d(s) + (P h)(s) - h(s)\big).$$
   Thus exhibiting a single vector $h$ with $\max_s (d + P h - h)(s) < 0$ is a complete, finite proof that $\alpha(p) \le \alpha_L(p) < 0$ and hence $p_c \ge p$.

## Factorized $O(L \cdot 2^L)$ Operator and Rigorous Error Analysis

- **Exact factorization:** Conditioned on state $s = (b_1, \dots, b_{L-1})$ (with $b_0 = b_L = 1$), the $L+1$ candidate sites $c_0, c_1, \dots, c_L$ at time $t+1$ are mutually independent Bernoulli random variables whose probabilities depend only on adjacent parent pairs $(b_{j-1}, b_j)$ ($p$ for one occupied parent, $q = 2p - p^2$ for two occupied parents, $0$ for none), and all sites $j > L$ are i.i.d. $\mathrm{Bernoulli}(q)$. Thus $(d + Ph)$ is computed exactly in $O(L \cdot 2^L)$ operations without forming the $N \times N$ matrix $P$.
- **Independent cross-check:** The factorized operator was cross-checked against a brute-force exact `fractions.Fraction` enumeration of all $2^{L+1}$ outcomes for $L \in \{4, 5, 6\}$, agreeing to $< 10^{-15}$ and verifying that the interval upper bound encloses the exact rational value.
- **Zero floating-point trust:** `run.py` first computes a candidate potential $h$ in `float64` via value iteration. Thereafter, every finite entry of $h$ is treated as an **exact dyadic rational**. All rational constants $p = 6389/10000$, $1 - p$, $q = 2p - p^2$, $1 - q$, and $1 - 2(L + 1/q)$ are enclosed in exact IEEE-754 `float64` intervals `[lo, hi]` verified in `fractions.Fraction`. Every addition and non-negative multiplication in the evaluation of $d + Ph - h$ uses conservative outward rounding (`np.nextafter(..., -np.inf)` for lower bounds, `np.nextafter(..., +np.inf)` for upper bounds) with pairwise tree reduction for dot products. By IEEE-754 correctness (every elementary arithmetic operation is correctly rounded to within 0.5 ULP, so stepping by 1 ULP outward strictly encloses the exact real result), the final scalar `max_gap_hi` is a guaranteed rigorous upper bound on $\max_s (d + Ph - h)(s)$.
- **Certified result:** At $L = 22$ and $p = 6389/10000$, `run.py` certifies $\alpha_{22}(6389/10000) \le -4.27 \times 10^{-5} < 0$ in ~43 seconds on a single core (~895 MB peak RAM).
