# Certified Lower Bound on the BB84 One-Way Error Threshold ($p^* \ge 0.131151$)

## Result
We certify that the asymptotic one-way secret-key error threshold $p^*$ of symmetric BB84 satisfies
$$p^* \in [0.131151,\; 0.1464467].$$
- **Certified lower bound:** $\ell = 131151/1000000 = 0.131151$, strictly exceeding both the refereed literature record $0.129379$ (Kern & Renes, QIC 2008) and the Physics Commons PC-250 checker-certified value $0.13011$.
- **Published upper bound:** $u = 1464467/10000000 = 0.1464467 > (2 - \sqrt{2})/4 \approx 0.1464466094$ (Moroder, Curty & Lütkenhaus, PRA 74, 052301, 2006), also verified in outward-rounded `mpmath.iv`.

## Protocol & Proof
Consider the one-way post-processing protocol where Alice:
1. Applies independent bit-flip noisy preprocessing $\tilde{X}_i = X_i \oplus N_i$ with $\Pr(N_i = 1) = s = 4999/10000$ to each raw key bit $X_i$.
2. Groups $m$ preprocessed bits into a repetition-code block, publicly announces the syndrome $U = (\tilde{X}_1 \oplus \tilde{X}_2, \dots, \tilde{X}_1 \oplus \tilde{X}_m)$, and retains $V = \tilde{X}_1$.

For any admissible symmetric Bell-diagonal state $\rho_q$ with Pauli weights $q_Y = y \in [0, p]$, $q_X = q_Z = p - y$, $q_I = 1 - 2p + y$:
- **Bob's conditional entropy:** With $\epsilon = p(1 - s) + (1 - p)s$, the inequality $h_2(q) \le 2\sqrt{q(1 - q)}$ yields the exact non-asymptotic upper bound
  $$H(V \mid U, Y^m) \le \left(2\sqrt{\epsilon(1 - \epsilon)}\right)^m = B(p, s)^m.$$
- **Eve's conditional entropy:** Conditioned on $U = 0$ (all syndromes are equivalent by symmetry), Eve's states given $V = 0, 1$ are $\sigma_0^{\otimes m}$ and $\sigma_1^{\otimes m}$, where $\sigma_v = (1 - p)\tau_0^{(v)} \oplus p\tau_1^{(v)}$ and $\tau_f^{(v)} = \frac{1}{2}\big(I + c_f Z + (-1)^v (1 - 2s)\sqrt{1 - c_f^2}\, X\big)$ with $c_0 = (1 - 3p + 2y)/(1 - p)$ and $c_1 = (p - 2y)/p$.
  By the Holevo–trace-distance inequality $\chi(\{\tfrac{1}{2}, \rho_0; \tfrac{1}{2}, \rho_1\}) \le \frac{1}{2}\|\rho_0 - \rho_1\|_1 = 1 - 2 P_{\mathrm{err}}(\rho_0, \rho_1)$, we have $H(V \mid U, E^m) \ge 2 P_{\mathrm{err}}(\sigma_0^{\otimes m}, \sigma_1^{\otimes m})$.
  By the Quantum Chernoff Bound (Audenaert et al., PRL 98, 160501, 2007; Nussbaum & Szkoła, Ann. Stat. 37, 1040–1057, 2009), since $\sigma_1 = (Z \oplus Z)\sigma_0(Z \oplus Z)$ is unitarily equivalent to $\sigma_0$, the minimum of $\mathrm{Tr}(\sigma_0^t \sigma_1^{1-t})$ occurs at $t = 1/2$, giving
  $$\lim_{m \to \infty} \frac{1}{m} \ln P_{\mathrm{err}}(\sigma_0^{\otimes m}, \sigma_1^{\otimes m}) = \ln Q_{\mathrm{tot}}(p, y, s),$$
  where $Q_{\mathrm{tot}}(p, y, s) = \mathrm{Tr}(\sqrt{\sigma_0}\sqrt{\sigma_1}) = (1 - p) Q(c_0, d) + p Q(c_1, d)$, $d = 1 - 2s$, and algebraically
  $$Q(c, d) = 1 - \frac{d^2 (1 - c^2)}{1 + \sqrt{4s(1 - s)(1 - c^2)}}.$$
- **Rigorous certification:** `run.py` uses 60-digit outward-rounded `mpmath.iv` interval arithmetic with adaptive bisection to cover the entire admissible parameter interval $y \in [0, p]$ with 10,739 subintervals, certifying a strictly positive uniform gap $\inf_{y \in [0, p]} (Q_{\mathrm{tot}}(p, y, s) - B(p, s)) > 2.63 \times 10^{-20} > 0$. Consequently, there exists a finite block length $m$ such that $H(V \mid U, E^m) > H(V \mid U, Y^m)$ for every admissible $q$, proving $r(p) > 0$ at $p = 0.131151$.

## Reproduction
```bash
python3 -I run.py
```
Runs in ~5 seconds on a single CPU core and prints `{"interval": ["0.131151", "0.1464467"]}` on the last line.
