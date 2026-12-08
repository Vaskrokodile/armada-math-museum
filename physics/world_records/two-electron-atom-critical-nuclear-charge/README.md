# Certified Upper Bound on the Critical Nuclear Charge $Z_c$ for Binding Two Electrons

## Result
We prove the rigorous enclosure
$$Z_c \in \left[\frac{1}{2},\ \frac{911039}{1000000}\right] = [0.5,\ 0.911039],$$
strictly improving the upper bound threshold $0.9111$ (true numerical value $Z_c \approx 0.911028224077$).

## Mathematical Proof
1. **Lower bound ($Z_c \ge 1/2$):** Established by Lieb's excess-charge inequality $N < 2Z + 1$ for $N = 2$.
2. **Upper bound ($Z_c \le 911039/1000000$):** By the Rayleigh–Ritz variational principle and the HVZ theorem (essential spectrum starting at $-Z^2/2$), exhibiting an explicit spatially symmetric trial function $\psi \in H^1(\mathbb{R}^6) \setminus \{0\}$ satisfying
   $$E(Z) = \frac{\langle \psi | H_Z | \psi \rangle}{\langle \psi | \psi \rangle} < -\frac{Z^2}{2}$$
   at $Z = 911039/1000000$ proves $\inf \sigma(H_Z) < -Z^2/2$, and hence $Z_c \le Z$.

### Trial Wavefunction & Exact Closed-Form Rational Integration
We use a 101-term, 3-shell Chandrasekhar–Hylleraas wavefunction in Hylleraas coordinates $(s, t, u) = (r_1 + r_2, r_1 - r_2, r_{12})$:
$$\psi(s, t, u) = \sum_{g=1}^{3} \sum_{i+j+k \le \omega_g} c_{g,i,j,k} \, s^i t^j u^k \left( e^{-a_g s - b_g t} + (-1)^j e^{-a_g s + b_g t} \right),$$
with exact rational exponents $(\alpha_g, \beta_g) \in \{(96/100, 36/100), (91/100, 12/100), (91/100, 2/100)\}$, $a_g = (\alpha_g + \beta_g)/2 > |b_g| = |\alpha_g - \beta_g|/2$, degrees $\omega = (5, 4, 2)$, and exact integer coefficients $c_{g,i,j,k}$.

Because $\psi$ is symmetric under $r_1 \leftrightarrow r_2$ ($t \mapsto -t$), smooth away from the Coulomb singularities, and decays exponentially as $s \to \infty$, $\psi \in H^1(\mathbb{R}^6)$ and integration by parts gives the exact Dirichlet kinetic form:
$$\frac{1}{2}(|\nabla_1 \psi|^2 + |\nabla_2 \psi|^2) u(s^2 - t^2) = u(s^2 - t^2)(\psi_s^2 + \psi_t^2 + \psi_u^2) + 2s(u^2 - t^2)\psi_s \psi_u + 2t(s^2 - u^2)\psi_t \psi_u.$$
Multiplying by the Hylleraas volume element $u(s^2 - t^2)$ cancels all denominators in the kinetic, nuclear ($-4Zsu$), and electron-electron ($s^2 - t^2$) integrands. Every matrix element reduces to finite integer linear combinations of the elementary integral
$$J(p, q, r; \gamma, \delta) = \int_0^\infty ds\, e^{-\gamma s} s^p \int_0^s du\, u^q \int_{-u}^{u} dt\, t^r e^{-\delta t}, \qquad \gamma > |\delta|.$$
Reversing the order of integration ($0 \le t \le u \le s < \infty$) yields a finite closed-form rational sum evaluated entirely in Python's exact `fractions.Fraction` arithmetic with zero floating-point operations or numerical quadrature.

## Verification
Running `run.py` computes the exact rational Rayleigh quotient $E(Z)$ at $Z = 911039/1000000$, asserts $S > 0$ and $E(Z) < -Z^2/2$ (exact margin $E(Z) + Z^2/2 \approx -1.72 \times 10^{-7} < 0$), and prints `{"interval": ["1/2", "911039/1000000"]}`.
