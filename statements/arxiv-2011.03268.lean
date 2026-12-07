import Mathlib

/-!
# A divisibility claim for `1 + p + ⋯ + p^(f-1)` (Claim 5.8)

Source: arXiv:2011.03268, Raju Krishnamoorthy and Mao Sheng, "Periodic de Rham bundles over
curves", Claim 5.8 (in the proof of their periodicity theorem, Section 5).

This file formalizes a PROVEN result of the paper (Claim 5.8), not the catalogue's open
conjecture. The catalogue sentence is: "We conjecture that irreducible periodic de Rham bundles
over smooth complex curves are motivic."

Setting and Claim 5.8 (verbatim). "Let p be large enough so that (p, N) = 1. Let 1 ≤ q ≤ N − 1 be
the unique number which is congruent to p modulo N. Set d = gcd(N, q − 1), and write N = dN',
q − 1 = dq'. Let k be the largest integer such that d^k divides q'.
Claim 5.8. N divides the number 1 + p + ··· + p^{f−1} for f = φ(N d^{k+1})."

Translation choices:
* `p` is a prime (the residue characteristic in the paper), and the statement is made for EVERY
  prime `p` with `gcd(p, N) = 1`; "large enough" only serves to ensure coprimality.
* `q` is given with `1 ≤ q ≤ N − 1` and `q ≡ p (mod N)`; `d`, `N'`, `q'` are given with
  `d = gcd(N, q − 1)`, `N = d N'`, `q − 1 = d q'`. `φ` is `Nat.totient`.
* "k is the largest integer such that d^k divides q'" is `d^k ∣ q' ∧ ¬ d^(k+1) ∣ q'` when `d ≥ 2`.
  When `d = 1` there is no largest such `k` (every power of `1` divides `q'`), but then
  `d^(k+1) = 1` and the claim reads `f = φ(N)`; it holds, and we state it for every `k` in that
  case (hypothesis `d = 1 ∨ (d^k ∣ q' ∧ ¬ d^(k+1) ∣ q')`).
* The only vacuous case is `q = 1`: then `q' = 0` and `d = N ≥ 2`, every power of `d` divides
  `q'`, so the paper's `k` is undefined there, and our hypothesis cannot hold.
* Note on the published proof: its step "lcm(N' d^{k+2}, q' d) = N (q − 1)" can fail (e.g.
  `N = 294`, `q = 145`: `d = 6`, `q' = 24`, `k = 1`, and the lcm is `N (q − 1) / 2`), although the
  claim itself is true. The accompanying proof instead argues prime by prime with a
  lifting-the-exponent argument.
-/

namespace OMA.S_arxiv_2011_03268

/-- Claim 5.8 of arXiv:2011.03268. -/
theorem main : ∀ (N p q : ℕ), p.Prime → Nat.Coprime p N → 1 ≤ q → q ≤ N - 1 → q ≡ p [MOD N] →
    ∀ d N' q' : ℕ, d = Nat.gcd N (q - 1) → N = d * N' → q - 1 = d * q' →
    ∀ k : ℕ, (d = 1 ∨ (d ^ k ∣ q' ∧ ¬ d ^ (k + 1) ∣ q')) →
      N ∣ ∑ i ∈ Finset.range (Nat.totient (N * d ^ (k + 1))), p ^ i := by
  sorry

end OMA.S_arxiv_2011_03268
