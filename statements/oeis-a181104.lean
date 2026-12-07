import Mathlib

/-!
# A181104: Dirichlet inverse of Ramanujan's L-series (A000594).

Source: https://oeis.org/A181104
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A181104 (Benoit Cloitre, Oct 03 2010), conjecture on
A000594 quoted in the first comment: Although it is conjectured that A000594(n) is never 0 here
a(n)=0 for infinitely many n.

Conventions:
* The sequence has offset 1 (data 1, 24, -252, 2048, -4830, -6048, 16744, 0, 177147, -115920,
  -534612, -516096, ...).
* The Ramanujan tau function (A000594) is given by q*Product_(k>=1) (1-q^k)^24 = Sum_(m>=1) tau(m)
  q^m: tau(m) is the coefficient of X^(m-1) in the polynomial Product_(k=1..m) (1 - X^k)^24 over ℤ
  (factors with k > m do not affect that coefficient); this is the helper `tau`.
* The conjecture quoted is that tau(n) != 0 for every n >= 1 (Lehmer).
-/

namespace OMA.S_oeis_a181104

open Polynomial in
/-- Ramanujan's tau function: the coefficient of q^m in q * Product_(k>=1) (1 - q^k)^24. -/
noncomputable def tau (m : ℕ) : ℤ :=
  (∏ k ∈ Finset.Icc 1 m, (1 - X ^ k : ℤ[X]) ^ 24).coeff (m - 1)

/-- The conjecture recorded in A181104. -/
theorem main : ∀ n : ℕ, 1 ≤ n → tau n ≠ 0 := by
  sorry

end OMA.S_oeis_a181104
