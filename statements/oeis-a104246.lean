import Mathlib

/-!
# A104246: Minimal number of tetrahedral numbers (A000292(k) = k(k+1)(k+2)/6) needed to sum to n.

Source: https://oeis.org/A104246
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A104246 (Eric W. Weisstein, Feb 26 2005), Pollock
tetrahedral conjecture as quoted in the comment: According to Dickson, Pollock conjectures that
a(n) <= 5 for all n.

Conventions:
* The sequence has offset 1 (data 1, 2, 3, 1, 2, 3, 4, 2, 3, 1, 2, 3, ...).
* a(n) <= 5 says that n is a sum of at most 5 tetrahedral numbers k*(k+1)*(k+2)/6 (k >= 1);
  allowing the value k = 0 (tetrahedral number 0) this is the same as n being a sum of exactly 5
  tetrahedral numbers with k >= 0, which is what is stated, with x : Fin 5 -> ℕ. The division by 6
  is exact. The range is n >= 1 (the offset).
-/

namespace OMA.S_oeis_a104246

/-- The conjecture recorded in A104246. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ x : Fin 5 → ℕ, ∑ i, x i * (x i + 1) * (x i + 2) / 6 = n := by
  sorry

end OMA.S_oeis_a104246
