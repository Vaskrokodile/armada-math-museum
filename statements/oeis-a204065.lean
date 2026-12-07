import Mathlib

/-!
# A204065: Least nonnegative integer k with n+k and n+k^2 both prime.

Source: https://oeis.org/A204065
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A204065 (Zhi-Wei Sun, Jan 09 2013), first sentence:
Conjecture: For any n > 0 not among 1, 21, 326, 341, 626, we have a(n) < sqrt(n)*log(n).

Conventions:
* The sequence has offset 1 (data 1, 0, 0, 1, 0, 1, 0, 3, 2, 1, 0, 1, ...).
* a(n) is the least nonnegative integer k with n + k and n + k^2 both prime, so a(n) <
  sqrt(n)*log(n) says that such a k with k < sqrt(n)*log(n) exists; the bound is a comparison of
  real numbers (`Real.sqrt`, `Real.log`).
* Only the first sentence of the conjecture is formalized.
-/

namespace OMA.S_oeis_a204065

/-- The conjecture recorded in A204065. -/
theorem main : ∀ n : ℕ, 0 < n → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 →
    ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime := by
  sorry

end OMA.S_oeis_a204065
