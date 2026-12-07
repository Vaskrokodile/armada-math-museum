import Mathlib

/-!
# OEIS A081278: Binomial transform of Chebyshev polynomial coefficients A001793.

Source: https://oeis.org/A081278

OEIS: "Conjecture: a(n) is the number of intervals in a poset closely related to
Hochschild lattices. The cardinality of the poset is A001792(n)."
The poset is not defined in the entry; the statement is the closed form
`9 a(n) = (n^2 + 8 n + 9) 3^n`.
-/

namespace OMA.S_oeis_a081278

def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ k * (k + 1) * (k + 4) / 4)

theorem main : ∀ n : ℕ, 9 * a n = (n ^ 2 + 8 * n + 9) * 3 ^ n := by
  sorry

end OMA.S_oeis_a081278
