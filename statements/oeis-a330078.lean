import Mathlib

/-!
# A330078: a(n) = denominator of Sum_{1 <= i < j <= d(n)} 1/(d_j - d_i), sum over ordered pairs of divisors of n, where d(n) is the number of divisors of n.

Source: https://oeis.org/A330078
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A330078 (Amiram Eldar, Nov 30 2019): Erdős and Nicolas
conjectured that H(n) = A330077(n)/a(n) < d(n) for all n > 5040.

Conventions:
* The sequence has offset 1 (data 1, 1, 2, 6, 4, 60, 6, 28, 24, 360, 10, 3960, ...).
* H(n) is the sum of 1/(b - a) over all pairs a < b of divisors of n, a rational number (helper
  `H`); the terms of the sequence are its denominators. d(n) is the number of divisors of n.
-/

namespace OMA.S_oeis_a330078

/-- H(n): the sum of 1/(b - a) over all pairs a < b of divisors of n. -/
def H (n : ℕ) : ℚ :=
  ∑ p ∈ (n.divisors ×ˢ n.divisors).filter (fun p => p.1 < p.2), 1 / ((p.2 : ℚ) - (p.1 : ℚ))

/-- The conjecture recorded in A330078. -/
theorem main : ∀ n : ℕ, 5040 < n → H n < ((n.divisors.card : ℕ) : ℚ) := by
  sorry

end OMA.S_oeis_a330078
