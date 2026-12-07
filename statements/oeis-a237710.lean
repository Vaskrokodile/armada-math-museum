import Mathlib

/-!
# A237710: Least prime p < n with pi(n-p) a square, or 0 if such a prime p does not exist.

Source: https://oeis.org/A237710
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A237710 (Zhi-Wei Sun, Feb 12 2014): According to the
conjecture in A237706, a(n) should be positive for all n > 2.

Conventions:
* The sequence has offset 1 (data 0, 0, 2, 2, 3, 5, 5, 7, 2, 2, 2, 2, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* pi(x) is `Nat.primeCounting x`, the number of primes not exceeding x.
* A square is `IsSquare` (0 included).
-/

namespace OMA.S_oeis_a237710

/-- The conjecture recorded in A237710. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p)) := by
  sorry

end OMA.S_oeis_a237710
