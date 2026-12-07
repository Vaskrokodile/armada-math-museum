import Mathlib

/-!
# A238268: The number of unordered ways that n can be written as the sum of two numbers of the form p or 2p, where p is prime.

Source: https://oeis.org/A238268
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A238268 (Lei Zhou, Feb 21 2014): It is conjectured that
all terms of this sequence are greater than zero.

Conventions:
* The sequence has offset 4 (data 1, 1, 2, 2, 3, 3, 3, 2, 3, 3, 3, 3, ...).
* A number of the form p or 2p (p prime) is the predicate `PP` (A001751). The terms are positive
  exactly when n = a + b with a and b of this form; the sequence is defined for n >= 4.
-/

namespace OMA.S_oeis_a238268

/-- m is a prime or twice a prime. -/
def PP (m : ℕ) : Prop := m.Prime ∨ ∃ p : ℕ, p.Prime ∧ m = 2 * p

/-- The conjecture recorded in A238268. -/
theorem main : ∀ n : ℕ, 4 ≤ n → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b := by
  sorry

end OMA.S_oeis_a238268
