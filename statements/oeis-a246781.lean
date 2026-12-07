import Mathlib

/-!
# A246781: Numbers n such that A182134(n) = 3, i.e., there exist only three primes p with prime(n) < p < prime(n)^(1 + 1/n).

Source: https://oeis.org/A246781
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A246781 (Farideh Firoozbakht, Oct 12 2014), Firoozbakht
conjecture as quoted in the comment: Firoozbakht's conjecture states that for every n, there
exists at least one prime p with prime(n) < p < prime(n)^(1+1/n).

Conventions:
* The sequence has offset 1 (data 12, 13, 16, 18, 20, 21, 27, 31, 34, 39, 44, 53, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* prime(n) is `pr n`; the real powers are `Real.rpow` (written ^ with a real exponent). The range
  is n >= 1. The statement is the one quoted (a prime strictly between prime(n) and
  prime(n)^(1+1/n)).
-/

namespace OMA.S_oeis_a246781

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A246781. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ pr n < p ∧
    (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a246781
