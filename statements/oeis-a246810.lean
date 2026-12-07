import Mathlib

/-!
# A246810: a(n) is the smallest number m such that np(m) = n, where np(m) is number of primes p such that prime(m) < p < prime(m)^(1 + 1/m).

Source: https://oeis.org/A246810
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A246810 (Farideh Firoozbakht and Jahangeer Kholdi, Oct
10 2014), Firoozbakht conjecture as quoted in the comment: Firoozbakht's conjecture says that for
every n, there exists at least one prime p where, prime(n) < p < prime(n)^(1 + 1/n).

Conventions:
* The sequence has offset 1 (data 1, 5, 12, 17, 25, 55, 83, 169, 207, 206, 384, 953, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* prime(n) is `pr n`; the real powers are `Real.rpow` (written ^ with a real exponent). The range
  is n >= 1. The statement is the one quoted (a prime strictly between prime(n) and
  prime(n)^(1+1/n)).
-/

namespace OMA.S_oeis_a246810

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A246810. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ p : ℕ, p.Prime ∧ pr n < p ∧
    (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a246810
