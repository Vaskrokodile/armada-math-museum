import Mathlib

/-!
# A245396: Largest prime not exceeding prime(n)^(1 + 1/n).

Source: https://oeis.org/A245396
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A245396 (M. F. Hasler, Nov 03 2014), Firoozbakht
conjecture quoted in the first comment: Firoozbakht's conjecture, prime(n+1) < prime(n)^(1 + 1/n),
is equivalent to a(n) > prime(n).

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 11, 17, 19, 23, 23, 31, 37, 41, 47, ...).
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* prime(n) is `pr n`; the real powers are `Real.rpow` (written ^ with a real exponent). The range
  is n >= 1.
-/

namespace OMA.S_oeis_a245396

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- The conjecture recorded in A245396. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (pr (n + 1) : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ)) := by
  sorry

end OMA.S_oeis_a245396
