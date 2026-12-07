import Mathlib

/-!
# A242879: Least positive integer k < n such that k*p == 1 (mod prime(k)) for some prime p < prime(k) and (n-k)*q == 1 (mod prime(n-k)) for some prime q < prime(n-k), or 0 if such a number k does not exist.

Source: https://oeis.org/A242879
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242879 (Zhi-Wei Sun, May 25 2014): According to the
conjecture in A242753, a(n) should be positive for all n > 3.

Conventions:
* The sequence has offset 1 (data 0, 0, 0, 2, 2, 2, 3, 2, 2, 3, 4, 2, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* The congruences are the Mathlib `Nat.ModEq`.
-/

namespace OMA.S_oeis_a242879

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- k*p == 1 (mod prime(k)) for some prime p < prime(k). -/
def G (k : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < pr k ∧ k * p ≡ 1 [MOD pr k]

/-- The conjecture recorded in A242879. -/
theorem main : ∀ n : ℕ, 3 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ G k ∧ G (n - k) := by
  sorry

end OMA.S_oeis_a242879
