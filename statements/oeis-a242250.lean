import Mathlib

/-!
# A242250: Least positive integer g < prime(n) such that g, 2^g - 1 and (g-1)! are all primitive roots modulo prime(n), or 0 if such a number g does not exist.

Source: https://oeis.org/A242250
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A242250 (Zhi-Wei Sun, May 09 2014): According to the
conjecture in A242248, a(n) should be positive for all n > 2.

Conventions:
* The sequence has offset 1 (data 1, 0, 3, 5, 8, 11, 5, 13, 21, 10, 12, 22, ...).
* a(n) is defined as the least number with a certain property (or 0 if there is none), so the
  assertion that a(n) is positive (exists) is the assertion that a number with the property
  exists; this existence statement is what is formalized.
* prime(k) is the k-th prime with prime(1) = 2; since `Nat.nth Nat.Prime` is 0-indexed (`Nat.nth
  Nat.Prime 0 = 2`), prime(k) is `Nat.nth Nat.Prime (k - 1)` for k >= 1. The helper `pr k` below
  is prime(k).
* An integer g is a primitive root modulo a prime P when its residue class has multiplicative
  order P - 1 in `ZMod P` (`orderOf`).
-/

namespace OMA.S_oeis_a242250

/-- prime(k), the k-th prime with prime(1) = 2 (for k >= 1). -/
noncomputable def pr (k : ℕ) : ℕ := Nat.nth Nat.Prime (k - 1)

/-- v is a primitive root modulo prime(n). -/
def IsPR (n v : ℕ) : Prop := orderOf ((v : ℕ) : ZMod (pr n)) = pr n - 1

/-- The conjecture recorded in A242250. -/
theorem main : ∀ n : ℕ, 2 < n → ∃ g : ℕ, 0 < g ∧ g < pr n ∧ IsPR n g ∧ IsPR n (2 ^ g - 1) ∧
    IsPR n (Nat.factorial (g - 1)) := by
  sorry

end OMA.S_oeis_a242250
