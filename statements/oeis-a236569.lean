import Mathlib

/-!
# OEIS A236569: least term p of A236568 with 2n - p prime
Source: https://oeis.org/A236569
Credit: @max-otc

Claim: a(n) > 0 for all n > 2. The site says this follows from the conjecture in A236566, and the file states this positivity claim directly.
Conventions: offset 1. A236568 is the set of primes p with prime(p+2)+2 prime, where prime(k) is the k-th prime, so prime(p+2) is `Nat.nth Nat.Prime (p+1)`. a(n) is the least such p with 2n - p prime, or 0 if there is none. Any such p satisfies p < 2n, so searching `List.range (2*n)` in increasing order is exact.
-/

namespace OMA.S_oeis_a236569

/-- p is a term of A236568: p prime and prime(p+2)+2 prime. -/
def InA236568 (p : ℕ) : Prop :=
  Nat.Prime p ∧ Nat.Prime (Nat.nth Nat.Prime (p + 1) + 2)

open Classical in
/-- A236569: least term p of A236568 with 2n - p prime, or 0 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  (((List.range (2 * n)).filter (fun p => decide (InA236568 p ∧ Nat.Prime (2 * n - p)))).head?).getD 0

theorem main : ∀ n : ℕ, 2 < n → 0 < a n := by
  sorry

end OMA.S_oeis_a236569
