import Mathlib

namespace OMA.S_oeis_a216714

/-- A000931, with the offset and initial values used in both formulas. -/
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | n + 3 => padovan (n + 1) + padovan n

/-- A216714 begins at index 5. -/
def a216714 (n : ℕ) : ℕ := 2 ^ (n - 5) - padovan n

/-- A038360 begins at index 3, using the formula credited to Saito in the entry. -/
def a038360 (n : ℕ) : ℕ := 2 ^ (n - 2) - padovan (n + 3)

/-- A216714 and A038360 agree after shifting the offset. -/
theorem main : ∀ n : ℕ, 3 ≤ n → a038360 n = a216714 (n + 3) := by
  sorry

end OMA.S_oeis_a216714
