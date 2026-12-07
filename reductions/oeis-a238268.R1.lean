import OMAStatements.S_oeis_a238268

-- Reduction oeis-a238268.R1: split into the finite range n ≤ 300 and the open tail n > 300.
-- Credit: @gblacher2

namespace OMA.R_oeis_a238268_R1

open OMA.S_oeis_a238268

/-- Finite range: n ≤ 300. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 4 ≤ n → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b

/-- Open tail: n > 300. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ≤ n → ∃ a b : ℕ, PP a ∧ PP b ∧ n = a + b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238268.main := by
  intro h1 h2 n hh0
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h hh0
  · exact h1 n h hh0

end OMA.R_oeis_a238268_R1
