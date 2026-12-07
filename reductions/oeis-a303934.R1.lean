import OMAStatements.S_oeis_a303934

-- Reduction oeis-a303934.R1: finite range plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a303934_R1

/-- The statement for `n ≤ 300` (finite range, checked case by case). -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

/-- The statement for `300 < n` (the open tail). -/
def H2 : Prop := ∀ n : ℕ, 300 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

/-- The two ranges together give the full statement. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303934.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a303934_R1
