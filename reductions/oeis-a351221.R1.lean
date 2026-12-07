import OMAStatements.S_oeis_a351221

-- Reduction oeis-a351221.R1: finite range n ≤ 300 plus the open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a351221_R1


/-- The statement for all n up to 300. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 300 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

/-- The statement for all n above 300. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351221.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a351221_R1
