import OMAStatements.S_oeis_a078611

-- Reduction oeis-a078611.R1: finite range up to 500 plus open tail.
-- Credit: @gblacher2

namespace OMA.R_oeis_a078611_R1

/-- Finite range (3 < p <= 500). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → p ≤ 500 → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

/-- Open tail (beyond 500). -/
def H2 : Prop :=
  ∀ p : ℕ, 500 < p → p.Prime → ∃ k : ℕ, 0 < k ∧ k < p ∧ (p - k).Prime ∧ (p + k).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078611.main := by
  intro h1 h2 p hp h3
  rcases Nat.lt_or_ge 500 p with h | h
  · exact h2 p h hp
  · exact h1 p hp h3 h

end OMA.R_oeis_a078611_R1
