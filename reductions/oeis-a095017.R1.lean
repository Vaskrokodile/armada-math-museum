import OMAStatements.S_oeis_a095017

/-! Reduction of A095017 (for n at least 1 there is a twin prime pair p, p + 2 with 2^n less than p at most 2^(n+1)) to the finite range n at most 24 and the open tail n greater than 24. -/
-- Credit: @gblacher2

namespace OMA.R_oeis_a095017_R1

/-- The finite range. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 24 → 1 ≤ n → ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime

/-- The open tail. -/
def H2 : Prop := ∀ n : ℕ, 24 < n → 1 ≤ n → ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a095017.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 24 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a095017_R1
