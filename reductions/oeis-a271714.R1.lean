import OMAStatements.S_oeis_a271714

/-!
# oeis-a271714: split off the finite range

H1 is the statement for `n ≤ 300`, a finite computation checked case by case.
H2 is the open part `n > 300`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a271714_R1

open OMA.S_oeis_a271714

/-- The finite range `n ≤ 300`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 →
    (0 < n → ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
    IsSquare ((10 * w + 5 * x) ^ 2 + (12 * y + 36 * z) ^ 2))

/-- The open part `n > 300`. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    (0 < n → ∃ w x y z : ℕ, 0 < w ∧ n = w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧
    IsSquare ((10 * w + 5 * x) ^ 2 + (12 * y + 36 * z) ^ 2))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271714.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 300 n with hN | hN
  · exact h2 n hN
  · exact h1 n hN

end OMA.R_oeis_a271714_R1
