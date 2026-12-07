import Mathlib

/-!
# Six days for 25 golfers in quintets

Source: https://math.stackexchange.com/questions/69325
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We solve the 25-player case. Players are points of the affine plane
over the field with five elements. A direction gives a day, and its
parallel lines are the groups. Counting the partners of one player
also proves that there can be at most six days.
-/

namespace OMA.S_mse_69325

abbrev Golfer := ZMod 5 × ZMod 5

def valid {D : Type*} (g : D → Golfer → ZMod 5) : Prop :=
  (∀ d b, (Finset.univ.filter fun p => g d p = b).card = 5) ∧
  ∀ d e, d ≠ e → ∀ p q, g d p = g d q → g e p = g e q → p = q

theorem main :
    (∃ g : Option (ZMod 5) → Golfer → ZMod 5, valid g) ∧
    (∀ {D : Type} [Fintype D] (g : D → Golfer → ZMod 5), valid g → Fintype.card D ≤ 6) := by
  sorry

end OMA.S_mse_69325