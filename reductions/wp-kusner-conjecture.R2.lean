import OMAStatements.S_wp_kusner_conjecture

/-! # A bound from the coordinate levels in an equilateral set -/

namespace OMA.R_wp_kusner_conjecture_R2

open OMA.S_wp_kusner_conjecture
open scoped Classical

-- For all but one coordinate, charge one dimension for each cut between
-- successive levels. The cuts in the omitted coordinate are nested.
def H1 : Prop :=
  ∀ (d : ℕ) (S : Finset (Fin d → ℝ)),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    ∀ i : Fin d, S.card ≤ 2 +
      ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)

-- The remaining configurations have many cuts even after omitting
-- any one coordinate. In particular, at least two coordinates must
-- each take four or more values on the set.
def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ S : Finset (Fin d → ℝ),
    (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) →
    (∀ i : Fin d, 2 * d < 2 +
      ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)) →
    S.card ≤ 2 * d

theorem main : H1 → H2 → type_of% @OMA.S_wp_kusner_conjecture.main := by
  intro hcuts hremaining d hd S hS
  by_cases hc : ∀ i : Fin d, 2 * d < 2 +
      ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1)
  · exact hremaining d hd S hS hc
  · obtain ⟨i, hi⟩ := not_forall.mp hc
    exact (hcuts d S hS i).trans (le_of_not_gt hi)

end OMA.R_wp_kusner_conjecture_R2
