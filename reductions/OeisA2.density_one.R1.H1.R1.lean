import OMAReductions.R_OeisA2_density_one_R1

-- Reduction OeisA2.density_one.R1.H1.R1 of step OeisA2.density_one.R1.H1
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Finset-Counting Reduction for the Kolakoski Sequence (`OeisA2`)

Eliminates `ℝ`, `ε > 0`, `∀ᶠ`, `Filter.atTop`, `Set.partialDensity`, `Set.ncard`, `Set.Iio`,
and division from `OMA.R_OeisA2_density_one_R1.H1`, reducing the upper density bound `≤ 1 / 2 + ε`
equivalently to the pure natural-number Finset inequality
`∀ k ≥ 1, ∃ B, ∀ b ≥ B, 2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card ≤ (k + 2) * b`.
-/

namespace OMA.R_OeisA2_density_one_R1_H1_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card ≤ (k + 2) * b) →
  (∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in Filter.atTop,
    ({n : ℕ | OeisA2.a n = 1} : Set ℕ).partialDensity Set.univ b ≤ 1 / 2 + ε)

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ b : ℕ, B ≤ b →
    2 * k * ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card ≤ (k + 2) * b

theorem main : H1 → H2 → OMA.R_OeisA2_density_one_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_OeisA2_density_one_R1_H1_R1
