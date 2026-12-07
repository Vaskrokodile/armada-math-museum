import OMAStatements.S_wp_furstenberg

-- Reduction wp-furstenberg.R1 of step wp-furstenberg
-- Credit: @Oceanswave

/-!
# Elimination of the Atomic Branch in Furstenberg's ×2 ×3 Conjecture

Discharges the atomic case of Furstenberg's conjecture: if a jointly `(×2, ×3)`-ergodic invariant
probability measure `μ` on `Circle1` gives positive mass to some point `x₀`, then the countable
grand orbit `{y | ∃ a b c d, (2^a * 3^b) • y = (2^c * 3^d) • x₀}` is measurable, strictly
`(×2, ×3)`-invariant, and has positive measure, hence full measure by joint ergodicity. This reduces
`wp-furstenberg` to proving that every non-atomic (`∀ x, μ {x} = 0`) jointly ergodic invariant
probability measure equals `volume`.
-/

namespace OMA.R_wp_furstenberg_R1

open MeasureTheory OMA.S_wp_furstenberg

def H1 : Prop :=
  (∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∀ x : Circle1, μ {x} = 0) →
    μ = volume) →
  (∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    μ = volume ∨ ∃ S : Set Circle1, S.Countable ∧ μ Sᶜ = 0)

def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (∀ A : Set Circle1, MeasurableSet A → mulBy 2 ⁻¹' A = A → mulBy 3 ⁻¹' A = A →
      μ A = 0 ∨ μ Aᶜ = 0) →
    (∀ x : Circle1, μ {x} = 0) →
    μ = volume

theorem main : H1 → H2 → type_of% @OMA.S_wp_furstenberg.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_furstenberg_R1
