import OMAStatements.S_wp_regularity_of_solutions_of_euler_equations

-- Reduction wp-regularity-of-solutions-of-euler-equations.R1 of wp-regularity-of-solutions-of-euler-equations
-- Credit: @Oceanswave

/-!
# Unit Sup-Norm Amplitude–Time Rescaling Reduction of 3D Incompressible Euler Regularity

Eliminates trivial zero initial data (`u₀ = 0`, which admits the global zero solution) and uses
the exact amplitude–time scaling invariance `(v x t, p x t) = (c • w x (c * t), c ^ 2 * q x (c * t))`
of the unforced 3D incompressible Euler equations together with compactness of closed balls and
Schwartz decay to normalize every nonzero smooth decaying initial velocity `u₀` to unit sup-norm
`(∀ x, ‖u₀ x‖ ≤ 1) ∧ (∃ x, ‖u₀ x‖ = 1)`.
-/

namespace OMA.R_wp_regularity_of_solutions_of_euler_equations_R1

open OMA.S_wp_regularity_of_solutions_of_euler_equations MeasureTheory Set InnerProductSpace
open scoped ContDiff

def H1 : Prop :=
  (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
    (∀ x : Vec, ‖u₀ x‖ ≤ 1) → (∃ x : Vec, ‖u₀ x‖ = 1) →
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p) →
  (∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p)

def H2 : Prop :=
  ∀ u₀ : Vec → Vec, InitialVelocityConditionDecay u₀ →
    (∀ x : Vec, ‖u₀ x‖ ≤ 1) → (∃ x : Vec, ‖u₀ x‖ = 1) →
    ∃ (v : Vec → ℝ → Vec) (p : Vec → ℝ → ℝ), EulerGlobalSmoothSolution u₀ v p

theorem main : H1 → H2 → type_of% @OMA.S_wp_regularity_of_solutions_of_euler_equations.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_regularity_of_solutions_of_euler_equations_R1
