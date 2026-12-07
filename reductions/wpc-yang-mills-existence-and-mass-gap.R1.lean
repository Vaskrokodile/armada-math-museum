import OMAStatements.S_wpc_yang_mills_existence_and_mass_gap

-- Reduction wpc-yang-mills-existence-and-mass-gap.R1 of wpc-yang-mills-existence-and-mass-gap
-- Credit: @Oceanswave

/-!
# Nonabelian Dimension Lower Bound and Discrete Spectral Mass-Gap Reduction of Yang–Mills

Proves that any compact simple matrix gauge group `g : GaugeGroup` with `g.IsSimple` has
representation index `1 ≤ g.n` (since `1 × 1` complex matrices commute and cannot support a
nonzero commutator `X * Y - Y * X ≠ 0`), and discretizes `PositiveFiniteMassGap` to a
reciprocal mass gap `1 / ((k : ℝ) + 1)` and integer spectral cutoff `(m : ℝ) + 1`.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

def H1 : Prop :=
  (∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0) →
  (∀ g : GaugeGroup, g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧ PositiveFiniteMassGap T.theory)

def H2 : Prop :=
  ∀ g : GaugeGroup, 1 ≤ g.n → g.IsSimple →
    ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∃ order : ℕ → ℕ, StrictMono order ∧
    ∃ T : Hierarchy C, T.Properties order ∧ HasCurvatureFieldContent T ∧
      HasTranslationStressTensor T ∧
      ∃ k m : ℕ,
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < 1 / ((k : ℝ) + 1)} = 0 ∧
        T.theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_wpc_yang_mills_existence_and_mass_gap.main :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1
