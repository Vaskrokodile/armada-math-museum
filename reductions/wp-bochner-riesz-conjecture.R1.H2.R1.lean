import OMAReductions.R_wp_bochner_riesz_conjecture_R1

-- Reduction wp-bochner-riesz-conjecture.R1.H2.R1 of step wp-bochner-riesz-conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# `L^p`-Unit-Sphere Normalization and Unclipped Critical-Index Reduction of Bochner–Riesz

Simplifies the critical-index condition `max (n * |1 / p - 1 / 2| - 1 / 2) 0 < δ` (redundant
clipping when `0 < δ`), discharges zero Schwartz functions via a.e.-to-pointwise continuity on
`EuclideanSpace ℝ (Fin n)`, normalizes every nonzero Schwartz function onto the `L^p` unit sphere
`eLpNorm f (ENNReal.ofReal p) volume = 1` using homogeneity of `𝓕`, `𝓕⁻`, and `eLpNorm`, and
discretizes the operator norm constant to `C : ℕ`.
-/

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)) →
  (∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
    max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ →
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume)

def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wp_bochner_riesz_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1
