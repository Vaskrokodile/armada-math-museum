import OMAStatements.S_wp_bochner_riesz_conjecture

-- Reduction wp-bochner-riesz-conjecture.R1 of Bochner–Riesz conjecture
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The iff is split into its three genuinely different mathematical pieces:
--   H1: dimension one, every positive order is bounded on every L^p, 1 < p (integrable kernel);
--   H2: dimension n >= 2, sufficiency in the strict range above the critical index
--       (Carleson-Sjolin for n = 2, the Bochner-Riesz conjecture proper for n >= 3);
--   H3: dimension n >= 2, necessity: unboundedness at or below the unclipped critical index
--       (the kernel decays like |x|^(-(n+1)/2-δ) and is not in L^p).
-- The glue (critical index is 0 in dimension one, the clipped index equals the unclipped
-- one whenever it is at least δ > 0, which forces n >= 2) is proved below.

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

namespace OMA.R_wp_bochner_riesz_conjecture_R1

/-- Dimension one: the unit Bochner-Riesz multiplier of any positive order is bounded on
`L^p` for every `1 < p`. -/
def H1 : Prop :=
  ∀ p δ : ℝ, 1 < p → 0 < δ →
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin 1) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin 1) → ℂ) (ENNReal.ofReal p) volume

/-- Dimension at least two, sufficiency: above the critical index the unit Bochner-Riesz
multiplier is bounded on `L^p`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
    max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ →
    ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume

/-- Dimension at least two, necessity: at or below the unclipped critical index
`n |1/p - 1/2| - 1/2` no uniform `L^p` bound holds. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p δ : ℝ, 1 < p → 0 < δ →
    δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 →
    ¬ ∃ C : ℝ≥0, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤
        (C : ℝ≥0∞) * eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume

lemma abs_inv_sub_half_le {p : ℝ} (hp : 1 < p) : |1 / p - 1 / 2| ≤ 1 / 2 := by
  have h0 : 0 < 1 / p := by positivity
  have h1 : 1 / p < 1 := by
    rw [div_lt_one (by linarith)]
    exact hp
  rw [abs_le]
  constructor <;> linarith

lemma critical_index_one {p : ℝ} (hp : 1 < p) :
    max (((1 : ℕ) : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 = 0 := by
  have h := abs_inv_sub_half_le hp
  apply max_eq_right
  rw [Nat.cast_one, one_mul]
  linarith

lemma le_unclipped_of_not_lt {n : ℕ} {p δ : ℝ} (hδ : 0 < δ)
    (h : ¬ max ((n : ℝ) * |1 / p - 1 / 2| - 1 / 2) 0 < δ) :
    δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 := by
  rw [not_lt] at h
  rcases le_max_iff.mp h with h | h
  · exact h
  · linarith

lemma two_le_of_le_unclipped {n : ℕ} (hn : 1 ≤ n) {p δ : ℝ} (hp : 1 < p) (hδ : 0 < δ)
    (h : δ ≤ (n : ℝ) * |1 / p - 1 / 2| - 1 / 2) : 2 ≤ n := by
  by_contra hn2
  have h1 : n = 1 := by omega
  subst h1
  have habs := abs_inv_sub_half_le hp
  rw [Nat.cast_one, one_mul] at h
  linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_bochner_riesz_conjecture.main := by
  intro hS1 hS2 hN n hn p δ hp hδ
  constructor
  · intro hB
    by_contra hlt
    have hle := le_unclipped_of_not_lt hδ hlt
    have hn2 := two_le_of_le_unclipped hn hp hδ hle
    exact hN n hn2 p δ hp hδ hle hB
  · intro h
    by_cases hn2 : 2 ≤ n
    · exact hS2 n hn2 p δ hp hδ h
    · have h1 : n = 1 := by omega
      subst h1
      exact hS1 p δ hp hδ

end OMA.R_wp_bochner_riesz_conjecture_R1
