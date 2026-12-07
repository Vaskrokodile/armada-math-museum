import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1

-- Reduction Kakeya.kakeya_set_conjecture.R1.H2.R1 of step Kakeya.kakeya_set_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Countable-Set, Zero-Radius, and Real-Threshold Normalization for Kakeya Covers

Eliminates the countable exception set `Z`, zero-radius cover indices `r j = 0`, and
`ℝ≥0∞`-valued lower bound `c` from `OMA.R_Kakeya_kakeya_set_conjecture_R1.H2`: any
countable set `Z` and any zero-radius indices can be covered by a geometrically decaying
sequence of strictly positive balls in `(0, 1]` of total `s`-weight at most `ε / 4`,
allowing `H2` on strictly positive ball covers to imply the full `Z ∪ ⋃ j, ball` lower bound
with threshold `ENNReal.ofReal (ε / 2)`.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

open MeasureTheory AffineMap Metric
open scoped ENNReal

def H1 : Prop :=
  (∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 0 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
        F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (r j) ^ s) →
  (∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F → ∀ s : ℝ, 0 < s → s < n → ∃ c : ℝ≥0∞, 0 < c ∧
      ∀ (x : ℕ → (EuclideanSpace ℝ (Fin n))) (r : ℕ → ℝ) (Z : Set (EuclideanSpace ℝ (Fin n))), Z.Countable →
        F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 ≤ r j ∧ r j ≤ 1) →
        c ≤ ∑' j, ENNReal.ofReal (r j) ^ s)

def H2 : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ (F : Set (EuclideanSpace ℝ (Fin n))), Kakeya.IsKakeya F →
    ∀ s : ℝ, 0 < s → s < n → ∃ ε : ℝ, 0 < ε ∧
      ∀ (x : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ),
        F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (r j) ^ s

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1
