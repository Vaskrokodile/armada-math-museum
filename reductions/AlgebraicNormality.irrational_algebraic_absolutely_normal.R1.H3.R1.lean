import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1

-- Reduction AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1 of step AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3
-- Credit: @Oceanswave

/-!
# Fractional-Part and Digit-Complement Reflection Reduction to `(0, 1 / 2)` for Algebraic Normality

Reduces `AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3` from all irrational
algebraic integers `x : ℝ` to those in the open half-interval `(0, 1 / 2)`: subtracting `⌊x⌋`
preserves integrality over `ℤ`, irrationality, and `digitSeq`, and for irrational `y ∈ (0, 1)` the
reflection `y ↦ 1 - y` preserves integrality and irrationality while complementing every base-`b`
digit `d ↦ b - 1 - d`, hence preserving `IsNormalInBase b`.
-/

open AlgebraicNormality NormalNumber

namespace OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1

def H1 : Prop :=
  (∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
    (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x) →
  (∀ x : ℝ, IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
    (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x)

def H2 : Prop :=
  ∀ x : ℝ, 0 < x → x < 1 / 2 → IsIntegral ℤ x → Irrational x → ∀ b : ℕ, 2 ≤ b →
    (∀ c j : ℕ, 2 ≤ j → c ^ j ≠ b) → IsNormalInBase b x

theorem main : H1 → H2 → OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1
