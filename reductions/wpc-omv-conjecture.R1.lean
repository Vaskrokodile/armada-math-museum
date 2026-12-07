import OMAStatements.S_wpc_omv_conjecture

-- Reduction wpc-omv-conjecture.R1 of step wpc-omv-conjecture
-- Credit: @Oceanswave

/-!
# Unit-Fraction Exponent and Constant-Free Asymptotic Reduction for the OMv Conjecture

Applies two analytic reductions to the Online Boolean Matrix–Vector (OMv) conjecture:
1. Discretizes the arbitrary real exponent slack `ε > 0` to unit fractions `1 / ((k : ℝ) + 1)`
   with `k : ℕ`.
2. Absorbs any multiplicative constant `C > 0` into the strictly smaller exponent slack
   `δ = ε - 1 / ((k : ℝ) + 1) > 0` above an explicit threshold `N₀`, eliminating `C` completely
   in favor of the asymptotic bound `(T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))` for `n ≥ N₀`.
-/

open OMA.S_wpc_omv_conjecture

namespace OMA.R_wpc_omv_conjecture_R1

def H1 : Prop :=
  (∀ k : ℕ,
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),
      (∀ n : ℕ, N₀ ≤ n → (T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ∧
      SolvesOMvInTime alg T) →
  (∀ ε : ℝ, 0 < ε →
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (C : ℝ),
      0 < C ∧
      (∀ n : ℕ, 0 < n → (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε)) ∧
      SolvesOMvInTime alg T)

def H2 : Prop :=
  ∀ k : ℕ,
    ¬ ∃ (alg : OnlineWordRAM) (T : ℕ → ℕ) (N₀ : ℕ),
      (∀ n : ℕ, N₀ ≤ n → (T n : ℝ) ≤ (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1))) ∧
      SolvesOMvInTime alg T

theorem main : H1 → H2 → type_of% @OMA.S_wpc_omv_conjecture.main :=
  fun h1 h2 => h1 h2

end OMA.R_wpc_omv_conjecture_R1
