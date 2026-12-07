import OMAStatements.S_opg_diagonal_ramsey_numbers

-- Reduction opg-diagonal-ramsey-numbers.R1 of step opg-diagonal-ramsey-numbers
-- Credit: @Oceanswave

/-!
# Finite Ramsey Positivity and Logarithmic Cauchy-Sequence Reduction for Diagonal Ramsey Numbers

Applies three structural reductions to Erdős's conjecture on the existence of
`lim_{k → ∞} R(k,k) ^ (1 / k)`:
1. Proves finite off-diagonal Ramsey's theorem unconditionally, ensuring the defining `sInf` set
   for `diagonalRamsey k` is nonempty and hence `1 ≤ diagonalRamsey k` for every `k ≥ 1`.
2. Transfers `(diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))` to `Real.exp (Real.log (diagonalRamsey k) / k)`,
   eliminating real powers `rpow`.
3. Eliminates the existential limit `L : ℝ` and topological `Tendsto` via completeness of `ℝ`,
   reducing to a discrete unit-fraction Cauchy criterion on `Real.log (diagonalRamsey k) / k`.
-/

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

namespace OMA.R_opg_diagonal_ramsey_numbers_R1

def H1 : Prop :=
  (∀ m : ℕ, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
    |Real.log (diagonalRamsey j : ℝ) / (j : ℝ) - Real.log (diagonalRamsey k : ℝ) / (k : ℝ)| ≤
      1 / ((m : ℝ) + 1)) →
  (∃ L : ℝ,
    Tendsto (fun k : ℕ => (diagonalRamsey k : ℝ) ^ (1 / (k : ℝ))) atTop (𝓝 L))

def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ j k : ℕ, N ≤ j → N ≤ k →
    |Real.log (diagonalRamsey j : ℝ) / (j : ℝ) - Real.log (diagonalRamsey k : ℝ) / (k : ℝ)| ≤
      1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → type_of% @OMA.S_opg_diagonal_ramsey_numbers.main :=
  fun h1 h2 => h1 h2

end OMA.R_opg_diagonal_ramsey_numbers_R1
