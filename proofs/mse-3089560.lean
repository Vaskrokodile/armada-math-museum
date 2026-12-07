import OMAStatements.S_mse_3089560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3089560.main := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    dsimp only [OMA.S_mse_3089560.label]
    split_ifs <;> omega
  · intro i j hi hj heq
    dsimp only [OMA.S_mse_3089560.label] at heq
    split_ifs at heq with h1 h2 <;> omega
  · intro v hv
    by_cases h2 : 2 * v ≤ n
    · refine ⟨2 * v, h2, ?_⟩
      dsimp only [OMA.S_mse_3089560.label]
      simp [Nat.mul_mod_right]
    · refine ⟨2 * (n - v) + 1, by omega, ?_⟩
      dsimp only [OMA.S_mse_3089560.label]
      have hodd : (2 * (n - v) + 1) % 2 ≠ 0 := by omega
      simp [hodd]
      omega
  · intro i hi
    dsimp only [OMA.S_mse_3089560.label]
    split_ifs with h1 h2 h2 <;> omega
