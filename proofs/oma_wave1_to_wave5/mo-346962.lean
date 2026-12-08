import OMAStatements.S_mo_346962
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=MAT_SEARCH>sym=real_eig;contra=1</ACT><EOS>

open OMA.S_mo_346962

theorem OMA.solution : type_of% @OMA.S_mo_346962.main := by
  intro P Q S hPQ hQP hSt hS
  have hT2 : T * T = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
  have hS2 : S * S = -1 := by
    calc
      S * S = (Q * T * P) * (Q * T * P) := by rw [hS]
      _ = Q * T * (P * Q) * T * P := by simp only [Matrix.mul_assoc]
      _ = Q * (T * T) * P := by rw [hPQ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Q * (-1) * P := by rw [hT2]
      _ = -(Q * P) := by simp
      _ = -1 := by rw [hQP]
  have h00 : (S * S) 0 0 = -1 := by
    rw [hS2]
    simp
  have hsym : S 1 0 = S 0 1 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hSt 0) 1
  have hsum : (S * S) 0 0 = S 0 0 * S 0 0 + S 0 1 * S 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h00, hsym] at hsum
  nlinarith [mul_self_nonneg (S 0 0), mul_self_nonneg (S 0 1)]
