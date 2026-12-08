import OMAStatements.S_mo_303008
import Mathlib

open OMA.S_mo_303008

theorem OMA.solution : type_of% @OMA.S_mo_303008.main := by
  intro a b c
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, J, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] <;> ring
