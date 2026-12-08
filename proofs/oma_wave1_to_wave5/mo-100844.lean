import OMAStatements.S_mo_100844
import Mathlib

open OMA.S_mo_100844

theorem OMA.solution : type_of% @OMA.S_mo_100844.main := by
  intro a b c d e f t
  dsimp only
  constructor
  · exact Matrix.det_transvection_of_ne (0 : Fin 4) (1 : Fin 4) (by decide) t
  · simp [pf, skew, Matrix.transvection, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_four, Matrix.one_apply, Matrix.single]
    ring