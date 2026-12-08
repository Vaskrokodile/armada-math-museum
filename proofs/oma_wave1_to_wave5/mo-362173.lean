import OMAStatements.S_mo_362173
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-362173
- discovered_by_model: spec_ana_25m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>heis=3x3;comm=ay=xb</ACT><EOS>
-/

open OMA.S_mo_362173

theorem OMA.solution : type_of% @OMA.S_mo_362173.main := by
  intro p a b c x y z
  constructor
  · intro h
    have h02 := congr_fun (congr_fun h 0) 2
    simp [U, Matrix.mul_apply, Fin.sum_univ_three] at h02
    linear_combination h02
  · intro h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;>
      (try rw [h]) <;> ring
