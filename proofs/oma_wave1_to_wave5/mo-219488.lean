import OMAStatements.S_mo_219488
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-219488
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>comm=[S,J];frob2=2*(a-d)^2</ACT><OBS><OK=1><SOLVED=1>comm
-/

open OMA.S_mo_219488

theorem OMA.solution : type_of% @OMA.S_mo_219488.main := by
  intro a b d
  simp only [Fin.sum_univ_two, Matrix.sub_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, symmetricMatrix, ones, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons]
  ring
