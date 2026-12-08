import OMAStatements.S_mo_321210
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-321210
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>sylv=charpolyyp+rrpoly;AB=BA</ACT><EOS>
-/

open OMA.S_mo_321210

theorem OMA.solution : type_of% @OMA.S_mo_321210.main := by
  intro n A B
  exact Matrix.charpoly_mul_comm A B
