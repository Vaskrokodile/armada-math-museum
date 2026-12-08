import OMAStatements.S_mo_438546
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-438546
- discovered_by_model: spec_ana_25m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>hom=map_prod;id=1;ins=1</ACT><OBS><OK=1><SOLVED=1>hom=map
-/

open OMA.S_mo_438546

theorem OMA.solution : type_of% @OMA.S_mo_438546.main := by
  intro n d M a b x y ha hb
  simp [List.map_append, List.prod_append, ha, hb]
