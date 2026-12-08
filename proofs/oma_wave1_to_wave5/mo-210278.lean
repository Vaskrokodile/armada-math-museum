import OMAStatements.S_mo_210278
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-210278
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>dom=7x39;sols=10</ACT><EOS>
-/

open OMA.S_mo_210278

theorem OMA.solution : type_of% @OMA.S_mo_210278.main := by
  decide
