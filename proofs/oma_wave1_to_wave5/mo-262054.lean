import OMAStatements.S_mo_262054
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 23):
- problem_id: mo-262054
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=POLY_CHECK>palin=t+1/t;field=1</ACT><EOS>
- verified_math_object: {"palindromic": true}
-/

open OMA.S_mo_262054

theorem OMA.solution : type_of% @OMA.S_mo_262054.main := by
  intro a b c t ht
  field_simp
  ring
