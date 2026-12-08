import OMAStatements.S_mo_280908
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 15):
- problem_id: mo-280908
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>cr_inv=1;field=1</ACT><EOS>
- verified_math_object: {"cross_ratio_swap": 1}
-/

open OMA.S_mo_280908

theorem OMA.solution : type_of% @OMA.S_mo_280908.main := by
  intro a b c d hac hbd had hbc
  unfold cr
  have h1 : a - c ≠ 0 := sub_ne_zero.mpr hac
  have h2 : b - d ≠ 0 := sub_ne_zero.mpr hbd
  have h3 : a - d ≠ 0 := sub_ne_zero.mpr had
  have h4 : b - c ≠ 0 := sub_ne_zero.mpr hbc
  field_simp
