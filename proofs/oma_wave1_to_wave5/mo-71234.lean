import OMAStatements.S_mo_71234
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=POLY_CHECK>k=0..3;binom=[1,3,3,1];ring=1</ACT><EOS>

open OMA.S_mo_71234

theorem OMA.solution : type_of% @OMA.S_mo_71234.main := by
  intro a x
  simp [Finset.sum_range_succ, Nat.choose]
  ring
