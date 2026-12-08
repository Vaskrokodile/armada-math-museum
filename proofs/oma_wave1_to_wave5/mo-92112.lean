import OMAStatements.S_mo_92112
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=MOD_OBSTRUCT>factor=s*(x-y)=0;nz=x-y;sol=0</ACT><EOS>

open OMA.S_mo_92112

theorem OMA.solution : type_of% @OMA.S_mo_92112.main := by
  intro p hp x y s t hxy hst hmul
  haveI : Fact p.Prime := ⟨hp⟩
  have hfac : s * (x - y) = 0 := by
    rw [mul_sub, hmul, ← hst, sub_self]
  have hnz : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hs : s = 0 := (mul_eq_zero.mp hfac).resolve_right hnz
  exact ⟨hs, hst.symm.trans hs⟩
