import OMAStatements.S_mo_76941
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=FINITE_CHECK>idx=n-1;wrap=0;sq=0;mod=2</ACT><EOS>

open OMA.S_mo_76941

theorem OMA.solution : type_of% @OMA.S_mo_76941.main := by
  intro n hn
  constructor
  · intro h
    have hwrap := h (n - 1) (by omega)
    have hmod : (n - 1 + 1) % n = 0 := by
      rw [Nat.sub_add_cancel hn, Nat.mod_self]
    rw [hmod] at hwrap
    omega
  · intro heven i hi
    by_cases hlast : i + 1 < n
    · rw [Nat.mod_eq_of_lt hlast]
      omega
    · have heq : i + 1 = n := by omega
      rw [heq, Nat.mod_self]
      omega
