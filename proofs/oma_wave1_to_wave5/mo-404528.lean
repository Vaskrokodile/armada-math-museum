import OMAStatements.S_mo_404528
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=MOD_OBSTRUCT>lt=a+b-n;ge=a+b-n;div=n</ACT><EOS>

open OMA.S_mo_404528

theorem OMA.solution : type_of% @OMA.S_mo_404528.main := by
  intro n a b hn ha hb
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h]
    push_cast
    ring
  · have hge : n ≤ a + b := Nat.le_of_not_lt h
    have hlt : a + b - n < n := by omega
    have hmod : (a + b) % n = a + b - n := by
      have hsub : a + b = (a + b - n) + n := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    rw [hmod, Nat.cast_sub hge]
    push_cast
    field_simp [hn0]
