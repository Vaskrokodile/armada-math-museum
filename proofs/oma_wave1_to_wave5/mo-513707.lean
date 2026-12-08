import OMAStatements.S_mo_513707
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-513707
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=GROUP_SEMI>elim=b=a,c=a;a=0;d=0</OBS><EOS>
-/

open OMA.S_mo_513707

theorem OMA.solution : type_of% @OMA.S_mo_513707.main := by
  intro G _ a b c d h₁ h₂ h₆ h₇
  have hb : b = a := by
    rw [← sub_eq_zero]
    calc
      b - a = -a + b := by abel
      _ = 0 := h₁
  rw [hb] at h₂ h₆ h₇
  have hc : c = a := by
    rw [← sub_eq_zero]
    calc
      c - a = a - (2 : ℤ) • a + c := by abel
      _ = 0 := h₇
  rw [hc] at h₂ h₆
  have ha : a = 0 := by
    calc
      a = (2 : ℤ) • a - (3 : ℤ) • a + (2 : ℤ) • a := by abel
      _ = 0 := h₆
  rw [ha] at hb hc h₂
  have hd : d = 0 := by simpa using h₂
  exact ⟨ha, hb, hc, hd⟩
