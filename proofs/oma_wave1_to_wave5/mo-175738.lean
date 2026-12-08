import OMAStatements.S_mo_175738
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=GROUP_SEMI>g=(2,0);mult=2;img=[(0,0),0,0)]</ACT><EOS>

open OMA.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h2 : ((2 : ZMod 4), (0 : ZMod 2)) = (1, 0) + (1, 0) := by decide
  have himg : f (2, 0) = f (1, 0) + f (1, 0) := by
    rw [h2, map_add]
  have hdouble : ∀ x : ZMod 4 × ZMod 2, x + x = (0, 0) ∨ x + x = (2, 0) := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> decide
  rcases hdouble (f (1, 0)) with hzero | htarget
  · exfalso
    have hfz : f (2, 0) = f (0, 0) := by
      have hz : f (0, 0) = (0, 0) := map_zero f
      rw [himg, hzero, hz]
    have hcontra : ((2 : ZMod 4), (0 : ZMod 2)) = (0, 0) := f.injective hfz
    exact (by decide : ((2 : ZMod 4), (0 : ZMod 2)) ≠ (0, 0)) hcontra
  · rw [himg, htarget]
