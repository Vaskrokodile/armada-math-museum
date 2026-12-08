import OMAStatements.S_mo_231675
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=IDENTITY_CHECK>mul=d>0;card=d*t+1</ACT><EOS>

open OMA.S_mo_231675

theorem OMA.solution : type_of% @OMA.S_mo_231675.main := by
  intro d t hd
  refine ⟨fun x => ?_, ?_⟩
  · have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    rw [div_le_iff₀ hdR, mul_comm]
    exact_mod_cast Iff.rfl
  · simp [Nat.card_Icc]
