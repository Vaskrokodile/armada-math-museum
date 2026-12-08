import OMAStatements.S_mo_193485
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=IDENTITY_CHECK>dist=1;r_lt=1/2;c0=0;c1=1</ACT><EOS>

open OMA.S_mo_193485

theorem OMA.solution : type_of% @OMA.S_mo_193485.main := by
  constructor
  · rintro c r hr ⟨h0, h1⟩
    have h0' : -r < 0 - c ∧ 0 - c < r := abs_lt.mp h0
    have h1' : -r < 1 - c ∧ 1 - c < r := abs_lt.mp h1
    linarith
  · intro r hr
    refine ⟨0, 1, ?_, ?_⟩ <;> simpa using hr
