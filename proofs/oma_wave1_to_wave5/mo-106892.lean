import OMAStatements.S_mo_106892
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=IDENTITY_CHECK>trans=a<=b<c<=d;iff=1</ACT><EOS>

open OMA.S_mo_106892

theorem OMA.solution : type_of% @OMA.S_mo_106892.main := by
  intro a b c d hab hcd
  constructor
  · intro hbc
    exact ⟨by linarith, by linarith, hbc, by linarith⟩
  · rintro ⟨_, _, hbc, _⟩
    exact hbc
