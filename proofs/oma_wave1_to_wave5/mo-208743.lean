import OMAStatements.S_mo_208743
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=IDENTITY_CHECK>gauss=sqrt(pi);half=1/2</ACT><EOS>

open OMA.S_mo_208743 MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_208743.main := by
  simpa using integral_gaussian_Ioi (1 : ℝ)
