import OMAStatements.S_mo_217567
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=IDENTITY_CHECK>sym=1-x;field=1</ACT><EOS>

open OMA.S_mo_217567

theorem OMA.solution : type_of% @OMA.S_mo_217567.main := by
  intro x h₀ h₁
  have hx0 : x ≠ 0 := ne_of_gt h₀
  have hx1 : 1 - x ≠ 0 := by linarith
  unfold g
  constructor
  · field_simp [hx0, hx1]
    ring
  · field_simp [hx0, hx1]
    ring
