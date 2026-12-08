import OMAStatements.S_mo_220040
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=IDENTITY_CHECK>dom=2;cod=15;cmp=lt</ACT><EOS>

open OMA.S_mo_220040

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hsurj
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank ℝ (LinearMap.range f) ≤ Module.finrank ℝ (Fin 2 → ℝ) :=
    LinearMap.finrank_range_le f
  rw [htop, finrank_top] at hle
  simp [Module.finrank_pi] at hle
