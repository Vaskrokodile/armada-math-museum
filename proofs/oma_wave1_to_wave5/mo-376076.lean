import OMAStatements.S_mo_376076
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_alg_25m
raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>l=-c;u=1;du=0</ACT><OBS><OK=1><SOLVED=1>l=1;du=0</ACT><OBS><OK=1><SOLVED=1>l=-c;
-/

open OMA.S_mo_376076

theorem OMA.solution : type_of% @OMA.S_mo_376076.main := by
  intro c hc
  refine ⟨-c, by linarith, fun _ => 1, fun _ => 0, rfl, ?_, rfl, rfl⟩
  intro x
  refine ⟨hasDerivAt_const x (1 : ℝ), ?_⟩
  have h0 : -(-c) * (1 : ℝ) - c * 1 = 0 := by ring
  rw [h0]
  exact hasDerivAt_const x (0 : ℝ)
