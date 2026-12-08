import OMAStatements.S_mo_139793
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-139793
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=GROUP_SEMI>inv=sigma^2=1;conj=u</ACT><EOS>
-/

open OMA.S_mo_139793

theorem OMA.solution : type_of% @OMA.S_mo_139793.main := by
  intro G _ σ hσ a u
  simp only [map_mul, map_inv, hσ]
  group
