import OMAStatements.S_mo_297439
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-297439
- discovered_by_model: spec_comb_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>hopf=1;ring=1,4;bh;riinh;riin,4</ACT>;b
-/

open OMA.S_mo_297439

theorem OMA.solution : type_of% @OMA.S_mo_297439.main := by
  intro z w
  simp [Complex.normSq_apply]
  ring
