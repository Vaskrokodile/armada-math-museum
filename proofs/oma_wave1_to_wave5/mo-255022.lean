import OMAStatements.S_mo_255022
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-255022
- discovered_by_model: spec_comb_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>yb_inv=1;comm=1</ACT><EOS>
-/

open OMA.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z hy hx
  refine ⟨?_, ?_⟩
  · simp only [S]
    have hx' : p + q * y * x - x ≠ 0 := by
      rwa [show q * y * x = q * x * y by ring]
    field_simp [hy, hx']
  · ring
