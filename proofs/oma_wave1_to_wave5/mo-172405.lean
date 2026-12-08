import OMAStatements.S_mo_172405
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=GROUP_SEMI>wit=(a*a^-1)*a;sub=1</ACT><EOS>

open scoped Pointwise
open OMA.S_mo_172405

theorem OMA.solution : type_of% @OMA.S_mo_172405.main := by
  intro G _ A a ha
  have hmem : (a * a⁻¹) * a ∈ (A * A⁻¹) * A :=
    Set.mul_mem_mul (Set.mul_mem_mul ha (Set.inv_mem_inv.mpr ha)) ha
  simpa using hmem
