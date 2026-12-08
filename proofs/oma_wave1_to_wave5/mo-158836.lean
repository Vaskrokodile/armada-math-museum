import OMAStatements.S_mo_158836
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=MOD_OBSTRUCT>trace=id;x=0;iff=1</ACT><EOS>

open OMA.S_mo_158836

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k _ hk x
  rw [Algebra.trace_self]
  simp only [LinearMap.id_coe, id_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, by rw [h, zero_pow (Nat.ne_of_gt hk)]⟩⟩
