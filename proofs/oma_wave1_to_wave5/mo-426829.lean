import OMAStatements.S_mo_426829
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_ana_25m
raw_decoded_dsl: <ACT><TOOL=GROUP_SEMI>adj=img_pre_fstar;ext=1</ACT><OBS><OK=1><SOLVED=1>ad;psi3
-/

open OMA.S_mo_426829

theorem OMA.solution : type_of% @OMA.S_mo_426829.main := by
  intro A B f
  refine ⟨?_, ?_⟩
  · intro S T
    exact Set.image_subset_iff
  · intro T S
    constructor
    · intro h b hb a ha
      exact h (by simpa [Set.mem_preimage, ha] using hb)
    · intro h a ha
      exact h ha a rfl
