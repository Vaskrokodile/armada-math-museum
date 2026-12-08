import OMAStatements.S_mo_182948
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 19):
- problem_id: mo-182948
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>ivt=bool;step=k,k+1</ACT><EOS>
- verified_math_object: {"discrete_ivt": true}
-/

open OMA.S_mo_182948

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra h
  push_neg at h
  have hconst : ∀ m ≤ n, f m = f 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← h m (by omega)]
      exact ih (by omega)
  have h1 : f i = f 0 := hconst i hi
  have h2 : f j = f 0 := hconst j hj
  rw [hfi] at h1
  rw [hfj] at h2
  have : true = false := h1.trans h2.symm
  cases this
