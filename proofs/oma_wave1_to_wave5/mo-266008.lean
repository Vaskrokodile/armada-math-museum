import OMAStatements.S_mo_266008
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-266008
- discovered_by_model: spec_nt_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>p>=2;mono_prod=1</ACT><EOS>
-/

open OMA.S_mo_266008

theorem OMA.solution : type_of% @OMA.S_mo_266008.main := by
  intro S f Y hS hY
  refine le_trans ?_ hY
  apply Finset.prod_le_prod
  · intro p hp
    rcases hS p hp with ⟨hprime, hf0, hf1⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hprime.one_lt.le
    have hdiv : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    rcases hS p hp with ⟨hprime, hf0, hf1⟩
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast hprime.one_lt.le
    have hdiv : f p / (p : ℝ) ≤ f p := div_le_self hf0 hp1
    exact inv_anti₀ (by linarith) (by linarith)
