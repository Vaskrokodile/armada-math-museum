import OMAStatements.S_mo_431967
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-431967
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>xt>=0;exp2>=e;mono=1</ACT><OBS><OK=1><SOLVED=1>xt>=0;exp2
-/

open OMA.S_mo_431967

theorem OMA.solution : type_of% @OMA.S_mo_431967.main := by
  intro f hf_cont hf_nonneg x hx
  have h_eq : Real.exp 1 * (∫ t : ℝ in (0 : ℝ)..1, f t) =
      ∫ t : ℝ in (0 : ℝ)..1, f t * Real.exp 1 := by
    rw [intervalIntegral.integral_mul_const, mul_comm]
  rw [h_eq]
  apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
  · exact (hf_cont.mul continuous_const).intervalIntegrable 0 1
  · exact (hf_cont.mul (Real.continuous_exp.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))).intervalIntegrable 0 1
  · intro t ht
    have hxt : 0 ≤ x * t := mul_nonneg hx ht.1
    have h1 : (1 : ℝ) ≤ Real.exp (x * t) := Real.one_le_exp hxt
    have h2 : Real.exp 1 ≤ Real.exp (Real.exp (x * t)) := Real.exp_le_exp.mpr h1
    exact mul_le_mul_of_nonneg_left h2 (hf_nonneg t ht)
