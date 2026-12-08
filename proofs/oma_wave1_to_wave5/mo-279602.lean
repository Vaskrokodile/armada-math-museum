import OMAStatements.S_mo_279602
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 35):
- problem_id: mo-279602
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>tri<=N;at_1=NN,t,t=1=N</ACT><EOS>
- verified_math_object: {"triangle_sum": true}
-/

open OMA.S_mo_279602

theorem OMA.solution : type_of% @OMA.S_mo_279602.main := by
  intro N
  constructor
  · intro z hz1
    have hz0 : z ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hz1
      norm_num at hz1
    have hterm : ∀ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ = 1 := by
      intro n _
      rw [Complex.cpow_def_of_ne_zero hz0, Complex.norm_exp]
      simp [Complex.mul_re, Complex.log_re, hz1]
    calc
      ‖S N z‖ = ‖∑ n ∈ Finset.Icc 1 N, z ^ (H n : ℂ)‖ := rfl
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖z ^ (H n : ℂ)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_congr rfl hterm
      _ = ((Finset.Icc 1 N).card : ℝ) := by simp
      _ = (N : ℝ) := by simp [Nat.card_Icc]
  · have hS1 : S N 1 = (N : ℂ) := by
      unfold S
      simp [Nat.card_Icc]
    rw [hS1]
    simp
