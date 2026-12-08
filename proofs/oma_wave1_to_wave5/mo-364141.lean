import OMAStatements.S_mo_364141
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-364141
- discovered_by_model: spec_nt_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>i1=1/2;lhs=1/2;c>=1</ACT><EOS>
-/

open OMA.S_mo_364141

theorem OMA.solution : type_of% @OMA.S_mo_364141.main := by
  intro C hC
  have h1 : ∀ ρ : ℝ, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ = (1 / 4 : ℝ) * ρ ^ 3 := by
    intro ρ
    rw [integral_id]
    by_cases hρ : ρ = 0
    · subst hρ; norm_num
    · field_simp; ring
  have h2 : (∫ ρ : ℝ in (0 : ℝ)..1, (∫ r : ℝ in (0 : ℝ)..ρ, r) ^ 2 / ρ) = 1 / 16 := by
    simp_rw [h1]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have h3 : (∫ r : ℝ in (0 : ℝ)..1, r) = 1 / 2 := by
    rw [integral_id]
    norm_num
  rw [h2, h3] at hC
  linarith
