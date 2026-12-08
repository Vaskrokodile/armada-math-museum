import OMAStatements.S_mse_4655227
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_math_150m): <ACT><TOOL=IDENTITY_CHECK>bd=pi/3,2pi/5;n_in=5,6</ACT><EOS>

open OMA.S_mse_4655227

theorem OMA.solution : type_of% @OMA.S_mse_4655227.main := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    by_contra h
    push_neg at h
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (by linarith) h
    rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi_div_three] at hc
    norm_num at hc
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    by_contra h
    push_neg at h
    have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi _) h
    rw [Real.cos_arccos (by norm_num) (by norm_num)] at hc
    set θ : ℝ := 2 * Real.pi / 5
    have h32 : Real.cos (3 * θ) = Real.cos (2 * θ) := by
      have harg : 3 * θ = 2 * Real.pi - 2 * θ := by ring
      rw [harg, Real.cos_two_pi_sub]
    rw [Real.cos_three_mul, Real.cos_two_mul] at h32
    have hlt1 : Real.cos θ < 1 := by
      have h0 : Real.cos θ < Real.cos 0 :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by dsimp [θ]; linarith) (by dsimp [θ]; positivity)
      simpa using h0
    have hfac : (Real.cos θ - 1) * (4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1) = 0 := by
      linarith
    have hne : Real.cos θ - 1 ≠ 0 := by linarith
    have hquad : 4 * Real.cos θ ^ 2 + 2 * Real.cos θ - 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hne
    nlinarith
  refine ⟨h1, h2, ?_⟩
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · simp [Real.pi_ne_zero] at hn
  · have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
    have hlt6 : (n : ℝ) < 6 := by nlinarith
    have hgt5 : (5 : ℝ) < (n : ℝ) := by nlinarith
    have hlt6_nat : n < 6 := by exact_mod_cast hlt6
    have hgt5_nat : 5 < n := by exact_mod_cast hgt5
    omega
