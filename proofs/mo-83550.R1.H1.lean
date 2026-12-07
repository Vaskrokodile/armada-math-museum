import OMAReductions.R_mo_83550_R1
import Mathlib

-- Step mo-83550.R1.H1: bridge from Diophantine bound on |n - m * pi| to n^2 * |sin n| -> +infty

theorem OMA.solution : OMA.R_mo_83550_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := h (Real.pi / 2 * B)
  refine ⟨N, fun n hn => ?_⟩
  let m : ℤ := round ((n : ℝ) / Real.pi)
  let x : ℝ := (n : ℝ) - (m : ℝ) * Real.pi
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx_bound : |x| ≤ Real.pi / 2 := by
    have hround : |(n : ℝ) / Real.pi - (m : ℝ)| ≤ 1 / 2 := abs_sub_round ((n : ℝ) / Real.pi)
    have hx_eq : x = ((n : ℝ) / Real.pi - (m : ℝ)) * Real.pi := by
      dsimp [x]
      field_simp [hpi.ne']
    rw [hx_eq, abs_mul, abs_of_pos hpi]
    calc
      |(n : ℝ) / Real.pi - (m : ℝ)| * Real.pi ≤ (1 / 2) * Real.pi :=
        mul_le_mul_of_nonneg_right hround hpi.le
      _ = Real.pi / 2 := by ring
  have hsin_eq : |Real.sin (n : ℝ)| = |Real.sin x| := by
    have hn_eq : (n : ℝ) = x + (m : ℝ) * Real.pi := by
      dsimp [x]
      ring
    rw [hn_eq, Real.sin_add_int_mul_pi, abs_mul]
    simp
  have hsin_lb : 2 / Real.pi * |x| ≤ |Real.sin x| := by
    rcases le_total 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx_bound ⊢
      exact (Real.mul_le_sin hx0 hx_bound).trans (le_abs_self _)
    · rw [abs_of_nonpos hx0] at hx_bound ⊢
      have hneg := Real.mul_le_sin (neg_nonneg.mpr hx0) hx_bound
      rw [Real.sin_neg] at hneg
      exact hneg.trans (neg_le_abs _)
  have hC : Real.pi / 2 * B ≤ (n : ℝ) ^ 2 * |x| := hN n hn m
  have h2pi : 0 ≤ 2 / Real.pi := by positivity
  calc
    B = 2 / Real.pi * (Real.pi / 2 * B) := by field_simp [hpi.ne']
    _ ≤ 2 / Real.pi * ((n : ℝ) ^ 2 * |x|) := mul_le_mul_of_nonneg_left hC h2pi
    _ = (n : ℝ) ^ 2 * (2 / Real.pi * |x|) := by ring
    _ ≤ (n : ℝ) ^ 2 * |Real.sin x| := mul_le_mul_of_nonneg_left hsin_lb (sq_nonneg _)
    _ = (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| := by rw [hsin_eq]
