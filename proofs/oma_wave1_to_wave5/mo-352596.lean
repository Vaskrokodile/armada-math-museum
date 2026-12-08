import OMAStatements.S_mo_352596
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_grp_25m
raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>diff=ab*poly;test=pi/4;ab=0</OBS><EOS>
-/

open OMA.S_mo_352596

theorem OMA.solution : type_of% @OMA.S_mo_352596.main := by
  intro a b
  constructor
  · intro h
    have h1 := h (Real.pi / 4)
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four] at h1
    have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hab : a * b = 0 := by nlinarith
    exact mul_eq_zero.mp hab
  · rintro (rfl | rfl) x <;> ring
