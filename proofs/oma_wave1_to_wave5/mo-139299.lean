import OMAStatements.S_mo_139299
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=QUAD_SOS>t2=1/2;c=1/2</ACT><EOS>

open OMA.S_mo_139299

theorem OMA.solution : type_of% @OMA.S_mo_139299.main := by
  refine ⟨1 / Real.sqrt 2, ?_, ?_⟩
  · have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith
  · intro x y hxy
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
      rw [← sq]; exact hsq
    have hid : (3 / 2 : ℝ) * (x ^ 2 + y ^ 2) - (x ^ 2 + x * y + y ^ 2) = (1 / 2 : ℝ) * (x - y) ^ 2 := by
      ring
    have hsos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (x - y) ^ 2 := by positivity
    linarith
