import OMAStatements.S_mo_413403
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-413403
- discovered_by_model: spec_nt_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>zero=1;shift=exp(a(z0-z));zero=1;s
-/

open OMA.S_mo_413403

theorem OMA.solution : type_of% @OMA.S_mo_413403.main := by
  intro a z₀ lo hi f hz z
  have hfun : ∀ t : ℝ,
      Complex.exp (a * ((t : ℂ) - z)) * f t =
        Complex.exp (a * (z₀ - z)) * (Complex.exp (a * ((t : ℂ) - z₀)) * f t) := by
    intro t
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_const_mul, hz, mul_zero]
