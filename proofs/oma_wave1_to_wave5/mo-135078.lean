import OMAStatements.S_mo_135078
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-135078
- discovered_by_model: spec_comb_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>ftc=exp(at)/a;const=T</ACT><EOS>
-/

open OMA.S_mo_135078

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨?_, ?_⟩
  · intro a ha T
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a) (Complex.exp (a * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t := by
        simpa using (hasDerivAt_id t).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => a * (x : ℂ)) a t := by
        simpa using h1.const_mul a
      have h3 : HasDerivAt (fun x : ℝ => Complex.exp (a * (x : ℂ)) / a)
          (Complex.exp (a * (t : ℂ)) * a / a) t :=
        (h2.cexp).div_const a
      rwa [mul_div_cancel_right₀ _ ha] at h3
    have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (a * (t : ℂ))) MeasureTheory.volume 0 T :=
      (by fun_prop : Continuous (fun t : ℝ => Complex.exp (a * (t : ℂ)))).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [sub_div]
  · intro T
    simp [Complex.real_smul]
