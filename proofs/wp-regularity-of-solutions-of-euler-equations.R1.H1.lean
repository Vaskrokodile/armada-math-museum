import OMAReductions.R_wp_regularity_of_solutions_of_euler_equations_R1
import Mathlib

-- Step wp-regularity-of-solutions-of-euler-equations.R1.H1:
-- Unit sup-norm amplitude-time rescaling for the 3D incompressible Euler equations.

namespace OMA.EulerH1Proof

open OMA.S_wp_regularity_of_solutions_of_euler_equations
open OMA.R_wp_regularity_of_solutions_of_euler_equations_R1
open MeasureTheory Set InnerProductSpace
open scoped ContDiff

/-- Trivial global zero solution for identically zero initial velocity. -/
private lemma zero_solution (u₀ : Vec → Vec) (h0 : ∀ x : Vec, u₀ x = 0) :
    EulerGlobalSmoothSolution u₀ (fun _ _ => 0) (fun _ _ => 0) := by
  refine
    { euler := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := ?_
      pressure_smooth := ?_
      integrable := ?_
      globally_bounded_energy := ?_ }
  · intro x t _
    have hgrad : gradient (fun _ : Vec => (0 : ℝ)) x = 0 := by
      simp [gradient]
    simp [hgrad]
  · intro x t _
    simp [divergence]
  · intro x
    exact (h0 x).symm
  · exact contDiffOn_const
  · exact contDiffOn_const
  · intro t _
    simp only [norm_zero]
    exact MemLp.zero
  · refine ⟨1, fun t _ => ?_⟩
    simp

/-- Scaling a smooth vector field multiplies its divergence by the scalar. -/
private lemma divergence_const_smul {f : Vec → Vec} (hf : ContDiff ℝ ∞ f) (c : ℝ) (x : Vec) :
    divergence (fun y => c • f y) x = c * divergence f x := by
  have hdiff : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : Vec => f y i) x := by
    intro i
    have hcoord : ContDiff ℝ ∞ (fun y : Vec => f y i) :=
      (EuclideanSpace.proj i : Vec →L[ℝ] ℝ).contDiff.comp hf
    exact hcoord.differentiable (by simp) x
  simp only [divergence, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfd : fderiv ℝ (fun y => c * f y i) x = c • fderiv ℝ (fun y => f y i) x :=
    fderiv_const_mul (hdiff i) c
  rw [hfd]
  simp [smul_eq_mul]

/-- A nonzero decaying smooth velocity field attains a global maximum norm. -/
private lemma exists_global_max_norm (u₀ : Vec → Vec) (hu : InitialVelocityConditionDecay u₀)
    (hx₁_ne : ∃ x₁ : Vec, u₀ x₁ ≠ 0) :
    ∃ x₀ : Vec, ∀ x : Vec, ‖u₀ x‖ ≤ ‖u₀ x₀‖ := by
  obtain ⟨x₁, hx₁⟩ := hx₁_ne
  have hpos : 0 < ‖u₀ x₁‖ := norm_pos_iff.mpr hx₁
  obtain ⟨C, hC⟩ := hu.decay 0 1
  have hC_bound : ∀ x : Vec, ‖u₀ x‖ ≤ C / (1 + ‖x‖) := by
    intro x
    have hx := hC x
    rw [norm_iteratedFDeriv_zero, Real.rpow_one] at hx
    exact hx
  have hC_pos : 0 < C := by
    have h1 := hC_bound x₁
    have hd : 0 < 1 + ‖x₁‖ := by positivity
    have hmul := mul_le_mul_of_nonneg_right h1 hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at hmul
    have : 0 < ‖u₀ x₁‖ * (1 + ‖x₁‖) := mul_pos hpos hd
    linarith
  let R : ℝ := max ‖x₁‖ (2 * C / ‖u₀ x₁‖)
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : Vec) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_max_left _ _
  have hcompact : IsCompact (Metric.closedBall (0 : Vec) R) := isCompact_closedBall 0 R
  have hcont : ContinuousOn (fun x : Vec => ‖u₀ x‖) (Metric.closedBall (0 : Vec) R) :=
    hu.smooth.continuous.norm.continuousOn
  obtain ⟨x₀, _, hx₀_max⟩ := hcompact.exists_isMaxOn ⟨x₁, hx₁_mem⟩ hcont
  refine ⟨x₀, fun x => ?_⟩
  by_cases hx : x ∈ Metric.closedBall (0 : Vec) R
  · exact hx₀_max hx
  · have hlt : R < ‖x‖ := by
      rwa [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hR2 : 2 * C / ‖u₀ x₁‖ ≤ R := le_max_right _ _
    have h1x : 2 * C / ‖u₀ x₁‖ < 1 + ‖x‖ := by linarith
    have hsmall : C / (1 + ‖x‖) < ‖u₀ x₁‖ := by
      have hd : 0 < 1 + ‖x‖ := by positivity
      rw [div_lt_iff₀ hd]
      have hmul : 2 * C < (1 + ‖x‖) * ‖u₀ x₁‖ := (div_lt_iff₀ hpos).mp h1x
      linarith
    exact (hC_bound x).trans (hsmall.le.trans (hx₀_max hx₁_mem))

/-- Positive scalar rescaling preserves `InitialVelocityConditionDecay`. -/
private lemma initial_smul_decay (u₀ : Vec → Vec) (hu : InitialVelocityConditionDecay u₀)
    {M : ℝ} (hM : 0 < M) :
    InitialVelocityConditionDecay (fun x => M⁻¹ • u₀ x) := by
  refine
    { div_free := fun x => by
        rw [divergence_const_smul hu.smooth M⁻¹ x, hu.div_free x, mul_zero]
      smooth := (contDiff_const (c := M⁻¹)).smul hu.smooth
      decay := ?_ }
  intro m K
  obtain ⟨C, hC⟩ := hu.decay m K
  refine ⟨M⁻¹ * C, fun x => ?_⟩
  have hsmul : iteratedFDeriv ℝ m (fun y => M⁻¹ • u₀ y) x =
      M⁻¹ • iteratedFDeriv ℝ m u₀ x := by
    have hsm : (fun y => M⁻¹ • u₀ y) = M⁻¹ • u₀ := rfl
    rw [hsm, iteratedFDeriv_const_smul_apply (hu.smooth.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))]
  rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hM.le)]
  calc M⁻¹ * ‖iteratedFDeriv ℝ m u₀ x‖
      ≤ M⁻¹ * (C / (1 + ‖x‖) ^ K) :=
        mul_le_mul_of_nonneg_left (hC x) (inv_nonneg.mpr hM.le)
    _ = (M⁻¹ * C) / (1 + ‖x‖) ^ K := by ring

/-- Amplitude-time rescaling `(x, t) ↦ (M • w x (M * t), M ^ 2 * q x (M * t))`
maps a global smooth Euler solution for `M⁻¹ • u₀` to one for `u₀`. -/
private lemma rescaled_solution (u₀ : Vec → Vec) {M : ℝ} (hM : 0 < M)
    (w : Vec → ℝ → Vec) (q : Vec → ℝ → ℝ)
    (hsol : EulerGlobalSmoothSolution (fun x => M⁻¹ • u₀ x) w q) :
    EulerGlobalSmoothSolution u₀ (fun x t => M • w x (M * t)) (fun x t => M ^ 2 * q x (M * t)) := by
  have hmaps : MapsTo (fun z : Vec × ℝ => (z.1, M * z.2)) (univ ×ˢ Ici 0) (univ ×ˢ Ici 0) := by
    intro z hz
    exact ⟨mem_univ _, mul_nonneg hM.le hz.2⟩
  have hφ : ContDiff ℝ ∞ (fun z : Vec × ℝ => (z.1, M * z.2)) :=
    contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
  have hvsmooth : ContDiffOn ℝ ∞ (Function.uncurry (fun x t => M • w x (M * t))) (univ ×ˢ Ici 0) := by
    have hcomp : ContDiffOn ℝ ∞ (fun z : Vec × ℝ => Function.uncurry w (z.1, M * z.2)) (univ ×ˢ Ici 0) :=
      hsol.velocity_smooth.comp hφ.contDiffOn hmaps
    exact (contDiffOn_const (c := M)).smul hcomp
  have hpsmooth : ContDiffOn ℝ ∞ (Function.uncurry (fun x t => M ^ 2 * q x (M * t))) (univ ×ˢ Ici 0) := by
    have hcomp : ContDiffOn ℝ ∞ (fun z : Vec × ℝ => Function.uncurry q (z.1, M * z.2)) (univ ×ˢ Ici 0) :=
      hsol.pressure_smooth.comp hφ.contDiffOn hmaps
    exact contDiffOn_const.mul hcomp
  have hw_space : ∀ s : ℝ, 0 ≤ s → ContDiff ℝ ∞ (fun y : Vec => w y s) := by
    intro s hs
    have hslice : ContDiff ℝ ∞ (fun y : Vec => (y, s)) := contDiff_id.prodMk contDiff_const
    exact hsol.velocity_smooth.comp_contDiff hslice (fun y => ⟨mem_univ y, hs⟩)
  have hq_space : ∀ s : ℝ, 0 ≤ s → ContDiff ℝ ∞ (fun y : Vec => q y s) := by
    intro s hs
    have hslice : ContDiff ℝ ∞ (fun y : Vec => (y, s)) := contDiff_id.prodMk contDiff_const
    exact hsol.pressure_smooth.comp_contDiff hslice (fun y => ⟨mem_univ y, hs⟩)
  refine
    { euler := ?_
      div_free := ?_
      initial_condition := ?_
      velocity_smooth := hvsmooth
      pressure_smooth := hpsmooth
      integrable := ?_
      globally_bounded_energy := ?_ }
  · intro x t ht
    have hMt : 0 ≤ M * t := mul_nonneg hM.le ht
    have hw_time : ContDiffOn ℝ ∞ (fun s : ℝ => w x s) (Ici 0) := by
      have hline : ContDiff ℝ ∞ (fun s : ℝ => (x, s)) := contDiff_const.prodMk contDiff_id
      exact hsol.velocity_smooth.comp hline.contDiffOn (fun s hs => ⟨mem_univ x, hs⟩)
    have hdw : DifferentiableWithinAt ℝ (fun s : ℝ => w x s) (Ici 0) (M * t) :=
      (hw_time.differentiableOn (by simp)) (M * t) hMt
    have hd_w : HasDerivWithinAt (fun s : ℝ => w x s)
        (derivWithin (fun s : ℝ => w x s) (Ici 0) (M * t)) (Ici 0) (M * t) :=
      hdw.hasDerivWithinAt
    have hd_mul : HasDerivWithinAt (fun τ : ℝ => M * τ) M (Ici 0) t := by
      simpa using (hasDerivWithinAt_id t (Ici 0)).const_mul M
    have hmaps_t : MapsTo (fun τ : ℝ => M * τ) (Ici 0) (Ici 0) :=
      fun τ hτ => mul_nonneg hM.le hτ
    have hd_comp : HasDerivWithinAt (fun τ : ℝ => w x (M * τ))
        (M • derivWithin (fun s : ℝ => w x s) (Ici 0) (M * t)) (Ici 0) t :=
      hd_w.scomp t hd_mul hmaps_t
    have hd_v : HasDerivWithinAt (fun τ : ℝ => M • w x (M * τ))
        (M • (M • derivWithin (fun s : ℝ => w x s) (Ici 0) (M * t))) (Ici 0) t :=
      hd_comp.const_smul M
    have hdt : derivWithin (fun τ : ℝ => M • w x (M * τ)) (Ici 0) t =
        (M ^ 2) • derivWithin (fun s : ℝ => w x s) (Ici 0) (M * t) := by
      rw [hd_v.derivWithin (uniqueDiffOn_Ici 0 t ht), smul_smul, sq]
    have hdiff_w : DifferentiableAt ℝ (fun y : Vec => w y (M * t)) x :=
      (hw_space (M * t) hMt).differentiable (by simp) x
    have hf_w : fderiv ℝ (fun y : Vec => M • w y (M * t)) x =
        M • fderiv ℝ (fun y : Vec => w y (M * t)) x :=
      fderiv_const_smul hdiff_w M
    have hconv : fderiv ℝ (fun y : Vec => M • w y (M * t)) x (M • w x (M * t)) =
        (M ^ 2) • fderiv ℝ (fun y : Vec => w y (M * t)) x (w x (M * t)) := by
      rw [hf_w, smul_apply, map_smul, smul_smul, sq]
    have hdiff_q : DifferentiableAt ℝ (fun y : Vec => q y (M * t)) x :=
      (hq_space (M * t) hMt).differentiable (by simp) x
    have hf_q : fderiv ℝ (fun y : Vec => M ^ 2 * q y (M * t)) x =
        (M ^ 2) • fderiv ℝ (fun y : Vec => q y (M * t)) x :=
      fderiv_const_mul hdiff_q (M ^ 2)
    have hgrad : gradient (fun y : Vec => M ^ 2 * q y (M * t)) x =
        (M ^ 2) • gradient (fun y : Vec => q y (M * t)) x := by
      simp only [gradient]
      rw [hf_q, map_smul]
    have heul := hsol.euler x (M * t) hMt
    rw [hdt, hconv, hgrad, ← smul_add, heul, smul_neg]
  · intro x t ht
    have hMt : 0 ≤ M * t := mul_nonneg hM.le ht
    rw [divergence_const_smul (hw_space (M * t) hMt) M x, hsol.div_free x (M * t) hMt, mul_zero]
  · intro x
    simp only [mul_zero]
    rw [hsol.initial_condition x, smul_inv_smul₀ hM.ne']
  · intro t ht
    have hMt : 0 ≤ M * t := mul_nonneg hM.le ht
    have heq : (fun x : Vec => ‖M • w x (M * t)‖) = fun x : Vec => M * ‖w x (M * t)‖ := by
      ext x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM]
    rw [heq]
    exact (hsol.integrable (M * t) hMt).const_mul M
  · obtain ⟨E, hE⟩ := hsol.globally_bounded_energy
    refine ⟨M ^ 2 * E, fun t ht => ?_⟩
    have hMt : 0 ≤ M * t := mul_nonneg hM.le ht
    have heq : (fun x : Vec => ‖M • w x (M * t)‖ ^ 2) =
        fun x : Vec => M ^ 2 * ‖w x (M * t)‖ ^ 2 := by
      ext x
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM, mul_pow]
    rw [heq, integral_const_mul]
    exact mul_lt_mul_of_pos_left (hE (M * t) hMt) (sq_pos_of_pos hM)

private theorem main : H1 := by
  intro h u₀ hu
  by_cases hzero : ∀ x : Vec, u₀ x = 0
  · exact ⟨_, _, zero_solution u₀ hzero⟩
  · push Not at hzero
    obtain ⟨x₀, hx₀⟩ := exists_global_max_norm u₀ hu hzero
    set M : ℝ := ‖u₀ x₀‖
    have hM : 0 < M := by
      obtain ⟨x₁, hx₁⟩ := hzero
      exact lt_of_lt_of_le (norm_pos_iff.mpr hx₁) (hx₀ x₁)
    let u₀' : Vec → Vec := fun x => M⁻¹ • u₀ x
    have hu' : InitialVelocityConditionDecay u₀' := initial_smul_decay u₀ hu hM
    have hle : ∀ x : Vec, ‖u₀' x‖ ≤ 1 := by
      intro x
      simp only [u₀', norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hM.le)]
      calc M⁻¹ * ‖u₀ x‖ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hx₀ x) (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne'
    have heq : ∃ x : Vec, ‖u₀' x‖ = 1 := by
      refine ⟨x₀, ?_⟩
      simp only [u₀', norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hM.le)]
      exact inv_mul_cancel₀ hM.ne'
    obtain ⟨w, q, hsol⟩ := h u₀' hu' hle heq
    exact ⟨_, _, rescaled_solution u₀ hM w q hsol⟩

end OMA.EulerH1Proof

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_euler_equations_R1.H1 :=
  OMA.EulerH1Proof.main
