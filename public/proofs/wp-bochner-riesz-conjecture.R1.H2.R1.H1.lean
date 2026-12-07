import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

private lemma fourier_const_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (r : ℂ) (u : V → ℂ) :
    𝓕 (r • u) = r • 𝓕 u :=
  VectorFourier.fourierIntegral_const_smul 𝐞 volume (innerₗ V) u r

private lemma fourierInv_const_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (r : ℂ) (u : V → ℂ) :
    𝓕⁻ (r • u) = r • 𝓕⁻ u := by
  ext w
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 volume (-innerₗ V) u r) w

theorem OMA.solution : OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1.H1 := by
  intro h n hn p δ hp hδ hcrit
  have hcrit' : (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ :=
    lt_of_le_of_lt (le_max_left _ _) hcrit
  obtain ⟨C, hC⟩ := h n hn p δ hp hδ hcrit'
  refine ⟨(C : ℝ≥0), fun f => ?_⟩
  set nf : ℝ≥0∞ := eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hnf_ne_top : nf ≠ ⊤ := (f.eLpNorm_lt_top (ENNReal.ofReal p) volume).ne
  by_cases hnf : nf = 0
  · have hae : (f : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] 0 :=
      (eLpNorm_eq_zero_iff f.continuous.aestronglyMeasurable hp_ne_zero).mp hnf
    have hf0 : (f : EuclideanSpace ℝ (Fin n) → ℂ) = 0 :=
      (f.continuous.ae_eq_iff_eq volume continuous_zero).mp hae
    have hF0 : (𝓕 (0 : EuclideanSpace ℝ (Fin n) → ℂ)) = 0 := by
      ext ξ
      simp [Real.fourier_eq]
    have hzero : (𝓕⁻ fun _ : EuclideanSpace ℝ (Fin n) => (0 : ℂ)) = 0 := by
      ext x
      simp [Real.fourierInv_eq]
    simp [hf0, hF0, hzero]
  · have hnf_toReal_pos : 0 < nf.toReal := ENNReal.toReal_pos hnf hnf_ne_top
    have hnf_eq : ENNReal.ofReal nf.toReal = nf := ENNReal.ofReal_toReal hnf_ne_top
    set c : ℝ := nf.toReal⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hnf_toReal_pos
    have hc_enorm : ‖(c : ℂ)‖ₑ = ENNReal.ofReal c := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    have hcn : ‖(c : ℂ)‖ₑ * nf = 1 := by
      rw [hc_enorm, ← hnf_eq, ← ENNReal.ofReal_mul hc_pos.le, inv_mul_cancel₀ hnf_toReal_pos.ne',
        ENNReal.ofReal_one]
    let g : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ := (c : ℂ) • f
    have hg_coe : (g : EuclideanSpace ℝ (Fin n) → ℂ) = (c : ℂ) • (f : EuclideanSpace ℝ (Fin n) → ℂ) := rfl
    have hg_norm : eLpNorm (g : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 := by
      rw [hg_coe, eLpNorm_const_smul, hcn]
    have hCg := hC g hg_norm
    set u : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ =>
      (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ
    have hgu : (fun ξ => (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (g : EuclideanSpace ℝ (Fin n) → ℂ) ξ) =
        (c : ℂ) • u := by
      ext ξ
      rw [hg_coe, fourier_const_smul]
      simp only [u, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hgu, fourierInv_const_smul, eLpNorm_const_smul] at hCg
    calc
      eLpNorm (𝓕⁻ u) (ENNReal.ofReal p) volume
          = 1 * eLpNorm (𝓕⁻ u) (ENNReal.ofReal p) volume := (one_mul _).symm
      _ = (nf * ‖(c : ℂ)‖ₑ) * eLpNorm (𝓕⁻ u) (ENNReal.ofReal p) volume := by rw [mul_comm nf, hcn]
      _ = nf * (‖(c : ℂ)‖ₑ * eLpNorm (𝓕⁻ u) (ENNReal.ofReal p) volume) := mul_assoc _ _ _
      _ ≤ nf * (C : ℝ≥0∞) := by gcongr
      _ = ((C : ℝ≥0) : ℝ≥0∞) * nf := by simp [mul_comm]
