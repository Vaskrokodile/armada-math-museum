import OMAReductions.R_Green36_green_36_R1_H2_R1

/-! Real-power monotonicity bridge for `Green36.green_36.R1.H2.R1.H1`. -/

private lemma rpow_natCast_one_div {x : ℝ} (hx : 0 ≤ x) {d : ℕ} (hd : 1 ≤ d) :
    (x ^ d) ^ ((1 : ℝ) / (d : ℝ)) = x := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast x d, ← Real.rpow_mul hx, mul_one_div_cancel hd0, Real.rpow_one]

theorem OMA.solution : OMA.R_Green36_green_36_R1_H2_R1.H1 := by
  intro h d N hd
  obtain ⟨n, hN, hn1, H, hGrp, hFin, A, B, hH_nat, hAB_nat, hprop⟩ := h d N hd
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd0 : (d : ℝ) ≠ 0 := hdpos.ne'
  have h1d_nonneg : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨n, hN, hn1, H, hGrp, hFin, A, B, ?_, ?_, hprop⟩
  · have hH_cast : (Nat.card H : ℝ) ^ d ≤ (n : ℝ) ^ (2 * d + 1) := by exact_mod_cast hH_nat
    have hpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg _) d) hH_cast h1d_nonneg
    rw [rpow_natCast_one_div (Nat.cast_nonneg _) hd] at hpow
    rw [← Real.rpow_natCast (n : ℝ) (2 * d + 1), ← Real.rpow_mul hn_nonneg] at hpow
    have hexp : ((2 * d + 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = 2 + (1 : ℝ) / (d : ℝ) := by
      push_cast
      field_simp
    rwa [hexp] at hpow
  · intro i
    have hAB_cast : (n : ℝ) ^ (2 * d - 1) ≤ (((A i).card : ℝ) * ((B i).card : ℝ)) ^ d := by
      exact_mod_cast hAB_nat i
    have hAB_nonneg : (0 : ℝ) ≤ ((A i).card : ℝ) * ((B i).card : ℝ) := by positivity
    have hpow := Real.rpow_le_rpow (pow_nonneg hn_nonneg _) hAB_cast h1d_nonneg
    rw [rpow_natCast_one_div hAB_nonneg hd] at hpow
    rw [← Real.rpow_natCast (n : ℝ) (2 * d - 1), ← Real.rpow_mul hn_nonneg] at hpow
    have hexp : ((2 * d - 1 : ℕ) : ℝ) * ((1 : ℝ) / (d : ℝ)) = 2 - (1 : ℝ) / (d : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ 2 * d by omega)]
      push_cast
      field_simp
    rwa [hexp] at hpow
