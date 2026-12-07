import OMAReductions.R_Green60_green_60_R2

open scoped Pointwise

/-!
# Bridge from the integer power core to Green's problem 60

Given `k ≥ 1` such that `|A|^(k+1) ≤ |A + A|^k` for every set `A` of squares with `|A| ≥ 2`,
taking `c = 1 / k` and raising both sides to the `1 / k` power yields `|A|^(1 + c) ≤ |A + A|`.
-/

theorem OMA.solution : OMA.R_Green60_green_60_R2.H1 := by
  rintro ⟨k, hk, hbound⟩
  refine ⟨(1 : ℝ) / (k : ℝ), by positivity, ?_⟩
  intro A hsq hcard
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hx_nonneg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hy_nonneg : (0 : ℝ) ≤ ((A + A).card : ℝ) := Nat.cast_nonneg _
  have hnat : (A.card : ℝ) ^ (k + 1) ≤ ((A + A).card : ℝ) ^ k := by
    exact_mod_cast hbound A hsq hcard
  have hrpow :
      ((A.card : ℝ) ^ (k + 1 : ℕ)) ^ ((1 : ℝ) / k) ≤
        (((A + A).card : ℝ) ^ (k : ℕ)) ^ ((1 : ℝ) / k) :=
    Real.rpow_le_rpow (by positivity) hnat (by positivity)
  have hlhs :
      ((A.card : ℝ) ^ (k + 1 : ℕ)) ^ ((1 : ℝ) / k) =
        (A.card : ℝ) ^ (1 + (1 : ℝ) / k) := by
    rw [← Real.rpow_natCast (A.card : ℝ) (k + 1), ← Real.rpow_mul hx_nonneg]
    congr 1
    push_cast
    field_simp
  have hrhs :
      (((A + A).card : ℝ) ^ (k : ℕ)) ^ ((1 : ℝ) / k) = ((A + A).card : ℝ) := by
    rw [← Real.rpow_natCast ((A + A).card : ℝ) k, ← Real.rpow_mul hy_nonneg]
    have hexp : (k : ℝ) * ((1 : ℝ) / k) = 1 := mul_one_div_cancel hk_ne
    rw [hexp, Real.rpow_one]
  rw [hlhs, hrhs] at hrpow
  exact hrpow
