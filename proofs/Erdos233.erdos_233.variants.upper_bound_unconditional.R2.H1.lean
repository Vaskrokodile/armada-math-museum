import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2.H1 := by
  rintro ⟨C, N₀, hbd⟩
  refine Asymptotics.IsBigO.of_bound (16 * (C : ℝ)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 2, fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hpow : (2 : ℕ) ^ Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have h := Real.log_le_log (by positivity) hpowR
    rwa [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast (by omega : 1 ≤ N)
  have hpow4 : (Nat.log 2 N : ℝ) ^ 4 ≤ 16 * (Real.log N) ^ 4 := by
    have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hlogN_le 4
    linarith [show (2 * Real.log (N : ℝ)) ^ 4 = 16 * (Real.log (N : ℝ)) ^ 4 by ring]
  have hsum : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      (C : ℝ) * (N : ℝ) * (Nat.log 2 N : ℝ) ^ 4 := by
    exact_mod_cast hbd N hN0
  have hbound : ((∑ n ∈ Finset.range N, (primeGap n) ^ 2 : ℕ) : ℝ) ≤
      16 * (C : ℝ) * ((N : ℝ) * (Real.log N) ^ 4) := by
    have hmul := mul_le_mul_of_nonneg_left hpow4 (show 0 ≤ (C : ℝ) * (N : ℝ) by positivity)
    linarith
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity),
    Real.norm_of_nonneg (by positivity)]
  push_cast at hbound
  exact hbound
