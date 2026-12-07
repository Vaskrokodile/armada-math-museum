import OMAReductions.R_oeis_a120934_R1

open OMA.S_oeis_a120934

private lemma floor_log_eq_of_exp_one_pow_bounds (p k : ℕ) (hp : 1 ≤ p)
    (hlo : Real.exp 1 ^ k ≤ (p : ℝ)) (hhi : (p : ℝ) < Real.exp 1 ^ (k + 1)) :
    Nat.floor (Real.log (p : ℝ)) = k := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hp
  have hp_ge_one : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  rw [Nat.floor_eq_iff (Real.log_nonneg hp_ge_one)]
  constructor
  · rw [Real.le_log_iff_exp_le hp_pos]
    have hexp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
      simpa using Real.exp_nat_mul (1 : ℝ) k
    rw [hexp]
    exact hlo
  · rw [Real.log_lt_iff_lt_exp hp_pos]
    have hexp : Real.exp ((k : ℝ) + 1) = Real.exp 1 ^ (k + 1) := by
      have hk1 : (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hk1]
      simpa using Real.exp_nat_mul (1 : ℝ) (k + 1)
    rw [hexp]
    exact hhi

private lemma floor_log_2 : Nat.floor (Real.log (2 : ℝ)) = 0 := by
  apply floor_log_eq_of_exp_one_pow_bounds 2 0 (by omega)
  · norm_num
  · norm_num
    linarith [Real.exp_one_gt_d9]

private lemma floor_log_11 : Nat.floor (Real.log (11 : ℝ)) = 2 := by
  apply floor_log_eq_of_exp_one_pow_bounds 11 2 (by omega)
  · have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h2 : Real.exp 1 ^ 2 ≤ 2.7182818286 ^ 2 := by nlinarith
    norm_num at h2 ⊢
    linarith
  · have h1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    norm_num at h2 ⊢
    linarith

private lemma floor_log_457 : Nat.floor (Real.log (457 : ℝ)) = 6 := by
  apply floor_log_eq_of_exp_one_pow_bounds 457 6 (by omega)
  · have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h2 : Real.exp 1 ^ 6 ≤ 2.7182818286 ^ 6 :=
      pow_le_pow_left₀ h0 h1.le 6
    norm_num at h2 ⊢
    linarith
  · have h1 : 2.7182818283 < Real.exp 1 := Real.exp_one_gt_d9
    have h2 : (2.7182818283 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    norm_num at h2 ⊢
    linarith

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n hn1 hn3
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    simp [primesInLogInterval, floor_log_2]
    decide
  · refine ⟨11, by norm_num, ?_⟩
    simp [primesInLogInterval, floor_log_11]
    decide
  · refine ⟨457, by norm_num, ?_⟩
    simp only [primesInLogInterval, Nat.cast_ofNat, floor_log_457]
    have hset : (Finset.Icc 457 (457 + 6)).filter Nat.Prime = {457, 461, 463} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hx1, hx2⟩, hp⟩
        interval_cases x
        · left; rfl
        · exfalso; exact absurd hp (by norm_num)
        · exfalso; exact absurd hp (by norm_num)
        · exfalso; exact absurd hp (by norm_num)
        · right; left; rfl
        · exfalso; exact absurd hp (by norm_num)
        · right; right; rfl
      · rintro (rfl | rfl | rfl) <;> refine ⟨by omega, by norm_num⟩
    rw [hset]
    decide
