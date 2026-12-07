import OMAReductions.R_OeisA2_density_one_R1_H1_R1

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨k, hk_pos, hk_inv⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) ≤ ε := by
    refine ⟨Nat.ceil (1 / ε) + 1, by omega, ?_⟩
    have h1 : 1 / ε < ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith [Nat.le_ceil (1 / ε)]
    have h2 : (0 : ℝ) < (Nat.ceil (1 / ε) + 1 : ℕ) := by positivity
    rw [div_le_iff₀ h2]
    have hmul := mul_lt_mul_of_pos_left h1 hε
    rw [mul_one_div_cancel hε.ne'] at hmul
    exact hmul.le
  obtain ⟨B, hB⟩ := h k hk_pos
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hB' : B ≤ b := le_trans (le_max_left B 1) hb
  have hb1 : 1 ≤ b := le_trans (le_max_right B 1) hb
  have hcard : ({n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b).ncard =
      ((Finset.range b).filter (fun n => OeisA2.a n = 1)).card := by
    have hset : {n : ℕ | OeisA2.a n = 1} ∩ Set.Iio b =
        ↑((Finset.range b).filter (fun n => OeisA2.a n = 1)) := by
      ext n
      simp [Set.mem_Iio, and_comm]
    rw [hset, Set.ncard_coe_finset]
  rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, hcard, Nat.ncard_Iio]
  have hreal : (2 : ℝ) * (k : ℝ) * (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) ≤
      ((k : ℝ) + 2) * (b : ℝ) := by
    exact_mod_cast hB b hB'
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk_pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  have hdiv : (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) / (b : ℝ) ≤
      1 / 2 + 1 / (k : ℝ) := by
    rw [div_le_iff₀ hb0]
    have h_eq : (1 / 2 + 1 / (k : ℝ)) * (b : ℝ) = ((k : ℝ) + 2) * (b : ℝ) / (2 * (k : ℝ)) := by
      field_simp
    rw [h_eq, le_div_iff₀ (by positivity)]
    linarith
  linarith
