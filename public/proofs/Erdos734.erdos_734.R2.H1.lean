import OMAReductions.R_Erdos734_erdos_734_R2

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by linarith [Real.sqrt_nonneg (C : ℝ)], ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, hPBD, hcards, hsq⟩ := hn
  refine ⟨H, hPBD, hcards, fun t => ?_⟩
  have h1 : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) * (n : ℝ) := by
    exact_mod_cast hsq t
  have h2 : ({e ∈ H | e.card = t}.card : ℝ) ≤ Real.sqrt ((C : ℝ) * (n : ℝ)) := by
    calc ({e ∈ H | e.card = t}.card : ℝ)
        = Real.sqrt (({e ∈ H | e.card = t}.card : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt ((C : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_mul (Nat.cast_nonneg C)] at h2
  nlinarith [Real.sqrt_nonneg (n : ℝ)]
