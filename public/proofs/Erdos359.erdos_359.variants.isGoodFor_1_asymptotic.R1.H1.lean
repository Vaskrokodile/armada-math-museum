import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1

private lemma goodFor_to_bounds {A : ℕ → ℕ} (hA : Erdos359.IsGoodFor A 1) :
    A 0 = 1 ∧ StrictMono A ∧
      ∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
        ∀ m : ℕ, A j < m → m < A (j + 1) →
          ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
  rcases hA with ⟨h0, hmono, hleast⟩
  refine ⟨h0, hmono, fun j => ?_⟩
  obtain ⟨⟨_, hne⟩, hmin⟩ := hleast j
  refine ⟨fun a b _ hbj => hne a b fun x hx => ?_, fun m hm1 hm2 => ?_⟩
  · simp only [Finset.mem_Icc, Finset.mem_Iic] at hx ⊢
    omega
  · by_contra! hno
    have hm_mem : m ∈ {m' : ℕ | A j < m' ∧
        ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m' ≠ ∑ i ∈ Finset.Icc a b, A i} := by
      refine ⟨hm1, fun a b hab => ?_⟩
      by_cases hle : a ≤ b
      · have hb : b ≤ j := by
          have := hab (Finset.mem_Icc.mpr ⟨hle, le_rfl⟩)
          simpa [Finset.mem_Iic] using this
        exact hno a b hle hb
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
        omega
    exact absurd (hmin hm_mem) (not_le_of_gt hm2)

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hA
  obtain ⟨h0, hmono, hcond⟩ := goodFor_to_bounds hA
  have hbound := h A h0 hmono hcond
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  rw [Filter.eventually_atTop]
  set M : ℕ := Nat.ceil (1 / c) + 1
  have hM_ge1 : 1 ≤ M := Nat.le_add_left 1 _
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_inv : 1 / (M : ℝ) ≤ c := by
    have h1 : 1 / c ≤ (M : ℝ) := by
      have := Nat.le_ceil (1 / c)
      push_cast [M]
      linarith
    rw [div_le_iff₀ hM_pos]
    calc (1 : ℝ) = c * (1 / c) := by field_simp
      _ ≤ c * (M : ℝ) := mul_le_mul_of_nonneg_left h1 hc.le
  obtain ⟨K₀, hK₀⟩ := hbound M hM_ge1
  refine ⟨max K₀ 3, fun k hk => ?_⟩
  have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk3 : 3 ≤ k := le_trans (le_max_right _ _) hk
  have hkR : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
  have hexp : Real.exp 1 < (k : ℝ) := lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hkR
  have hlog1 : 1 < Real.log (k : ℝ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (k : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (k : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := by
    rw [← Real.log_one]
    exact Real.log_lt_log one_pos hlog1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hnum_nonneg : 0 ≤ (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) := by positivity
  have hb := hK₀ k hk0
  change ‖(A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))‖ ≤
    c * ‖(k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnum_nonneg]
  have heq : |(A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))| =
      |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| /
        Real.log (Real.log (k : ℝ)) := by
    have hmul : |(A k : ℝ) - (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))| *
        |Real.log (Real.log (k : ℝ))| =
        |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| := by
      rw [← abs_mul]
      congr 1
      field_simp [hloglog_pos.ne']
    rw [abs_of_pos hloglog_pos] at hmul
    exact (eq_div_iff hloglog_pos.ne').mpr hmul
  rw [heq]
  have hdiv : |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| /
      Real.log (Real.log (k : ℝ)) ≤
      (1 / (M : ℝ)) * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) := by
    rw [div_le_iff₀ hloglog_pos]
    calc |(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)|
        = (|(A k : ℝ) * Real.log (Real.log (k : ℝ)) - (k : ℝ) * Real.log (k : ℝ)| * (M : ℝ)) / (M : ℝ) := by
          field_simp [hM_pos.ne']
      _ ≤ ((k : ℝ) * Real.log (k : ℝ)) / (M : ℝ) := div_le_div_of_nonneg_right hb hM_pos.le
      _ = (1 / (M : ℝ)) * ((k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))) *
            Real.log (Real.log (k : ℝ)) := by
          field_simp [hM_pos.ne', hloglog_pos.ne']
  exact le_trans hdiv (mul_le_mul_of_nonneg_right hM_inv hnum_nonneg)
