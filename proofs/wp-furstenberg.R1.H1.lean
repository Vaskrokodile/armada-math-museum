import OMAReductions.R_wp_furstenberg_R1

-- Proof of step wp-furstenberg.R1.H1 (elimination of the atomic branch)

open MeasureTheory OMA.S_wp_furstenberg

private lemma finite_nsmul_eq (m : ℕ) (hm : 0 < m) (z : Circle1) :
    {y : Circle1 | m • y = z}.Finite := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  refine ((Finset.Icc ⌈-t⌉ ⌊(m : ℝ) - t⌋).finite_toSet.image
    (fun k : ℤ => (((t + (k : ℝ)) / (m : ℝ) : ℝ) : Circle1))).subset ?_
  intro y hy
  simp only [Set.mem_setOf_eq] at hy
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective y
  set r : ℝ := Int.fract r₀
  have hmk : (r : Circle1) = (r₀ : Circle1) := by
    change QuotientAddGroup.mk r = QuotientAddGroup.mk r₀
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    refine ⟨⌊r₀⌋, ?_⟩
    dsimp [r]
    rw [Int.fract, zsmul_eq_mul, mul_one]
    ring
  rw [← hmk] at hy
  have hmul : m • (r : Circle1) = (((m : ℝ) * r : ℝ) : Circle1) := by
    change m • (QuotientAddGroup.mk r : AddCircle (1 : ℝ)) = QuotientAddGroup.mk ((m : ℝ) * r)
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  rw [hmul] at hy
  change QuotientAddGroup.mk ((m : ℝ) * r) = QuotientAddGroup.mk t at hy
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hy
  obtain ⟨k, hk⟩ := hy
  rw [zsmul_eq_mul, mul_one] at hk
  have hr_eq : r = (t + ((-k : ℤ) : ℝ)) / (m : ℝ) := by
    push_cast
    field_simp [hm_ne]
    linarith
  refine ⟨-k, ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_Icc]
    have h0 : 0 ≤ r := Int.fract_nonneg r₀
    have h1 : r < 1 := Int.fract_lt_one r₀
    rw [hr_eq, le_div_iff₀ hm_pos, zero_mul] at h0
    rw [hr_eq, div_lt_one hm_pos] at h1
    push_cast at h0 h1 ⊢
    exact ⟨Int.ceil_le.mpr (by push_cast; linarith), Int.le_floor.mpr (by push_cast; linarith)⟩
  · rw [← hmk, hr_eq]

theorem OMA.solution : OMA.R_wp_furstenberg_R1.H1 := by
  intro h μ hprob h2 h3 herg
  by_cases hna : ∀ x : Circle1, μ {x} = 0
  · exact Or.inl (h μ hprob h2 h3 herg hna)
  · push_neg at hna
    obtain ⟨x₀, hx₀⟩ := hna
    refine Or.inr ?_
    let S : Set Circle1 := {y | ∃ a b c d : ℕ, (2 ^ a * 3 ^ b) • y = (2 ^ c * 3 ^ d) • x₀}
    have hS_count : S.Countable := by
      have hS_eq : S = ⋃ p : ℕ × ℕ × ℕ × ℕ,
          {y : Circle1 | (2 ^ p.1 * 3 ^ p.2.1) • y = (2 ^ p.2.2.1 * 3 ^ p.2.2.2) • x₀} := by
        ext y
        simp [S]
      rw [hS_eq]
      refine Set.countable_iUnion fun p => ?_
      exact (finite_nsmul_eq (2 ^ p.1 * 3 ^ p.2.1) (by positivity) _).countable
    have hS_meas : MeasurableSet S := hS_count.measurableSet
    have hS2 : mulBy 2 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, S, mulBy]
      constructor
      · rintro ⟨a, b, c, d, hab⟩
        exact ⟨a + 1, b, c, d, by rwa [show 2 ^ (a + 1) * 3 ^ b = (2 ^ a * 3 ^ b) * 2 by ring, mul_smul]⟩
      · rintro ⟨a, b, c, d, hab⟩
        refine ⟨a, b, c + 1, d, ?_⟩
        rw [← mul_smul, show (2 ^ a * 3 ^ b) * 2 = 2 * (2 ^ a * 3 ^ b) by ring, mul_smul, hab,
          ← mul_smul, show 2 * (2 ^ c * 3 ^ d) = 2 ^ (c + 1) * 3 ^ d by ring]
    have hS3 : mulBy 3 ⁻¹' S = S := by
      ext y
      simp only [Set.mem_preimage, Set.mem_setOf_eq, S, mulBy]
      constructor
      · rintro ⟨a, b, c, d, hab⟩
        exact ⟨a, b + 1, c, d, by rwa [show 2 ^ a * 3 ^ (b + 1) = (2 ^ a * 3 ^ b) * 3 by ring, mul_smul]⟩
      · rintro ⟨a, b, c, d, hab⟩
        refine ⟨a, b, c, d + 1, ?_⟩
        rw [← mul_smul, show (2 ^ a * 3 ^ b) * 3 = 3 * (2 ^ a * 3 ^ b) by ring, mul_smul, hab,
          ← mul_smul, show 3 * (2 ^ c * 3 ^ d) = 2 ^ c * 3 ^ (d + 1) by ring]
    have hx₀S : x₀ ∈ S := ⟨0, 0, 0, 0, rfl⟩
    have hS_ne : μ S ≠ 0 := by
      intro h0
      apply hx₀
      exact le_antisymm (h0 ▸ measure_mono (Set.singleton_subset_iff.mpr hx₀S)) zero_le
    exact ⟨S, hS_count, (herg S hS_meas hS2 hS3).resolve_left hS_ne⟩
