import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

private theorem firstKindTerm_six_k_sub_one (k i : ℕ) (hk : 1 ≤ k) :
    CunninghamChain.firstKindTerm (6 * k - 1) i = 6 * k * 2 ^ i - 1 := by
  induction i with
  | zero => simp [CunninghamChain.firstKindTerm]
  | succ i ih =>
    simp only [CunninghamChain.firstKindTerm, ih]
    have hm : 1 ≤ 6 * k * 2 ^ i :=
      Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.one_le_pow i 2 (by decide))
    have hmul : 6 * k * 2 ^ (i + 1) = 2 * (6 * k * 2 ^ i) := by
      rw [pow_succ]
      ac_rfl
    rw [hmul]
    omega

theorem OMA.solution : OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1.H1 := by
  intro h L
  obtain ⟨k, hk1, hk⟩ := h (max L 1) (le_max_right L 1)
  refine ⟨6 * k - 1, fun i hi => ?_⟩
  rw [firstKindTerm_six_k_sub_one k i hk1]
  exact hk i (lt_of_lt_of_le hi (le_max_left L 1))
