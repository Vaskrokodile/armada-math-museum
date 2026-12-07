import OMAReductions.R_OeisA7918_conjecture1_R1_H2_R1

private lemma a_4 : OeisA7918.a 4 = 5 := by
  dsimp [OeisA7918.a]
  have h : IsLeast { p : ℕ | p.Prime ∧ 4 ≤ p } 5 := by
    refine ⟨⟨by norm_num, by omega⟩, fun p hp => ?_⟩
    by_contra hlt
    have hp_ge : 4 ≤ p := hp.2
    have hp4 : p = 4 := by omega
    rw [hp4] at hp
    exact absurd hp.1 (by norm_num)
  exact h.csInf_eq

private lemma a_5 : OeisA7918.a 5 = 5 := by
  dsimp [OeisA7918.a]
  have h : IsLeast { p : ℕ | p.Prime ∧ 5 ≤ p } 5 :=
    ⟨⟨by norm_num, le_rfl⟩, fun _ hp => hp.2⟩
  exact h.csInf_eq

theorem OMA.solution : OMA.R_OeisA7918_conjecture1_R1_H2_R1.H1 := by
  intro h n hn
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with
    rfl | rfl | rfl | rfl | rfl | hn6
  · refine ⟨1, Nat.one_pos, fun k hk => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [OeisA7918.a_1]
    norm_num
  · refine ⟨1, Nat.one_pos, fun k hk => ?_⟩
    rw [OeisA7918.a_2]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num
  · refine ⟨2, by omega, fun k hk => ?_⟩
    rw [OeisA7918.a_3]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> norm_num
  · refine ⟨6, by omega, fun k hk => ?_⟩
    rw [a_4]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> norm_num
  · refine ⟨6, by omega, fun k hk => ?_⟩
    rw [a_5]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> norm_num
  · obtain ⟨m, hm1, hm⟩ := h n hn6
    exact ⟨30 * m, by omega, hm⟩
