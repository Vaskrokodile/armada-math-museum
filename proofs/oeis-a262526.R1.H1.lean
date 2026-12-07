import OMAReductions.R_oeis_a262526_R1

open OMA.S_oeis_a262526

private lemma r_one : r 1 = 1 := by decide
private lemma r_two_eq : r 2 = 2 := by decide
private lemma r_three_eq : r 3 = 3 := by decide
private lemma r_four_eq : r 4 = 4 := by decide

private lemma card_ge_of_list (n m : ℕ) (l : List (ℕ × ℕ × ℕ))
    (hcard : l.toFinset.card = m)
    (hsub : ∀ t ∈ l, t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = n ∧
      IsPal t.1 ∧ IsPal t.2.1 ∧ IsPal t.2.2) :
    m ≤ r n := by
  rw [← hcard]
  unfold r
  apply Finset.card_le_card
  intro t ht
  rw [List.mem_toFinset] at ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsub t ht
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨?_, ?_, ?_⟩, h1, h2, h3, h4, h5, h6⟩ <;> omega

private lemma r_le_of_le_four (a : ℕ) (ha : a ≤ 4) (ha_pos : 1 ≤ a) : r a = a := by
  interval_cases a
  · exact r_one
  · exact r_two_eq
  · exact r_three_eq
  · exact r_four_eq

private lemma r_ge_of_k (k : ℕ) (hk2 : 2 ≤ k) (hk12 : k ≤ 12) :
    min k 5 ≤ r k := by
  interval_cases k
  · exact card_ge_of_list 2 2 [(0, 0, 2), (0, 1, 1)] (by decide) (by decide)
  · exact card_ge_of_list 3 3 [(0, 0, 3), (0, 1, 2), (1, 1, 1)] (by decide) (by decide)
  · exact card_ge_of_list 4 4 [(0, 0, 4), (0, 1, 3), (0, 2, 2), (1, 1, 2)] (by decide) (by decide)
  · exact card_ge_of_list 5 5
      [(0, 0, 5), (0, 1, 4), (0, 2, 3), (1, 1, 3), (1, 2, 2)] (by decide) (by decide)
  · exact card_ge_of_list 6 5
      [(0, 0, 6), (0, 1, 5), (0, 2, 4), (0, 3, 3), (1, 1, 4)] (by decide) (by decide)
  · exact card_ge_of_list 7 5
      [(0, 0, 7), (0, 1, 6), (0, 2, 5), (0, 3, 4), (1, 1, 5)] (by decide) (by decide)
  · exact card_ge_of_list 8 5
      [(0, 0, 8), (0, 1, 7), (0, 2, 6), (0, 3, 5), (0, 4, 4)] (by decide) (by decide)
  · exact card_ge_of_list 9 5
      [(0, 0, 9), (0, 1, 8), (0, 2, 7), (0, 3, 6), (0, 4, 5)] (by decide) (by decide)
  · exact card_ge_of_list 10 5
      [(0, 1, 9), (0, 2, 8), (0, 3, 7), (0, 4, 6), (0, 5, 5)] (by decide) (by decide)
  · exact card_ge_of_list 11 5
      [(0, 0, 11), (0, 2, 9), (0, 3, 8), (0, 4, 7), (0, 5, 6)] (by decide) (by decide)
  · exact card_ge_of_list 12 5
      [(0, 1, 11), (0, 3, 9), (0, 4, 8), (0, 5, 7), (0, 6, 6)] (by decide) (by decide)

theorem OMA.solution : OMA.R_oeis_a262526_R1.H1 := by
  intro a ha ha4 k hak hk12
  have ha_pos : 1 ≤ a := by
    simp only [aData, List.mem_cons, List.not_mem_nil, or_false] at ha
    omega
  have hra : r a = a := r_le_of_le_four a ha4 ha_pos
  have hrk : min k 5 ≤ r k := r_ge_of_k k (by omega) hk12
  omega
