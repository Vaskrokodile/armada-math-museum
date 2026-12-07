import OMAReductions.R_oeis_a195901_R1

open OMA.S_oeis_a195901

private def checkOne (n k : ℕ) : Bool :=
  1 ≤ k && k < n && Nat.gcd k n == 1 && (quots n k).foldr max 0 ≤ 5

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: ks => checkOne n k && checkFrom (n + 1) ks

private lemma checkOne_spec {n k : ℕ} (h : checkOne n k = true) :
    1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5 := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  exact ⟨h1, h2, Nat.coprime_iff_gcd_eq_one.mpr h3, h4⟩

private lemma checkFrom_spec :
    ∀ (m : ℕ) (ks : List ℕ), checkFrom m ks = true →
      ∀ n : ℕ, m ≤ n → n < m + ks.length →
        ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ Nat.Coprime k n ∧ (quots n k).foldr max 0 ≤ 5
  | _, [], _, _, hm, hlt => by simp only [List.length_nil, Nat.add_zero] at hlt; omega
  | m, k :: ks, h, n, hm, hlt => by
    simp only [checkFrom, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact ⟨k, checkOne_spec h.1⟩
    · simp only [List.length_cons] at hlt
      exact checkFrom_spec (m + 1) ks h.2 n hgt (by omega)

private def w1 : List ℕ :=
  [1, 1, 1, 1, 5, 2, 3, 2, 3, 2, 5, 3, 3, 4, 3, 3, 5, 4, 9, 4, 5, 4, 5, 7, 5]

private def w2 : List ℕ :=
  [5, 5, 5, 7, 7, 7, 7, 9, 6, 11, 7, 7, 7, 7, 9, 11, 8, 13, 8, 11, 9, 11, 9, 9, 11]

private def w3 : List ℕ :=
  [9, 10, 17, 12, 13, 10, 11, 11, 11, 11, 11, 11, 11, 12, 25, 12, 13, 13, 13, 15, 17, 13, 13, 13, 13]

private def w4 : List ℕ :=
  [16, 17, 14, 17, 14, 17, 16, 19, 16, 15, 16, 17, 16, 17, 16, 17, 16, 33, 17, 17, 17, 17, 17, 19, 18]

private def w5 : List ℕ :=
  [19, 18, 27, 22, 19, 19, 23, 19, 19, 19, 31, 21, 25, 22, 25, 20, 21, 22, 23, 21, 21, 22, 23, 23, 55]

private def w6 : List ℕ :=
  [22, 23, 23, 27, 23, 23, 23, 23, 26, 25, 24, 31, 24, 27, 25, 31, 25, 31, 26, 25, 41, 31, 26, 29]

private lemma w1_len : w1.length = 25 := rfl
private lemma w2_len : w2.length = 25 := rfl
private lemma w3_len : w3.length = 25 := rfl
private lemma w4_len : w4.length = 25 := rfl
private lemma w5_len : w5.length = 25 := rfl
private lemma w6_len : w6.length = 24 := rfl

private lemma w1_ok : checkFrom 2 w1 = true := by decide
private lemma w2_ok : checkFrom 27 w2 = true := by decide
private lemma w3_ok : checkFrom 52 w3 = true := by decide
private lemma w4_ok : checkFrom 77 w4 = true := by decide
private lemma w5_ok : checkFrom 102 w5 = true := by decide
private lemma w6_ok : checkFrom 127 w6 = true := by decide

theorem OMA.solution : OMA.R_oeis_a195901_R1.H1 := by
  intro n hn1 hn2
  rcases (by omega : n < 27 ∨ (27 ≤ n ∧ n < 52) ∨ (52 ≤ n ∧ n < 77) ∨
      (77 ≤ n ∧ n < 102) ∨ (102 ≤ n ∧ n < 127) ∨ 127 ≤ n) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · exact checkFrom_spec 2 w1 w1_ok n hn1 (by rw [w1_len]; omega)
  · exact checkFrom_spec 27 w2 w2_ok n h1 (by rw [w2_len]; omega)
  · exact checkFrom_spec 52 w3 w3_ok n h1 (by rw [w3_len]; omega)
  · exact checkFrom_spec 77 w4 w4_ok n h1 (by rw [w4_len]; omega)
  · exact checkFrom_spec 102 w5 w5_ok n h1 (by rw [w5_len]; omega)
  · exact checkFrom_spec 127 w6 w6_ok n h1 (by rw [w6_len]; omega)
