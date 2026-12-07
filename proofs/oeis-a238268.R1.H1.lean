import OMAReductions.R_oeis_a238268_R1

private def isSmallPrime (m : ℕ) : Bool :=
  m == 2 || m == 3 || m == 5 || m == 7 || m == 11 || m == 13 || m == 17 ||
  (17 < m && m < 361 &&
    m % 2 != 0 && m % 3 != 0 && m % 5 != 0 && m % 7 != 0 &&
    m % 11 != 0 && m % 13 != 0 && m % 17 != 0)

private theorem isSmallPrime_sound {m : ℕ} (h : isSmallPrime m = true) : m.Prime := by
  simp only [isSmallPrime, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
    ⟨⟨⟨⟨⟨⟨⟨⟨hm17, hm361⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · by_contra hnp
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : m.minFac < 19 := by nlinarith
    have hmf : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmod : m % m.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m)
    have hsmall : ∀ p < 19, p.Prime →
        p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by decide
    rcases hsmall m.minFac hlt hmf with hp | hp | hp | hp | hp | hp | hp <;>
      rw [hp] at hmod <;> contradiction

private def isPP (m : ℕ) : Bool :=
  isSmallPrime m || (m % 2 == 0 && isSmallPrime (m / 2))

private theorem isPP_sound {m : ℕ} (h : isPP m = true) : OMA.S_oeis_a238268.PP m := by
  simp only [isPP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h1 | ⟨h2, h3⟩
  · exact Or.inl (isSmallPrime_sound h1)
  · exact Or.inr ⟨m / 2, isSmallPrime_sound h3, by omega⟩

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | n, a :: rest => a ≤ n && isPP a && isPP (n - a) && checkFrom (n + 1) rest

private theorem checkFrom_spec (k : ℕ) (l : List ℕ) (h : checkFrom k l = true)
    (n : ℕ) (hk : k ≤ n) (hn : n < k + l.length) :
    ∃ a b : ℕ, OMA.S_oeis_a238268.PP a ∧ OMA.S_oeis_a238268.PP b ∧ n = a + b := by
  induction l generalizing k with
  | nil => simp at hn; omega
  | cons a rest ih =>
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hle, ha⟩, hna⟩, hrest⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact ⟨a, k - a, isPP_sound ha, isPP_sound hna, by omega⟩
    · simp only [List.length_cons] at hn
      exact ih (k + 1) hrest (by omega) (by omega)

private def ws1 : List ℕ := [
    2, 2, 2, 2, 2, 2, 3, 4, 2, 2, 3, 2, 2, 3, 4, 2, 3, 2, 3, 4, 2, 2, 3, 4, 2,
    3, 4, 2, 3, 2, 3, 4, 2, 3, 4, 2, 2, 3, 4, 2, 3, 2, 3, 4, 2, 2, 3, 4, 5, 6
  ]

private theorem ws1_ok : checkFrom 4 ws1 = true := by decide

private theorem ws1_len : ws1.length = 50 := by decide

private def ws2 : List ℕ := [
    7, 2, 3, 4, 5, 6, 2, 2, 3, 2, 2, 3, 4, 5, 6, 2, 3, 4, 5, 2, 3, 2, 2, 3, 4,
    5, 6, 2, 3, 4, 2, 2, 3, 4, 2, 3, 4, 2, 3, 4, 5, 6, 2, 3, 4, 2, 3, 4, 5, 2
  ]

private theorem ws2_ok : checkFrom 54 ws2 = true := by decide

private theorem ws2_len : ws2.length = 50 := by decide

private def ws3 : List ℕ := [
    3, 2, 3, 4, 2, 2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 6, 2, 3, 4, 5, 2, 3, 4, 5, 6,
    2, 3, 4, 5, 2, 3, 4, 2, 3, 4, 2, 3, 2, 3, 4, 2, 3, 4, 5, 2, 3, 4, 2, 3, 2
  ]

private theorem ws3_ok : checkFrom 104 ws3 = true := by decide

private theorem ws3_len : ws3.length = 50 := by decide

private def ws4 : List ℕ := [
    3, 4, 5, 6, 7, 2, 2, 3, 4, 5, 6, 2, 3, 4, 2, 2, 3, 4, 5, 6, 7, 2, 3, 4, 5,
    6, 2, 2, 3, 2, 3, 4, 5, 6, 7, 10, 11, 10, 11, 2, 3, 2, 2, 3, 4, 2, 3, 2, 3, 4
  ]

private theorem ws4_ok : checkFrom 154 ws4 = true := by decide

private theorem ws4_len : ws4.length = 50 := by decide

private def ws5 : List ℕ := [
    2, 3, 4, 5, 2, 3, 4, 5, 6, 2, 3, 4, 2, 3, 4, 5, 2, 3, 4, 5, 6, 2, 3, 4, 2,
    2, 3, 2, 3, 4, 5, 2, 3, 4, 5, 6, 7, 2, 3, 2, 3, 4, 5, 6, 7, 10, 11, 10, 11, 2
  ]

private theorem ws5_ok : checkFrom 204 ws5 = true := by decide

private theorem ws5_len : ws5.length = 50 := by decide

private def ws6 : List ℕ := [
    3, 4, 2, 3, 4, 2, 3, 4, 5, 6, 2, 2, 3, 4, 5, 6, 7, 2, 3, 2, 3, 4, 2, 3, 4,
    2, 2, 3, 4, 2, 3, 2, 3, 4, 5, 6, 7, 10, 11, 10, 11, 2, 3, 4, 5, 6, 2
  ]

private theorem ws6_ok : checkFrom 254 ws6 = true := by decide

private theorem ws6_len : ws6.length = 47 := by decide

theorem OMA.solution : OMA.R_oeis_a238268_R1.H1 := by
  intro n hn300 hn4
  by_cases h1 : n < 54
  · exact checkFrom_spec 4 ws1 ws1_ok n hn4 (by rw [ws1_len]; omega)
  · by_cases h2 : n < 104
    · exact checkFrom_spec 54 ws2 ws2_ok n (by omega) (by rw [ws2_len]; omega)
    · by_cases h3 : n < 154
      · exact checkFrom_spec 104 ws3 ws3_ok n (by omega) (by rw [ws3_len]; omega)
      · by_cases h4 : n < 204
        · exact checkFrom_spec 154 ws4 ws4_ok n (by omega) (by rw [ws4_len]; omega)
        · by_cases h5 : n < 254
          · exact checkFrom_spec 204 ws5 ws5_ok n (by omega) (by rw [ws5_len]; omega)
          · exact checkFrom_spec 254 ws6 ws6_ok n (by omega) (by rw [ws6_len]; omega)
