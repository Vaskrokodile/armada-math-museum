import OMAReductions.R_oeis_a089348_R1

private def noDiv12From : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    Nat.blt n (d * d) || (n % d != 0 && n % (d + 2) != 0 &&
      (Nat.blt n ((d + 6) * (d + 6)) || (n % (d + 6) != 0 && n % (d + 8) != 0 && noDiv12From fuel n (d + 12))))

private theorem noDiv12From_sound :
    ∀ (fuel n d p : ℕ), noDiv12From fuel n d = true →
      d ≤ p → p * p ≤ n → p % 6 = 5 ∨ p % 6 = 1 → d % 6 = 5 → n % p ≠ 0
  | 0, _, _, _, h, _, _, _, _ => by simp [noDiv12From] at h
  | fuel + 1, n, d, p, h, hdp, hsq, hp6, hd6 => by
    intro hmod
    unfold noDiv12From at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, bne_iff_ne] at h
    rcases h with hlt1 | ⟨⟨hnd, hnd2⟩, hrest⟩
    · have : d * d ≤ p * p := Nat.mul_le_mul hdp hdp
      omega
    · have hne1 : p ≠ d := by
        rintro rfl
        exact hnd hmod
      have hne2 : p ≠ d + 2 := by
        rintro rfl
        exact hnd2 hmod
      have hdp6 : d + 6 ≤ p := by omega
      rcases hrest with hlt2 | ⟨⟨hnd6, hnd8⟩, hrec⟩
      · have : (d + 6) * (d + 6) ≤ p * p := Nat.mul_le_mul hdp6 hdp6
        omega
      · have hne3 : p ≠ d + 6 := by
          rintro rfl
          exact hnd6 hmod
        have hne4 : p ≠ d + 8 := by
          rintro rfl
          exact hnd8 hmod
        have hnext : d + 12 ≤ p := by omega
        exact noDiv12From_sound fuel n (d + 12) p hrec hnext hsq hp6 (by omega) hmod

private def isPrimeFast (n : ℕ) : Bool :=
  Nat.blt 1 n && (n == 2 || n == 3 || (n % 2 != 0 && n % 3 != 0 && noDiv12From 66 n 5))

private theorem isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : Nat.Prime n := by
  unfold isPrimeFast at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨hn1, hrest⟩
  rcases hrest with (rfl | rfl) | ⟨⟨hn2, hn3⟩, hno⟩
  · decide
  · decide
  · by_contra hnp
    have hp : (n.minFac).Prime := Nat.minFac_prime (by omega)
    have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hp2 : n.minFac ≠ 2 := by
      rintro heq
      rw [heq] at hmod
      exact hn2 hmod
    have hp3 : n.minFac ≠ 3 := by
      rintro heq
      rw [heq] at hmod
      exact hn3 hmod
    have hp_not_dvd2 : ¬ 2 ∣ n.minFac := fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h2).symm
    have hp_not_dvd3 : ¬ 3 ∣ n.minFac := fun h3 => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp h3).symm
    have hm2 : n.minFac % 2 ≠ 0 := fun h2 => hp_not_dvd2 (Nat.dvd_of_mod_eq_zero h2)
    have hm3 : n.minFac % 3 ≠ 0 := fun h3 => hp_not_dvd3 (Nat.dvd_of_mod_eq_zero h3)
    have hp_ge2 : 2 ≤ n.minFac := hp.two_le
    have hsq' : n.minFac * n.minFac ≤ n := by simpa [sq] using hsq
    have hmod6 : n.minFac % 6 = 5 ∨ n.minFac % 6 = 1 := by omega
    have hp5 : 5 ≤ n.minFac := by omega
    exact noDiv12From_sound 66 n 5 n.minFac hno hp5 hsq' hmod6 (by decide) hmod

private def checkList : ℕ → List ℕ → Bool
  | _, [] => true
  | n, k :: rest =>
    Nat.blt 0 k && Nat.blt k n && isPrimeFast (10 * k * n + 1) && checkList (n + 1) rest

private theorem checkList_sound :
    ∀ (ks : List ℕ) (start : ℕ), checkList start ks = true →
      ∀ n : ℕ, start ≤ n → n < start + ks.length →
        OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1
  | [], start, _, n, _, hlt => by simp at hlt; omega
  | k :: rest, start, hcheck, n, hle, hlt => by
    simp only [checkList, Bool.and_eq_true, Nat.blt_eq] at hcheck
    rcases hcheck with ⟨⟨⟨hk0, hkn⟩, hp⟩, hrest⟩
    by_cases hns : n = start
    · subst hns
      have hprime : Nat.Prime (10 * k * n + 1) := isPrimeFast_sound (10 * k * n + 1) hp
      have hmem : 10 * k * n + 1 ∈ {p : ℕ | Nat.Prime p ∧ ∃ k' : ℕ, 0 < k' ∧ p = 10 * k' * n + 1} :=
        ⟨hprime, k, hk0, rfl⟩
      have hle_a : OMA.S_oeis_a089348.a n ≤ 10 * k * n + 1 := Nat.sInf_le hmem
      have hlt_b : 10 * k * n + 1 < 10 * n ^ 2 + 1 := by nlinarith
      exact lt_of_le_of_lt hle_a hlt_b
    · simp only [List.length_cons] at hlt
      exact checkList_sound rest (start + 1) hrest n (by omega) (by omega)

private theorem range_of_check (ks : List ℕ) (start stop : ℕ)
    (hcheck : checkList start ks = true)
    (hlen : start + ks.length = stop) :
    ∀ n : ℕ, start ≤ n → n < stop → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 := by
  subst hlen
  exact checkList_sound ks start hcheck

private theorem chunk01 : ∀ n : ℕ, 3 ≤ n → n < 53 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 1, 2, 1, 1, 3, 2, 1, 3, 2, 1, 2, 1, 4, 6, 1, 1, 2, 1, 3, 2, 1, 1, 2, 1, 1, 5, 2, 1, 2, 1, 3, 2, 5, 4, 2, 3, 1, 2, 1, 1, 2, 4, 1, 2, 7, 1, 6, 2, 1] 3 53 rfl rfl

private theorem chunk02 : ∀ n : ℕ, 53 ≤ n → n < 103 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 6, 5, 1, 3, 2, 1, 3, 3, 1, 1, 2, 1, 3, 2, 1, 1, 3, 3, 9, 2, 1, 1, 3, 3, 3, 2, 1, 1, 14, 3, 3, 2, 2, 1, 3, 2, 1, 6, 2, 1, 2, 5, 1, 6, 1, 3, 5, 1] 53 103 rfl rfl

private theorem chunk03 : ∀ n : ℕ, 103 ≤ n → n < 153 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 2, 1, 1, 2, 2, 1, 3, 2, 3, 3, 2, 1, 5, 1, 1, 2, 1, 3, 2, 1, 7, 9, 2, 4, 6, 1, 1, 2, 1, 7, 3, 3, 1, 2, 1, 9, 2, 3, 3, 2, 6, 1, 6, 1, 1, 5, 2, 1, 2] 103 153 rfl rfl

private theorem chunk04 : ∀ n : ℕ, 153 ≤ n → n < 203 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 3, 3, 2, 1, 5, 2, 1, 2, 1, 4, 8, 2, 7, 3, 2, 4, 3, 4, 1, 2, 1, 4, 3, 2, 4, 2, 1, 1, 8, 1, 3, 2, 1, 1, 2, 4, 1, 2, 4, 1, 2, 1, 3, 5, 5, 6, 2, 1, 4] 153 203 rfl rfl

private theorem chunk05 : ∀ n : ℕ, 203 ≤ n → n < 253 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 3, 3, 5, 3, 1, 3, 2, 1, 2, 1, 1, 3, 1, 4, 11, 3, 7, 2, 1, 3, 2, 1, 3, 5, 1, 3, 8, 1, 3, 3, 1, 1, 2, 1, 1, 6, 2, 1, 5, 2, 1, 3, 5, 3, 5, 5, 9, 2, 1] 203 253 rfl rfl

private theorem chunk06 : ∀ n : ℕ, 253 ≤ n → n < 303 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 2, 1, 3, 9, 3, 1, 5, 6, 1, 2, 2, 3, 15, 1, 9, 2, 3, 1, 2, 1, 1, 2, 2, 3, 5, 1, 1, 3, 2, 4, 3, 1, 1, 2, 3, 6, 2, 2, 3, 2, 2, 4, 6, 1, 3, 2, 1, 1, 5] 253 303 rfl rfl

private theorem chunk07 : ∀ n : ℕ, 303 ≤ n → n < 353 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 1, 2, 1, 4, 3, 5, 4, 2, 1, 3, 3, 2, 4, 3, 1, 1, 3, 2, 1, 6, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 15, 2, 1, 1, 2, 1, 7, 8, 2, 4, 3, 7, 1, 5, 2, 1, 2, 1, 4] 303 353 rfl rfl

private theorem chunk08 : ∀ n : ℕ, 353 ≤ n → n < 403 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [9, 1, 3, 2, 1, 1, 3, 4, 3, 3, 1, 4, 5, 2, 1, 5, 1, 1, 3, 3, 6, 2, 3, 1, 2, 2, 4, 5, 2, 1, 3, 2, 1, 5, 2, 1, 8, 3, 1, 2, 1, 3, 2, 5, 4, 3, 3, 1, 5, 1] 353 403 rfl rfl

private theorem chunk09 : ∀ n : ℕ, 403 ≤ n → n < 453 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [6, 2, 1, 9, 3, 2, 1, 3, 1, 4, 3, 3, 3, 9, 3, 3, 8, 1, 1, 5, 1, 1, 2, 1, 1, 3, 2, 6, 9, 2, 4, 2, 4, 6, 2, 2, 1, 8, 2, 1, 2, 1, 1, 3, 2, 1, 11, 2, 4, 2] 403 453 rfl rfl

private theorem chunk10 : ∀ n : ℕ, 453 ≤ n → n < 503 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 6, 5, 1, 3, 2, 1, 4, 2, 1, 4, 2, 1, 6, 2, 6, 1, 6, 2, 1, 2, 3, 1, 2, 4, 3, 8, 1, 3, 3, 1, 13, 3, 1, 1, 8, 2, 6, 3, 4, 1, 3, 1, 4, 2, 6, 4, 11, 1, 1] 453 503 rfl rfl

private theorem chunk11 : ∀ n : ℕ, 503 ≤ n → n < 553 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 3, 1, 5, 2, 1, 2, 1, 3, 3, 3, 6, 2, 2, 1, 3, 5, 3, 8, 3, 1, 9, 2, 1, 9, 1, 6, 2, 7, 9, 3, 5, 1, 5, 3, 1, 2, 4, 3, 9, 1, 1, 11, 3, 1, 12, 4, 1, 5, 1] 503 553 rfl rfl

private theorem chunk12 : ∀ n : ℕ, 553 ≤ n → n < 603 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 5, 3, 7, 5, 1, 1, 5, 3, 4, 2, 1, 1, 2, 3, 3, 6, 1, 1, 9, 3, 1, 5, 4, 4, 3, 1, 1, 2, 1, 3, 2, 1, 1, 6, 1, 4, 2, 2, 3, 3, 4, 3, 3, 2, 1, 2, 4, 1, 2] 553 603 rfl rfl

private theorem chunk13 : ∀ n : ℕ, 603 ≤ n → n < 653 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [4, 3, 2, 3, 3, 2, 1, 1, 11, 1, 1, 2, 1, 3, 5, 3, 7, 2, 1, 1, 3, 6, 6, 6, 1, 4, 8, 1, 1, 2, 4, 7, 3, 1, 9, 3, 2, 4, 2, 1, 10, 8, 1, 3, 2, 1, 1, 2, 3, 1] 603 653 rfl rfl

private theorem chunk14 : ∀ n : ℕ, 653 ≤ n → n < 703 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [6, 4, 1, 2, 1, 1, 6, 3, 7, 2, 3, 4, 6, 1, 3, 8, 1, 1, 2, 2, 4, 9, 5, 1, 5, 1, 1, 6, 3, 4, 9, 1, 3, 2, 1, 3, 2, 5, 1, 2, 5, 6, 2, 1, 1, 11, 1, 1, 3, 3] 653 703 rfl rfl

private theorem chunk15 : ∀ n : ℕ, 703 ≤ n → n < 753 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [6, 2, 4, 9, 3, 5, 10, 9, 2, 1, 3, 2, 1, 2, 2, 7, 5, 2, 1, 3, 2, 4, 3, 7, 7, 2, 3, 4, 2, 1, 1, 6, 1, 7, 2, 5, 3, 9, 1, 7, 3, 4, 1, 3, 4, 1, 8, 3, 3, 6] 703 753 rfl rfl

private theorem chunk16 : ∀ n : ℕ, 753 ≤ n → n < 803 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 2, 1, 12, 2, 1, 7, 9, 1, 7, 3, 7, 12, 3, 1, 1, 2, 3, 4, 2, 1, 3, 8, 2, 4, 2, 2, 3, 2, 2, 1, 5, 3, 4, 2, 3, 1, 5, 3, 4, 2, 1, 7, 3, 5, 3, 2, 1, 3] 753 803 rfl rfl

private theorem chunk17 : ∀ n : ℕ, 803 ≤ n → n < 853 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 3, 3, 3, 2, 1, 6, 1, 1, 12, 3, 3, 2, 1, 1, 2, 1, 4, 2, 1, 1, 2, 7, 3, 5, 2, 1, 6, 1, 6, 2, 8, 6, 5, 2, 4, 3, 4, 4, 3, 1, 3, 2, 1, 3, 11, 2, 1, 2, 1] 803 853 rfl rfl

private theorem chunk18 : ∀ n : ℕ, 853 ≤ n → n < 903 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [9, 3, 5, 6, 6, 1, 3, 3, 5, 6, 5, 1, 3, 2, 2, 1, 5, 2, 4, 3, 1, 1, 3, 1, 4, 8, 2, 4, 3, 1, 1, 2, 4, 1, 5, 2, 12, 3, 3, 15, 5, 1, 1, 2, 1, 6, 2, 1, 1, 2] 853 903 rfl rfl

private theorem chunk19 : ∀ n : ℕ, 903 ≤ n → n < 953 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 11, 2, 3, 3, 1, 6, 12, 3, 9, 8, 1, 1, 2, 1, 4, 2, 3, 1, 2, 1, 3, 2, 2, 1, 5, 3, 1, 3, 2, 1, 2, 3, 1, 5, 1, 3, 5, 1, 1, 8, 3, 1, 3, 7, 1, 2, 1, 1] 903 953 rfl rfl

private theorem chunk20 : ∀ n : ℕ, 953 ≤ n → n < 1003 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 2, 1, 2, 2, 4, 2, 1, 7, 8, 1, 3, 2, 1, 12, 9, 2, 3, 2, 1, 3, 3, 2, 4, 2, 1, 1, 3, 1, 6, 2, 2, 1, 3, 1, 3, 3, 1, 7, 2, 1, 1, 3, 3, 15, 2, 7, 7, 2, 5] 953 1003 rfl rfl

private theorem chunk21 : ∀ n : ℕ, 1003 ≤ n → n < 1053 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 11, 2, 1, 3, 2, 1, 2, 1, 7, 2, 1, 1, 6, 2, 1, 5, 4, 1, 2, 5, 4, 9, 2, 1, 3, 3, 1, 3, 1, 1, 2, 3, 3, 20, 4, 1, 6, 3, 4, 6, 3, 4, 2, 7, 7, 2, 1, 3, 12] 1003 1053 rfl rfl

private theorem chunk22 : ∀ n : ℕ, 1053 ≤ n → n < 1103 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 6, 2, 2, 4, 3, 3, 1, 2, 5, 1, 5, 1, 3, 2, 5, 1, 2, 1, 7, 3, 2, 3, 2, 1, 1, 3, 2, 18, 5, 1, 9, 2, 1, 3, 5, 1, 9, 2, 2, 4, 2, 4, 6, 3, 2, 3, 5, 4, 7] 1053 1103 rfl rfl

private theorem chunk23 : ∀ n : ℕ, 1103 ≤ n → n < 1153 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 5, 3, 3, 1, 9, 6, 3, 3, 6, 1, 6, 11, 1, 1, 5, 2, 3, 6, 2, 13, 2, 1, 1, 2, 4, 3, 5, 1, 1, 8, 4, 1, 2, 2, 3, 3, 7, 1, 3, 2, 13, 2, 2, 1, 2, 1, 3, 2, 2] 1103 1153 rfl rfl

private theorem chunk24 : ∀ n : ℕ, 1153 ≤ n → n < 1203 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 2, 1, 10, 11, 5, 7, 2, 4, 1, 5, 9, 4, 2, 4, 1, 5, 1, 7, 5, 1, 3, 3, 3, 3, 2, 2, 1, 5, 1, 1, 3, 14, 4, 2, 2, 3, 2, 3, 4, 5, 1, 3, 6, 1, 1, 2, 2, 1, 3] 1153 1203 rfl rfl

private theorem chunk25 : ∀ n : ℕ, 1203 ≤ n → n < 1253 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 3, 2, 1, 3, 2, 1, 6, 4, 9, 2, 3, 1, 20, 3, 3, 5, 1, 10, 3, 1, 1, 3, 4, 1, 3, 1, 3, 8, 5, 3, 5, 6, 4, 8, 1, 1, 2, 1, 7, 3, 1, 6, 5, 3, 1, 3, 1, 3] 1203 1253 rfl rfl

private theorem chunk26 : ∀ n : ℕ, 1253 ≤ n → n < 1303 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 1, 9, 2, 5, 4, 6, 1, 1, 3, 2, 1, 2, 2, 1, 6, 11, 18, 6, 1, 9, 6, 4, 3, 2, 1, 1, 2, 2, 1, 5, 1, 6, 5, 2, 4, 3, 2, 1, 2, 3, 1, 3, 6, 9, 5, 2, 1, 2, 2] 1253 1303 rfl rfl

private theorem chunk27 : ∀ n : ℕ, 1303 ≤ n → n < 1353 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [4, 6, 4, 3, 2, 2, 4, 3, 5, 1, 2, 4, 1, 2, 1, 3, 5, 6, 3, 8, 11, 1, 2, 5, 6, 2, 1, 3, 6, 2, 1, 2, 2, 4, 3, 1, 6, 2, 1, 1, 2, 1, 1, 2, 4, 9, 2, 4, 3, 5] 1303 1353 rfl rfl

private theorem chunk28 : ∀ n : ℕ, 1353 ≤ n → n < 1403 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 7, 5, 5, 6, 5, 1, 3, 8, 2, 4, 2, 4, 7, 3, 1, 1, 5, 1, 1, 8, 2, 1, 3, 2, 1, 2, 4, 7, 15, 1, 1, 2, 4, 3, 3, 6, 1, 17, 1, 1, 6, 2, 6, 2, 2, 7, 2, 1, 3] 1353 1403 rfl rfl

private theorem chunk29 : ∀ n : ℕ, 1403 ≤ n → n < 1453 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [6, 2, 1, 3, 1, 1, 2, 2, 3, 9, 3, 7, 3, 6, 4, 5, 3, 6, 14, 1, 4, 8, 1, 4, 2, 1, 12, 3, 2, 1, 2, 1, 3, 6, 7, 12, 6, 1, 1, 3, 1, 3, 2, 1, 3, 2, 9, 7, 2, 6] 1403 1453 rfl rfl

private theorem chunk30 : ∀ n : ℕ, 1453 ≤ n → n < 1503 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 5, 1, 1, 3, 4, 1, 2, 2, 1, 3, 7, 3, 6, 5, 3, 3, 2, 3, 6, 1, 1, 2, 3, 1, 6, 2, 6, 5, 1, 1, 5, 1, 4, 2, 2, 1, 3, 5, 6, 9, 2, 1, 2, 6, 4, 3, 6, 4, 3] 1453 1503 rfl rfl

private theorem chunk31 : ∀ n : ℕ, 1503 ≤ n → n < 1553 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 3, 8, 1, 7, 2, 1, 1, 18, 1, 1, 6, 4, 1, 2, 3, 4, 5, 3, 7, 3, 1, 3, 8, 1, 3, 8, 6, 7, 6, 1, 3, 3, 1, 6, 3, 1, 1, 6, 2, 6, 2, 1, 1, 2, 3, 3, 6, 1, 4] 1503 1553 rfl rfl

private theorem chunk32 : ∀ n : ℕ, 1553 ≤ n → n < 1603 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 1, 1, 2, 7, 1, 2, 1, 3, 3, 17, 1, 6, 1, 1, 3, 4, 4, 6, 3, 1, 2, 3, 1, 2, 5, 1, 2, 3, 4, 3, 3, 6, 2, 2, 1, 5, 1, 6, 5, 3, 4, 6, 3, 1, 5, 1, 1, 5, 4] 1553 1603 rfl rfl

private theorem chunk33 : ∀ n : ℕ, 1603 ≤ n → n < 1653 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 3, 5, 1, 2, 12, 1, 6, 1, 10, 2, 1, 4, 2, 2, 3, 2, 2, 12, 2, 1, 6, 3, 3, 7, 2, 3, 1, 2, 13, 3, 5, 6, 1, 6, 1, 3, 2, 1, 1, 8, 4, 1, 5, 2, 1, 9, 8, 3, 5] 1603 1653 rfl rfl

private theorem chunk34 : ∀ n : ℕ, 1653 ≤ n → n < 1703 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [5, 4, 14, 1, 3, 2, 2, 3, 3, 5, 1, 3, 1, 1, 12, 4, 1, 3, 3, 7, 2, 1, 6, 2, 3, 3, 2, 2, 1, 2, 1, 7, 3, 2, 1, 5, 3, 1, 5, 1, 1, 3, 4, 9, 2, 1, 3, 3, 1, 1] 1653 1703 rfl rfl

private theorem chunk35 : ∀ n : ℕ, 1703 ≤ n → n < 1753 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 3, 8, 2, 3, 5, 7, 7, 3, 2, 3, 2, 3, 3, 2, 1, 7, 2, 4, 1, 3, 2, 6, 5, 6, 1, 5, 7, 1, 3, 1, 1, 2, 4, 6, 2, 1, 9, 2, 1, 3, 5, 6, 1, 2, 1, 3, 11, 3] 1703 1753 rfl rfl

private theorem chunk36 : ∀ n : ℕ, 1753 ≤ n → n < 1803 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [4, 2, 1, 4, 2, 1, 6, 2, 2, 3, 8, 2, 3, 3, 11, 1, 2, 2, 4, 3, 2, 6, 6, 1, 4, 6, 1, 3, 5, 5, 10, 15, 1, 10, 3, 1, 1, 2, 1, 1, 3, 4, 7, 3, 1, 1, 6, 3, 6, 8] 1753 1803 rfl rfl

private theorem chunk37 : ∀ n : ℕ, 1803 ≤ n → n < 1853 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 3, 1, 6, 2, 6, 9, 3, 1, 1, 3, 7, 6, 2, 1, 1, 3, 1, 6, 5, 3, 1, 9, 2, 4, 6, 1, 1, 9, 7, 1, 3, 2, 1, 2, 2, 1, 2, 4, 3, 6, 1, 1, 3, 1, 4, 3, 2, 1] 1803 1853 rfl rfl

private theorem chunk38 : ∀ n : ℕ, 1853 ≤ n → n < 1903 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 4, 3, 3, 9, 2, 2, 4, 6, 4, 3, 5, 1, 1, 2, 1, 1, 3, 2, 1, 5, 2, 4, 3, 2, 4, 3, 3, 6, 5, 5, 4, 6, 3, 4, 2, 3, 1, 11, 2, 3, 9, 6, 3, 3, 5, 1, 8, 4] 1853 1903 rfl rfl

private theorem chunk39 : ∀ n : ℕ, 1903 ≤ n → n < 1953 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 11, 1, 9, 11, 1, 3, 2, 3, 1, 2, 1, 6, 2, 6, 1, 3, 3, 1, 6, 1, 4, 2, 3, 4, 2, 5, 1, 6, 5, 3, 6, 6, 9, 3, 1, 1, 5, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 4, 2] 1903 1953 rfl rfl

private theorem chunk40 : ∀ n : ℕ, 1953 ≤ n → n < 2003 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 1, 11, 4, 1, 2, 2, 4, 3, 2, 13, 3, 2, 1, 2, 1, 7, 9, 10, 7, 2, 3, 1, 2, 2, 3, 2, 1, 4, 11, 10, 1, 5, 1, 3, 2, 1, 4, 2, 2, 3, 8, 2, 1, 12, 5, 1, 8, 1, 1] 1953 2003 rfl rfl

private theorem chunk41 : ∀ n : ℕ, 2003 ≤ n → n < 2053 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 7, 1, 8, 1, 18, 3, 1, 3, 2, 12, 10, 8, 1, 4, 2, 4, 1, 3, 3, 1, 6, 4, 1, 3, 7, 7, 3, 13, 3, 8, 1, 3, 8, 7, 3, 9, 2, 1, 2, 1, 1, 5, 3, 7, 2, 3, 6, 5, 1] 2003 2053 rfl rfl

private theorem chunk42 : ∀ n : ℕ, 2053 ≤ n → n < 2103 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [7, 2, 1, 3, 2, 2, 4, 2, 1, 3, 8, 1, 4, 3, 2, 1, 2, 8, 3, 9, 1, 10, 11, 2, 1, 11, 5, 3, 2, 2, 6, 2, 4, 3, 6, 2, 4, 2, 3, 1, 3, 4, 3, 5, 2, 1, 2, 1, 1, 18] 2053 2103 rfl rfl

private theorem chunk43 : ∀ n : ℕ, 2103 ≤ n → n < 2153 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 6, 2, 1, 3, 3, 2, 1, 2, 1, 3, 2, 5, 6, 8, 3, 1, 3, 1, 1, 2, 4, 9, 3, 4, 3, 5, 3, 9, 2, 8, 1, 2, 3, 6, 11, 1, 1, 2, 2, 7, 5, 2, 3, 5, 1, 1, 6, 6, 1] 2103 2153 rfl rfl

private theorem chunk44 : ∀ n : ℕ, 2153 ≤ n → n < 2203 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 3, 4, 6, 7, 10, 5, 1, 1, 9, 2, 3, 3, 1, 3, 5, 3, 1, 6, 2, 7, 2, 1, 4, 2, 4, 3, 5, 7, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 3, 4, 6, 3, 1, 4, 2, 1, 4, 2, 2] 2153 2203 rfl rfl

private theorem chunk45 : ∀ n : ℕ, 2203 ≤ n → n < 2253 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 6, 1, 4, 6, 4, 1, 2, 1, 3, 5, 2, 15, 6, 1, 3, 2, 3, 6, 6, 8, 3, 2, 4, 1, 3, 1, 6, 2, 2, 6, 3, 2, 6, 2, 1, 1, 6, 3, 3, 6, 1, 10, 14, 3, 1, 11, 1, 1, 5] 2203 2253 rfl rfl

private theorem chunk46 : ∀ n : ℕ, 2253 ≤ n → n < 2303 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 1, 3, 2, 1, 2, 2, 3, 5, 1, 3, 2, 1, 4, 2, 2, 1, 5, 4, 1, 11, 1, 1, 3, 2, 4, 3, 5, 1, 2, 3, 3, 9, 1, 1, 8, 5, 1, 2, 1, 3, 3, 4, 1, 8, 4, 4, 3, 1, 1] 2253 2303 rfl rfl

private theorem chunk47 : ∀ n : ℕ, 2303 ≤ n → n < 2353 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 3, 5, 1, 1, 2, 4, 6, 5, 1, 6, 2, 3, 4, 5, 2, 1, 8, 2, 3, 5, 1, 7, 5, 6, 1, 2, 1, 1, 3, 2, 3, 9, 1, 3, 12, 3, 7, 5, 1, 3, 2, 3, 7, 12, 7, 3, 6, 2] 2303 2353 rfl rfl

private theorem chunk48 : ∀ n : ℕ, 2353 ≤ n → n < 2403 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 3, 4, 1, 5, 1, 10, 6, 2, 15, 3, 3, 3, 3, 1, 12, 2, 7, 4, 2, 3, 1, 2, 1, 10, 3, 2, 1, 12, 5, 1, 2, 2, 4, 2, 6, 3, 6, 1, 3, 8, 2, 4, 3, 1, 1, 2, 1, 3, 8] 2353 2403 rfl rfl

private theorem chunk49 : ∀ n : ℕ, 2403 ≤ n → n < 2453 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [3, 6, 9, 1, 1, 5, 1, 4, 2, 1, 21, 2, 1, 3, 2, 1, 15, 5, 7, 3, 5, 2, 1, 15, 2, 1, 3, 3, 3, 11, 2, 10, 15, 4, 1, 2, 1, 7, 2, 1, 3, 5, 3, 4, 8, 1, 3, 5, 4, 3] 2403 2453 rfl rfl

private theorem chunk50 : ∀ n : ℕ, 2453 ≤ n → n < 2503 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [5, 2, 1, 2, 1, 4, 3, 2, 1, 8, 1, 4, 3, 4, 1, 5, 1, 3, 3, 3, 6, 2, 6, 4, 3, 1, 7, 5, 4, 1, 8, 1, 1, 5, 2, 9, 6, 2, 3, 3, 4, 3, 8, 2, 1, 3, 4, 6, 2, 5] 2453 2503 rfl rfl

private theorem chunk51 : ∀ n : ℕ, 2503 ≤ n → n < 2553 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 5, 2, 3, 3, 9, 4, 14, 1, 1, 2, 8, 6, 2, 1, 3, 3, 4, 10, 2, 2, 3, 8, 1, 4, 6, 2, 1, 3, 1, 3, 6, 5, 3, 2, 9, 1, 9, 1, 3, 11, 6, 7, 5, 1, 3, 3, 2, 7, 3] 2503 2553 rfl rfl

private theorem chunk52 : ∀ n : ℕ, 2553 ≤ n → n < 2603 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 3, 1, 6, 8, 3, 1, 3, 1, 7, 5, 8, 9, 2, 2, 4, 3, 2, 4, 2, 1, 4, 2, 1, 6, 2, 1, 3, 9, 3, 1, 3, 2, 3, 3, 4, 7, 3, 3, 1, 8, 1, 4, 2, 1, 7, 8, 2, 1] 2553 2603 rfl rfl

private theorem chunk53 : ∀ n : ℕ, 2603 ≤ n → n < 2653 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [9, 1, 12, 2, 4, 3, 2, 2, 1, 8, 5, 1, 2, 1, 1, 2, 3, 4, 9, 5, 3, 3, 1, 1, 2, 2, 7, 3, 8, 1, 12, 4, 4, 2, 1, 15, 6, 3, 3, 9, 1, 4, 2, 6, 3, 6, 2, 1, 3, 3] 2603 2653 rfl rfl

private theorem chunk54 : ∀ n : ℕ, 2653 ≤ n → n < 2703 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [4, 3, 2, 1, 5, 2, 1, 2, 4, 3, 9, 1, 7, 8, 4, 1, 2, 1, 1, 2, 1, 3, 3, 5, 6, 3, 7, 1, 6, 1, 3, 2, 7, 1, 3, 1, 1, 3, 4, 1, 2, 2, 1, 6, 3, 1, 5, 2, 1, 5] 2653 2703 rfl rfl

private theorem chunk55 : ∀ n : ℕ, 2703 ≤ n → n < 2753 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 4, 2, 1, 7, 8, 1, 4, 3, 5, 13, 3, 6, 7, 5, 2, 1, 2, 1, 4, 9, 1, 4, 2, 1, 1, 2, 2, 3, 5, 4, 3, 3, 1, 4, 3, 3, 7, 3, 3, 1, 2, 3, 4, 2, 1, 3, 2, 2, 3] 2703 2753 rfl rfl

private theorem chunk56 : ∀ n : ℕ, 2753 ≤ n → n < 2803 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 1, 1, 9, 4, 1, 6, 2, 1, 5, 1, 10, 5, 3, 4, 5, 1, 1, 15, 2, 4, 3, 1, 6, 2, 3, 1, 3, 2, 22, 2, 2, 1, 2, 6, 3, 6, 1, 4, 3, 3, 1, 2, 1, 3, 5, 7, 1, 12, 2] 2753 2803 rfl rfl

private theorem chunk57 : ∀ n : ℕ, 2803 ≤ n → n < 2853 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 2, 1, 3, 3, 1, 4, 6, 1, 4, 3, 3, 1, 3, 9, 1, 11, 1, 1, 5, 3, 9, 2, 4, 3, 6, 3, 10, 5, 3, 3, 2, 1, 3, 5, 15, 6, 3, 1, 7, 5, 4, 6, 2, 2, 4, 15, 4, 3, 2] 2803 2853 rfl rfl

private theorem chunk58 : ∀ n : ℕ, 2853 ≤ n → n < 2903 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [9, 1, 15, 7, 1, 6, 1, 7, 2, 1, 1, 20, 2, 1, 3, 5, 4, 5, 1, 3, 5, 6, 1, 6, 1, 3, 3, 2, 13, 2, 3, 4, 11, 7, 1, 8, 2, 1, 9, 1, 12, 2, 2, 1, 11, 8, 7, 11, 4, 1] 2853 2903 rfl rfl

private theorem chunk59 : ∀ n : ℕ, 2903 ≤ n → n < 2953 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [2, 3, 3, 3, 3, 6, 5, 1, 7, 5, 1, 3, 6, 2, 3, 3, 1, 1, 3, 1, 1, 2, 1, 4, 3, 9, 7, 2, 1, 3, 2, 4, 12, 5, 2, 7, 21, 1, 1, 3, 4, 3, 2, 2, 3, 5, 3, 1, 2, 4] 2903 2953 rfl rfl

private theorem chunk60 : ∀ n : ℕ, 2953 ≤ n → n < 3001 → OMA.S_oeis_a089348.a n < 10 * n ^ 2 + 1 :=
  range_of_check [1, 9, 3, 3, 2, 1, 3, 3, 1, 3, 5, 1, 3, 5, 1, 3, 3, 3, 6, 2, 7, 1, 6, 1, 6, 2, 2, 15, 2, 5, 3, 3, 1, 6, 3, 1, 3, 8, 5, 1, 6, 3, 10, 2, 4, 4, 2, 3] 2953 3001 rfl rfl

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := by
  intro n hn1 hn2
  if n < 1503 then
    if n < 753 then
      if n < 353 then
        if n < 153 then
          if n < 53 then
            exact chunk01 n (by omega) (by omega)
          else
            if n < 103 then
              exact chunk02 n (by omega) (by omega)
            else
              exact chunk03 n (by omega) (by omega)
        else
          if n < 253 then
            if n < 203 then
              exact chunk04 n (by omega) (by omega)
            else
              exact chunk05 n (by omega) (by omega)
          else
            if n < 303 then
              exact chunk06 n (by omega) (by omega)
            else
              exact chunk07 n (by omega) (by omega)
      else
        if n < 553 then
          if n < 453 then
            if n < 403 then
              exact chunk08 n (by omega) (by omega)
            else
              exact chunk09 n (by omega) (by omega)
          else
            if n < 503 then
              exact chunk10 n (by omega) (by omega)
            else
              exact chunk11 n (by omega) (by omega)
        else
          if n < 653 then
            if n < 603 then
              exact chunk12 n (by omega) (by omega)
            else
              exact chunk13 n (by omega) (by omega)
          else
            if n < 703 then
              exact chunk14 n (by omega) (by omega)
            else
              exact chunk15 n (by omega) (by omega)
    else
      if n < 1103 then
        if n < 903 then
          if n < 803 then
            exact chunk16 n (by omega) (by omega)
          else
            if n < 853 then
              exact chunk17 n (by omega) (by omega)
            else
              exact chunk18 n (by omega) (by omega)
        else
          if n < 1003 then
            if n < 953 then
              exact chunk19 n (by omega) (by omega)
            else
              exact chunk20 n (by omega) (by omega)
          else
            if n < 1053 then
              exact chunk21 n (by omega) (by omega)
            else
              exact chunk22 n (by omega) (by omega)
      else
        if n < 1303 then
          if n < 1203 then
            if n < 1153 then
              exact chunk23 n (by omega) (by omega)
            else
              exact chunk24 n (by omega) (by omega)
          else
            if n < 1253 then
              exact chunk25 n (by omega) (by omega)
            else
              exact chunk26 n (by omega) (by omega)
        else
          if n < 1403 then
            if n < 1353 then
              exact chunk27 n (by omega) (by omega)
            else
              exact chunk28 n (by omega) (by omega)
          else
            if n < 1453 then
              exact chunk29 n (by omega) (by omega)
            else
              exact chunk30 n (by omega) (by omega)
  else
    if n < 2253 then
      if n < 1853 then
        if n < 1653 then
          if n < 1553 then
            exact chunk31 n (by omega) (by omega)
          else
            if n < 1603 then
              exact chunk32 n (by omega) (by omega)
            else
              exact chunk33 n (by omega) (by omega)
        else
          if n < 1753 then
            if n < 1703 then
              exact chunk34 n (by omega) (by omega)
            else
              exact chunk35 n (by omega) (by omega)
          else
            if n < 1803 then
              exact chunk36 n (by omega) (by omega)
            else
              exact chunk37 n (by omega) (by omega)
      else
        if n < 2053 then
          if n < 1953 then
            if n < 1903 then
              exact chunk38 n (by omega) (by omega)
            else
              exact chunk39 n (by omega) (by omega)
          else
            if n < 2003 then
              exact chunk40 n (by omega) (by omega)
            else
              exact chunk41 n (by omega) (by omega)
        else
          if n < 2153 then
            if n < 2103 then
              exact chunk42 n (by omega) (by omega)
            else
              exact chunk43 n (by omega) (by omega)
          else
            if n < 2203 then
              exact chunk44 n (by omega) (by omega)
            else
              exact chunk45 n (by omega) (by omega)
    else
      if n < 2603 then
        if n < 2403 then
          if n < 2303 then
            exact chunk46 n (by omega) (by omega)
          else
            if n < 2353 then
              exact chunk47 n (by omega) (by omega)
            else
              exact chunk48 n (by omega) (by omega)
        else
          if n < 2503 then
            if n < 2453 then
              exact chunk49 n (by omega) (by omega)
            else
              exact chunk50 n (by omega) (by omega)
          else
            if n < 2553 then
              exact chunk51 n (by omega) (by omega)
            else
              exact chunk52 n (by omega) (by omega)
      else
        if n < 2803 then
          if n < 2703 then
            if n < 2653 then
              exact chunk53 n (by omega) (by omega)
            else
              exact chunk54 n (by omega) (by omega)
          else
            if n < 2753 then
              exact chunk55 n (by omega) (by omega)
            else
              exact chunk56 n (by omega) (by omega)
        else
          if n < 2903 then
            if n < 2853 then
              exact chunk57 n (by omega) (by omega)
            else
              exact chunk58 n (by omega) (by omega)
          else
            if n < 2953 then
              exact chunk59 n (by omega) (by omega)
            else
              exact chunk60 n (by omega) (by omega)
