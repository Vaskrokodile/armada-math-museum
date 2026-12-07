import OMAReductions.R_oeis_a357039_R1

private lemma ad_prime_sq (p : ℕ) (hp : p.Prime) :
    OMA.S_oeis_a357039.ad (p * p) = 2 * p := by
  have hsq : p * p = p ^ 2 := (sq p).symm
  have hpf : (p * p).primeFactors = {p} := by
    rw [hsq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors]
  have hfac : (p * p).factorization p = 2 := by
    rw [hsq, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hp.factorization,
      Finsupp.single_eq_same, mul_one]
  rw [OMA.S_oeis_a357039.ad, hpf, Finset.sum_singleton, hfac, Nat.mul_div_cancel_left p hp.pos]
  ring

private lemma ad_prime_mul (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    OMA.S_oeis_a357039.ad (p * q) = p + q := by
  have hpf : (p * q).primeFactors = {p, q} := by
    rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
    ext x
    simp
  have hfac : (p * q).factorization = Finsupp.single p 1 + Finsupp.single q 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  rw [OMA.S_oeis_a357039.ad, hpf, Finset.sum_pair hne, hfac]
  simp [Finsupp.single_apply, hne, hne.symm, Nat.mul_div_cancel_left q hp.pos,
    Nat.mul_div_cancel p hq.pos, Nat.add_comm]

private def isSmallPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
    (2 ≤ p && p < 200 && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 &&
      p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma isSmallPrime_prime (p : ℕ) (h : isSmallPrime p = true) : p.Prime := by
  unfold isSmallPrime at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) |
    ⟨⟨⟨⟨⟨⟨⟨hp2, hp200⟩, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · by_contra hnp
    have hq_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hq_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq_le : p.minFac ≤ 14 := by
      by_contra hgt
      have : 15 ≤ p.minFac := by omega
      nlinarith
    have hq_two : 2 ≤ p.minFac := hq_prime.two_le
    have hmod : p.minFac % 2 = 0 ∨ p.minFac % 3 = 0 ∨ p.minFac % 5 = 0 ∨
        p.minFac % 7 = 0 ∨ p.minFac % 11 = 0 ∨ p.minFac % 13 = 0 := by
      set q := p.minFac
      interval_cases q <;> decide
    rcases hmod with hm | hm | hm | hm | hm | hm
    · exact h2 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))
    · exact h3 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))
    · exact h5 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))
    · exact h7 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))
    · exact h11 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))
    · exact h13 (Nat.mod_eq_zero_of_dvd (dvd_trans (Nat.dvd_of_mod_eq_zero hm) hq_dvd))

private def okPair (n : ℕ) (pq : ℕ × ℕ) : Bool :=
  isSmallPrime pq.1 && isSmallPrime pq.2 && (pq.1 + pq.2 == 2 * n)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | pq :: rest => okPair n pq && checkAll (n + 1) rest

private lemma checkAll_get (n : ℕ) (l : List (ℕ × ℕ)) (h : checkAll n l = true)
    (i : ℕ) (hi : i < l.length) :
    okPair (n + i) l[i] = true := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons hd tl ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (n + 1) h.2 j (by simpa using hi)
      have hidx : n + 1 + j = n + (j + 1) := by omega
      simpa [hidx] using this

private def primePairs : List (ℕ × ℕ) :=
  [
    (2, 2), (3, 3), (3, 5), (5, 5), (5, 7), (7, 7),
    (3, 13), (5, 13), (3, 17), (11, 11), (5, 19), (13, 13),
    (5, 23), (7, 23), (3, 29), (17, 17), (5, 31), (19, 19),
    (3, 37), (5, 37), (3, 41), (23, 23), (5, 43), (3, 47),
    (5, 47), (7, 47), (3, 53), (29, 29), (7, 53), (31, 31),
    (3, 61), (5, 61), (7, 61), (3, 67), (5, 67), (37, 37),
    (3, 73), (5, 73), (7, 73), (41, 41), (5, 79), (43, 43),
    (5, 83), (7, 83), (3, 89), (47, 47), (7, 89), (19, 79),
    (3, 97), (5, 97), (3, 101), (53, 53), (5, 103), (3, 107),
    (3, 109), (5, 109), (3, 113), (59, 59), (7, 113), (61, 61),
    (11, 113), (13, 113), (19, 109), (3, 127), (5, 127), (67, 67),
    (5, 131), (7, 131), (3, 137), (71, 71), (5, 139), (73, 73),
    (11, 137), (11, 139), (3, 149), (3, 151), (5, 151), (79, 79),
    (3, 157), (5, 157), (7, 157), (83, 83), (5, 163), (3, 167),
    (5, 167), (7, 167), (3, 173), (89, 89), (7, 173), (3, 179),
    (3, 181), (5, 181), (7, 181), (11, 179), (11, 181), (97, 97),
    (3, 193), (5, 193), (3, 197)
  ]

private lemma primePairs_length : primePairs.length = 99 := rfl

private lemma primePairs_ok : checkAll 2 primePairs = true := by decide

theorem OMA.solution : OMA.R_oeis_a357039_R1.H1 := by
  intro n hn_le hn_ge
  have hi : n - 2 < primePairs.length := by rw [primePairs_length]; omega
  have hok := checkAll_get 2 primePairs primePairs_ok (n - 2) hi
  simp only [okPair, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hp_b, hq_b⟩, hsum⟩
  have hp : primePairs[n - 2].1.Prime := isSmallPrime_prime _ hp_b
  have hq : primePairs[n - 2].2.Prime := isSmallPrime_prime _ hq_b
  have h2n : primePairs[n - 2].1 + primePairs[n - 2].2 = 2 * n := by
    have : 2 + (n - 2) = n := by omega
    rw [this] at hsum
    exact hsum
  refine ⟨primePairs[n - 2].1 * primePairs[n - 2].2, ?_⟩
  by_cases hne : primePairs[n - 2].1 = primePairs[n - 2].2
  · rw [hne, ad_prime_sq _ hq]
    omega
  · rw [ad_prime_mul _ _ hp hq hne, h2n]
