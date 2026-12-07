import OMAReductions.R_oeis_a101349_R1

private def trialWheelFuel : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else if Nat.beq (n % (d + 2)) 0 then false
    else trialWheelFuel fuel n (d + 6)

private def isPrimeFast (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else if Nat.beq n 3 then true
  else if Nat.beq (n % 3) 0 then false
  else trialWheelFuel 40 n 5

private lemma trialWheelFuel_sound :
    ∀ fuel n d, trialWheelFuel fuel n d = true → d % 6 = 5 →
      ∀ m, d ≤ m → m % 2 ≠ 0 → m % 3 ≠ 0 → m * m ≤ n → ¬ m ∣ n
  | 0, _, _, h, _, _, _, _, _, _, _ => by simp [trialWheelFuel] at h
  | fuel + 1, n, d, h, hd6, m, hm_ge, hm2, hm3, hm_sq, hm_dvd => by
    unfold trialWheelFuel at h
    by_cases hlt : Nat.blt n (d * d) = true
    · have hlt' : n < d * d := by simpa [Nat.blt_eq] using hlt
      have : d * d ≤ m * m := Nat.mul_le_mul hm_ge hm_ge
      omega
    · rw [if_neg hlt] at h
      by_cases hdvd1 : Nat.beq (n % d) 0 = true
      · simp [hdvd1] at h
      · rw [if_neg hdvd1] at h
        by_cases hdvd2 : Nat.beq (n % (d + 2)) 0 = true
        · simp [hdvd2] at h
        · rw [if_neg hdvd2] at h
          have h1 : n % d ≠ 0 := by simpa [Nat.beq_eq] using hdvd1
          have h2 : n % (d + 2) ≠ 0 := by simpa [Nat.beq_eq] using hdvd2
          by_cases hm_lt6 : m < d + 6
          · have hm_cases : m = d ∨ m = d + 2 := by omega
            rcases hm_cases with rfl | rfl
            · exact h1 (Nat.mod_eq_zero_of_dvd hm_dvd)
            · exact h2 (Nat.mod_eq_zero_of_dvd hm_dvd)
          · exact trialWheelFuel_sound fuel n (d + 6) h (by omega) m (by omega) hm2 hm3 hm_sq hm_dvd

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : Nat.Prime n := by
  by_cases hlt2 : n < 2
  · have hlt2b : Nat.blt n 2 = true := by simpa [Nat.blt_eq] using hlt2
    simp [isPrimeFast, hlt2b] at h
  · have hlt2b : Nat.blt n 2 = false := Bool.eq_false_iff.mpr (by simpa [Nat.blt_eq] using hlt2)
    by_cases heq2 : n = 2
    · subst heq2
      exact Nat.prime_two
    · have heq2b : Nat.beq n 2 = false := Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using heq2)
      by_cases heven : n % 2 = 0
      · have hevenb : Nat.beq (n % 2) 0 = true := by simpa [Nat.beq_eq] using heven
        simp [isPrimeFast, hlt2b, heq2b, hevenb] at h
      · have hevenb : Nat.beq (n % 2) 0 = false :=
          Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using heven)
        by_cases heq3 : n = 3
        · subst heq3
          exact Nat.prime_three
        · have heq3b : Nat.beq n 3 = false :=
            Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using heq3)
          by_cases hdiv3 : n % 3 = 0
          · have hdiv3b : Nat.beq (n % 3) 0 = true := by simpa [Nat.beq_eq] using hdiv3
            simp [isPrimeFast, hlt2b, heq2b, hevenb, heq3b, hdiv3b] at h
          · have hdiv3b : Nat.beq (n % 3) 0 = false :=
              Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using hdiv3)
            have htrial : trialWheelFuel 40 n 5 = true := by
              simpa [isPrimeFast, hlt2b, heq2b, hevenb, heq3b, hdiv3b] using h
            by_contra hnp
            have hne1 : n ≠ 1 := by omega
            have hp : Nat.Prime n.minFac := Nat.minFac_prime hne1
            have hpdvd : n.minFac ∣ n := Nat.minFac_dvd n
            have hpsq : n.minFac * n.minFac ≤ n := by
              simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
            have hm2 : n.minFac % 2 ≠ 0 := by
              intro hm20
              have : 2 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hm20) hpdvd
              exact heven (Nat.mod_eq_zero_of_dvd this)
            have hm3 : n.minFac % 3 ≠ 0 := by
              intro hm30
              have : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero hm30) hpdvd
              exact hdiv3 (Nat.mod_eq_zero_of_dvd this)
            have hp_ge2 : 2 ≤ n.minFac := hp.two_le
            have hp_ge5 : 5 ≤ n.minFac := by omega
            exact trialWheelFuel_sound 40 n 5 htrial rfl n.minFac hp_ge5 hm2 hm3 hpsq hpdvd

private def countPrimesPow2 : ℕ → ℕ → ℕ
  | 0, start => if isPrimeFast start then 1 else 0
  | d + 1, start =>
    countPrimesPow2 d start + countPrimesPow2 d (start + 2 ^ d)

private lemma countPrimesPow2_le :
    ∀ d start,
      countPrimesPow2 d start + Nat.count Nat.Prime start ≤
        Nat.count Nat.Prime (start + 2 ^ d)
  | 0, start => by
    simp only [countPrimesPow2, pow_zero, Nat.count_succ]
    by_cases hpf : isPrimeFast start = true
    · have hp : Nat.Prime start := isPrimeFast_sound hpf
      rw [if_pos hpf, if_pos hp]
      omega
    · rw [if_neg hpf]
      omega
  | d + 1, start => by
    simp only [countPrimesPow2]
    have ih1 := countPrimesPow2_le d start
    have ih2 := countPrimesPow2_le d (start + 2 ^ d)
    have heq : start + 2 ^ (d + 1) = start + 2 ^ d + 2 ^ d := by
      rw [pow_succ]; omega
    rw [heq]
    omega

private lemma blk0_val : countPrimesPow2 12 0 = 564 := rfl
private lemma blk1_val : countPrimesPow2 12 4096 = 464 := rfl
private lemma blk2_val : countPrimesPow2 12 8192 = 441 := rfl
private lemma blk3_val : countPrimesPow2 12 12288 = 431 := rfl
private lemma blk4_val : countPrimesPow2 12 16384 = 412 := rfl
private lemma blk5_val : countPrimesPow2 12 20480 = 413 := rfl
private lemma blk6_val : countPrimesPow2 12 24576 = 399 := rfl

private lemma count_nat_prime_28672 : 3001 ≤ Nat.count Nat.Prime 28672 := by
  have h0 := countPrimesPow2_le 12 0
  have h1 := countPrimesPow2_le 12 4096
  have h2 := countPrimesPow2_le 12 8192
  have h3 := countPrimesPow2_le 12 12288
  have h4 := countPrimesPow2_le 12 16384
  have h5 := countPrimesPow2_le 12 20480
  have h6 := countPrimesPow2_le 12 24576
  rw [blk0_val, Nat.count_zero] at h0
  rw [blk1_val] at h1
  rw [blk2_val] at h2
  rw [blk3_val] at h3
  rw [blk4_val] at h4
  rw [blk5_val] at h5
  rw [blk6_val] at h6
  norm_num at h0 h1 h2 h3 h4 h5 h6
  omega

private def cubePrimes : List ℕ :=
  [2, 11, 29, 67, 127, 223, 347, 521, 733, 1009, 1361, 1733, 2203, 2749, 3389,
   4099, 4919, 5839, 6863, 8009, 9277, 10651, 12197, 13829, 15629, 17579, 19687,
   21961, 24391]

private def checkCubePrimes : ℕ → List ℕ → Bool
  | _, [] => true
  | k, q :: qs =>
    isPrimeFast q && decide (k ^ 3 < q) && decide (q < (k + 1) ^ 3) &&
      checkCubePrimes (k + 1) qs

private lemma checkCubePrimes_valid : checkCubePrimes 1 cubePrimes = true := rfl

private lemma checkCubePrimes_sound :
    ∀ (qs : List ℕ) (k m : ℕ), checkCubePrimes k qs = true →
      k ≤ m → m < k + qs.length →
      ∃ q, Nat.Prime q ∧ m ^ 3 < q ∧ q < (m + 1) ^ 3
  | [], k, m, _, hkm, hm => by simp at hm; omega
  | q :: qs, k, m, h, hkm, hm => by
    unfold checkCubePrimes at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨hq_fast, hq_lo⟩, hq_hi⟩, hrest⟩
    rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
    · exact ⟨q, isPrimeFast_sound hq_fast, hq_lo, hq_hi⟩
    · simp only [List.length_cons] at hm
      exact checkCubePrimes_sound qs (k + 1) m hrest (by omega) (by omega)

private lemma infinite_primes : (Set.ofPred Nat.Prime).Infinite :=
  Set.infinite_of_not_bddAbove Nat.not_bddAbove_setOfPred_prime

theorem OMA.solution : OMA.R_oeis_a101349_R1.H1 := by
  intro n hn1 hn3000
  by_contra hlt
  have hlt' : 1 < OMA.S_oeis_a101349.a n := Nat.lt_of_not_le hlt
  rcases (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hlt').1 with ⟨a, ha, b, hb, hab⟩
  have hpair : ∃ k₁ k₂,
      OMA.S_oeis_a101349.prime n < k₁ ^ 3 ∧ k₁ < k₂ ∧
      k₂ ^ 3 < OMA.S_oeis_a101349.prime (n + 1) := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, b, ha.1, h, hb.2⟩
    · exact ⟨b, a, hb.1, h, ha.2⟩
  rcases hpair with ⟨k₁, k₂, hk₁_lo, hk₁₂, hk₂_hi⟩
  have hk₁_succ_lt : (k₁ + 1) ^ 3 < OMA.S_oeis_a101349.prime (n + 1) := by
    calc (k₁ + 1) ^ 3 ≤ k₂ ^ 3 := Nat.pow_le_pow_left hk₁₂ 3
      _ < OMA.S_oeis_a101349.prime (n + 1) := hk₂_hi
  have hp_ge2 : 2 ≤ OMA.S_oeis_a101349.prime n :=
    (Nat.nth_mem_of_infinite infinite_primes (n - 1)).two_le
  have hk₁_pos : 1 ≤ k₁ := by
    by_contra hk0
    have hk0' : k₁ = 0 := by omega
    subst hk0'
    omega
  have hp_ub : OMA.S_oeis_a101349.prime (n + 1) < 28672 := by
    have hle : OMA.S_oeis_a101349.prime (n + 1) ≤ Nat.nth Nat.Prime 3000 := by
      unfold OMA.S_oeis_a101349.prime
      have heq : n + 1 - 1 = n := by omega
      rw [heq]
      exact (Nat.nth_strictMono infinite_primes).monotone hn3000
    have hlt3000 : Nat.nth Nat.Prime 3000 < 28672 :=
      Nat.nth_lt_of_lt_count (by have := count_nat_prime_28672; omega)
    omega
  have hk₁_le29 : k₁ ≤ 29 := by
    by_contra hk30
    have h31 : 31 ^ 3 ≤ (k₁ + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h31_val : 31 ^ 3 = 29791 := by norm_num
    omega
  have hlen : cubePrimes.length = 29 := rfl
  rcases checkCubePrimes_sound cubePrimes 1 k₁ checkCubePrimes_valid hk₁_pos (by omega) with
    ⟨q, hq_prime, hq_lo, hq_hi⟩
  have hq_between :
      OMA.S_oeis_a101349.prime n < q ∧ q < OMA.S_oeis_a101349.prime (n + 1) :=
    ⟨lt_trans hk₁_lo hq_lo, lt_trans hq_hi hk₁_succ_lt⟩
  let m := Nat.count Nat.Prime q
  have hm_eq : Nat.nth Nat.Prime m = q := Nat.nth_count hq_prime
  have h_lo_idx : n - 1 < m := by
    rw [← Nat.nth_lt_nth infinite_primes, hm_eq]
    exact hq_between.1
  have h_hi_idx : m < n := by
    rw [← Nat.nth_lt_nth infinite_primes, hm_eq]
    have heq : n + 1 - 1 = n := by omega
    simpa [OMA.S_oeis_a101349.prime, heq] using hq_between.2
  omega
