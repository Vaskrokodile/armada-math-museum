import OMAReductions.R_oeis_a078611_R1

private def isPrimeFast (m : ℕ) : Bool :=
  1 < m &&
  (m == 2 || m % 2 != 0) &&
  (m == 3 || m % 3 != 0) &&
  (m == 5 || m % 5 != 0) &&
  (m == 7 || m % 7 != 0) &&
  (m == 11 || m % 11 != 0) &&
  (m == 13 || m % 13 != 0) &&
  (m == 17 || m % 17 != 0) &&
  (m == 19 || m % 19 != 0) &&
  (m == 23 || m % 23 != 0)

private lemma prime_mod_ne {p d : ℕ} (hp : p.Prime) (hd : d ≠ 1) :
    (p == d || p % d != 0) = true := by
  by_cases hmod : p % d = 0
  · have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2
    · exact absurd h1 hd
    · simp [h2]
  · simp [hmod]

private lemma isPrimeFast_complete {p : ℕ} (hp : p.Prime) : isPrimeFast p = true := by
  unfold isPrimeFast
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hp.one_lt, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  all_goals exact prime_mod_ne hp (by decide)

private lemma small_prime_mem {q : ℕ} (hq : q.Prime) (hq28 : q ≤ 28) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 := by
  have h2 : 2 ≤ q := hq.two_le
  interval_cases q <;> first | decide | (exfalso; revert hq; decide)

private lemma isPrimeFast_sound {m : ℕ} (hm : m < 841) (hf : isPrimeFast m = true) : m.Prime := by
  unfold isPrimeFast at hf
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    decide_eq_true_eq] at hf
  rcases hf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm1, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩, h23⟩
  by_contra hnp
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq28 : m.minFac ≤ 28 := by nlinarith
  rcases small_prime_mem hq hq28 with h | h | h | h | h | h | h | h | h
  · rw [h] at hqd hq; rcases h2 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h3 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h5 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h7 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h11 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h13 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h17 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h19 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)
  · rw [h] at hqd hq; rcases h23 with rfl | hne; exact hnp hq; exact hne (Nat.mod_eq_zero_of_dvd hqd)

private def findGoodK (p k : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 =>
    if k < p && k < 340 && isPrimeFast (p - k) && isPrimeFast (p + k) then some k
    else findGoodK p (k + 1) fuel

private lemma findGoodK_sound (p k fuel : ℕ) (hk : 0 < k)
    (h : (findGoodK p k fuel).isSome = true) :
    ∃ k', 0 < k' ∧ k' < p ∧ k' < 340 ∧ isPrimeFast (p - k') = true ∧ isPrimeFast (p + k') = true := by
  induction fuel generalizing k with
  | zero => simp [findGoodK] at h
  | succ f ih =>
    unfold findGoodK at h
    split at h
    · rename_i cond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at cond
      rcases cond with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      exact ⟨k, hk, h1, h2, h3, h4⟩
    · exact ih (k + 1) (by omega) h

private def checkTree (lo : ℕ) : ℕ → Bool
  | 0 => lo ≤ 3 || 500 < lo || !isPrimeFast lo || (findGoodK lo 1 85).isSome
  | d + 1 => checkTree lo d && checkTree (lo + 2 ^ d) d

private lemma checkTree_sound (lo d p : ℕ) (h : checkTree lo d = true)
    (hlo : lo ≤ p) (hhi : p < lo + 2 ^ d) (hp3 : 3 < p) (hp500 : p ≤ 500)
    (hpf : isPrimeFast p = true) :
    (findGoodK p 1 85).isSome = true := by
  induction d generalizing lo with
  | zero =>
    have : p = lo := by omega
    subst this
    unfold checkTree at h
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    rcases h with ((hle | hgt) | hnp) | hsome
    · omega
    · omega
    · rw [hpf] at hnp; contradiction
    · exact hsome
  | succ d ih =>
    unfold checkTree at h
    simp only [Bool.and_eq_true] at h
    by_cases hmid : p < lo + 2 ^ d
    · exact ih lo h.1 hlo hmid
    · exact ih (lo + 2 ^ d) h.2 (by omega) (by rw [Nat.pow_succ, Nat.mul_two] at hhi; omega)

private theorem checkTree_500 : checkTree 0 9 = true := by rfl

theorem OMA.solution : OMA.R_oeis_a078611_R1.H1 := by
  intro p hp hp3 hp500
  have hpf : isPrimeFast p = true := isPrimeFast_complete hp
  have hsome := checkTree_sound 0 9 p checkTree_500 (Nat.zero_le p) (by omega) hp3 hp500 hpf
  rcases findGoodK_sound p 1 85 Nat.one_pos hsome with ⟨k, hk0, hkp, hk340, hsub, hadd⟩
  exact ⟨k, hk0, hkp, isPrimeFast_sound (by omega) hsub, isPrimeFast_sound (by omega) hadd⟩
