import OMAReductions.R_oeis_a095017_R1

private def noDivRange (p lo len : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if len == 0 then true
    else if p < lo * lo then true
    else if len == 1 then p % lo != 0
    else
      let half := len / 2
      noDivRange p lo half fuel && noDivRange p (lo + 2 * half) (len - half) fuel

private theorem noDivRange_sound (p lo len fuel : ℕ) (h : noDivRange p lo len fuel = true) :
    ∀ k : ℕ, lo ≤ k → k < lo + 2 * len → k * k ≤ p → (k - lo) % 2 = 0 → ¬ k ∣ p := by
  induction fuel generalizing lo len with
  | zero => simp [noDivRange] at h
  | succ fuel ih =>
    intro k hk1 hk2 hksq hpar hdvd
    unfold noDivRange at h
    split_ifs at h with hlen0 hsq hlen1
    · have : len = 0 := beq_iff_eq.mp hlen0
      omega
    · have : lo * lo ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · have : len = 1 := beq_iff_eq.mp hlen1
      have hkeq : k = lo := by omega
      subst hkeq
      simp only [bne_iff_ne, ne_eq] at h
      exact h (Nat.mod_eq_zero_of_dvd hdvd)
    · simp only [Bool.and_eq_true] at h
      have hlen2 : 2 ≤ len := by
        have h0 : len ≠ 0 := fun e => hlen0 (beq_iff_eq.mpr e)
        have h1 : len ≠ 1 := fun e => hlen1 (beq_iff_eq.mpr e)
        omega
      let half := len / 2
      by_cases hlt : k < lo + 2 * half
      · exact ih lo half h.1 k hk1 hlt hksq hpar hdvd
      · have hk1' : lo + 2 * half ≤ k := by omega
        have hk2' : k < (lo + 2 * half) + 2 * (len - half) := by omega
        have hpar' : (k - (lo + 2 * half)) % 2 = 0 := by omega
        exact ih (lo + 2 * half) (len - half) h.2 k hk1' hk2' hksq hpar' hdvd

private theorem prime_of_noDivRange (p : ℕ) (hp2 : 2 < p) (hodd : p % 2 = 1)
    (hpbound : p ≤ 16777291) (h : noDivRange p 3 2050 13 = true) : p.Prime := by
  by_contra hnp
  have hm_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hm_dvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hm_odd : p.minFac % 2 = 1 := by
    rcases hm_prime.eq_two_or_odd with h2 | h1
    · exfalso
      rw [h2] at hm_dvd
      omega
    · exact h1
  have hm_ge3 : 3 ≤ p.minFac := by
    have := hm_prime.two_le
    omega
  have hm_lt : p.minFac < 3 + 2 * 2050 := by
    nlinarith
  exact noDivRange_sound p 3 2050 13 h p.minFac hm_ge3 hm_lt (by simpa [sq] using hm_sq) (by omega) hm_dvd

private def checkTwin (n p : ℕ) : Bool :=
  Nat.blt (2 ^ n) p &&
  Nat.ble p (2 ^ (n + 1)) &&
  Nat.blt 2 p &&
  (p % 2 == 1) &&
  Nat.ble (p + 2) 16777291 &&
  noDivRange p 3 2050 13 &&
  noDivRange (p + 2) 3 2050 13

private theorem checkTwin_sound (n p : ℕ) (h : checkTwin n p = true) :
    2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p.Prime ∧ (p + 2).Prime := by
  simp only [checkTwin, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2,
    prime_of_noDivRange p h3 h4 (by omega) h6,
    prime_of_noDivRange (p + 2) (by omega) (by omega) h5 h7⟩

private def witness : ℕ → ℕ
  | 1 => 3
  | 2 => 5
  | 3 => 11
  | 4 => 17
  | 5 => 41
  | 6 => 71
  | 7 => 137
  | 8 => 269
  | 9 => 521
  | 10 => 1031
  | 11 => 2081
  | 12 => 4127
  | 13 => 8219
  | 14 => 16451
  | 15 => 32801
  | 16 => 65537
  | 17 => 131111
  | 18 => 262151
  | 19 => 524351
  | 20 => 1048889
  | 21 => 2097257
  | 22 => 4194581
  | 23 => 8388617
  | 24 => 16777289
  | _ => 0

private def allValid : ℕ → Bool
  | 0 => true
  | n + 1 => checkTwin (n + 1) (witness (n + 1)) && allValid n

private theorem allValid_sound (k n : ℕ) (h : allValid k = true) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    checkTwin n (witness n) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [allValid, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega)

theorem OMA.solution : OMA.R_oeis_a095017_R1.H1 := by
  intro n hn24 hn1
  exact ⟨witness n, checkTwin_sound n (witness n) (allValid_sound 24 n rfl hn1 hn24)⟩
