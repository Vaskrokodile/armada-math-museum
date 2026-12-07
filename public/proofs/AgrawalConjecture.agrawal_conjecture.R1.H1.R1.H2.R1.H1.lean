import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

/-! Derives the strengthened arithmetic hypotheses and packages `q ^ k` as `IsPrimePow`. -/

theorem OMA.solution : OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h n p hn1 hnp hodd hp hp5 hcop hmul hndvd
  have hmin3 : 3 ≤ n.minFac := by
    have h2 := (Nat.minFac_prime hn1.ne').two_le
    rcases Nat.lt_or_ge n.minFac 3 with hlt | hge
    · have hne : n.minFac = 2 := by omega
      obtain ⟨d, hd⟩ := hne ▸ Nat.minFac_dvd n
      obtain ⟨k, hk⟩ := hodd
      omega
    · exact hge
  have h21 : 21 ≤ n := by
    calc
      21 = (5 + 2) * 3 := by norm_num
      _ ≤ (p + 2) * n.minFac := Nat.mul_le_mul (by omega) hmin3
      _ ≤ n := hmul
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have hd2 : ¬ 2 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 2 hd with h2 | h2 <;> omega
    have hd3 : ¬ 3 ∣ p := by
      intro hd
      rcases hp.eq_one_or_self_of_dvd 3 hd with h3 | h3 <;> omega
    have hm2 : p % 2 ≠ 0 := fun h2 => hd2 (Nat.dvd_of_mod_eq_zero h2)
    have hm3 : p % 3 ≠ 0 := fun h3 => hd3 (Nat.dvd_of_mod_eq_zero h3)
    omega
  have hmod_ne0 : n % p ≠ 0 := by
    intro h0
    have hd : p ∣ n := Nat.dvd_of_mod_eq_zero h0
    have hg : p ∣ Nat.gcd n p := Nat.dvd_gcd hd dvd_rfl
    rw [hcop.gcd_eq_one] at hg
    have := Nat.le_of_dvd Nat.one_pos hg
    omega
  have hmod_ne1 : n % p ≠ 1 := by
    intro h1
    have hdiv := Nat.div_add_mod n p
    rw [h1] at hdiv
    apply hndvd
    refine ⟨p * (n / p) ^ 2 + 2 * (n / p), Nat.sub_eq_of_eq_add ?_⟩
    nlinarith
  have hmod_lt : n % p + 1 < p := by
    have hlt : n % p < p := Nat.mod_lt n hp.pos
    by_contra! hge
    have hpeq : n % p + 1 = p := by omega
    have hdiv := Nat.div_add_mod n p
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn1.le
    apply hndvd
    refine ⟨k * (n / p + 1), Nat.sub_eq_of_eq_add ?_⟩
    nlinarith
  have hmod1 : 2 ≤ n % p := by omega
  have hmod2 : n % p + 2 ≤ p := by omega
  obtain ⟨q, k, hq, hk, hdvd, hpoly⟩ := h n p h21 hnp hodd hmin3 hp hp6 hmod1 hmod2 hmul
  exact ⟨q ^ k, hq.isPrimePow.pow (by omega), hdvd, hpoly⟩
