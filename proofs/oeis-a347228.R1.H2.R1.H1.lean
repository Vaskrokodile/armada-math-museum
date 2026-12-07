import OMAReductions.R_oeis_a347228_R1_H2_R1

open OMA.S_oeis_a347228

private lemma even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → α) (hg_mem : ∀ x ∈ s, g x ∈ s) (hg_inv : ∀ x ∈ s, g (g x) = x)
    (hg_ne : ∀ x ∈ s, g x ≠ x) : Even s.card := by
  suffices h : ∀ n : ℕ, ∀ t : Finset α, t.card = n → (∀ x ∈ t, g x ∈ t) →
      (∀ x ∈ t, g (g x) = x) → (∀ x ∈ t, g x ≠ x) → Even t.card from
    h s.card s rfl hg_mem hg_inv hg_ne
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht_card ht_mem ht_inv ht_ne
    by_cases hne : t.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hgx : g x ∈ t := ht_mem x hx
      have hne_gx : g x ≠ x := ht_ne x hx
      let t' := (t.erase x).erase (g x)
      have hgx_er : g x ∈ t.erase x := Finset.mem_erase.mpr ⟨hne_gx, hgx⟩
      have hcard_er : (t.erase x).card + 1 = t.card := Finset.card_erase_add_one hx
      have hcard_t' : t'.card + 1 = (t.erase x).card := Finset.card_erase_add_one hgx_er
      have ht'_lt : t'.card < n := by omega
      have ht'_mem : ∀ y ∈ t', g y ∈ t' := by
        intro y hy
        have hy1 : y ≠ g x := (Finset.mem_erase.mp hy).1
        have hy2 : y ∈ t.erase x := (Finset.mem_erase.mp hy).2
        have hy3 : y ≠ x := (Finset.mem_erase.mp hy2).1
        have hy4 : y ∈ t := (Finset.mem_erase.mp hy2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, ht_mem y hy4⟩⟩
        · intro hgy
          have := congrArg g hgy
          rw [ht_inv y hy4, ht_inv x hx] at this
          exact hy3 this
        · intro hgy
          have := congrArg g hgy
          rw [ht_inv y hy4] at this
          exact hy1 this
      have ht'_inv : ∀ y ∈ t', g (g y) = y := by
        intro y hy
        exact ht_inv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have ht'_ne : ∀ y ∈ t', g y ≠ y := by
        intro y hy
        exact ht_ne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
      have heven' := ih t'.card ht'_lt t' rfl ht'_mem ht'_inv ht'_ne
      have hcard_eq : t.card = t'.card + 2 := by omega
      rw [hcard_eq]
      exact heven'.add (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma a344695_one : a344695 1 = 1 := by
  simp [a344695, sigma, psi]

private lemma sigma_one : sigma 1 = 1 := by
  simp [sigma]

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  simpa [sigma, ArithmeticFunction.sigma_apply] using
    (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime h

private lemma sigma_prime_pow {p e : ℕ} (hp : p.Prime) :
    sigma (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  simp only [sigma, Nat.divisors_prime_pow hp]
  rw [Finset.sum_map]
  rfl

private lemma not_two_dvd_sigma_two_pow (e : ℕ) : ¬ 2 ∣ sigma (2 ^ e) := by
  rw [sigma_prime_pow Nat.prime_two, Finset.sum_range_succ']
  simp only [pow_zero]
  intro h
  have hdvd : 2 ∣ ∑ i ∈ Finset.range e, 2 ^ (i + 1) := by
    apply Finset.dvd_sum
    intro i _
    rw [pow_succ']
    exact dvd_mul_right 2 (2 ^ i)
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right hdvd).mp h
  omega

private lemma zmod2_cast_eq_zero_iff (k : ℕ) : (k : ZMod 2) = 0 ↔ 2 ∣ k :=
  CharP.cast_eq_zero_iff (ZMod 2) 2 k

private lemma not_two_dvd_sigma_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ 2 ∣ sigma (p ^ e) ↔ Even e := by
  rw [sigma_prime_pow hp]
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact (hp2 rfl).elim
    · exact h
  have hz : ((∑ i ∈ Finset.range (e + 1), p ^ i : ℕ) : ZMod 2) = ((e + 1 : ℕ) : ZMod 2) := by
    push_cast
    have hpz : (p : ZMod 2) = 1 := by
      have : (p : ZMod 2) = ((p % 2 : ℕ) : ZMod 2) := by
        simpa using (ZMod.natCast_mod p 2).symm
      rw [this, hp_odd]
      simp
    simp [hpz]
  rw [← zmod2_cast_eq_zero_iff, hz, zmod2_cast_eq_zero_iff]
  rw [Nat.even_iff]
  omega

private lemma two_dvd_a344695_iff {n : ℕ} (hn : 1 ≤ n) :
    2 ∣ a344695 n ↔ 2 ∣ sigma n := by
  constructor
  · intro h
    exact dvd_trans h (Nat.gcd_dvd_left _ _)
  · intro hsig
    refine Nat.dvd_gcd hsig ?_
    have hex : ∃ p ∈ n.primeFactors, p ≠ 2 := by
      by_contra hno
      push_neg at hno
      have hpow : n = 2 ^ n.factorization 2 := by
        have hself := Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)
        rw [Finsupp.prod, Nat.support_factorization] at hself
        by_cases h2mem : 2 ∈ n.primeFactors
        · have hsub : n.primeFactors = {2} := by
            ext q
            simp only [Finset.mem_singleton]
            exact ⟨fun hq => hno q hq, fun hq => hq ▸ h2mem⟩
          rw [hsub, Finset.prod_singleton] at hself
          exact hself.symm
        · have hsub : n.primeFactors = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            have := hno q hq
            subst this
            exact h2mem hq
          rw [hsub, Finset.prod_empty] at hself
          have h2zero : n.factorization 2 = 0 := by
            rw [← hself, Nat.factorization_one]
            rfl
          rw [h2zero, pow_zero]
          exact hself.symm
      rw [hpow] at hsig
      exact not_two_dvd_sigma_two_pow (n.factorization 2) hsig
    obtain ⟨p, hp, hp2⟩ := hex
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_odd : p % 2 = 1 := by
      rcases hprime.eq_two_or_odd with rfl | h
      · exact (hp2 rfl).elim
      · exact h
    have h2p1 : 2 ∣ p + 1 := by omega
    have hterm : p ^ (n.factorization p - 1) * (p + 1) ∣ psi n :=
      Finset.dvd_prod_of_mem _ hp
    exact dvd_trans h2p1 (dvd_trans (dvd_mul_left _ _) hterm)

private lemma factorization_prime_pow_at {p e q : ℕ} (hp : p.Prime) :
    (p ^ e).factorization q = if q = p then e else 0 := by
  rw [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization]
  by_cases hqp : q = p
  · subst hqp
    simp
  · rw [if_neg hqp, Finsupp.single_apply, if_neg (Ne.symm hqp), mul_zero]

private lemma factorization_div_eq {d b p : ℕ} (hb : b ∣ d) (hd : d ≠ 0) :
    (d / b).factorization p = d.factorization p - b.factorization p := by
  have hb0 : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_dvd_iff] at hb
    exact hd hb
  have hmul : b * (d / b) = d := Nat.mul_div_cancel' hb
  have hdb0 : d / b ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmul
    exact hd hmul.symm
  have hfac := Nat.factorization_mul hb0 hdb0
  rw [hmul] at hfac
  have := congrArg (fun f => f p) hfac
  simp only [Finsupp.coe_add, Pi.add_apply] at this
  omega

private lemma factorization_mul_prime_pow_at {p e b q : ℕ} (hp : p.Prime) (hb : b ≠ 0) :
    (p ^ e * b).factorization q = (if q = p then e else 0) + b.factorization q := by
  rw [Nat.factorization_mul (pow_ne_zero e hp.ne_zero) hb, Finsupp.coe_add, Pi.add_apply,
    factorization_prime_pow_at hp]

private lemma factorization_div_prime_pow_at {p e b q : ℕ} (hp : p.Prime) (hdvd : p ^ e ∣ b)
    (hb : b ≠ 0) :
    (b / p ^ e).factorization q = b.factorization q - (if q = p then e else 0) := by
  rw [factorization_div_eq hdvd hb, factorization_prime_pow_at hp]

private lemma factorization_two_mul_at {b q : ℕ} (hb : b ≠ 0) :
    (2 * b).factorization q = (if q = 2 then 1 else 0) + b.factorization q := by
  simpa using factorization_mul_prime_pow_at Nat.prime_two (e := 1) hb

private lemma factorization_div_two_at {b q : ℕ} (hdvd : 2 ∣ b) (hb : b ≠ 0) :
    (b / 2).factorization q = b.factorization q - (if q = 2 then 1 else 0) := by
  simpa using factorization_div_prime_pow_at Nat.prime_two (e := 1) (by simpa using hdvd) hb

private lemma not_two_dvd_sigma_iff {n : ℕ} (hn : 1 ≤ n) :
    ¬ 2 ∣ sigma n ↔ ∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p) := by
  suffices h : ∀ k : ℕ, ∀ m : ℕ, m = k → 1 ≤ m →
      (¬ 2 ∣ sigma m ↔ ∀ p ∈ m.primeFactors, p ≠ 2 → Even (m.factorization p)) from
    h n n rfl hn
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro m hm_eq hm1
    by_cases hm_one : m = 1
    · subst hm_one
      simp [sigma_one]
    · have hm_gt : 1 < m := by omega
      let p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      let e := m.factorization p
      have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hpm
      let r := m / p ^ e
      have hpe_dvd : p ^ e ∣ m := Nat.ordProj_dvd m p
      have hm_split : p ^ e * r = m := Nat.mul_div_cancel' hpe_dvd
      have hr_pos : 1 ≤ r := by
        rcases Nat.eq_zero_or_pos r with hr0 | hrpos
        · rw [hr0, mul_zero] at hm_split
          omega
        · exact hrpos
      have hpe_ge2 : 2 ≤ p ^ e := by
        calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
      have hr_lt : r < k := by
        rw [← hm_eq]
        calc r < 2 * r := by omega
          _ ≤ p ^ e * r := Nat.mul_le_mul_right r hpe_ge2
          _ = m := hm_split
      have hp_not_dvd_r : ¬ p ∣ r := by
        intro hpr
        have hpe1 : p ^ (e + 1) ∣ m := by
          rw [← hm_split, pow_succ]
          exact mul_dvd_mul_left (p ^ e) hpr
        have hle := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpe1
        omega
      have hcop : Nat.Coprime (p ^ e) r :=
        ((hp.coprime_iff_not_dvd).mpr hp_not_dvd_r).pow_left e
      have hsig_mul : sigma m = sigma (p ^ e) * sigma r := by
        rw [← hm_split]
        exact sigma_mul_of_coprime hcop
      have hih := ih r hr_lt r rfl hr_pos
      have hnot_mul : ¬ 2 ∣ sigma m ↔ ¬ 2 ∣ sigma (p ^ e) ∧ ¬ 2 ∣ sigma r := by
        rw [hsig_mul, Nat.Prime.dvd_mul Nat.prime_two]
        tauto
      rw [hnot_mul, hih]
      have hfac_m : ∀ q, m.factorization q = (if q = p then e else 0) + r.factorization q := by
        intro q
        rw [← hm_split]
        exact factorization_mul_prime_pow_at hp (by omega)
      have hr_fac_p : r.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_r
      constructor
      · intro ⟨h1, h2⟩ q hq hq2
        rw [hfac_m q]
        by_cases hqp : q = p
        · subst hqp
          rw [if_pos rfl, hr_fac_p, add_zero]
          exact (not_two_dvd_sigma_odd_prime_pow hp hq2).mp h1
        · rw [if_neg hqp, zero_add]
          have hqr : q ∈ r.primeFactors := by
            have hq_prime := Nat.prime_of_mem_primeFactors hq
            have hqdvd : q ∣ p ^ e * r := hm_split ▸ Nat.dvd_of_mem_primeFactors hq
            rcases hq_prime.dvd_mul.mp hqdvd with hqpe | hqr
            · exfalso
              have := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hqpe)
              exact hqp this
            · exact Nat.mem_primeFactors.mpr ⟨hq_prime, hqr, by omega⟩
          exact h2 q hqr hq2
      · intro hall
        constructor
        · by_cases hp2 : p = 2
          · rw [hp2]
            exact not_two_dvd_sigma_two_pow e
          · refine (not_two_dvd_sigma_odd_prime_pow hp hp2).mpr ?_
            have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
            have heven := hall p hpmem hp2
            rw [hfac_m p, if_pos rfl, hr_fac_p, add_zero] at heven
            exact heven
        · intro q hqr hq2
          have hqm : q ∈ m.primeFactors := by
            have hq_prime := Nat.prime_of_mem_primeFactors hqr
            have hqdvd : q ∣ m := hm_split ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqr) _
            exact Nat.mem_primeFactors.mpr ⟨hq_prime, hqdvd, by omega⟩
          have hqp : q ≠ p := by
            intro hqp
            subst hqp
            exact hp_not_dvd_r (Nat.dvd_of_mem_primeFactors hqr)
          have heven := hall q hqm hq2
          rw [hfac_m q, if_neg hqp, zero_add] at heven
          exact heven

private def hasSupport (n : ℕ) : Prop :=
  ∃ s ∈ Finset.range (n + 1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2)

private lemma hasSupport_iff {n : ℕ} (hn : 1 ≤ n) :
    hasSupport n ↔ n.factorization 2 ≤ 1 ∧ ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 2 := by
  constructor
  · rintro ⟨s, _, hs_odd, hs_sf, hns⟩
    have hs_pos : 1 ≤ s := by omega
    have hs2_not_dvd : ¬ 2 ∣ s := by omega
    have hs2 : s.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hs2_not_dvd
    have hs_fac : ∀ p ∈ s.primeFactors, s.factorization p = 1 := by
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ s.factorization p := hprime.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      have h2 : ¬ 2 ≤ s.factorization p := by
        intro hle
        exact hs_sf p hp ((hprime.pow_dvd_iff_le_factorization (by omega)).mpr hle)
      omega
    rcases hns with rfl | rfl
    · constructor
      · rw [Nat.factorization_pow]
        simp [hs2]
      · intro p hp hp2
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hps : p ∣ s := hprime.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
        have hps_mem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hps, by omega⟩
        rw [Nat.factorization_pow]
        simp [hs_fac p hps_mem]
    · have hs2_ne : s ^ 2 ≠ 0 := by positivity
      constructor
      · rw [factorization_two_mul_at hs2_ne, if_pos rfl, Nat.factorization_pow]
        simp [hs2]
      · intro p hp hp2
        have hprime := Nat.prime_of_mem_primeFactors hp
        have hpdvd : p ∣ 2 * s ^ 2 := Nat.dvd_of_mem_primeFactors hp
        have hps2 : p ∣ s ^ 2 := by
          rcases hprime.dvd_mul.mp hpdvd with hp2d | hps2
          · exfalso
            exact hp2 ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp hp2d)
          · exact hps2
        have hps : p ∣ s := hprime.dvd_of_dvd_pow hps2
        have hps_mem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hps, by omega⟩
        rw [factorization_two_mul_at hs2_ne, if_neg hp2, zero_add, Nat.factorization_pow]
        simp [hs_fac p hps_mem]
  · rintro ⟨h2, hodd⟩
    let S := n.primeFactors.erase 2
    let s := ∏ p ∈ S, p
    have hs_odd : s % 2 = 1 := by
      have hs_ndvd : ¬ 2 ∣ s := by
        intro h2s
        obtain ⟨q, hqS, h2q⟩ := (Nat.prime_two.prime.dvd_finset_prod_iff (g := id)).mp h2s
        have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqS
        have hq_ne : q ≠ 2 := (Finset.mem_erase.mp hqS).1
        have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
        exact hq_ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2q).symm
      omega
    have hs_sf : ∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s := by
      intro p hp hp2s
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨q, hqS, hpq⟩ := (hprime.prime.dvd_finset_prod_iff (g := id)).mp hps
      have hq_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hqS)
      have hp_eq_q : p = q := (Nat.prime_dvd_prime_iff_eq hprime hq_prime).mp hpq
      subst hp_eq_q
      have hsplit : s = p * ∏ r ∈ S.erase p, r := (Finset.mul_prod_erase S id hqS).symm
      rw [hsplit, sq] at hp2s
      have hp_prod : p ∣ ∏ r ∈ S.erase p, r :=
        Nat.dvd_of_mul_dvd_mul_left hprime.pos hp2s
      obtain ⟨r, hrS, hpr⟩ := (hprime.prime.dvd_finset_prod_iff (g := id)).mp hp_prod
      have hr_ne : r ≠ p := (Finset.mem_erase.mp hrS).1
      have hr_prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hrS))
      exact hr_ne ((Nat.prime_dvd_prime_iff_eq hprime hr_prime).mp hpr).symm
    have hs2_eq : s ^ 2 = ∏ p ∈ S, p ^ n.factorization p := by
      dsimp only [s]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl ?_
      intro p hpS
      have hpmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hpS
      have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
      rw [hodd p hpmem hp2]
    have hns : n = s ^ 2 ∨ n = 2 * s ^ 2 := by
      have hself := (Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)).symm
      rw [Finsupp.prod, Nat.support_factorization] at hself
      by_cases h2mem : 2 ∈ n.primeFactors
      · right
        have h2pos : 1 ≤ n.factorization 2 :=
          Nat.prime_two.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors h2mem)
        have h2eq : n.factorization 2 = 1 := by omega
        rw [← Finset.mul_prod_erase n.primeFactors (fun p => p ^ n.factorization p) h2mem,
          h2eq, pow_one] at hself
        rw [hs2_eq]
        exact hself
      · left
        have hS_eq : S = n.primeFactors := Finset.erase_eq_of_notMem h2mem
        rw [hs2_eq, hS_eq]
        exact hself
    refine ⟨s, Finset.mem_range.mpr ?_, hs_odd, hs_sf, hns⟩
    have hs_pos : 1 ≤ s := by omega
    rcases hns with h_eq | h_eq <;> rw [h_eq]
    · calc s = s * 1 := (mul_one s).symm
        _ ≤ s * s := Nat.mul_le_mul_left s hs_pos
        _ = s ^ 2 := (sq s).symm
        _ < s ^ 2 + 1 := Nat.lt_succ_self _
    · calc s ≤ s ^ 2 := by nlinarith
        _ < 2 * s ^ 2 + 1 := by omega

private lemma zmod2_cast_eq_ite (k : ℕ) :
    (k : ZMod 2) = if ¬ 2 ∣ k then 1 else 0 := by
  by_cases h : 2 ∣ k
  · rw [if_neg (not_not.mpr h)]
    exact (zmod2_cast_eq_zero_iff k).mpr h
  · rw [if_pos h]
    have hk : k % 2 = 1 := by omega
    have : (k : ZMod 2) = ((k % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod k 2).symm
    rw [this, hk]
    simp

theorem OMA.solution : OMA.R_oeis_a347228_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_oeis_a347228_R1_H2_R1.H1]
  intro d hd
  have hd0 : d ≠ 0 := by omega
  let m : ℕ → ZMod 2 := fun n => if ∃ s ∈ Finset.range (n + 1),
    s % 2 = 1 ∧ (∀ p ∈ s.primeFactors, ¬ p ^ 2 ∣ s) ∧ (n = s ^ 2 ∨ n = 2 * s ^ 2) then 1 else 0
  change -(∑ b ∈ d.properDivisors, (a344695 (d / b) : ZMod 2) * m b) = m d
  rw [neg_eq_iff_add_eq_zero]
  have hsum_div : (∑ b ∈ d.properDivisors, (a344695 (d / b) : ZMod 2) * m b) + m d =
      ∑ b ∈ d.divisors, (a344695 (d / b) : ZMod 2) * m b := by
    have hd_not_mem : d ∉ d.properDivisors := by simp [Nat.mem_properDivisors]
    rw [← Nat.insert_self_properDivisors hd0, Finset.sum_insert hd_not_mem]
    rw [Nat.div_self (by omega : 0 < d), a344695_one]
    simp [add_comm]
  rw [hsum_div]
  let Q : ℕ → Prop := fun b => ¬ 2 ∣ sigma (d / b) ∧ hasSupport b
  have hterm : ∀ b ∈ d.divisors,
      (a344695 (d / b) : ZMod 2) * m b = if Q b then (1 : ZMod 2) else 0 := by
    intro b hb
    have hbd : b ∣ d := Nat.dvd_of_mem_divisors hb
    have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hb
    have hdb_pos : 1 ≤ d / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbd) hb_pos
    have ha : (a344695 (d / b) : ZMod 2) = if ¬ 2 ∣ sigma (d / b) then 1 else 0 := by
      rw [zmod2_cast_eq_ite]
      simp only [two_dvd_a344695_iff hdb_pos]
    have hm : m b = if hasSupport b then 1 else 0 := by
      dsimp only [m, hasSupport]
      congr 1
    rw [ha, hm]
    by_cases h1 : ¬ 2 ∣ sigma (d / b)
    · by_cases h2 : hasSupport b
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, one_mul]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
    · by_cases h2 : hasSupport b
      · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1), zero_mul]
      · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1), zero_mul]
  rw [Finset.sum_congr rfl hterm]
  let S := d.divisors.filter Q
  have hsum_card : (∑ b ∈ d.divisors, if Q b then (1 : ZMod 2) else 0) = (S.card : ZMod 2) := by
    rw [Finset.sum_boole]
  rw [hsum_card, zmod2_cast_eq_zero_iff]
  suffices heven : Even S.card by
    exact even_iff_two_dvd.mp heven
  have hQ_mem : ∀ b ∈ S, b ∣ d ∧ 1 ≤ b ∧ 1 ≤ d / b ∧
      (∀ p, p.Prime → p ≠ 2 → Even ((d / b).factorization p)) ∧
      b.factorization 2 ≤ 1 ∧
      (∀ p, p.Prime → p ≠ 2 → b.factorization p = 0 ∨ b.factorization p = 2) := by
    intro b hb
    have hbd_mem := (Finset.mem_filter.mp hb).1
    have hQb := (Finset.mem_filter.mp hb).2
    have hbd : b ∣ d := Nat.dvd_of_mem_divisors hbd_mem
    have hb_pos : 1 ≤ b := Nat.pos_of_mem_divisors hbd_mem
    have hdb_pos : 1 ≤ d / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbd) hb_pos
    have hsig := (not_two_dvd_sigma_iff hdb_pos).mp hQb.1
    have hsup := (hasSupport_iff hb_pos).mp hQb.2
    refine ⟨hbd, hb_pos, hdb_pos, ?_, hsup.1, ?_⟩
    · intro p hp hp2
      by_cases hpm : p ∈ (d / b).primeFactors
      · exact hsig p hpm hp2
      · have hzero : (d / b).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hpm (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
        rw [hzero]
        exact ⟨0, rfl⟩
    · intro p hp hp2
      by_cases hpm : p ∈ b.primeFactors
      · right
        exact hsup.2 p hpm hp2
      · left
        exact Nat.factorization_eq_zero_of_not_dvd (fun hdvd => hpm (Nat.mem_primeFactors.mpr ⟨hp, hdvd, by omega⟩))
  by_cases h2d : 2 ∣ d
  · let g : ℕ → ℕ := fun b => if 2 ∣ b then b / 2 else 2 * b
    refine even_card_of_involution S g ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbd, hb_pos, _, hsig, hb2, hbodd⟩ := hQ_mem b hb
      have hgb_dvd : g b ∣ d := by
        dsimp only [g]
        split_ifs with h2b
        · exact dvd_trans (Nat.div_dvd_of_dvd h2b) hbd
        · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd
            ((Nat.prime_two.coprime_iff_not_dvd).mpr h2b) h2d hbd
      have hgb_pos : 1 ≤ g b := by
        dsimp only [g]
        split_ifs with h2b
        · exact Nat.div_pos (Nat.le_of_dvd hb_pos h2b) (by norm_num)
        · omega
      have hdgb_pos : 1 ≤ d / g b := Nat.div_pos (Nat.le_of_dvd (by omega) hgb_dvd) hgb_pos
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgb_dvd, hd0⟩, ?_, ?_⟩
      · refine (not_two_dvd_sigma_iff hdgb_pos).mpr ?_
        intro p hp hp2
        have hprime := Nat.prime_of_mem_primeFactors hp
        rw [factorization_div_eq hgb_dvd hd0]
        have hfac_gb : (g b).factorization p = b.factorization p := by
          dsimp only [g]
          split_ifs with h2b
          · rw [factorization_div_two_at h2b (by omega), if_neg hp2, tsub_zero]
          · rw [factorization_two_mul_at (by omega), if_neg hp2, zero_add]
        rw [hfac_gb, ← factorization_div_eq hbd hd0]
        exact hsig p hprime hp2
      · refine (hasSupport_iff hgb_pos).mpr ?_
        dsimp only [g]
        split_ifs with h2b
        · constructor
          · rw [factorization_div_two_at h2b (by omega), if_pos rfl]
            omega
          · intro p hp hp2
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            rw [factorization_div_two_at h2b (by omega), if_neg hp2, tsub_zero]
            rcases hbodd p hp_prime hp2 with h0 | h2
            · exfalso
              have := Nat.dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.div_dvd_of_dvd h2b)
              have := hp_prime.factorization_pos_of_dvd (by omega) this
              omega
            · exact h2
        · constructor
          · have hb2_zero : b.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2b
            rw [factorization_two_mul_at (by omega), if_pos rfl, hb2_zero]
          · intro p hp hp2
            have hp_prime := Nat.prime_of_mem_primeFactors hp
            rw [factorization_two_mul_at (by omega), if_neg hp2, zero_add]
            rcases hbodd p hp_prime hp2 with h0 | h2
            · exfalso
              have hpdvd : p ∣ 2 * b := Nat.dvd_of_mem_primeFactors hp
              have hpb : p ∣ b := by
                rcases hp_prime.dvd_mul.mp hpdvd with hp2d | hpb
                · exact (hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2d)).elim
                · exact hpb
              have := hp_prime.factorization_pos_of_dvd (by omega) hpb
              omega
            · exact h2
    · intro b hb
      obtain ⟨_, hb_pos, _, _, hb2, _⟩ := hQ_mem b hb
      by_cases h2b : 2 ∣ b
      · have hndvd : ¬ 2 ∣ b / 2 := by
          have h2_ge : 1 ≤ b.factorization 2 :=
            Nat.prime_two.factorization_pos_of_dvd (by omega) h2b
          have hzero : (b / 2).factorization 2 = 0 := by
            rw [factorization_div_two_at h2b (by omega), if_pos rfl]
            omega
          intro h2b2
          have := Nat.prime_two.factorization_pos_of_dvd
            (Nat.div_pos (Nat.le_of_dvd hb_pos h2b) (by norm_num)).ne' h2b2
          omega
        simp only [g, h2b, hndvd, ↓reduceIte]
        exact Nat.mul_div_cancel' h2b
      · have hdvd2 : 2 ∣ 2 * b := dvd_mul_right 2 b
        simp only [g, h2b, hdvd2, ↓reduceIte]
        exact Nat.mul_div_cancel_left b (by norm_num)
    · intro b hb
      obtain ⟨_, hb_pos, _, _, _, _⟩ := hQ_mem b hb
      dsimp only [g]
      split_ifs with h2b <;> omega
  · let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hp2 : p ≠ 2 := by
      intro h
      rw [h] at hpd
      exact h2d hpd
    by_cases hodd_d : Odd (d.factorization p)
    · have hS_empty : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro b hb
        obtain ⟨hbd, hb_pos, _, hsig, _, hbodd⟩ := hQ_mem b hb
        have h1 : Even ((d / b).factorization p) := hsig p hp hp2
        have h2 : Even (b.factorization p) := by
          rcases hbodd p hp hp2 with h0 | h2
          · rw [h0]; exact ⟨0, rfl⟩
          · rw [h2]; exact even_two
        have hle : b.factorization p ≤ d.factorization p :=
          (Nat.factorization_le_iff_dvd (by omega) hd0).mpr hbd p
        have hfac := factorization_div_eq hbd hd0 (p := p)
        have hd_eq : d.factorization p = (d / b).factorization p + b.factorization p := by omega
        have heven_d : Even (d.factorization p) := hd_eq ▸ h1.add h2
        exact (Nat.not_even_iff_odd.mpr hodd_d) heven_d
      rw [hS_empty]
      simp
    · have heven_d : Even (d.factorization p) := Nat.not_odd_iff_even.mp hodd_d
      have hdp_pos : 1 ≤ d.factorization p := hp.factorization_pos_of_dvd hd0 hpd
      have hdp_ge2 : 2 ≤ d.factorization p := by
        rcases heven_d with ⟨k, hk⟩
        omega
      have hp2d : p ^ 2 ∣ d := (hp.pow_dvd_iff_le_factorization hd0).mpr hdp_ge2
      let g : ℕ → ℕ := fun b => if p ^ 2 ∣ b then b / p ^ 2 else p ^ 2 * b
      have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
      refine even_card_of_involution S g ?_ ?_ ?_
      · intro b hb
        obtain ⟨hbd, hb_pos, _, hsig, hb2, hbodd⟩ := hQ_mem b hb
        have hgb_dvd : g b ∣ d := by
          dsimp only [g]
          split_ifs with hp2b
          · exact dvd_trans (Nat.div_dvd_of_dvd hp2b) hbd
          · have hpnb : ¬ p ∣ b := by
              intro hpb
              have := hp.factorization_pos_of_dvd (by omega) hpb
              rcases hbodd p hp hp2 with h0 | h2
              · omega
              · exact hp2b ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
            have hcop : Nat.Coprime (p ^ 2) b :=
              ((hp.coprime_iff_not_dvd).mpr hpnb).pow_left 2
            exact hcop.mul_dvd_of_dvd_of_dvd hp2d hbd
        have hgb_pos : 1 ≤ g b := by
          dsimp only [g]
          split_ifs with hp2b
          · exact Nat.div_pos (Nat.le_of_dvd hb_pos hp2b) hp2_pos
          · exact Nat.mul_pos hp2_pos hb_pos
        have hdgb_pos : 1 ≤ d / g b := Nat.div_pos (Nat.le_of_dvd (by omega) hgb_dvd) hgb_pos
        refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgb_dvd, hd0⟩, ?_, ?_⟩
        · refine (not_two_dvd_sigma_iff hdgb_pos).mpr ?_
          intro q hq hq2
          have hq_prime := Nat.prime_of_mem_primeFactors hq
          rw [factorization_div_eq hgb_dvd hd0]
          dsimp only [g]
          split_ifs with hp2b
          · have hbfac : b.factorization p = 2 := by
              have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hp2b
              rcases hbodd p hp hp2 with h0 | h2 <;> omega
            rw [factorization_div_prime_pow_at hp hp2b (by omega)]
            by_cases hqp : q = p
            · subst hqp
              rw [if_pos rfl, hbfac, tsub_self, tsub_zero]
              exact heven_d
            · rw [if_neg hqp, tsub_zero, ← factorization_div_eq hbd hd0]
              exact hsig q hq_prime hq2
          · rw [factorization_mul_prime_pow_at hp (by omega)]
            have hbfac_p : b.factorization p = 0 := by
              rcases hbodd p hp hp2 with h0 | h2
              · exact h0
              · exfalso
                exact hp2b ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
            by_cases hqp : q = p
            · subst hqp
              rw [if_pos rfl, hbfac_p, add_zero]
              rcases heven_d with ⟨k, hk⟩
              have : d.factorization p - 2 = (k - 1) + (k - 1) := by omega
              rw [this]
              exact ⟨k - 1, rfl⟩
            · rw [if_neg hqp, zero_add, ← factorization_div_eq hbd hd0]
              exact hsig q hq_prime hq2
        · refine (hasSupport_iff hgb_pos).mpr ?_
          dsimp only [g]
          split_ifs with hp2b
          · constructor
            · rw [factorization_div_prime_pow_at hp hp2b (by omega), if_neg (Ne.symm hp2), tsub_zero]
              exact hb2
            · intro q hq hq2
              have hq_prime := Nat.prime_of_mem_primeFactors hq
              rw [factorization_div_prime_pow_at hp hp2b (by omega)]
              by_cases hqp : q = p
              · subst hqp
                exfalso
                have hbfac : b.factorization p = 2 := by
                  have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hp2b
                  rcases hbodd p hp hp2 with h0 | h2 <;> omega
                have hpos := hq_prime.factorization_pos_of_dvd
                  (Nat.div_pos (Nat.le_of_dvd hb_pos hp2b) hp2_pos).ne' (Nat.dvd_of_mem_primeFactors hq)
                rw [factorization_div_prime_pow_at hp hp2b (by omega), if_pos rfl, hbfac, tsub_self] at hpos
                omega
              · rw [if_neg hqp, tsub_zero]
                rcases hbodd q hq_prime hq2 with h0 | h2
                · exfalso
                  have hqb : q ∣ b := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hp2b)
                  have := hq_prime.factorization_pos_of_dvd (by omega) hqb
                  omega
                · exact h2
          · constructor
            · rw [factorization_mul_prime_pow_at hp (by omega), if_neg (Ne.symm hp2), zero_add]
              exact hb2
            · intro q hq hq2
              have hq_prime := Nat.prime_of_mem_primeFactors hq
              rw [factorization_mul_prime_pow_at hp (by omega)]
              by_cases hqp : q = p
              · subst hqp
                have hbfac_p : b.factorization p = 0 := by
                  rcases hbodd p hp hp2 with h0 | h2
                  · exact h0
                  · exfalso
                    exact hp2b ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega))
                rw [if_pos rfl, hbfac_p, add_zero]
              · rw [if_neg hqp, zero_add]
                rcases hbodd q hq_prime hq2 with h0 | h2
                · exfalso
                  have hqdvd : q ∣ p ^ 2 * b := Nat.dvd_of_mem_primeFactors hq
                  have hqb : q ∣ b := by
                    rcases hq_prime.dvd_mul.mp hqdvd with hqp2 | hqb
                    · exact (hqp ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hqp2))).elim
                    · exact hqb
                  have := hq_prime.factorization_pos_of_dvd (by omega) hqb
                  omega
                · exact h2
      · intro b hb
        obtain ⟨_, hb_pos, _, _, _, hbodd⟩ := hQ_mem b hb
        by_cases hp2b : p ^ 2 ∣ b
        · have hndvd : ¬ p ^ 2 ∣ b / p ^ 2 := by
            have hbfac : b.factorization p = 2 := by
              have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hp2b
              rcases hbodd p hp hp2 with h0 | h2 <;> omega
            have hzero : (b / p ^ 2).factorization p = 0 := by
              rw [factorization_div_prime_pow_at hp hp2b (by omega), if_pos rfl, hbfac, tsub_self]
            intro h
            have hle := (hp.pow_dvd_iff_le_factorization
              (Nat.div_pos (Nat.le_of_dvd hb_pos hp2b) hp2_pos).ne').mp h
            omega
          simp only [g, hp2b, hndvd, ↓reduceIte]
          exact Nat.mul_div_cancel' hp2b
        · have hp2_mul : p ^ 2 ∣ p ^ 2 * b := dvd_mul_right (p ^ 2) b
          simp only [g, hp2b, hp2_mul, ↓reduceIte]
          exact Nat.mul_div_cancel_left b hp2_pos
      · intro b hb
        obtain ⟨_, hb_pos, _, _, _, _⟩ := hQ_mem b hb
        have hp2_ge4 : 4 ≤ p ^ 2 := by
          have : 3 ≤ p := by
            have := hp.two_le
            omega
          nlinarith
        dsimp only [g]
        split_ifs with hp2b
        · have hle : b / p ^ 2 < b := Nat.div_lt_self hb_pos (by omega)
          omega
        · nlinarith
