import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1

/-!
# Euler's Structure Theorem for Odd Perfect Numbers with Least Prime Factor 3

Proves `OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1.H1`:
for any odd perfect number `n` with `4 ≤ n.primeFactors.card` and `Nat.minFac n = 3`,
there exists a unique special prime `p ∈ n.primeFactors` with `p % 4 = 1` and
`n.factorization p % 4 = 1` while all other prime factors `q ≠ p` have even exponent,
yielding `Even (n.factorization 3)`, `2 ≤ n.factorization 3`, and `n % 36 = 9`.
-/

namespace OMA.OddPerfectEuler

open ArithmeticFunction Finset

private def S (q e : ℕ) : ℕ := ∑ i ∈ Finset.range (e + 1), q ^ i

private lemma S_zero (q : ℕ) : S q 0 = 1 := by
  simp [S]

private lemma S_succ (q e : ℕ) : S q (e + 1) = q * S q e + 1 := by
  rw [S, S, Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

private lemma S_pos (q e : ℕ) : 0 < S q e := by
  rw [S]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), by simp⟩

private lemma S_mod_two (q e : ℕ) (hq : q % 2 = 1) : S q e % 2 = (e + 1) % 2 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_succ, Nat.add_mod, Nat.mul_mod, hq, ih]
    omega

private lemma S_mod_four_of_mod_four_eq_one (q e : ℕ) (hq : q % 4 = 1) :
    S q e % 4 = (e + 1) % 4 := by
  induction e with
  | zero => simp [S]
  | succ e ih =>
    rw [S_succ, Nat.add_mod, Nat.mul_mod, hq, ih]
    omega

private lemma S_odd_dvd (q m : ℕ) : (q + 1) ∣ S q (2 * m + 1) := by
  induction m with
  | zero => exact ⟨1, by simp [S, Finset.sum_range_succ]; ring⟩
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, S_succ, S_succ]
    obtain ⟨t, ht⟩ := ih
    exact ⟨q * q * t + 1, by rw [ht]; ring⟩

private lemma four_dvd_S_of_mod_four_eq_three (q e : ℕ) (hq : q % 4 = 3) (he : e % 2 = 1) :
    4 ∣ S q e := by
  obtain ⟨m, rfl⟩ : ∃ m, e = 2 * m + 1 := ⟨e / 2, by omega⟩
  have h4 : 4 ∣ q + 1 := ⟨(q + 1) / 4, by omega⟩
  exact dvd_trans h4 (S_odd_dvd q m)

private lemma two_dvd_finset_prod (s : Finset ℕ) (f : ℕ → ℕ)
    (h : 2 ∣ ∏ q ∈ s, f q) : ∃ p ∈ s, 2 ∣ f p := by
  induction s using Finset.induction_on with
  | empty =>
    simp at h
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨p, hp, hdp⟩ := ih h2
      exact ⟨p, Finset.mem_insert_of_mem hp, hdp⟩

private lemma sigma_one_eq_prod_S (n : ℕ) (hn : n ≠ 0) :
    sigma 1 n = ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
  rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun q hq => ?_
  rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]
  rfl

private lemma prod_mod_four_eq_one (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ q ∈ s, f q % 4 = 1) : (∏ q ∈ s, f q) % 4 = 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Nat.mul_mod, hf a (Finset.mem_insert_self a s),
      ih (fun q hq => hf q (Finset.mem_insert_of_mem hq))]

private lemma pow_even_mod_four (q k : ℕ) (hq : q % 2 = 1) : (q ^ (2 * k)) % 4 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases hq4 with h | h <;> simp [sq, Nat.mul_mod, h]

private lemma pow_mod_four_eq_one (q k : ℕ) (hq : q % 4 = 1) : (q ^ k) % 4 = 1 := by
  rw [Nat.pow_mod, hq]
  simp

private lemma euler_odd_perfect_minFac_three :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h n hperf hodd hcard hmin3
  have hn0 : 0 < n := hperf.2
  have hn_ne : n ≠ 0 := hn0.ne'
  have hsum : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn0).mp hperf
  have hsigma : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact hsum
  have hprod : ∏ q ∈ n.primeFactors, S q (n.factorization q) = 2 * n := by
    rw [← sigma_one_eq_prod_S n hn_ne]
    exact hsigma
  have hodd_mod : n % 2 = 1 := Nat.odd_iff.mp hodd
  have h2_dvd_prod : 2 ∣ ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
    rw [hprod]
    exact dvd_mul_right 2 n
  have h4_ndvd_prod : ¬ 4 ∣ ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
    rw [hprod]
    omega
  obtain ⟨p, hp, h2_dvd_p⟩ := two_dvd_finset_prod n.primeFactors (fun q => S q (n.factorization q)) h2_dvd_prod
  have h_other_ndvd : ∀ q ∈ n.primeFactors, q ≠ p → ¬ 2 ∣ S q (n.factorization q) := by
    intro q hq hqp h2_dvd_q
    have hq_erase : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqp, hq⟩
    have h_dvd1 : S q (n.factorization q) ∣ ∏ r ∈ n.primeFactors.erase p, S r (n.factorization r) :=
      Finset.dvd_prod_of_mem _ hq_erase
    have h_mul : ∏ r ∈ n.primeFactors, S r (n.factorization r) =
        S p (n.factorization p) * ∏ r ∈ n.primeFactors.erase p, S r (n.factorization r) :=
      (Finset.mul_prod_erase n.primeFactors (fun r => S r (n.factorization r)) hp).symm
    have h4_dvd : 4 ∣ ∏ r ∈ n.primeFactors, S r (n.factorization r) := by
      rw [h_mul]
      exact dvd_trans (mul_dvd_mul h2_dvd_p h2_dvd_q) (mul_dvd_mul_left _ h_dvd1)
    exact h4_ndvd_prod h4_dvd
  have h_other_even : ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q) := by
    intro q hq hqp
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    have hndvd := h_other_ndvd q hq hqp
    have hpar := S_mod_two q (n.factorization q) hq_odd
    rw [Nat.even_iff]
    omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have h4_ndvd_p : ¬ 4 ∣ S p (n.factorization p) := fun h4 =>
    h4_ndvd_prod (dvd_trans h4 (Finset.dvd_prod_of_mem _ hp))
  have hep_odd : n.factorization p % 2 = 1 := by
    have hpar := S_mod_two p (n.factorization p) hp_odd
    omega
  have hp4 : p % 4 = 1 := by
    have hp_cases : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hp_cases with h1 | h3
    · exact h1
    · exfalso
      exact h4_ndvd_p (four_dvd_S_of_mod_four_eq_three p (n.factorization p) h3 hep_odd)
  have hep4 : n.factorization p % 4 = 1 := by
    have hSp4 := S_mod_four_of_mod_four_eq_one p (n.factorization p) hp4
    omega
  have h3_dvd : 3 ∣ n := hmin3 ▸ Nat.minFac_dvd n
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3_dvd, hn_ne⟩
  have h3_ne_p : (3 : ℕ) ≠ p := by omega
  have heven3 : Even (n.factorization 3) := h_other_even 3 h3_mem h3_ne_p
  have hpos3 : 0 < n.factorization 3 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn_ne h3_dvd
  have h2le3 : 2 ≤ n.factorization 3 := by
    obtain ⟨k, hk⟩ := heven3
    omega
  have h9_dvd : 9 ∣ n := by
    have hpow : 3 ^ 2 ∣ 3 ^ n.factorization 3 := Nat.pow_dvd_pow 3 h2le3
    exact dvd_trans hpow (Nat.ordProj_dvd n 3)
  have hn4 : n % 4 = 1 := by
    have hfac : n = ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      nth_rw 1 [← Nat.prod_factorization_pow_eq_self hn_ne]
      rw [Nat.prod_factorization_eq_prod_primeFactors]
    rw [hfac]
    refine prod_mod_four_eq_one n.primeFactors (fun q => q ^ n.factorization q) fun q hq => ?_
    by_cases hqp : q = p
    · subst hqp
      exact pow_mod_four_eq_one q (n.factorization q) hp4
    · obtain ⟨k, hk⟩ := h_other_even q hq hqp
      rw [show n.factorization q = 2 * k by omega]
      have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
      exact pow_even_mod_four q k hq_odd
  have hn36 : n % 36 = 9 := by omega
  exact h n hn0 hsum hn36 hcard hmin3 heven3 h2le3 ⟨p, hp, hp4, hep4, h_other_even⟩

end OMA.OddPerfectEuler

theorem OMA.solution :
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1.H1 :=
  OMA.OddPerfectEuler.euler_odd_perfect_minFac_three
