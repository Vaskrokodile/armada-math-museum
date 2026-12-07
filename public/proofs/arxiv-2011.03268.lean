import OMAStatements.S_arxiv_2011_03268
import Mathlib

namespace OMA.Arxiv201103268Proof

open OMA.S_arxiv_2011_03268

private lemma geom_sum_mul_pred (p m : ℕ) (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range m, p ^ i) * (p - 1) = p ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpm : 1 ≤ p ^ m := Nat.one_le_pow m p hp
    have hpmp : 1 ≤ p ^ m * p := by rw [← pow_succ]; exact Nat.one_le_pow (m + 1) p hp
    have hle : p ^ m ≤ p ^ m * p := Nat.le_mul_of_pos_right _ hp
    rw [pow_succ]
    zify [hp, hpm, hpmp, hle]
    ring

private lemma geom_sum_mul_split (p r m : ℕ) :
    ∑ i ∈ Finset.range (r * m), p ^ i =
      (∑ j ∈ Finset.range m, (p ^ r) ^ j) * (∑ i ∈ Finset.range r, p ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, add_mul]
    congr 1
    calc
      ∑ x ∈ Finset.range r, p ^ (r * m + x)
        = ∑ x ∈ Finset.range r, (p ^ r) ^ m * p ^ x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [pow_add, pow_mul]
      _ = (p ^ r) ^ m * ∑ x ∈ Finset.range r, p ^ x := by rw [← Finset.mul_sum]

private lemma geom_sum_modEq_card (p r n : ℕ) (hp : p ≡ 1 [MOD r]) :
    (∑ i ∈ Finset.range n, p ^ i) ≡ n [MOD r] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hpow : p ^ n ≡ 1 [MOD r] := by simpa using hp.pow n
    exact ih.add hpow

private lemma prime_pow_dvd_geom_sum {r : ℕ} (hr : r.Prime) :
    ∀ e p m : ℕ, p ≡ 1 [MOD r] → r ^ e ∣ m → r ^ e ∣ ∑ i ∈ Finset.range m, p ^ i := by
  intro e
  induction e with
  | zero => intro _ _ _ _; simp
  | succ e ih =>
    intro p m hp1 hdiv
    rcases hdiv with ⟨t, rfl⟩
    have hm : r ^ (e + 1) * t = r * (r ^ e * t) := by ring
    rw [hm, geom_sum_mul_split]
    have hd1 : r ^ e ∣ ∑ j ∈ Finset.range (r ^ e * t), (p ^ r) ^ j := by
      refine ih (p ^ r) (r ^ e * t) ?_ (dvd_mul_right _ _)
      simpa using hp1.pow r
    have hd2 : r ∣ ∑ i ∈ Finset.range r, p ^ i := by
      have hmod := geom_sum_modEq_card p r r hp1
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod)
    rw [pow_succ]
    exact mul_dvd_mul hd1 hd2

end OMA.Arxiv201103268Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q hp hcop hq1 hqN hqp d N' q' hd hN hq' k _
  have hNpos : 0 < N := by omega
  have hdN : d ∣ N := hd ▸ Nat.gcd_dvd_left N (q - 1)
  have hdq : d ∣ q - 1 := hd ▸ Nat.gcd_dvd_right N (q - 1)
  have hp1 : 1 ≤ p := hp.one_lt.le
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro r e hr hre
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have hrN : r ∣ N := dvd_trans (dvd_pow_self r he.ne') hre
  have hqr : q ≡ p [MOD r] := hqp.of_dvd hrN
  by_cases hrd : r ∣ d
  · have hrq : r ∣ q - 1 := dvd_trans hrd hdq
    have hqmod : q ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' hq1).2 hrq).symm
    have hpmod : p ≡ 1 [MOD r] := hqr.symm.trans hqmod
    have hdvd : r ^ (e + 1) ∣ N * d ^ (k + 1) := by
      have h1 : r ^ (e + 1) = r ^ e * r := pow_succ r e
      have h2 : r ∣ d ^ (k + 1) := dvd_trans hrd (dvd_pow_self d (Nat.succ_ne_zero k))
      rw [h1]
      exact mul_dvd_mul hre h2
    have htot : Nat.totient (r ^ (e + 1)) ∣ Nat.totient (N * d ^ (k + 1)) :=
      Nat.totient_dvd_of_dvd hdvd
    rw [Nat.totient_prime_pow_succ hr e] at htot
    have hre_tot : r ^ e ∣ Nat.totient (N * d ^ (k + 1)) :=
      dvd_trans (dvd_mul_right _ _) htot
    exact OMA.Arxiv201103268Proof.prime_pow_dvd_geom_sum hr e p _ hpmod hre_tot
  · have hnrq : ¬ r ∣ q - 1 := fun h => hrd (hd ▸ Nat.dvd_gcd hrN h)
    have hnrp : ¬ r ∣ p - 1 := by
      intro h
      have hpmod : p ≡ 1 [MOD r] := ((Nat.modEq_iff_dvd' hp1).2 h).symm
      have hqmod : q ≡ 1 [MOD r] := hqr.trans hpmod
      exact hnrq ((Nat.modEq_iff_dvd' hq1).1 hqmod.symm)
    have hcop_re : Nat.Coprime (r ^ e) (p - 1) :=
      (hr.coprime_iff_not_dvd.2 hnrp).pow_left e
    have hre_prod : r ^ e ∣ N * d ^ (k + 1) := dvd_trans hre (dvd_mul_right _ _)
    have htot : Nat.totient (r ^ e) ∣ Nat.totient (N * d ^ (k + 1)) :=
      Nat.totient_dvd_of_dvd hre_prod
    have hcop_p_re : Nat.Coprime p (r ^ e) := hcop.coprime_dvd_right hre
    have heuler : p ^ Nat.totient (r ^ e) ≡ 1 [MOD r ^ e] := Nat.ModEq.pow_totient hcop_p_re
    rcases htot with ⟨u, hu⟩
    have hfpow : p ^ Nat.totient (N * d ^ (k + 1)) ≡ 1 [MOD r ^ e] := by
      rw [hu, pow_mul]
      simpa using heuler.pow u
    have h1pow : 1 ≤ p ^ Nat.totient (N * d ^ (k + 1)) := Nat.one_le_pow _ _ hp1
    have hdvd_sub : r ^ e ∣ p ^ Nat.totient (N * d ^ (k + 1)) - 1 :=
      (Nat.modEq_iff_dvd' h1pow).1 hfpow.symm
    rw [← OMA.Arxiv201103268Proof.geom_sum_mul_pred p _ hp1] at hdvd_sub
    exact hcop_re.dvd_of_dvd_mul_right hdvd_sub
