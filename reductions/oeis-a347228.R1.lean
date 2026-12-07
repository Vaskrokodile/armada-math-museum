import OMAStatements.S_oeis_a347228
import Mathlib

/-!
# Nonvanishing of the Dirichlet inverse of gcd(σ, ψ)

A prime occurring once in the index contributes a factor −(p+1). At a prime
power the inverse has an explicit nonzero value. After eliminating those cases,
two distinct primes give an exponent rectangle with prescribed boundary values.
For three or more primes it suffices to check the signed proper-divisor
expansion at depth floor(log₂ n) on powerful indices.

Source: OEIS A347228 (https://oeis.org/A347228).
-/

namespace OMA.R_oeis_a347228_R1
open OMA.S_oeis_a347228

/-- Nonvanishing inside a two-prime exponent rectangle with explicit boundary values. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ x : ℕ → ℕ → ℤ,
    x 0 0 = 1 →
    (∀ k, x (k+2) 0 = ((p+1:ℤ)^2-1)*(-(p+1:ℤ))^k) →
    (∀ k, x 0 (k+2) = ((q+1:ℤ)^2-1)*(-(q+1:ℤ))^k) →
    (∀ k, x 1 k = -(p+1:ℤ)*x 0 k) →
    (∀ k, x k 1 = -(q+1:ℤ)*x k 0) →
    (∀ i j : ℕ, 2 ≤ i → 2 ≤ j →
      ∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1),
        (a344695 (p^(i-r)*q^(j-s)):ℤ)*x r s = 0) →
    ∀ i j : ℕ, 2 ≤ i → 2 ≤ j → x i j ≠ 0

/-- The finite alternating divisor expansion for a powerful integer with at least three prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → 3 ≤ n.primeFactors.card →
    (∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) →
    let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
      (fun _ prev d => if d = 1 then 1 else
        -(∑ b ∈ d.properDivisors, (a344695 (d/b):ℤ)*prev b))
    v (Nat.log 2 n) n ≠ 0

private lemma Fone : a344695 1 = 1 := by simp [a344695,sigma,psi]
private lemma sigPrime (p : ℕ) (hp : p.Prime) : sigma p = p+1 := by
  rw [sigma,hp.divisors]
  simp [hp.ne_one.symm,add_comm]
private lemma psiPrimeMul (p n : ℕ) (hp : p.Prime) (hn : ¬p ∣ n) : psi (p*n) = (p+1)*psi n := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
  have hnp : p ∉ n.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  unfold psi
  rw [Nat.primeFactors_mul hp.ne_zero hn0,hp.primeFactors,Finset.singleton_union,Finset.prod_insert hnp,
    Nat.factorization_mul hp.ne_zero hn0]
  simp only [Finsupp.add_apply,hp.factorization_self,Nat.factorization_eq_zero_of_not_dvd hn,add_zero,
    Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hne : p≠q := by rintro rfl; exact hnp hq
  simp [hp.factorization,Finsupp.single_eq_of_ne hne.symm]

private lemma input_fresh (p n : ℕ) (hp : p.Prime) (hn : ¬p ∣ n) :
    a344695 (p*n) = (p+1)*a344695 n := by
  have hσ : sigma (p*n) = (p+1)*sigma n := by
    rw [←sigPrime p hp]
    exact (hp.coprime_iff_not_dvd.mpr hn).sum_divisors_mul
  rw [a344695, hσ, psiPrimeMul p n hp hn,Nat.gcd_mul_left]
  rfl

private lemma sum_fresh (p n : ℕ) (hp : p.Prime) (hn : ¬p ∣ n) (v : ℕ → ℤ) :
    ∑ d ∈ (p*n).divisors, v d = ∑ d ∈ n.divisors, (v d + v (p*d)) := by
  rw [(hp.coprime_iff_not_dvd.mpr hn).divisors_mul,Finset.sum_map]
  change ∑ i ∈ (p.divisors ×ˢ n.divisors).attach, v (i.val.1*i.val.2) = _
  rw [Finset.sum_attach (p.divisors ×ˢ n.divisors) (fun i => v (i.1*i.2)),
    Finset.sum_product,hp.divisors, Finset.sum_add_distrib]
  simp [hp.ne_one.symm,add_comm]

theorem inverse_fresh (a : ℕ → ℤ) (ha : IsDirichletInv a) (p : ℕ) (hp : p.Prime)
    (n : ℕ) (hn : ¬p ∣ n) : a (p*n) = -(p+1:ℤ)*a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn0 : n ≠ 0 := by rintro rfl; exact hn (dvd_zero p)
    have h0 := ha.2 (p*n) (by nlinarith [hp.two_le,Nat.pos_of_ne_zero hn0])
    rw [sum_fresh p n hp hn] at h0
    have ev (d : ℕ) (hd : d ∈ n.divisors) :
        (a344695 (p*n/d):ℤ)*a d + (a344695 (p*n/(p*d)):ℤ)*a (p*d) =
        (a344695 (n/d):ℤ)*(a (p*d)+(p+1:ℤ)*a d) := by
      have hdn := Nat.dvd_of_mem_divisors hd
      have hq : ¬p ∣ n/d := fun h => hn (h.trans (Nat.div_dvd_of_dvd hdn))
      rw [Nat.mul_div_assoc _ hdn, Nat.mul_div_mul_left _ _ hp.pos,input_fresh p _ hp hq]
      push_cast; ring
    rw [Finset.sum_congr rfl ev, ←Nat.cons_self_properDivisors hn0,Finset.sum_cons] at h0
    have hz : (∑ d ∈ n.properDivisors, (a344695 (n/d):ℤ)*(a (p*d)+(p+1:ℤ)*a d)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      have hdn := Nat.mem_properDivisors.mp hd
      rw [ih d hdn.2 (fun h => hn (h.trans hdn.1))]
      ring
    rw [hz,Nat.div_self (by omega),Fone] at h0
    push_cast at h0; linarith

theorem onlyPowerful (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (h : ∀ n : ℕ, 1 ≤ n → (∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) → a n ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) : a n ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hall : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n
    · exact h n hn hall
    push Not at hall
    obtain ⟨p, hp, ⟨m,rfl⟩, h2⟩ := hall
    have hm : m ≠ 0 := by rintro rfl; simp at hn
    have hf : ¬p ∣ m := by
      intro hd
      exact h2 (by simpa [pow_two] using Nat.mul_dvd_mul_left p hd)
    have hlt : m < p*m := by nlinarith [hp.two_le, Nat.pos_of_ne_zero hm]
    rw [inverse_fresh a ha p hp m hf]
    exact mul_ne_zero (neg_ne_zero.mpr (by positivity)) (ih m hlt (by omega))

private lemma sigStep (p k : ℕ) (hp : p.Prime) :
    sigma (p^(k+1)) = 1 + p * sigma (p^k) := by
  simp only [sigma,Nat.sum_divisors_prime_pow hp]
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp [pow_succ,mul_comm,add_comm]

private lemma powerInputGcd (p k : ℕ) (hp : p.Prime) :
    a344695 (p^k) = (sigma (p^k)).gcd (p+1) := by
  cases k with
  | zero => simp [a344695,sigma,psi]
  | succ k =>
    have h : p.Coprime (sigma (p^(k+1))) := by
      rw [Nat.coprime_comm, Nat.Coprime, sigStep p k hp, Nat.gcd_add_mul_left_left]
      simp
    simp only [a344695,psi,Nat.primeFactors_prime_pow (by omega : k+1 ≠ 0) hp,
      Finset.prod_singleton, Nat.factorization_pow_self hp,Nat.add_sub_cancel]
    exact Nat.Coprime.gcd_mul_left_cancel_right _ (h.pow_left k)

private lemma inputPeriodic (p k : ℕ) (hp : p.Prime) :
    a344695 (p^(k+2)) = a344695 (p^k) := by
  rw [powerInputGcd p (k+2) hp,powerInputGcd p k hp,sigStep p (k+1) hp,sigStep p k hp]
  have ht : 1 + p * (1+p*sigma (p^k)) = (p+1) + p^2 * sigma (p^k) := by ring
  rw [ht,add_comm,Nat.gcd_add_self_left]
  exact Nat.Coprime.gcd_mul_left_cancel _ ((show p.Coprime (p+1) by simp).pow_left 2)

private lemma convolutionAt (a : ℕ → ℤ) (ha : IsDirichletInv a) (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    ∑ j ∈ Finset.range (k+1), (a344695 (p^(k-j)):ℤ)*a (p^j) = 0 := by
  have hn : 2 ≤ p^k := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ]
    nlinarith [hp.two_le, show 0 < p^l from pow_pos hp.pos _]
  have h := ha.2 _ hn
  rw [Nat.sum_divisors_prime_pow hp] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.pow_div (by simpa using Finset.mem_range.mp hj : j ≤ k) hp.pos]

private lemma breakSum (a : ℕ → ℤ) (ha : IsDirichletInv a) (p k : ℕ) (hp : p.Prime) :
    (∑ j ∈ Finset.range (k+1), (a344695 (p^(k-j)):ℤ)*a (p^j)) +
        (p+1:ℤ)*a (p^(k+1)) + a (p^(k+2)) = 0 := by
  have h := convolutionAt a ha p (k+2) hp (by omega)
  rw [Finset.sum_range_succ,Finset.sum_range_succ] at h
  have e : ∀ j ∈ Finset.range (k+1), (a344695 (p^(k+2-j)):ℤ)*a (p^j) =
      (a344695 (p^(k-j)):ℤ)*a (p^j) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [show k+2-j=k-j+2 by omega,inputPeriodic p (k-j) hp]
  have fp : a344695 p = p+1 := by
    simpa [Fone] using input_fresh p 1 hp hp.not_dvd_one
  rw [Finset.sum_congr rfl e] at h
  simpa [show k+2-(k+1)=1 by omega,fp,Fone] using h

theorem inversePrimePower (a : ℕ → ℤ) (ha : IsDirichletInv a) (p k : ℕ) (hp : p.Prime) :
    a (p^(k+2)) = ((p+1:ℤ)^2-1) * (-(p+1:ℤ))^k := by
  induction k with
  | zero =>
    have h := breakSum a ha p 0 hp
    have hb := inverse_fresh a ha p hp 1 hp.not_dvd_one
    simp [ha.1] at hb
    simp [ha.1,Fone,hb] at h
    simp only [zero_add,pow_zero,mul_one]
    linarith
  | succ k ih =>
    have h := breakSum a ha p (k+1) hp
    rw [convolutionAt a ha p (k+1) hp (by omega),zero_add] at h
    change (p+1:ℤ) * a (p^(k+2)) + a (p^(k+3)) = 0 at h
    rw [ih] at h
    rw [pow_succ (-(p+1:ℤ))]
    linear_combination h

private theorem rectSum (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (v : ℕ → ℤ) :
    (∑ d ∈ (p^i*q^j).divisors, v d) =
      ∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1), v (p^r*q^s) := by
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow i j
  rw [hc.divisors_mul,Finset.sum_map]
  change (∑ t ∈ ((p^i).divisors ×ˢ (q^j).divisors).attach, v (t.val.1*t.val.2)) = _
  rw [Finset.sum_attach ((p^i).divisors ×ˢ (q^j).divisors) (fun t => v (t.1*t.2)),Finset.sum_product,Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro r hr
  exact Nat.sum_divisors_prime_pow hq

private theorem rectConvolution (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (i j : ℕ) (hi : 2 ≤ i) :
    ∑ r ∈ Finset.range (i+1), ∑ s ∈ Finset.range (j+1),
      (a344695 (p^(i-r)*q^(j-s)):ℤ)*a (p^r*q^s) = 0 := by
  have hpow : p ≤ p^i := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ i by omega)
  have hn : 2 ≤ p^i*q^j := by nlinarith [hp.two_le,show 0 < q^j from pow_pos hq.pos _]
  have h := ha.2 _ hn
  rw [rectSum p q i j hp hq hne] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro r hr
  apply Finset.sum_congr rfl
  intro s hs
  have hr' := Finset.mem_range.mp hr
  have hs' := Finset.mem_range.mp hs
  have fac : p^i*q^j = (p^(i-r)*q^(j-s))*(p^r*q^s) := by
    rw [mul_mul_mul_comm,←pow_add,←pow_add]
    congr 2 <;> omega
  rw [fac,Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _))]

private theorem manyPrimes (h : H2) (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (n : ℕ) (hn : 1 ≤ n) (hcard : 3 ≤ n.primeFactors.card)
    (hpow : ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n) : a n ≠ 0 := by
  let v : ℕ → ℕ → ℤ := Nat.rec (fun d => if d = 1 then 1 else 0)
    (fun _ prev d => if d = 1 then 1 else
      -(∑ b ∈ d.properDivisors, (a344695 (d/b):ℤ)*prev b))
  have hv : ∀ k d, 0 < d → d < 2^(k+1) → v k d = a d := by
    intro k
    induction k with
    | zero =>
      intro d hd hbound
      have : d=1 := by norm_num at hbound; omega
      subst d; simp [v,ha.1]
    | succ k ih =>
      intro d hd hbound
      by_cases hone : d=1
      · subst d; simp [v,ha.1]
      change (if d=1 then 1 else -_) = a d
      rw [if_neg hone]
      have hconv := ha.2 d (by omega)
      rw [← Nat.cons_self_properDivisors hd.ne',Finset.sum_cons,Nat.div_self hd,Fone] at hconv
      have e : ∀ b ∈ d.properDivisors, (a344695 (d/b):ℤ)*v k b = (a344695 (d/b):ℤ)*a b := by
        intro b hb
        have hbpos := Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨(Nat.mem_properDivisors.mp hb).1,hd.ne'⟩)
        obtain ⟨c,hc⟩ := (Nat.mem_properDivisors.mp hb).1
        have hlt := (Nat.mem_properDivisors.mp hb).2
        have hc2 : 2 ≤ c := by by_contra! hsmall; interval_cases c <;> simp_all
        have hle : 2*b ≤ d := by nlinarith
        rw [pow_succ 2 (k+1)] at hbound
        rw [ih b hbpos (by omega)]
      rw [Finset.sum_congr rfl e]
      push_cast at hconv; linarith
  have hh : v (Nat.log 2 n) n ≠ 0 := h n hn hcard hpow
  rwa [hv _ _ hn (Nat.lt_pow_succ_log_self (by decide) n)] at hh

private lemma twoPrimes (h : H1) (a : ℕ → ℤ) (ha : IsDirichletInv a)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p≠q) (i j : ℕ)
    (hi : 2 ≤ i) (hj : 2 ≤ j) : a (p^i*q^j) ≠ 0 := by
  apply h p q hp hq hne (fun r s => a (p^r*q^s)) _ _ _ _ _ _ i j hi hj
  · simpa using ha.1
  · intro k; simpa using inversePrimePower a ha p k hp
  · intro k; simpa using inversePrimePower a ha q k hq
  · intro k
    have hc := ((Nat.coprime_primes hp hq).mpr hne).pow_right k
    simpa using inverse_fresh a ha p hp (q^k) (hp.coprime_iff_not_dvd.mp hc)
  · intro k
    have hc := ((Nat.coprime_primes hp hq).mpr hne).symm.pow_right k
    simpa [mul_comm q] using inverse_fresh a ha q hq (p^k) (hq.coprime_iff_not_dvd.mp hc)
  · intro u v hu _
    exact rectConvolution a ha p q hp hq hne u v hu

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347228.main := by
  intro htwo hmany a ha
  apply onlyPowerful a ha
  intro n hn hpow
  have hn0 : n≠0 := by omega
  have eqn := Nat.prod_primeFactors_pow_factorization hn0
  have ex (p : ℕ) (hm : p ∈ n.primeFactors) : 2 ≤ n.factorization p :=
    ((Nat.prime_of_mem_primeFactors hm).pow_dvd_iff_le_factorization hn0).mp
      (hpow p (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm))
  by_cases hmany' : 3 ≤ n.primeFactors.card
  · exact manyPrimes hmany a ha n hn hmany' hpow
  interval_cases heq : n.primeFactors.card
  · rw [Finset.card_eq_zero.mp heq] at eqn; simp at eqn
    simp [eqn, ha.1]
  · obtain ⟨p,hs⟩ := Finset.card_eq_one.mp heq
    have hm : p ∈ n.primeFactors := by simp [hs]
    have hp := Nat.prime_of_mem_primeFactors hm
    have he := ex p hm
    rw [hs,Finset.prod_singleton] at eqn
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le he
    rw [eqn,hk,add_comm 2 k,inversePrimePower a ha p k hp]
    apply mul_ne_zero
    · have : (2:ℤ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith
    · exact pow_ne_zero _ (neg_ne_zero.mpr (by positivity))
  · obtain ⟨p,q,hne,hs⟩ := Finset.card_eq_two.mp heq
    have hm : p ∈ n.primeFactors := by simp [hs]
    have hq : q ∈ n.primeFactors := by simp [hs]
    rw [hs,Finset.prod_pair hne] at eqn
    rw [eqn]
    exact twoPrimes htwo a ha p q (Nat.prime_of_mem_primeFactors hm)
      (Nat.prime_of_mem_primeFactors hq) hne _ _ (ex p hm) (ex q hq)

end OMA.R_oeis_a347228_R1
