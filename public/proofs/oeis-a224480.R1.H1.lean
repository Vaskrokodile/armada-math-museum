import OMAReductions.R_oeis_a224480_R1

namespace OeisA224480R1H1

open Polynomial

/-! ### Part 1: Rabin's Irreducibility Criterion over `ZMod q` -/

private lemma pow_sub_one_dvd_pow_mul_sub_one (q d k : ℕ) :
    q ^ d - 1 ∣ q ^ (d * k) - 1 := by
  cases q with
  | zero =>
    cases d with
    | zero => simp
    | succ d =>
      cases k with
      | zero => simp
      | succ k => simp [Nat.zero_pow (Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos k))]
  | succ q =>
    have hq1 : 1 ≤ q + 1 := by omega
    have h1 : 1 ≤ (q + 1) ^ d := Nat.one_le_pow _ _ hq1
    have h2 : 1 ≤ (q + 1) ^ (d * k) := Nat.one_le_pow _ _ hq1
    have hZ : (((q + 1) ^ d - 1 : ℕ) : ℤ) ∣ (((q + 1) ^ (d * k) - 1 : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
      clear h1 h2
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add]
        have hrew : ((q + 1 : ℕ) : ℤ) ^ (d * k) * ((q + 1 : ℕ) : ℤ) ^ d - 1 =
            (((q + 1 : ℕ) : ℤ) ^ (d * k) - 1) * ((q + 1 : ℕ) : ℤ) ^ d + (((q + 1 : ℕ) : ℤ) ^ d - 1) := by ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
    exact Int.natCast_dvd_natCast.mp hZ

private lemma dvd_of_pow_sub_one_dvd {q d n : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (hdvd : q ^ d - 1 ∣ q ^ n - 1) : d ∣ n := by
  have hq1 : 1 ≤ q := by omega
  have hqd_gt1 : 1 < q ^ d := by
    have : q ≤ q ^ d := Nat.le_self_pow (by omega) q
    omega
  rw [Nat.dvd_iff_mod_eq_zero]
  by_contra hm
  let k := n / d
  let m := n % d
  have hm_lt : m < d := Nat.mod_lt n (by omega)
  have hn_eq : n = d * k + m := (Nat.div_add_mod n d).symm
  have hqm1 : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq1
  have hqdk1 : 1 ≤ q ^ (d * k) := Nat.one_le_pow _ _ hq1
  have hqn1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq1
  have hdvd_k : (((q ^ d - 1 : ℕ) : ℤ)) ∣ (((q ^ (d * k) - 1 : ℕ) : ℤ)) :=
    Int.natCast_dvd_natCast.mpr (pow_sub_one_dvd_pow_mul_sub_one q d k)
  have hdvd_n : (((q ^ d - 1 : ℕ) : ℤ)) ∣ (((q ^ n - 1 : ℕ) : ℤ)) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have hdecomp : ((q ^ n - 1 : ℕ) : ℤ) =
      (q : ℤ) ^ m * ((q ^ (d * k) - 1 : ℕ) : ℤ) + ((q ^ m - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hqn1, Nat.cast_sub hqdk1, Nat.cast_sub hqm1]
    push_cast
    rw [hn_eq, pow_add]
    ring
  have hdvd_mZ : (((q ^ d - 1 : ℕ) : ℤ)) ∣ (((q ^ m - 1 : ℕ) : ℤ)) := by
    have hsub := dvd_sub hdvd_n (dvd_mul_of_dvd_right hdvd_k ((q : ℤ) ^ m))
    rwa [hdecomp, add_sub_cancel_left] at hsub
  have hdvd_m : q ^ d - 1 ∣ q ^ m - 1 := Int.natCast_dvd_natCast.mp hdvd_mZ
  have hqm_lt : q ^ m < q ^ d := Nat.pow_lt_pow_right hq hm_lt
  have hqm_pos : 0 < q ^ m - 1 := by
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have : q ≤ q ^ m := Nat.le_self_pow (by omega) q
    omega
  have hle := Nat.le_of_dvd hqm_pos hdvd_m
  omega

private lemma rabin_irreducible (q : ℕ) [hq : Fact q.Prime] (f : (ZMod q)[X])
    (hmonic : f.Monic) (hdeg : 1 ≤ f.natDegree)
    (hfull : f ∣ X ^ (q ^ f.natDegree) - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ f.natDegree →
      IsCoprime f (X ^ (q ^ (f.natDegree / r)) - X)) :
    Irreducible f := by
  set n := f.natDegree
  have hq_ge2 : 2 ≤ q := hq.out.two_le
  have hnu : ¬ IsUnit f := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff]
  refine ⟨hnu, fun a b hab => ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hau, hbu⟩
  have hf0 : f ≠ 0 := hmonic.ne_zero
  have ha0 : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hf0 hab
  have hb0 : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hf0 hab
  obtain ⟨g, hg_irr, hga⟩ := WfDvdMonoid.exists_irreducible_factor hau ha0
  have hgf : g ∣ f := dvd_trans hga ⟨b, hab⟩
  have hdeg_add : f.natDegree = a.natDegree + b.natDegree := by
    rw [hab, Polynomial.natDegree_mul ha0 hb0]
  have hb_deg : 1 ≤ b.natDegree := by
    by_contra hb0_lt
    have hb_eq0 : b.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero] at hb_eq0
    exact hbu (Polynomial.isUnit_iff_degree_eq_zero.mpr (le_antisymm hb_eq0 (Polynomial.zero_le_degree_iff.mpr hb0)))
  have ha_lt : a.natDegree < n := by omega
  have hg_le : g.natDegree ≤ a.natDegree := Polynomial.natDegree_le_of_dvd hga ha0
  have hg_deg_pos : 1 ≤ g.natDegree := by
    by_contra hg0_lt
    have hg_eq0 : g.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero] at hg_eq0
    exact hg_irr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr (le_antisymm hg_eq0 (Polynomial.zero_le_degree_iff.mpr hg_irr.ne_zero)))
  set d := g.natDegree
  have hd_lt : d < n := by omega
  have hg_fact : Fact (Irreducible g) := ⟨hg_irr⟩
  let α : AdjoinRoot g := AdjoinRoot.root g
  have hchar : CharP (AdjoinRoot g) q :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod q) (AdjoinRoot g))) q
  have hfinrank : Module.finrank (ZMod q) (AdjoinRoot g) = d := by
    exact ((AdjoinRoot.powerBasis hg_irr.ne_zero).finrank).trans (AdjoinRoot.powerBasis_dim hg_irr.ne_zero)
  have hmodfin : Module.Finite (ZMod q) (AdjoinRoot g) := (AdjoinRoot.powerBasis hg_irr.ne_zero).finite
  have hfin : Finite (AdjoinRoot g) := Module.finite_of_finite (ZMod q)
  let hft : Fintype (AdjoinRoot g) := Fintype.ofFinite (AdjoinRoot g)
  have hcard : Fintype.card (AdjoinRoot g) = q ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod q), ZMod.card, hfinrank]
  have hg_dvd_full : g ∣ X ^ (q ^ n) - X := dvd_trans hgf hfull
  have hα_pow_n : α ^ (q ^ n) = α := by
    have hmk : AdjoinRoot.mk g (X ^ (q ^ n) - X) = 0 := AdjoinRoot.mk_eq_zero.mpr hg_dvd_full
    rw [← AdjoinRoot.aeval_eq] at hmk
    simpa [α, sub_eq_zero] using hmk
  have hforall_pow_n : ∀ x : AdjoinRoot g, x ^ (q ^ n) = x := by
    intro x
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      rw [← AdjoinRoot.aeval_eq]
      induction p using Polynomial.induction_on with
      | C c =>
        simp only [Polynomial.aeval_C, ← map_pow]
        congr 1
        clear hα_pow_n
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [map_add]
        rw [add_pow_char_pow, ih₁, ih₂]
      | monomial k c _ =>
        simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow]
        congr 1
        · rw [← map_pow]
          congr 1
          clear hα_pow_n
          induction n with
          | zero => simp
          | succ m ihm => rw [pow_succ, pow_mul, ihm, ZMod.pow_card]
        · rw [← pow_mul, mul_comm (k + 1) (q ^ n), pow_mul, hα_pow_n]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := (AdjoinRoot g)ˣ)
  have hord : orderOf ζ = q ^ d - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hζ, Nat.card_units, Nat.card_eq_fintype_card, hcard]
  have hqn_pos : 1 ≤ q ^ n := Nat.one_le_pow _ _ hq.out.pos
  have hζ_pow : ζ ^ (q ^ n - 1) = 1 := by
    apply Units.ext
    have h1 : ((ζ : AdjoinRoot g)) ^ (q ^ n) = ζ := hforall_pow_n ζ
    rw [← Nat.sub_add_cancel hqn_pos, pow_succ] at h1
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact mul_right_cancel₀ ζ.ne_zero (by simpa [one_mul] using h1)
  have hdvd_pow : q ^ d - 1 ∣ q ^ n - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hζ_pow
  have hd_dvd_n : d ∣ n := dvd_of_pow_sub_one_dvd hq_ge2 hg_deg_pos hdvd_pow
  obtain ⟨m, hm_eq⟩ := hd_dvd_n
  have hm_gt1 : 1 < m := by
    rcases Nat.lt_trichotomy m 1 with hm0 | rfl | hm1
    · have : m = 0 := by omega
      subst this; simp at hm_eq; omega
    · simp at hm_eq; omega
    · exact hm1
  let r := m.minFac
  have hr_prime : r.Prime := Nat.minFac_prime (by omega)
  have hr_dvd_m : r ∣ m := Nat.minFac_dvd m
  have hr_dvd_n : r ∣ n := dvd_trans hr_dvd_m ⟨d, by rw [hm_eq, mul_comm]⟩
  obtain ⟨k, hk_eq⟩ := hr_dvd_m
  have hnr_eq : n / r = d * k := by
    rw [hm_eq, hk_eq, show d * (r * k) = r * (d * k) by ring]
    exact Nat.mul_div_right _ hr_prime.pos
  have hd_dvd_nr : d ∣ n / r := ⟨k, hnr_eq⟩
  have hpow_dvd : q ^ d - 1 ∣ q ^ (n / r) - 1 := by
    rw [hnr_eq]
    exact pow_sub_one_dvd_pow_mul_sub_one q d k
  have hα_pow_d : α ^ (q ^ d) = α := by
    have := FiniteField.pow_card α
    rwa [hcard] at this
  have hα_pow_nr : α ^ (q ^ (n / r)) = α := by
    by_cases hα0 : α = 0
    · rw [hα0, zero_pow (Nat.ne_zero_of_lt (Nat.one_le_pow _ _ hq.out.pos))]
    · have hqd_pos : 1 ≤ q ^ d := Nat.one_le_pow _ _ hq.out.pos
      have hqnr_pos : 1 ≤ q ^ (n / r) := Nat.one_le_pow _ _ hq.out.pos
      have hα_sub1 : α ^ (q ^ d - 1) = 1 := by
        apply mul_right_cancel₀ hα0
        rw [← pow_succ, Nat.sub_add_cancel hqd_pos, one_mul]
        exact hα_pow_d
      obtain ⟨t, ht⟩ := hpow_dvd
      rw [← Nat.sub_add_cancel hqnr_pos, pow_succ, ht, pow_mul, hα_sub1, one_pow, one_mul]
  have hg_dvd_nr : g ∣ X ^ (q ^ (n / r)) - X := by
    rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
    simp [α, hα_pow_nr]
  have hunit_g : IsUnit g := (hcop r hr_prime hr_dvd_n).isUnit_of_dvd' hgf hg_dvd_nr
  exact hg_irr.not_isUnit hunit_g

/-! ### Part 2: Fast Primality & First 100 Primes -/

private def p100Chunk0 : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
private def p100Chunk1 : List Nat := [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]
private def p100Chunk2 : List Nat := [233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379]
private def p100Chunk3 : List Nat := [383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

private def primes100 : List Nat :=
  [p100Chunk0, p100Chunk1, p100Chunk2, p100Chunk3].flatten

private def noOddDivFrom (n : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if n < d * d then true
    else (n % d != 0) && noOddDivFrom n fuel (d + 2)

private def isPrimeFast (n : Nat) : Bool :=
  if n == 2 then true
  else 2 < n && (n % 2 != 0) && noOddDivFrom n 30 3

private lemma noOddDivFrom_iff (n fuel d : Nat) (hd : d % 2 = 1) :
    noOddDivFrom n fuel d = true ↔
      ∀ m, d ≤ m → m < d + 2 * fuel → m * m ≤ n → m % 2 = 1 → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [noOddDivFrom, true_iff]
    intro m hm1 hm2
    omega
  | succ fuel ih =>
    simp only [noOddDivFrom]
    split_ifs with h1
    · simp only [true_iff]
      intro m hm1 _ hm3 _ _
      have : d * d ≤ m * m := Nat.mul_le_mul hm1 hm1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero, ih (d + 2) (by omega)]
      constructor
      · intro ⟨hnd, hrest⟩ m hm1 hm2 hm3 hm4 hm5
        rcases eq_or_lt_of_le hm1 with rfl | hlt
        · exact hnd hm5
        · exact hrest m (by omega) (by omega) hm3 hm4 hm5
      · intro h
        refine ⟨h d le_rfl (by omega) (by omega) hd, ?_⟩
        intro m hm1 hm2 hm3 hm4 hm5
        exact h m (by omega) (by omega) hm3 hm4 hm5

private lemma isPrimeFast_iff (n : Nat) (hn : n < 3600) :
    isPrimeFast n = true ↔ Nat.Prime n := by
  simp only [isPrimeFast]
  by_cases hn2 : n = 2
  · subst hn2
    simp [Nat.prime_two]
  · have hbeq : (n == 2) = false := beq_false_of_ne hn2
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero, noOddDivFrom_iff n 30 3 (by decide)]
    constructor
    · intro ⟨⟨h2, hodd⟩, hnd⟩
      by_contra hnp
      have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmsq : n.minFac * n.minFac ≤ n := by nlinarith
      have hlt63 : n.minFac < 63 := by nlinarith
      have hmin_ne2 : n.minFac ≠ 2 := by
        rintro heq
        apply hodd
        rw [← heq]
        exact Nat.minFac_dvd n
      have hmin_ge3 : 3 ≤ n.minFac := by
        have := hmin_prime.two_le
        omega
      have hmin_odd : n.minFac % 2 = 1 := by
        rcases hmin_prime.eq_two_or_odd with h2' | hodd'
        · exact absurd h2' hmin_ne2
        · exact hodd'
      exact hnd n.minFac hmin_ge3 (by omega) hmsq hmin_odd (Nat.minFac_dvd n)
    · intro hp
      have h2 : 2 < n := by
        have := hp.two_le
        omega
      have hnd2 : ¬ 2 ∣ n := by
        intro hdvd
        rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
      refine ⟨⟨h2, hnd2⟩, fun m hm1 _ hmsq _ hdvd => ?_⟩
      have hm_lt : m < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd m hdvd with h | h <;> omega

private def primesUpTo542 : List Nat :=
  (List.range 542).filter isPrimeFast

private lemma primes100_len : primes100.length = 100 := by decide

private lemma rf0 : (List.range' 0 98).filter isPrimeFast = p100Chunk0 := by decide
private lemma rf1 : (List.range' 98 132).filter isPrimeFast = p100Chunk1 := by decide
private lemma rf2 : (List.range' 230 150).filter isPrimeFast = p100Chunk2 := by decide
private lemma rf3 : (List.range' 380 162).filter isPrimeFast = p100Chunk3 := by decide

private lemma primesUpTo542_eq : primesUpTo542 = primes100 := by
  have hr : List.range 542 = List.range' 0 98 ++ (List.range' 98 132 ++ (List.range' 230 150 ++ List.range' 380 162)) := by
    rw [List.range_eq_range']
    rw [show (542 : Nat) = 98 + 444 from rfl, List.range'_append]
    rw [show (444 : Nat) = 132 + 312 from rfl, List.range'_append]
    rw [show (312 : Nat) = 150 + 162 from rfl, List.range'_append]
  dsimp [primesUpTo542, primes100]
  rw [hr]
  simp only [List.filter_append, List.append_nil]
  rw [rf0, rf1, rf2, rf3]

private lemma primes100_pairwise : primes100.Pairwise (· < ·) := by
  rw [← primesUpTo542_eq]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma primes100_nodup : primes100.Nodup :=
  primes100_pairwise.imp (fun h => ne_of_lt h)

private lemma filter_lt_length_of_pairwise {L : List Nat} (hpw : L.Pairwise (· < ·))
    (j : Nat) (hj : j < L.length) :
    (L.filter (· < L[j])).length = j := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    rw [List.pairwise_cons] at hpw
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, List.filter_cons, lt_self_iff_false, decide_false,
        Bool.false_eq_true, ↓reduceIte]
      have hnil : as.filter (· < a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq, not_lt]
        exact le_of_lt (hpw.1 x hx)
      simp [hnil]
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      have hmem : as[j] ∈ as := List.getElem_mem hj
      have ha : a < as[j] := hpw.1 as[j] hmem
      simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true ha, ↓reduceIte,
        List.length_cons, Nat.add_right_cancel_iff]
      exact ih hpw.2 j hj

private lemma nthPrime_eq_getD (i : Nat) (hi1 : 1 ≤ i) (hi2 : i ≤ 100) :
    Nat.nth Nat.Prime (i - 1) = primes100.getD (i - 1) 0 := by
  have hj : i - 1 < 100 := by omega
  have hlen : i - 1 < primes100.length := by rw [primes100_len]; exact hj
  set q := primes100.getD (i - 1) 0
  have hq_elem : q = primes100[i - 1] := by
    simp [q, List.getD_eq_getElem?_getD, hlen]
  have hq_filt : q ∈ primesUpTo542 := by
    rw [primesUpTo542_eq, hq_elem]
    exact List.getElem_mem hlen
  simp only [primesUpTo542, List.mem_filter, List.mem_range] at hq_filt
  obtain ⟨hq_lt, hq_fast⟩ := hq_filt
  have hq_prime : Nat.Prime q := (isPrimeFast_iff q (by omega)).mp hq_fast
  have hcount_lt : (primes100.filter (· < q)).length = i - 1 := by
    rw [hq_elem]
    exact filter_lt_length_of_pairwise primes100_pairwise (i - 1) hlen
  have hset_eq : (Finset.range q).filter Nat.Prime = primes100.toFinset.filter (· < q) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · intro ⟨hr_lt, hr_prime⟩
      refine ⟨?_, hr_lt⟩
      rw [← primesUpTo542_eq]
      simp only [primesUpTo542, List.mem_filter, List.mem_range]
      exact ⟨by omega, (isPrimeFast_iff r (by omega)).mpr hr_prime⟩
    · intro ⟨hr_mem, hr_lt⟩
      refine ⟨hr_lt, ?_⟩
      rw [← primesUpTo542_eq] at hr_mem
      simp only [primesUpTo542, List.mem_filter, List.mem_range] at hr_mem
      exact (isPrimeFast_iff r (by omega)).mp hr_mem.2
  have hcard : Nat.count Nat.Prime q = i - 1 := by
    rw [Nat.count_eq_card_filter_range, hset_eq]
    have hnodup_filt : (primes100.filter (· < q)).Nodup := primes100_nodup.filter _
    have htofin : primes100.toFinset.filter (· < q) = (primes100.filter (· < q)).toFinset := by
      ext r
      simp
    rw [htofin, List.toFinset_card_of_nodup hnodup_filt, hcount_lt]
  rw [← hcard]
  exact Nat.nth_count hq_prime

/-! ### Part 3: Packed-`Nat` Polynomial Arithmetic & Soundness -/

private def B : Nat := 2 ^ 52
private def B2 : Nat := B * B
private def B3 : Nat := B2 * B
private def B4 : Nat := B3 * B

private lemma B_pos : 0 < B := by decide

private def packList : List Nat → Nat
  | [] => 0
  | a :: as => a + B * packList as

private def normPacked (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | d + 1, P => (P % B) % q + B * normPacked q d (P / B)

private def norm4 (q P : Nat) : Nat :=
  (P % B) % q + B * ((P / B % B) % q) + B2 * ((P / B2 % B) % q) + B3 * ((P / B3 % B) % q)

private def normChunks4 (q : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, P => norm4 q P + B4 * normChunks4 q k (P / B4)

private def normPacked4 (q n P : Nat) : Nat :=
  let q4 := n / 4
  let r4 := n % 4
  normChunks4 q q4 P + B ^ (4 * q4) * normPacked q r4 (P / B ^ (4 * q4))

private lemma normPacked_add (q a b P : Nat) :
    normPacked q (a + b) P = normPacked q a P + B ^ a * normPacked q b (P / B ^ a) := by
  induction a generalizing P with
  | zero => simp [normPacked]
  | succ a ih =>
    rw [Nat.succ_add, normPacked, normPacked, ih (P / B), pow_succ', Nat.div_div_eq_div_mul]
    ring

private lemma norm4_eq (q P : Nat) : norm4 q P = normPacked q 4 P := by
  simp only [norm4, normPacked, B2, B3, Nat.div_div_eq_div_mul, Nat.mul_assoc]
  ring

private lemma normChunks4_eq (q k P : Nat) : normChunks4 q k P = normPacked q (4 * k) P := by
  induction k generalizing P with
  | zero => simp [normChunks4, normPacked]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm (4 * k) 4, normPacked_add q 4 (4 * k) P]
    rw [normChunks4, norm4_eq, ih (P / B4)]
    have hB4 : B4 = B ^ 4 := by simp [B4, B3, B2]; ring
    rw [hB4]

private lemma normPacked4_eq (q n P : Nat) : normPacked4 q n P = normPacked q n P := by
  dsimp only [normPacked4]
  rw [normChunks4_eq, ← normPacked_add, Nat.div_add_mod]

private noncomputable def evalB (q : Nat) : Nat → Nat → (ZMod q)[X]
  | 0, _ => 0
  | d + 1, A => C ((A % B : Nat) : ZMod q) + X * evalB q d (A / B)

private def LimbsLt (b : Nat) : Nat → Nat → Prop
  | 0, A => A = 0
  | d + 1, A => A % B < b ∧ LimbsLt b d (A / B)

private lemma evalB_zero (q d : Nat) : evalB q d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [evalB, ih]

private lemma LimbsLt_zero (b d : Nat) (hb : 0 < b) : LimbsLt b d 0 := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨by simpa using hb, by simpa using ih⟩

private lemma LimbsLt_mono {b₁ b₂ d A : Nat} (h : b₁ ≤ b₂) (hA : LimbsLt b₁ d A) :
    LimbsLt b₂ d A := by
  induction d generalizing A with
  | zero => exact hA
  | succ d ih => exact ⟨lt_of_lt_of_le hA.1 h, ih hA.2⟩

private lemma LimbsLt_mono_d {b d₁ d₂ A : Nat} (hb : 0 < b) (hd : d₁ ≤ d₂)
    (hA : LimbsLt b d₁ A) : LimbsLt b d₂ A := by
  induction d₁ generalizing d₂ A with
  | zero =>
    rw [hA]
    exact LimbsLt_zero b d₂ hb
  | succ d₁ ih =>
    cases d₂ with
    | zero => omega
    | succ d₂ => exact ⟨hA.1, ih (Nat.le_of_succ_le_succ hd) hA.2⟩

private lemma evalB_mono_d {q b d₁ d₂ A : Nat} (hd : d₁ ≤ d₂)
    (hA : LimbsLt b d₁ A) : evalB q d₂ A = evalB q d₁ A := by
  induction d₁ generalizing d₂ A with
  | zero =>
    rw [hA, evalB_zero, evalB_zero]
  | succ d₁ ih =>
    cases d₂ with
    | zero => omega
    | succ d₂ => simp only [evalB, ih (Nat.le_of_succ_le_succ hd) hA.2]

private lemma lt_B_pow_of_LimbsLt {b d A : Nat} (hb : b ≤ B) (hA : LimbsLt b d A) :
    A < B ^ d := by
  induction d generalizing A with
  | zero => rw [hA]; simp
  | succ d ih =>
    have h1 : A % B < B := lt_of_lt_of_le hA.1 hb
    have h2 : A / B < B ^ d := ih hA.2
    have hpow : B ^ (d + 1) = B * B ^ d := pow_succ' B d
    have hdecomp : A = B * (A / B) + A % B := (Nat.div_add_mod A B).symm
    nlinarith

private lemma evalB_degree_lt (q d A : Nat) : (evalB q d A).degree < (d : WithBot ℕ) := by
  induction d generalizing A with
  | zero => simp [evalB]
  | succ d ih =>
    rw [evalB]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos d))
    · by_cases h0 : evalB q d (A / B) = 0
      · simp [h0]
      · have hne : (evalB q d (A / B)).degree ≠ ⊥ := Polynomial.degree_ne_bot.mpr h0
        cases hd : (evalB q d (A / B)).degree with
        | bot => exact absurd hd hne
        | coe k =>
          have hk : k < d := WithBot.coe_lt_coe.mp (hd ▸ ih (A / B))
          calc (X * evalB q d (A / B)).degree
              ≤ X.degree + (evalB q d (A / B)).degree := Polynomial.degree_mul_le _ _
            _ ≤ ((1 : ℕ) : WithBot ℕ) + (k : WithBot ℕ) := by
                rw [hd]; exact add_le_add Polynomial.degree_X_le le_rfl
            _ < ((d + 1 : ℕ) : WithBot ℕ) := by
                rw [← Nat.cast_add]
                exact Nat.cast_lt.mpr (by omega)

private lemma evalB_add {q b₁ b₂ d A₁ A₂ : Nat}
    (h₁ : LimbsLt b₁ d A₁) (h₂ : LimbsLt b₂ d A₂) (hsum : b₁ + b₂ ≤ B) :
    LimbsLt (b₁ + b₂) d (A₁ + A₂) ∧ evalB q d (A₁ + A₂) = evalB q d A₁ + evalB q d A₂ := by
  induction d generalizing A₁ A₂ with
  | zero =>
    rw [h₁, h₂]
    simp [LimbsLt, evalB]
  | succ d ih =>
    have hlt : A₁ % B + A₂ % B < B := lt_of_lt_of_le (Nat.add_lt_add h₁.1 h₂.1) hsum
    have hdecomp : A₁ + A₂ = (A₁ % B + A₂ % B) + B * (A₁ / B + A₂ / B) := by
      have d1 := Nat.div_add_mod A₁ B
      have d2 := Nat.div_add_mod A₂ B
      nlinarith
    have hmod : (A₁ + A₂) % B = A₁ % B + A₂ % B := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (A₁ + A₂) / B = A₁ / B + A₂ / B := by
      rw [hdecomp, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hlt, zero_add]
    have ih' := ih h₁.2 h₂.2
    refine ⟨⟨by rw [hmod]; exact Nat.add_lt_add h₁.1 h₂.1, by rw [hdiv]; exact ih'.1⟩, ?_⟩
    simp only [evalB, hmod, hdiv, ih'.2, Nat.cast_add, map_add]
    ring

private lemma evalB_const_mul {q mc b d c A : Nat}
    (hc : c < mc) (hA : LimbsLt b d A) (hmul : mc * b ≤ B) :
    LimbsLt (mc * b) d (c * A) ∧ evalB q d (c * A) = C ((c : Nat) : ZMod q) * evalB q d A := by
  induction d generalizing A with
  | zero =>
    rw [hA]
    simp [LimbsLt, evalB]
  | succ d ih =>
    have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hA.1
    have hmc_pos : 0 < mc := lt_of_le_of_lt (Nat.zero_le _) hc
    have hbound : c * (A % B) < mc * b := by
      rcases eq_or_ne c 0 with rfl | hc0
      · rw [zero_mul]; exact Nat.mul_pos hmc_pos hb_pos
      · exact Nat.mul_lt_mul_of_lt_of_lt hc hA.1
    have hlt : c * (A % B) < B := lt_of_lt_of_le hbound hmul
    have hdecomp : c * A = c * (A % B) + B * (c * (A / B)) := by
      have d1 := Nat.div_add_mod A B
      nlinarith
    have hmod : (c * A) % B = c * (A % B) := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (c * A) / B = c * (A / B) := by
      rw [hdecomp, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hlt, zero_add]
    have ih' := ih hA.2
    refine ⟨⟨by rw [hmod]; exact hbound, by rw [hdiv]; exact ih'.1⟩, ?_⟩
    simp only [evalB, hmod, hdiv, ih'.2, Nat.cast_mul, map_mul]
    ring

private lemma evalB_B_mul {q b d A : Nat} (hb : 0 < b) (hA : LimbsLt b d A) :
    LimbsLt b (d + 1) (B * A) ∧ evalB q (d + 1) (B * A) = X * evalB q d A := by
  refine ⟨⟨by simpa using hb, by simpa [Nat.mul_div_right _ B_pos] using hA⟩, ?_⟩
  simp [evalB, Nat.mul_div_right _ B_pos]

private lemma evalB_mul {q b₁ b₂ d₁ d₂ A₁ A₂ : Nat}
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂)
    (h₁ : LimbsLt b₁ d₁ A₁) (h₂ : LimbsLt b₂ d₂ A₂) (hm : d₁ * (b₁ * b₂) ≤ B) :
    LimbsLt (d₁ * (b₁ * b₂)) (d₁ + d₂ - 1) (A₁ * A₂) ∧
      evalB q (d₁ + d₂ - 1) (A₁ * A₂) = evalB q d₁ A₁ * evalB q d₂ A₂ := by
  induction d₁ generalizing A₁ with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.reduceAdd, Nat.one_mul, Nat.add_sub_cancel_left] at hm ⊢
      have hA1_div : A₁ / B = 0 := h₁.2
      have hA1_eq : A₁ = A₁ % B := by
        have := Nat.div_add_mod A₁ B
        rw [hA1_div, mul_zero, zero_add] at this
        exact this.symm
      have hA1_lt : A₁ < b₁ := hA1_eq ▸ h₁.1
      have hcm := evalB_const_mul (q := q) hA1_lt h₂ hm
      refine ⟨hcm.1, ?_⟩
      rw [hcm.2]
      conv_rhs => rw [evalB, hA1_div, evalB_zero, mul_zero, add_zero, ← hA1_eq]
    | succ k' =>
      set d₁' := k' + 1
      have hd1'_pos : 1 ≤ d₁' := by omega
      have hm' : d₁' * (b₁ * b₂) ≤ B := le_trans (Nat.mul_le_mul_right _ (by omega)) hm
      have h1_tail := h₁.2
      have hih := ih hd1'_pos h1_tail hm'
      have hdecomp : A₁ * A₂ = (A₁ % B) * A₂ + B * ((A₁ / B) * A₂) := by
        have := Nat.div_add_mod A₁ B
        nlinarith
      have hle_hm : b₁ * b₂ ≤ (d₁' + 1) * (b₁ * b₂) := Nat.le_mul_of_pos_left _ (by omega)
      have hterm1_cm := evalB_const_mul (q := q) h₁.1 h₂ (le_trans hle_hm hm)
      have hprod_pos : 0 < b₁ * b₂ := Nat.mul_pos hb₁ hb₂
      have hlen1 : d₂ ≤ d₁' + d₂ := by omega
      have hterm1_lt : LimbsLt (b₁ * b₂) (d₁' + d₂) ((A₁ % B) * A₂) :=
        LimbsLt_mono_d hprod_pos hlen1 hterm1_cm.1
      have hterm1_ev : evalB q (d₁' + d₂) ((A₁ % B) * A₂) = C ((A₁ % B : Nat) : ZMod q) * evalB q d₂ A₂ :=
        (evalB_mono_d hlen1 hterm1_cm.1).trans hterm1_cm.2
      have hterm2_bm := evalB_B_mul (q := q) (Nat.mul_pos hd1'_pos hprod_pos) hih.1
      have heq_len : d₁' + d₂ - 1 + 1 = d₁' + d₂ := by omega
      rw [heq_len] at hterm2_bm
      have hsum_b : b₁ * b₂ + d₁' * (b₁ * b₂) = (d₁' + 1) * (b₁ * b₂) := by ring
      have hadd := evalB_add (q := q) hterm1_lt hterm2_bm.1 (by rw [hsum_b]; exact hm)
      have heq_res : d₁' + 1 + d₂ - 1 = d₁' + d₂ := by omega
      rw [heq_res]
      refine ⟨by rw [hdecomp, ← hsum_b]; exact hadd.1, ?_⟩
      rw [hdecomp, hadd.2, hterm1_ev, hterm2_bm.2, hih.2]
      simp only [evalB]
      ring

private lemma mod_B_pow_split_aux (k P : Nat) :
    (P % B ^ (k + 1)) % B = P % B ∧ (P % B ^ (k + 1)) / B = (P / B) % B ^ k := by
  have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
  have hlt : P % B < B := Nat.mod_lt P B_pos
  have hlt2 : P % B + B * ((P / B) % B ^ k) < B * B ^ k := by
    have : (P / B) % B ^ k < B ^ k := Nat.mod_lt _ (pow_pos B_pos k)
    nlinarith
  have hpeq : P = (P % B + B * ((P / B) % B ^ k)) + (B * B ^ k) * ((P / B) / B ^ k) := by
    have hdm := Nat.div_add_mod P B
    have hdm2 := Nat.div_add_mod (P / B) (B ^ k)
    nlinarith
  have h1 : P % B ^ (k + 1) = P % B + B * ((P / B) % B ^ k) := by
    rw [hpow]
    conv_lhs => rw [hpeq]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt2]
  exact ⟨by rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt],
         by rw [h1, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hlt, zero_add]⟩

private lemma evalB_mod_B_pow (q k P : Nat) : evalB q k (P % B ^ k) = evalB q k P := by
  induction k generalizing P with
  | zero => simp [evalB]
  | succ k ih =>
    have hs := mod_B_pow_split_aux k P
    rw [evalB, evalB, hs.1, hs.2, ih]

private lemma evalB_split {q b k m P : Nat} (hP : LimbsLt b (k + m) P) :
    LimbsLt b k (P % B ^ k) ∧ LimbsLt b m (P / B ^ k) ∧
      evalB q (k + m) P = evalB q k (P % B ^ k) + X ^ k * evalB q m (P / B ^ k) := by
  induction k generalizing P with
  | zero =>
    rw [Nat.zero_add] at hP
    exact ⟨Nat.mod_one P, by simpa using hP, by simp [evalB]⟩
  | succ k ih =>
    rw [Nat.succ_add] at hP
    have ih' := ih hP.2
    have hs := mod_B_pow_split_aux k P
    have hdiv : P / B ^ (k + 1) = (P / B) / B ^ k := by
      rw [pow_succ', Nat.div_div_eq_div_mul]
    refine ⟨⟨by rw [hs.1]; exact hP.1, by rw [hs.2]; exact ih'.1⟩,
      by rw [hdiv]; exact ih'.2.1, ?_⟩
    rw [Nat.succ_add, evalB, ih'.2.2]
    conv_rhs => rw [evalB, hs.1, hs.2, hdiv]
    rw [pow_succ']
    ring

private lemma evalB_normPacked (q d P : Nat) (hq : 0 < q) (hqB : q ≤ B) :
    LimbsLt q d (normPacked q d P) ∧ evalB q d (normPacked q d P) = evalB q d P := by
  induction d generalizing P with
  | zero => simp [normPacked, LimbsLt, evalB]
  | succ d ih =>
    have hlt : (P % B) % q < q := Nat.mod_lt _ hq
    have hltB : (P % B) % q < B := lt_of_lt_of_le hlt hqB
    have hmod : normPacked q (d + 1) P % B = (P % B) % q := by
      simp [normPacked, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltB]
    have hdiv : normPacked q (d + 1) P / B = normPacked q d (P / B) := by
      simp [normPacked, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hltB]
    have ih' := ih (P / B)
    refine ⟨⟨by rw [hmod]; exact hlt, by rw [hdiv]; exact ih'.1⟩, ?_⟩
    simp only [evalB, hmod, hdiv, ih'.2, ZMod.natCast_mod]

private lemma LimbsLt_packList {b : Nat} (hb : 0 < b) (hbB : b ≤ B) :
    ∀ (L : List Nat) (d : Nat), L.length ≤ d → (∀ c ∈ L, c < b) →
      LimbsLt b d (packList L)
  | [], d, _, _ => LimbsLt_zero b d hb
  | a :: as, 0, hlen, _ => by simp at hlen
  | a :: as, d + 1, hlen, hmem => by
    have ha : a < b := hmem a (by simp)
    have haB : a < B := lt_of_lt_of_le ha hbB
    have hmod : packList (a :: as) % B = a := by
      simp [packList, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haB]
    have hdiv : packList (a :: as) / B = packList as := by
      simp [packList, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt haB]
    exact ⟨by rw [hmod]; exact ha,
      by rw [hdiv]; exact LimbsLt_packList hb hbB as d (by simp at hlen; omega) (fun c hc => hmem c (by simp [hc]))⟩

private lemma evalB_packList (q : Nat) :
    ∀ (L : List Nat) (d : Nat), L.length ≤ d → (∀ c ∈ L, c < B) →
      evalB q d (packList L) = ∑ i ∈ Finset.range L.length, C ((L.getD i 0 : Nat) : ZMod q) * X ^ i
  | [], d, _, _ => by simp [packList, evalB_zero]
  | a :: as, 0, hlen, _ => by simp at hlen
  | a :: as, d + 1, hlen, hmem => by
    have haB : a < B := hmem a (by simp)
    have hmod : packList (a :: as) % B = a := by
      simp [packList, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haB]
    have hdiv : packList (a :: as) / B = packList as := by
      simp [packList, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt haB]
    rw [evalB, hmod, hdiv, evalB_packList q as d (by simp at hlen; omega) (fun c hc => hmem c (by simp [hc]))]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ']
    ring

private lemma evalB_one (q d : Nat) (hd : 1 ≤ d) : evalB q d 1 = 1 := by
  cases d with
  | zero => omega
  | succ d =>
    have hB1 : 1 < B := by decide
    simp [evalB, Nat.mod_eq_of_lt hB1, Nat.div_eq_of_lt hB1, evalB_zero]

private lemma evalB_B_pow (q k m : Nat) (hm : k < m) :
    evalB q m (B ^ k) = X ^ k := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero]
    exact evalB_one q m (by omega)
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hB : B ^ (k + 1) = B * B ^ k := pow_succ' B k
      rw [hB, evalB]
      simp only [Nat.mul_mod_right, Nat.cast_zero, map_zero, zero_add, Nat.mul_div_right _ B_pos]
      rw [ih m (by omega), pow_succ']

private lemma LimbsLt_B_pow (b k m : Nat) (hb : 1 < b) (hm : k < m) :
    LimbsLt b m (B ^ k) := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      have hB1 : 1 < B := by decide
      simp only [pow_zero, LimbsLt, Nat.mod_eq_of_lt hB1, Nat.div_eq_of_lt hB1]
      exact ⟨hb, LimbsLt_zero b m (by omega)⟩
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [pow_succ']
      exact (evalB_B_mul (q := 2) (by omega) (ih m (by omega))).1

private lemma LimbsLt_add_B_pow {b n A : Nat} (hb : 1 < b) (hbB : b ≤ B) (hA : LimbsLt b n A) :
    LimbsLt b (n + 1) (A + B ^ n) := by
  induction n generalizing A with
  | zero =>
    rw [hA, zero_add, pow_zero]
    have hB1 : 1 < B := by decide
    rw [zero_add]
    exact ⟨by rw [Nat.mod_eq_of_lt hB1]; exact hb, by rw [Nat.div_eq_of_lt hB1]; rfl⟩
  | succ k ih =>
    rw [pow_succ']
    have hlt : A % B < B := lt_of_lt_of_le hA.1 hbB
    have hdecomp : A + B * B ^ k = A % B + B * (A / B + B ^ k) := by
      have := Nat.div_add_mod A B
      nlinarith
    have hmod : (A + B * B ^ k) % B = A % B := by
      rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (A + B * B ^ k) / B = A / B + B ^ k := by
      rw [hdecomp, Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hlt, zero_add]
    exact ⟨by rw [hmod]; exact hA.1, by rw [hdiv]; exact ih hA.2⟩

private lemma evalB_add_B_pow {q b n A : Nat} (hb : 1 < b) (hbB : b ≤ B) (hA : LimbsLt b n A) :
    evalB q (n + 1) (A + B ^ n) = X ^ n + evalB q n A := by
  have hlt := LimbsLt_add_B_pow hb hbB hA
  have hsp := evalB_split (q := q) (k := n) (m := 1) hlt
  have hltB : A < B ^ n := lt_B_pow_of_LimbsLt hbB hA
  have hmod : (A + B ^ n) % B ^ n = A := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltB]
  have hdiv : (A + B ^ n) / B ^ n = 1 := by
    rw [Nat.add_div_right _ (pow_pos B_pos n), Nat.div_eq_of_lt hltB, zero_add]
  rw [hmod, hdiv, evalB_one q 1 (by omega), mul_one, add_comm (evalB q n A) (X ^ n)] at hsp
  exact hsp.2.2

/-! ### Part 4: Barrett Modular Reduction & Frobenius Matrix Soundness -/

private def barrettMod (q n shiftN shiftNm2 invFS fNeg P : Nat) : Nat :=
  let P_lo := P % shiftN
  let P_hi := P / shiftN
  let Q := normPacked4 q (n - 1) ((P_hi * invFS) / shiftNm2)
  normPacked4 q n (P_lo + Q * fNeg)

private lemma degree_lt_pred_le {R : Type*} [Semiring R] {p : R[X]} {m : ℕ}
    (h : p.degree < ((m + 1 : ℕ) : WithBot ℕ)) : p.degree ≤ (m : WithBot ℕ) := by
  cases hp : p.degree with
  | bot => exact bot_le
  | coe d =>
    rw [hp] at h
    exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp h))

private lemma barrettMod_sound {q n invFS fFull fPos fNeg P : Nat}
    (hq_prime : Nat.Prime q) (hq_lt : q < 3600) (hn2 : 2 ≤ n) (hn100 : n ≤ 100)
    (hfPos : LimbsLt q n fPos) (hfNeg : LimbsLt q n fNeg)
    (hfFull_eq : fFull = fPos + B ^ n)
    (hf_neg_sum : evalB q n fPos + evalB q n fNeg = 0)
    (hinv_lt : LimbsLt q (n - 1) invFS)
    (hinv_chk : normPacked q (n - 1) ((invFS * fFull) / B ^ n) = B ^ (n - 2))
    (hP : LimbsLt (n * (q * q)) (2 * n - 1) P) :
    let R := barrettMod q n (B ^ n) (B ^ (n - 2)) invFS fNeg P
    let f := evalB q (n + 1) fFull
    LimbsLt q n R ∧ f ∣ evalB q (2 * n - 1) P - evalB q n R := by
  have hq_pos : 0 < q := hq_prime.pos
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have : Fact q.Prime := ⟨hq_prime⟩
  have h1q : Fact (1 < q) := ⟨hq_ge2⟩
  have hqB : q ≤ B := by
    have h3600 : 3600 ≤ B := by decide
    omega
  have hB_big : 100 * (100 * (3600 * 3600) * 3600) ≤ B := by decide
  have hq2_le : q * q ≤ 3600 * 3600 := Nat.mul_le_mul hq_lt.le hq_lt.le
  have hB_bound1 : (n - 1) * (q * q) ≤ B :=
    le_trans (by calc (n - 1) * (q * q) ≤ 100 * (3600 * 3600) := Nat.mul_le_mul (by omega) hq2_le
      _ ≤ 100 * (100 * (3600 * 3600) * 3600) := by omega) hB_big
  have hB_bound2 : (n - 1) * (n * (q * q) * q) ≤ B :=
    le_trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul hn100 hq2_le) hq_lt.le)) hB_big
  have hB_bound3 : n * (q * q) + (n - 1) * (q * q) ≤ B := by
    have h1 : n * (q * q) ≤ 100 * (3600 * 3600) := Nat.mul_le_mul hn100 hq2_le
    have h2 : (n - 1) * (q * q) ≤ 100 * (3600 * 3600) := Nat.mul_le_mul (by omega) hq2_le
    have h3 : 100 * (3600 * 3600) + 100 * (3600 * 3600) ≤ B := by decide
    omega
  have hq2_pos : 0 < q * q := Nat.mul_pos hq_pos hq_pos
  have hnq2_pos : 0 < n * (q * q) := Nat.mul_pos (by omega) hq2_pos
  have hfFull_lt : LimbsLt q (n + 1) fFull := hfFull_eq ▸ LimbsLt_add_B_pow hq_ge2 hqB hfPos
  have hf_eq : evalB q (n + 1) fFull = X ^ n + evalB q n fPos :=
    hfFull_eq ▸ evalB_add_B_pow hq_ge2 hqB hfPos
  have hf_sub_eq : evalB q (n + 1) fFull = X ^ n - evalB q n fNeg := by
    rw [hf_eq, eq_neg_of_add_eq_zero_left hf_neg_sum, sub_eq_add_neg]
  have hf_monic : (evalB q (n + 1) fFull).Monic := by
    rw [hf_eq]
    exact Polynomial.monic_X_pow_add (evalB_degree_lt q n fPos)
  have hf_deg : (evalB q (n + 1) fFull).degree = (n : WithBot ℕ) := by
    rw [hf_eq, Polynomial.degree_add_eq_left_of_degree_lt]
    · exact Polynomial.degree_X_pow n
    · rw [Polynomial.degree_X_pow]
      exact evalB_degree_lt q n fPos
  have hinvF_mul := evalB_mul (q := q) hq_pos hq_pos (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n + 1)
    hinv_lt hfFull_lt hB_bound1
  have heq_len1 : n - 1 + (n + 1) - 1 = n + (n - 1) := by omega
  rw [heq_len1] at hinvF_mul
  have hinv_split := evalB_split (q := q) (k := n) (m := n - 1) hinvF_mul.1
  set R_small := evalB q n ((invFS * fFull) % B ^ n)
  have hR_small_deg : R_small.degree < (n : WithBot ℕ) := evalB_degree_lt q n _
  have hinv_norm := evalB_normPacked q (n - 1) ((invFS * fFull) / B ^ n) hq_pos hqB
  have hinv_eq_X : evalB q (n - 1) ((invFS * fFull) / B ^ n) = X ^ (n - 2) := by
    rw [← hinv_norm.2, hinv_chk, evalB_B_pow q (n - 2) (n - 1) (by omega)]
  have hinv_id : evalB q (n - 1) invFS * evalB q (n + 1) fFull = R_small + X ^ (2 * n - 2) := by
    rw [← hinvF_mul.2, hinv_split.2.2, hinv_eq_X, ← pow_add, show n + (n - 2) = 2 * n - 2 by omega]
  have heq_len2 : 2 * n - 1 = n + (n - 1) := by omega
  have hP' : LimbsLt (n * (q * q)) (n + (n - 1)) P := heq_len2 ▸ hP
  have hP_split := evalB_split (q := q) (k := n) (m := n - 1) hP'
  set P_lo := P % B ^ n
  set P_hi := P / B ^ n
  have hPhi_mul := evalB_mul (q := q) hnq2_pos hq_pos (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n - 1)
    hP_split.2.1 hinv_lt hB_bound2
  have heq_len3 : n - 1 + (n - 1) - 1 = (n - 2) + (n - 1) := by omega
  rw [heq_len3] at hPhi_mul
  have hPhi_split := evalB_split (q := q) (k := n - 2) (m := n - 1) hPhi_mul.1
  set T_poly := evalB q (n - 2) ((P_hi * invFS) % B ^ (n - 2))
  set Q := normPacked q (n - 1) ((P_hi * invFS) / B ^ (n - 2))
  have hQ_norm := evalB_normPacked q (n - 1) ((P_hi * invFS) / B ^ (n - 2)) hq_pos hqB
  have hPhi_id : evalB q (n - 1) P_hi * evalB q (n - 1) invFS = T_poly + X ^ (n - 2) * evalB q (n - 1) Q := by
    rw [← hPhi_mul.2, hPhi_split.2.2, hQ_norm.2]
  set f := evalB q (n + 1) fFull
  set H := evalB q (n - 1) P_hi * X ^ n - evalB q (n - 1) Q * f
  have hH_mul : H * X ^ (n - 2) = T_poly * f - evalB q (n - 1) P_hi * R_small := by
    have hpow : X ^ n * X ^ (n - 2) = (X ^ (2 * n - 2) : (ZMod q)[X]) := by
      rw [← pow_add, show n + (n - 2) = 2 * n - 2 by omega]
    calc H * X ^ (n - 2)
        = evalB q (n - 1) P_hi * X ^ (2 * n - 2) - (X ^ (n - 2) * evalB q (n - 1) Q) * f := by
          dsimp [H]; rw [sub_mul, mul_assoc, hpow]; ring
      _ = evalB q (n - 1) P_hi * (evalB q (n - 1) invFS * f - R_small) -
          (evalB q (n - 1) P_hi * evalB q (n - 1) invFS - T_poly) * f := by
          rw [hinv_id, hPhi_id]; ring_nf
      _ = T_poly * f - evalB q (n - 1) P_hi * R_small := by ring
  have hdeg_Tf : (T_poly * f).degree < ((2 * n - 2 : ℕ) : WithBot ℕ) := by
    by_cases hT0 : T_poly = 0
    · simp [hT0]
    · have hTf0 : T_poly * f ≠ 0 := mul_ne_zero hT0 hf_monic.ne_zero
      have hT_nat : T_poly.natDegree < n - 2 := by
        have h1 := evalB_degree_lt q (n - 2) ((P_hi * invFS) % B ^ (n - 2))
        rwa [Polynomial.degree_eq_natDegree hT0, Nat.cast_lt] at h1
      have hf_nat : f.natDegree = n := by
        have h1 := hf_deg
        rwa [Polynomial.degree_eq_natDegree hf_monic.ne_zero, Nat.cast_inj] at h1
      rw [Polynomial.degree_eq_natDegree hTf0, Nat.cast_lt]
      calc (T_poly * f).natDegree ≤ T_poly.natDegree + f.natDegree := Polynomial.natDegree_mul_le
        _ < (n - 2) + n := by omega
        _ = 2 * n - 2 := by omega
  have hdeg_PR : (evalB q (n - 1) P_hi * R_small).degree < ((2 * n - 2 : ℕ) : WithBot ℕ) := by
    by_cases hPhi0 : evalB q (n - 1) P_hi = 0
    · simp [hPhi0]
    · by_cases hR0 : R_small = 0
      · simp [hR0]
      · have hPR0 : evalB q (n - 1) P_hi * R_small ≠ 0 := mul_ne_zero hPhi0 hR0
        have hPhi_nat : (evalB q (n - 1) P_hi).natDegree < n - 1 := by
          have h1 := evalB_degree_lt q (n - 1) P_hi
          rwa [Polynomial.degree_eq_natDegree hPhi0, Nat.cast_lt] at h1
        have hR_nat : R_small.natDegree < n := by
          have h1 := hR_small_deg
          rwa [Polynomial.degree_eq_natDegree hR0, Nat.cast_lt] at h1
        rw [Polynomial.degree_eq_natDegree hPR0, Nat.cast_lt]
        calc (evalB q (n - 1) P_hi * R_small).natDegree
            ≤ (evalB q (n - 1) P_hi).natDegree + R_small.natDegree := Polynomial.natDegree_mul_le
          _ < 2 * n - 2 := by omega
  have hdeg_Hmul : (H * X ^ (n - 2)).degree < ((2 * n - 2 : ℕ) : WithBot ℕ) := by
    rw [hH_mul]
    exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hdeg_Tf hdeg_PR)
  have hdeg_H : H.degree < (n : WithBot ℕ) := by
    by_contra hge
    have hH0 : H ≠ 0 := by
      intro h0
      rw [h0, Polynomial.degree_zero] at hge
      exact hge (WithBot.bot_lt_coe n)
    have hH_nat : n ≤ H.natDegree := by
      have hge' : (n : WithBot ℕ) ≤ H.degree := le_of_not_gt hge
      rwa [Polynomial.degree_eq_natDegree hH0, Nat.cast_le] at hge'
    have hmx : (X ^ (n - 2) : (ZMod q)[X]).Monic := Polynomial.monic_X_pow _
    have hHX0 : H * X ^ (n - 2) ≠ 0 := mul_ne_zero hH0 hmx.ne_zero
    have hdeg_eq : (H * X ^ (n - 2)).natDegree = H.natDegree + (n - 2) := by
      rw [Polynomial.natDegree_mul hH0 hmx.ne_zero, Polynomial.natDegree_X_pow]
    have hlt_nat : (H * X ^ (n - 2)).natDegree < 2 * n - 2 := by
      rwa [Polynomial.degree_eq_natDegree hHX0, Nat.cast_lt] at hdeg_Hmul
    omega
  have hQ_fNeg := evalB_mul (q := q) hq_pos hq_pos (by omega : 1 ≤ n - 1) (by omega : 1 ≤ n)
    hQ_norm.1 hfNeg hB_bound1
  have heq_len4 : n - 1 + n - 1 = 2 * n - 2 := by omega
  rw [heq_len4] at hQ_fNeg
  have hP_lo_ext := LimbsLt_mono_d hnq2_pos (by omega : n ≤ 2 * n - 1) hP_split.1
  have hP_lo_ev := evalB_mono_d (q := q) (by omega : n ≤ 2 * n - 1) hP_split.1
  have hQf_ext := LimbsLt_mono_d (Nat.mul_pos (by omega) hq2_pos) (by omega : 2 * n - 2 ≤ 2 * n - 1) hQ_fNeg.1
  have hQf_ev := evalB_mono_d (q := q) (by omega : 2 * n - 2 ≤ 2 * n - 1) hQ_fNeg.1
  have hS_add := evalB_add (q := q) hP_lo_ext hQf_ext hB_bound3
  have heq_len5 : 2 * n - 1 = n + (n - 1) := by omega
  have hS_split := evalB_split (q := q) (k := n) (m := n - 1) (heq_len5 ▸ hS_add.1)
  set S := P_lo + Q * fNeg
  have hPQf_deg : (evalB q (2 * n - 1) P - evalB q (n - 1) Q * f).degree < (n : WithBot ℕ) := by
    have : evalB q (2 * n - 1) P - evalB q (n - 1) Q * f = evalB q n P_lo + H := by
      rw [heq_len2, hP_split.2.2]; dsimp [H]; ring
    rw [this]
    exact lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (evalB_degree_lt q n P_lo) hdeg_H)
  have hPQf_eq : evalB q (2 * n - 1) P - evalB q (n - 1) Q * f =
      evalB q n (S % B ^ n) + X ^ n * (evalB q (n - 1) (S / B ^ n) + evalB q (n - 1) P_hi - evalB q (n - 1) Q) := by
    have h1 : evalB q (2 * n - 1) S = evalB q n (S % B ^ n) + X ^ n * evalB q (n - 1) (S / B ^ n) := by
      rw [heq_len5]; exact hS_split.2.2
    have h2 : evalB q (2 * n - 1) S = evalB q n P_lo + evalB q (n - 1) Q * evalB q n fNeg := by
      rw [hS_add.2, hP_lo_ev, hQf_ev, hQ_fNeg.2]
    calc evalB q (2 * n - 1) P - evalB q (n - 1) Q * f
        = evalB q n P_lo + X ^ n * evalB q (n - 1) P_hi - evalB q (n - 1) Q * (X ^ n - evalB q n fNeg) := by
          rw [heq_len2, hP_split.2.2, hf_sub_eq]
      _ = (evalB q n P_lo + evalB q (n - 1) Q * evalB q n fNeg) + X ^ n * (evalB q (n - 1) P_hi - evalB q (n - 1) Q) := by
          ring
      _ = evalB q n (S % B ^ n) + X ^ n * (evalB q (n - 1) (S / B ^ n) + evalB q (n - 1) P_hi - evalB q (n - 1) Q) := by
          rw [← h2, h1]; ring
  set rem_coeff := evalB q (n - 1) (S / B ^ n) + evalB q (n - 1) P_hi - evalB q (n - 1) Q
  have hrem_zero : rem_coeff = 0 := by
    by_contra hne
    have hX_mon : (X ^ n : (ZMod q)[X]).Monic := Polynomial.monic_X_pow n
    have hdeg_big : (n : WithBot ℕ) ≤ (X ^ n * rem_coeff).degree := by
      rw [mul_comm, hX_mon.degree_mul, Polynomial.degree_X_pow]
      have h0 : (0 : WithBot ℕ) ≤ rem_coeff.degree := Polynomial.zero_le_degree_iff.mpr hne
      calc (n : WithBot ℕ) = (0 : WithBot ℕ) + (n : WithBot ℕ) := (zero_add _).symm
        _ ≤ rem_coeff.degree + (n : WithBot ℕ) := add_le_add h0 le_rfl
    have hdeg_small : (X ^ n * rem_coeff).degree < (n : WithBot ℕ) := by
      have : X ^ n * rem_coeff = (evalB q (2 * n - 1) P - evalB q (n - 1) Q * f) - evalB q n (S % B ^ n) := by
        rw [hPQf_eq]; ring
      rw [this]
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hPQf_deg (evalB_degree_lt q n _))
    exact not_lt_of_ge hdeg_big hdeg_small
  have hR_norm := evalB_normPacked q n S hq_pos hqB
  have hS_mod_eq : evalB q n (S % B ^ n) = evalB q n S := evalB_mod_B_pow q n S
  dsimp [barrettMod]
  rw [normPacked4_eq, normPacked4_eq]
  refine ⟨hR_norm.1, ?_⟩
  rw [hR_norm.2, ← hS_mod_eq]
  refine ⟨evalB q (n - 1) Q, ?_⟩
  rw [hrem_zero, mul_zero, add_zero] at hPQf_eq
  calc evalB q (2 * n - 1) P - evalB q n (S % B ^ n)
      = evalB q (n - 1) Q * f := by rw [← hPQf_eq]; ring
    _ = f * evalB q (n - 1) Q := mul_comm _ _

private def polyMulFast (q n shiftN shiftNm2 invFS fNeg a b : Nat) : Nat :=
  barrettMod q n shiftN shiftNm2 invFS fNeg (a * b)

private def polyPowFast (q n shiftN shiftNm2 invFS fNeg base : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    if e == 0 then 1
    else
      let half := polyPowFast q n shiftN shiftNm2 invFS fNeg base fuel (e / 2)
      let sq := polyMulFast q n shiftN shiftNm2 invFS fNeg half half
      if e % 2 == 0 then sq
      else polyMulFast q n shiftN shiftNm2 invFS fNeg sq base

private lemma polyMulFast_sound {q n invFS fFull fPos fNeg a b : Nat}
    (hq_prime : Nat.Prime q) (hq_lt : q < 3600) (hn2 : 2 ≤ n) (hn100 : n ≤ 100)
    (hfPos : LimbsLt q n fPos) (hfNeg : LimbsLt q n fNeg)
    (hfFull_eq : fFull = fPos + B ^ n)
    (hf_neg_sum : evalB q n fPos + evalB q n fNeg = 0)
    (hinv_lt : LimbsLt q (n - 1) invFS)
    (hinv_chk : normPacked q (n - 1) ((invFS * fFull) / B ^ n) = B ^ (n - 2))
    (ha : LimbsLt q n a) (hb : LimbsLt q n b) :
    let r := polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg a b
    LimbsLt q n r ∧ evalB q (n + 1) fFull ∣ evalB q n a * evalB q n b - evalB q n r := by
  have hB_big : 100 * (3600 * 3600) ≤ B := by decide
  have hq2_le : q * q ≤ 3600 * 3600 := Nat.mul_le_mul hq_lt.le hq_lt.le
  have hmul := evalB_mul (q := q) hq_prime.pos hq_prime.pos (by omega) (by omega) ha hb
    (le_trans (Nat.mul_le_mul hn100 hq2_le) hB_big)
  have heq : n + n - 1 = 2 * n - 1 := by omega
  rw [heq] at hmul
  have hbs := barrettMod_sound hq_prime hq_lt hn2 hn100 hfPos hfNeg hfFull_eq hf_neg_sum
    hinv_lt hinv_chk hmul.1
  exact ⟨hbs.1, by rw [← hmul.2]; exact hbs.2⟩

private lemma polyPowFast_sound {q n invFS fFull fPos fNeg base : Nat}
    (hq_prime : Nat.Prime q) (hq_lt : q < 3600) (hn2 : 2 ≤ n) (hn100 : n ≤ 100)
    (hfPos : LimbsLt q n fPos) (hfNeg : LimbsLt q n fNeg)
    (hfFull_eq : fFull = fPos + B ^ n)
    (hf_neg_sum : evalB q n fPos + evalB q n fNeg = 0)
    (hinv_lt : LimbsLt q (n - 1) invFS)
    (hinv_chk : normPacked q (n - 1) ((invFS * fFull) / B ^ n) = B ^ (n - 2))
    (hbase : LimbsLt q n base) (fuel e : Nat) :
    let r := polyPowFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg base fuel e
    LimbsLt q n r ∧ (e < 2 ^ fuel → evalB q (n + 1) fFull ∣ (evalB q n base) ^ e - evalB q n r) := by
  induction fuel generalizing e with
  | zero =>
    dsimp [polyPowFast]
    refine ⟨LimbsLt_B_pow q 0 n hq_prime.two_le (by omega) |> fun h => by simpa using h, fun he => ?_⟩
    have he0 : e = 0 := by omega
    subst he0
    rw [pow_zero, evalB_one q n (by omega), sub_self]
    exact dvd_zero _
  | succ fuel ih =>
    by_cases he0 : e = 0
    · subst he0
      simp only [polyPowFast, beq_self_eq_true, ↓reduceIte]
      refine ⟨LimbsLt_B_pow q 0 n hq_prime.two_le (by omega) |> fun h => by simpa using h, fun _ => ?_⟩
      rw [pow_zero, evalB_one q n (by omega), sub_self]
      exact dvd_zero _
    · have hbeq : (e == 0) = false := beq_false_of_ne he0
      dsimp only [polyPowFast]
      rw [hbeq, if_neg Bool.false_ne_true]
      set half := polyPowFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg base fuel (e / 2)
      have ih_half := ih (e / 2)
      have hsq := polyMulFast_sound hq_prime hq_lt hn2 hn100 hfPos hfNeg hfFull_eq hf_neg_sum
        hinv_lt hinv_chk ih_half.1 ih_half.1
      set sq := polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg half half
      have hdvd_sq : e < 2 ^ (fuel + 1) →
          evalB q (n + 1) fFull ∣ (evalB q n base) ^ (2 * (e / 2)) - evalB q n sq := by
        intro he
        have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
        have hd_half := ih_half.2 he2
        have hd_sq := hsq.2
        have hd_pow2 : evalB q (n + 1) fFull ∣ (evalB q n base) ^ (2 * (e / 2)) - (evalB q n half) ^ 2 := by
          rw [pow_mul', sq_sub_sq]
          exact dvd_mul_of_dvd_right hd_half _
        have hsum := dvd_add hd_pow2 hd_sq
        have hsq_eq : (evalB q n half) ^ 2 = evalB q n half * evalB q n half := _root_.sq _
        rw [hsq_eq, sub_add_sub_cancel] at hsum
        exact hsum
      by_cases heven : e % 2 == 0
      · simp only [heven, ↓reduceIte]
        refine ⟨hsq.1, fun he => ?_⟩
        have he_eq : 2 * (e / 2) = e := by
          have : e % 2 = 0 := beq_iff_eq.mp heven
          omega
        rw [← he_eq]
        exact hdvd_sq he
      · simp only [heven, Bool.false_eq_true, ↓reduceIte]
        have hmul := polyMulFast_sound hq_prime hq_lt hn2 hn100 hfPos hfNeg hfFull_eq hf_neg_sum
          hinv_lt hinv_chk hsq.1 hbase
        refine ⟨hmul.1, fun he => ?_⟩
        have he_eq : 2 * (e / 2) + 1 = e := by
          have : e % 2 ≠ 0 := fun h => heven (beq_iff_eq.mpr h)
          omega
        have hd1 := hdvd_sq he
        have hd2 := dvd_mul_of_dvd_left hd1 (evalB q n base)
        have hd3 := dvd_add hd2 hmul.2
        have hpow_rew : (evalB q n base) ^ e = (evalB q n base) ^ (2 * (e / 2)) * evalB q n base := by
          conv_lhs => rw [← he_eq, pow_succ]
        have hrew : ((evalB q n base) ^ (2 * (e / 2)) - evalB q n sq) * evalB q n base +
            (evalB q n sq * evalB q n base - evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg sq base)) =
            (evalB q n base) ^ (2 * (e / 2)) * evalB q n base -
              evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg sq base) := by ring
        have hd4 : evalB q (n + 1) fFull ∣ (evalB q n base) ^ (2 * (e / 2)) * evalB q n base -
            evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg sq base) := by
          rwa [hrew] at hd3
        rwa [hpow_rew]

private def buildPowers (q n shiftN shiftNm2 invFS fNeg x1 : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, cur => cur :: buildPowers q n shiftN shiftNm2 invFS fNeg x1 k (polyMulFast q n shiftN shiftNm2 invFS fNeg cur x1)

private lemma buildPowers_sound {q n invFS fFull fPos fNeg x1 : Nat}
    (hq_prime : Nat.Prime q) (hq_lt : q < 3600) (hn2 : 2 ≤ n) (hn100 : n ≤ 100)
    (hfPos : LimbsLt q n fPos) (hfNeg : LimbsLt q n fNeg)
    (hfFull_eq : fFull = fPos + B ^ n)
    (hf_neg_sum : evalB q n fPos + evalB q n fNeg = 0)
    (hinv_lt : LimbsLt q (n - 1) invFS)
    (hinv_chk : normPacked q (n - 1) ((invFS * fFull) / B ^ n) = B ^ (n - 2))
    (hx1 : LimbsLt q n x1) :
    ∀ k offset cur, LimbsLt q n cur →
      evalB q (n + 1) fFull ∣ (evalB q n x1) ^ offset - evalB q n cur →
      let M := buildPowers q n (B ^ n) (B ^ (n - 2)) invFS fNeg x1 k cur
      M.length = k ∧
        (∀ m ∈ M, LimbsLt q n m) ∧
        (∀ j, j < M.length → evalB q (n + 1) fFull ∣ (evalB q n x1) ^ (offset + j) - evalB q n (M.getD j 0))
  | 0, _, _, _, _ => ⟨rfl, fun _ h => by simp [buildPowers] at h,
      fun _ hj => by simp [buildPowers] at hj⟩
  | k + 1, offset, cur, hcur, hdvd => by
    have hmul := polyMulFast_sound hq_prime hq_lt hn2 hn100 hfPos hfNeg hfFull_eq hf_neg_sum
      hinv_lt hinv_chk hcur hx1
    have hdvd_next : evalB q (n + 1) fFull ∣ (evalB q n x1) ^ (offset + 1) -
        evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg cur x1) := by
      have h1 := dvd_mul_of_dvd_left hdvd (evalB q n x1)
      have h2 := dvd_add h1 hmul.2
      have hrew : ((evalB q n x1) ^ offset - evalB q n cur) * evalB q n x1 +
          (evalB q n cur * evalB q n x1 - evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg cur x1)) =
          (evalB q n x1) ^ (offset + 1) - evalB q n (polyMulFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg cur x1) := by
        rw [pow_succ]; ring
      rwa [hrew] at h2
    have ih := buildPowers_sound hq_prime hq_lt hn2 hn100 hfPos hfNeg hfFull_eq hf_neg_sum
      hinv_lt hinv_chk hx1 k (offset + 1) _ hmul.1 hdvd_next
    dsimp [buildPowers]
    refine ⟨by simp [ih.1], ?_, ?_⟩
    · intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm'
      · exact hcur
      · exact ih.2.1 m hm'
    · intro j hj
      cases j with
      | zero => simpa using hdvd
      | succ j =>
        simp only [Nat.succ_lt_succ_iff] at hj
        rw [show offset + (j + 1) = (offset + 1) + j by omega]
        exact ih.2.2 j hj

private def matVecAux (acc : Nat) : List Nat → Nat → Nat
  | [], _ => acc
  | m :: ms, x => matVecAux (acc + (x % B) * m) ms (x / B)

private def matVec4 (acc : Nat) : List Nat → Nat → Nat
  | m0 :: m1 :: m2 :: m3 :: ms, x =>
    let x1 := x / B
    let x2 := x1 / B
    let x3 := x2 / B
    matVec4 (acc + (x % B) * m0 + (x1 % B) * m1 + (x2 % B) * m2 + (x3 % B) * m3) ms (x3 / B)
  | m :: ms, x => matVec4 (acc + (x % B) * m) ms (x / B)
  | [], _ => acc

private lemma matVec4_eq (acc : Nat) (M : List Nat) (x : Nat) :
    matVec4 acc M x = matVecAux acc M x := by
  match M with
  | [] => rfl
  | [m0] => simp [matVec4, matVecAux]
  | [m0, m1] => simp [matVec4, matVecAux]
  | [m0, m1, m2] => simp [matVec4, matVecAux]
  | m0 :: m1 :: m2 :: m3 :: ms =>
    dsimp [matVec4, matVecAux]
    exact matVec4_eq _ ms _
termination_by M.length

private lemma matVecAux_add (acc : Nat) (M : List Nat) (x : Nat) :
    matVecAux acc M x = acc + matVecAux 0 M x := by
  induction M generalizing acc x with
  | nil => simp [matVecAux]
  | cons m ms ih =>
    rw [matVecAux, matVecAux, ih (acc + x % B * m), ih (0 + x % B * m)]
    ring

private lemma comp_X_pow_q (q : Nat) [Fact q.Prime] (h : (ZMod q)[X]) :
    h.comp (X ^ q) = h ^ q := by
  induction h using Polynomial.induction_on with
  | C c => simp [← map_pow, ZMod.pow_card]
  | add h₁ h₂ ih₁ ih₂ =>
    simp only [Polynomial.add_comp, ih₁, ih₂, add_pow_char]
  | monomial k c _ =>
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp, mul_pow,
      ← map_pow, ZMod.pow_card]
    rw [← pow_mul, ← pow_mul, mul_comm q (k + 1)]

private lemma dvd_comp_sub_comp {R : Type*} [CommRing R] (f a b h : R[X])
    (hab : f ∣ a - b) : f ∣ h.comp a - h.comp b := by
  induction h using Polynomial.induction_on with
  | C c => simp
  | add h₁ h₂ ih₁ ih₂ =>
    simp only [Polynomial.add_comp]
    have := dvd_add ih₁ ih₂
    rwa [show h₁.comp a - h₁.comp b + (h₂.comp a - h₂.comp b) = h₁.comp a + h₂.comp a - (h₁.comp b + h₂.comp b) by ring] at this
  | monomial k c _ =>
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_trans hab (sub_dvd_pow_sub_pow a b (k + 1))) _

private lemma matVecAux_sound {q n : Nat} (hq_prime : Nat.Prime q) (hq_lt : q < 3600)
    (hn100 : n ≤ 100) (hn_pos : 1 ≤ n) (f x1_poly : (ZMod q)[X]) :
    ∀ (M : List Nat) (offset x : Nat),
      M.length ≤ n →
      LimbsLt q M.length x →
      (∀ m ∈ M, LimbsLt q n m) →
      (∀ j, j < M.length → f ∣ x1_poly ^ (offset + j) - evalB q n (M.getD j 0)) →
      LimbsLt (M.length * (q * q) + 1) n (matVecAux 0 M x) ∧
        f ∣ x1_poly ^ offset * (evalB q M.length x).comp x1_poly - evalB q n (matVecAux 0 M x)
  | [], offset, x, _, hx, _, _ => by
    rw [hx]
    simp only [matVecAux, List.length_nil, Nat.zero_mul, zero_add, Polynomial.zero_comp,
      mul_zero, evalB_zero, sub_self, dvd_zero, and_true]
    exact LimbsLt_zero 1 n Nat.one_pos
  | m :: ms, offset, x, hlen, hx, hm_lt, hm_dvd => by
    have hq_pos : 0 < q := hq_prime.pos
    have hq2_pos : 0 < q * q := Nat.mul_pos hq_pos hq_pos
    have hq2_le : q * q ≤ 3600 * 3600 := Nat.mul_le_mul hq_lt.le hq_lt.le
    have hB_big : 100 * (3600 * 3600) + 1 ≤ B := by decide
    have hih := matVecAux_sound hq_prime hq_lt hn100 hn_pos f x1_poly ms (offset + 1) (x / B)
      (by simp at hlen; omega) hx.2 (fun y hy => hm_lt y (by simp [hy]))
      (fun j hj => by
        rw [show offset + 1 + j = offset + (j + 1) by omega]
        exact hm_dvd (j + 1) (by simp; omega))
    have hm0 : LimbsLt q n m := hm_lt m (by simp)
    have hcm := evalB_const_mul (q := q) hx.1 hm0 (by
      have : q * q ≤ 100 * (3600 * 3600) := by nlinarith
      omega)
    have hsum_b : q * q + (ms.length * (q * q) + 1) = (ms.length + 1) * (q * q) + 1 := by ring
    have hadd := evalB_add (q := q) hcm.1 hih.1 (by
      rw [hsum_b]
      have hml : (ms.length + 1) ≤ 100 := by simp at hlen; omega
      have : (ms.length + 1) * (q * q) + 1 ≤ 100 * (3600 * 3600) + 1 := by
        have := Nat.mul_le_mul hml hq2_le
        omega
      omega)
    have hmat_eq : matVecAux 0 (m :: ms) x = (x % B) * m + matVecAux 0 ms (x / B) := by
      rw [matVecAux, zero_add, matVecAux_add]
    refine ⟨by rw [hmat_eq]; simpa [hsum_b] using hadd.1, ?_⟩
    rw [hmat_eq, hadd.2, hcm.2]
    have hdvd0 : f ∣ x1_poly ^ offset - evalB q n m := by simpa using hm_dvd 0 (by simp)
    have hdvd_t1 : f ∣ C ((x % B : Nat) : ZMod q) * (x1_poly ^ offset - evalB q n m) :=
      dvd_mul_of_dvd_right hdvd0 _
    have hdvd_sum := dvd_add hdvd_t1 hih.2
    have hcomp_eq : (evalB q (ms.length + 1) x).comp x1_poly =
        C ((x % B : Nat) : ZMod q) + x1_poly * (evalB q ms.length (x / B)).comp x1_poly := by
      simp [evalB, Polynomial.add_comp, Polynomial.mul_comp]
    rw [List.length_cons, hcomp_eq]
    have hrew : C ((x % B : Nat) : ZMod q) * (x1_poly ^ offset - evalB q n m) +
        (x1_poly ^ (offset + 1) * (evalB q ms.length (x / B)).comp x1_poly - evalB q n (matVecAux 0 ms (x / B))) =
        x1_poly ^ offset * (C ((x % B : Nat) : ZMod q) + x1_poly * (evalB q ms.length (x / B)).comp x1_poly) -
        (C ((x % B : Nat) : ZMod q) * evalB q n m + evalB q n (matVecAux 0 ms (x / B))) := by
      rw [pow_succ]; ring
    rwa [hrew] at hdvd_sum

private def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (r, e) :: rest => r ^ e * prodPow rest

private lemma dvd_prodPow (fs : List (Nat × Nat))
    (hprimes : ∀ re ∈ fs, Nat.Prime re.1) (r : Nat) (hr : Nat.Prime r)
    (hdvd : r ∣ prodPow fs) : ∃ re ∈ fs, r = re.1 := by
  induction fs with
  | nil =>
    simp only [prodPow] at hdvd
    exact absurd hdvd hr.not_dvd_one
  | cons re rest ih =>
    simp only [prodPow] at hdvd
    rcases hr.dvd_mul.mp hdvd with h1 | h2
    · have hqr : r ∣ re.1 := hr.dvd_of_dvd_pow h1
      have hre : Nat.Prime re.1 := hprimes re (by simp)
      refine ⟨re, by simp, ?_⟩
      exact (hre.eq_one_or_self_of_dvd r hqr).resolve_left hr.ne_one
    · obtain ⟨x, hx_mem, hrx⟩ := ih (fun y hy => hprimes y (by simp [hy])) h2
      exact ⟨x, by simp [hx_mem], hrx⟩

private def frobStepLoop (q n : Nat) (M : List Nat) (fFull : Nat)
    : Nat → Nat → Nat → List (Nat × Nat × List Nat × List Nat) → Bool
  | 0, _, cur, targets => (cur == B) && targets.isEmpty
  | rem + 1, k, cur, targets =>
    let cur' := normPacked4 q n (matVec4 0 M cur)
    match targets with
    | [] => frobStepLoop q n M fFull rem (k + 1) cur' []
    | (r, _, uL, vL) :: rest =>
      if n / r == k then
        let g := normPacked4 q n (cur' + (q - 1) * B)
        let u := packList uL
        let v := packList vL
        if normPacked4 q (2 * n) (u * fFull + v * g) == 1 then
          frobStepLoop q n M fFull rem (k + 1) cur' rest
        else false
      else frobStepLoop q n M fFull rem (k + 1) cur' targets

private lemma frobStepLoop_sound {q n fFull fPos : Nat}
    (hq_prime : Nat.Prime q) (hq_lt : q < 3600) (hn2 : 2 ≤ n) (hn100 : n ≤ 100)
    (hfPos : LimbsLt q n fPos) (hfFull_eq : fFull = fPos + B ^ n)
    (M : List Nat) (hM_len : M.length = n)
    (hM_lt : ∀ m ∈ M, LimbsLt q n m)
    (x1 : Nat) (hM_dvd : ∀ j, j < M.length → evalB q (n + 1) fFull ∣ (evalB q n x1) ^ j - evalB q n (M.getD j 0))
    (hx1_frob : evalB q (n + 1) fFull ∣ X ^ q - evalB q n x1) :
    ∀ rem k cur targets,
      1 ≤ k →
      LimbsLt q n cur →
      evalB q (n + 1) fFull ∣ X ^ (q ^ (k - 1)) - evalB q n cur →
      (∀ t ∈ targets, t.2.2.1.length ≤ n ∧ (∀ c ∈ t.2.2.1, c < q) ∧
                       t.2.2.2.length ≤ n ∧ (∀ c ∈ t.2.2.2, c < q)) →
      frobStepLoop q n M fFull rem k cur targets = true →
      evalB q (n + 1) fFull ∣ X ^ (q ^ (k - 1 + rem)) - X ∧
        (∀ t ∈ targets, IsCoprime (evalB q (n + 1) fFull) (X ^ (q ^ (n / t.1)) - X)) := by
  have : Fact q.Prime := ⟨hq_prime⟩
  have hq_pos : 0 < q := hq_prime.pos
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hqB : q ≤ B := by
    have h3600 : 3600 ≤ B := by decide
    omega
  have hB_big : 100 * (3600 * 3600) ≤ B := by decide
  have hq2_le : q * q ≤ 3600 * 3600 := Nat.mul_le_mul hq_lt.le hq_lt.le
  have hfFull_lt : LimbsLt q (n + 1) fFull := hfFull_eq ▸ LimbsLt_add_B_pow hq_ge2 hqB hfPos
  set f := evalB q (n + 1) fFull
  intro rem
  induction rem with
  | zero =>
    intro k cur targets _ _ hdvd _ hchk
    simp only [frobStepLoop, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    refine ⟨?_, fun _ ht => by simp at ht⟩
    have hB1 : evalB q n B = X := by simpa [pow_one] using evalB_B_pow q 1 n (by omega)
    rw [Nat.add_zero]
    rwa [hB1] at hdvd
  | succ rem ih =>
    intro k cur targets hk hcur hdvd htargets hchk
    set cur' := normPacked4 q n (matVec4 0 M cur)
    have hmat := matVecAux_sound hq_prime hq_lt hn100 (by omega) f (evalB q n x1) M 0 cur
      (by omega) (hM_len ▸ hcur) hM_lt (by simpa using hM_dvd)
    have hcur'_eq : cur' = normPacked q n (matVecAux 0 M cur) := by
      dsimp [cur']; rw [matVec4_eq, normPacked4_eq]
    have hcur'_norm := evalB_normPacked q n (matVecAux 0 M cur) hq_pos hqB
    have hcur'_lt : LimbsLt q n cur' := hcur'_eq ▸ hcur'_norm.1
    have hcur'_ev : evalB q n cur' = evalB q n (matVecAux 0 M cur) := hcur'_eq ▸ hcur'_norm.2
    have hcur'_dvd : f ∣ X ^ (q ^ k) - evalB q n cur' := by
      have hcomp1 : f ∣ (evalB q n cur).comp (X ^ q) - (evalB q n cur).comp (evalB q n x1) :=
        dvd_comp_sub_comp f (X ^ q) (evalB q n x1) (evalB q n cur) hx1_frob
      rw [comp_X_pow_q] at hcomp1
      have hpow_q : f ∣ (X ^ (q ^ (k - 1))) ^ q - (evalB q n cur) ^ q :=
        dvd_trans hdvd (sub_dvd_pow_sub_pow _ _ q)
      rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega] at hpow_q
      have hmat2 : f ∣ (evalB q n cur).comp (evalB q n x1) - evalB q n cur' := by
        have hm := hmat.2
        simp only [hM_len, pow_zero, one_mul] at hm
        rwa [hcur'_ev]
      have htot := dvd_add (dvd_add hpow_q hcomp1) hmat2
      rwa [sub_add_sub_cancel, sub_add_sub_cancel] at htot
    have hstep_k : k - 1 + (rem + 1) = k + 1 - 1 + rem := by omega
    cases targets with
    | nil =>
      dsimp only [frobStepLoop] at hchk
      have hih := ih (k + 1) cur' [] (by omega) hcur'_lt (by simpa using hcur'_dvd)
        (fun _ h => by simp at h) hchk
      exact ⟨hstep_k ▸ hih.1, fun _ h => by simp at h⟩
    | cons t rest =>
      rcases t with ⟨r, e, uL, vL⟩
      dsimp only [frobStepLoop] at hchk
      by_cases hmatch : (n / r == k) = true
      · rw [hmatch, if_pos rfl] at hchk
        have hnr_eq : n / r = k := beq_iff_eq.mp hmatch
        set g := normPacked4 q n (cur' + (q - 1) * B)
        set u := packList uL
        set v := packList vL
        have hbez : normPacked4 q (2 * n) (u * fFull + v * g) = 1 := by
          by_cases hb : (normPacked4 q (2 * n) (u * fFull + v * g) == 1) = true
          · exact beq_iff_eq.mp hb
          · simp [hb] at hchk
        have hchk_rest : frobStepLoop q n M fFull rem (k + 1) cur' rest = true := by
          simpa [hbez] using hchk
        have hih := ih (k + 1) cur' rest (by omega) hcur'_lt (by simpa using hcur'_dvd)
          (fun y hy => htargets y (by simp [hy])) hchk_rest
        have ht0 := htargets (r, e, uL, vL) (by simp)
        have hu_lt : LimbsLt q n u := LimbsLt_packList hq_pos hqB uL n ht0.1 ht0.2.1
        have hv_lt : LimbsLt q n v := LimbsLt_packList hq_pos hqB vL n ht0.2.2.1 ht0.2.2.2
        have hg_norm := evalB_normPacked q n (cur' + (q - 1) * B) hq_pos hqB
        have hg_eq_norm : g = normPacked q n (cur' + (q - 1) * B) := by dsimp [g]; rw [normPacked4_eq]
        have hg_lt : LimbsLt q n g := hg_eq_norm ▸ hg_norm.1
        have hB_lt : LimbsLt q n B := by
          simpa [pow_one] using LimbsLt_B_pow q 1 n hq_ge2 (by omega)
        have hq1B_cm := evalB_const_mul (q := q) (mc := q) (by omega : q - 1 < q) hB_lt
          (by have hqq : q * q ≤ 3600 * 3600 := Nat.mul_le_mul hq_lt.le hq_lt.le; omega)
        have hg_add := evalB_add (q := q) hcur'_lt hq1B_cm.1 (by
          have h1 : q + q * q ≤ 3600 + 3600 * 3600 := by nlinarith
          have h2 : 3600 + 3600 * 3600 ≤ B := by decide
          omega)
        have hg_poly : evalB q n g = evalB q n cur' - X := by
          have hB1 : evalB q n B = X := by simpa [pow_one] using evalB_B_pow q 1 n (by omega)
          rw [hg_eq_norm, hg_norm.2, hg_add.2, hq1B_cm.2, hB1]
          have hqm1 : ((q - 1 : Nat) : ZMod q) = -1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, ZMod.natCast_self, zero_sub]
          rw [hqm1, map_neg, map_one]
          ring
        have huf := evalB_mul (q := q) hq_pos hq_pos (by omega) (by omega) hu_lt hfFull_lt
          (le_trans (Nat.mul_le_mul hn100 hq2_le) hB_big)
        have hvg := evalB_mul (q := q) hq_pos hq_pos (by omega) (by omega) hv_lt hg_lt
          (le_trans (Nat.mul_le_mul hn100 hq2_le) hB_big)
        have hvg_ext := LimbsLt_mono_d (Nat.mul_pos (by omega) (Nat.mul_pos hq_pos hq_pos))
          (by omega : n + n - 1 ≤ n + (n + 1) - 1) hvg.1
        have hvg_ev := evalB_mono_d (q := q) (by omega : n + n - 1 ≤ n + (n + 1) - 1) hvg.1
        have hsum_add := evalB_add (q := q) huf.1 hvg_ext (by
          have : n * (q * q) + n * (q * q) ≤ 2 * 100 * (3600 * 3600) := by
            have := Nat.mul_le_mul hn100 hq2_le; omega
          have h2b : 2 * 100 * (3600 * 3600) ≤ B := by decide
          omega)
        have heq2n : n + (n + 1) - 1 = 2 * n := by omega
        rw [heq2n] at hsum_add huf hvg_ev
        have hbez_norm := evalB_normPacked q (2 * n) (u * fFull + v * g) hq_pos hqB
        have hbez_id : evalB q n u * f + evalB q n v * (evalB q n cur' - X) = 1 := by
          have h1 : evalB q (2 * n) (u * fFull + v * g) = 1 := by
            rw [← hbez_norm.2, ← normPacked4_eq, hbez, evalB_one q (2 * n) (by omega)]
          rw [hsum_add.2, huf.2, hvg_ev, hvg.2, hg_poly] at h1
          exact h1
        obtain ⟨w, hw⟩ := hcur'_dvd
        have hcop_nr : IsCoprime f (X ^ (q ^ (n / r)) - X) := by
          rw [hnr_eq]
          refine ⟨evalB q n u - evalB q n v * w, evalB q n v, ?_⟩
          have hcur'_eq_sub : evalB q n cur' - X = (X ^ (q ^ k) - X) - w * f := by
            have : evalB q n cur' = X ^ (q ^ k) - w * f := by rw [mul_comm w f, ← hw]; ring
            rw [this]; ring
          rw [hcur'_eq_sub] at hbez_id
          linear_combination hbez_id
        refine ⟨hstep_k ▸ hih.1, fun y hy => ?_⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · exact hcop_nr
        · exact hih.2 y hy'
      · rw [if_neg hmatch] at hchk
        have hih := ih (k + 1) cur' ((r, e, uL, vL) :: rest) (by omega) hcur'_lt (by simpa using hcur'_dvd)
          htargets hchk
        exact ⟨hstep_k ▸ hih.1, hih.2⟩

private def checkEntry (n q : Nat) (invFSList : List Nat)
    (targets : List (Nat × Nat × List Nat × List Nat)) : Bool :=
  (2 ≤ n) && (n ≤ 100) && (q < 3600) && isPrimeFast q && (q ≤ (n + 4) * (n + 5) + 1) &&
  (invFSList.length ≤ n - 1) && (invFSList.all (· < q)) &&
  (prodPow (targets.map (fun t => (t.1, t.2.1))) == n) &&
  targets.all (fun t => t.1 < 3600 && isPrimeFast t.1 &&
    t.2.2.1.length ≤ n && t.2.2.1.all (· < q) &&
    t.2.2.2.length ≤ n && t.2.2.2.all (· < q)) &&
  let fCoeffs := ((primes100.take n).reverse).map (· % q)
  let fPos := packList fCoeffs
  let fFull := fPos + B ^ n
  let fNeg := packList (fCoeffs.map (fun c => (q - c) % q))
  let invFS := packList invFSList
  let shiftN := B ^ n
  let shiftNm2 := B ^ (n - 2)
  (normPacked4 q (n - 1) ((invFS * fFull) / shiftN) == B ^ (n - 2)) &&
  let x1 := polyPowFast q n shiftN shiftNm2 invFS fNeg B 13 q
  let M := buildPowers q n shiftN shiftNm2 invFS fNeg x1 n 1
  frobStepLoop q n M fFull n 1 B targets

private lemma map_P_eq (n q : Nat) (hn1 : 1 ≤ n) (hn2 : n ≤ 100) (hq : 0 < q) (hqB : q ≤ B) :
    ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) =
      X ^ n + evalB q n (packList (((primes100.take n).reverse).map (· % q))) := by
  set L := ((primes100.take n).reverse).map (· % q)
  have hlen_take : (primes100.take n).length = n := by
    simp [List.length_take, primes100_len, Nat.min_eq_left hn2]
  have hlen_L : L.length = n := by
    simp [L, List.length_map, List.length_reverse, primes100_len, Nat.min_eq_left hn2]
  have hmem_L : ∀ c ∈ L, c < B := by
    intro c hc
    simp only [L, List.mem_map] at hc
    rcases hc with ⟨a, _, rfl⟩
    exact lt_of_lt_of_le (Nat.mod_lt a hq) hqB
  have hev := evalB_packList q L n (le_of_eq hlen_L) hmem_L
  rw [hev, hlen_L]
  simp only [OMA.S_oeis_a224480.P, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, eq_intCast, Int.cast_natCast]
  congr 1
  refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k₁ hk₁ k₂ hk₂ h
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    refine ⟨n - i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hi : n - k < L.length := by rw [hlen_L]; omega
    have hget : L.getD (n - k) 0 = primes100.getD (k - 1) 0 % q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      simp only [Option.getD_some, L, List.getElem_map, List.getElem_reverse,
        hlen_take, List.getElem_take]
      have hidx : n - 1 - (n - k) = k - 1 := by omega
      have hk1 : k - 1 < primes100.length := by rw [primes100_len]; omega
      simp only [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
    rw [hget, ZMod.natCast_mod, ← nthPrime_eq_getD k hk.1 (le_trans hk.2 hn2),
      Polynomial.map_natCast, Polynomial.C_eq_natCast]

private lemma checkEntry_sound (n q : Nat) (invFSList : List Nat)
    (targets : List (Nat × Nat × List Nat × List Nat))
    (hchk : checkEntry n q invFSList targets = true) :
    q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
      Irreducible ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, and_assoc] at hchk
  rcases hchk with ⟨hn2, hn100, hq_lt, hq_fast, hq_bd, hinv_len, hinv_lt, hprod, ht_all, hinv_chk, hfrob⟩
  have hq_prime : Nat.Prime q := (isPrimeFast_iff q hq_lt).mp hq_fast
  have hq_pos : 0 < q := hq_prime.pos
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hqB : q ≤ B := by
    have h3600 : 3600 ≤ B := by decide
    omega
  have : Fact q.Prime := ⟨hq_prime⟩
  let fCoeffs := ((primes100.take n).reverse).map (· % q)
  let fPos := packList fCoeffs
  let fFull := fPos + B ^ n
  let fNeg := packList (fCoeffs.map (fun c => (q - c) % q))
  let invFS := packList invFSList
  have hfC_len : fCoeffs.length = n := by
    simp [fCoeffs, List.length_map, List.length_reverse, List.length_take, primes100_len, Nat.min_eq_left hn100]
  have hfC_lt : ∀ c ∈ fCoeffs, c < q := by
    intro c hc
    simp only [fCoeffs, List.mem_map] at hc
    rcases hc with ⟨a, _, rfl⟩
    exact Nat.mod_lt a hq_pos
  have hfPos_lt : LimbsLt q n fPos := LimbsLt_packList hq_pos hqB fCoeffs n (le_of_eq hfC_len) hfC_lt
  have hfNeg_len : (fCoeffs.map (fun c => (q - c) % q)).length = n := by
    simp [hfC_len]
  have hfNeg_lt : LimbsLt q n fNeg := LimbsLt_packList hq_pos hqB _ n (le_of_eq hfNeg_len) (by
    intro c hc; simp only [List.mem_map] at hc; rcases hc with ⟨a, _, rfl⟩; exact Nat.mod_lt _ hq_pos)
  have hf_neg_sum : evalB q n fPos + evalB q n fNeg = 0 := by
    have hm1 : ∀ c ∈ fCoeffs, c < B := fun c hc => lt_of_lt_of_le (hfC_lt c hc) hqB
    have hm2 : ∀ c ∈ fCoeffs.map (fun c => (q - c) % q), c < B := by
      intro c hc; simp only [List.mem_map] at hc; rcases hc with ⟨a, _, rfl⟩; exact lt_of_lt_of_le (Nat.mod_lt _ hq_pos) hqB
    rw [evalB_packList q fCoeffs n (le_of_eq hfC_len) hm1,
        evalB_packList q (fCoeffs.map (fun c => (q - c) % q)) n (le_of_eq hfNeg_len) hm2]
    rw [hfC_len, hfNeg_len, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hi' : i < fCoeffs.length := by rw [hfC_len]; exact hi
    have hget : (fCoeffs.map (fun c => (q - c) % q)).getD i 0 = (q - fCoeffs.getD i 0) % q := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simpa using hi'), List.getElem?_eq_getElem hi']
      simp
    rw [hget, ← add_mul, ← map_add]
    have hle : fCoeffs.getD i 0 < q := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      exact hfC_lt _ (List.getElem_mem hi')
    have hsum_q : ((fCoeffs.getD i 0 : Nat) : ZMod q) + (((q - fCoeffs.getD i 0) % q : Nat) : ZMod q) = 0 := by
      rw [ZMod.natCast_mod, ← Nat.cast_add, Nat.add_sub_of_le hle.le, ZMod.natCast_self]
    rw [hsum_q, map_zero, zero_mul]
  have hinv_lt' : LimbsLt q (n - 1) invFS := LimbsLt_packList hq_pos hqB invFSList (n - 1) hinv_len hinv_lt
  have hinv_chk' : normPacked q (n - 1) ((invFS * fFull) / B ^ n) = B ^ (n - 2) := by
    rw [← normPacked4_eq]
    exact hinv_chk
  have hB_lt : LimbsLt q n B := by simpa [pow_one] using LimbsLt_B_pow q 1 n hq_ge2 (by omega)
  let x1 := polyPowFast q n (B ^ n) (B ^ (n - 2)) invFS fNeg B 13 q
  have hx1 := polyPowFast_sound hq_prime hq_lt hn2 hn100 hfPos_lt hfNeg_lt rfl hf_neg_sum
    hinv_lt' hinv_chk' hB_lt 13 q
  have hq_13 : q < 2 ^ 13 := by omega
  have hB_ev : evalB q n B = X := by simpa [pow_one] using evalB_B_pow q 1 n (by omega)
  have hx1_frob : evalB q (n + 1) fFull ∣ X ^ q - evalB q n x1 := by
    have h := hx1.2 hq_13
    rwa [hB_ev] at h
  have hB_zero : evalB q (n + 1) fFull ∣ (evalB q n x1) ^ 0 - evalB q n 1 := by
    rw [pow_zero, evalB_one q n (by omega), sub_self]
    exact dvd_zero _
  have h1_lt : LimbsLt q n 1 := by
    simpa [pow_zero] using LimbsLt_B_pow q 0 n hq_ge2 (by omega)
  have hM := buildPowers_sound hq_prime hq_lt hn2 hn100 hfPos_lt hfNeg_lt rfl hf_neg_sum
    hinv_lt' hinv_chk' hx1.1 n 0 1 h1_lt hB_zero
  have hB_dvd0 : evalB q (n + 1) fFull ∣ X ^ (q ^ (1 - 1)) - evalB q n B := by
    rw [Nat.sub_self, pow_zero, pow_one, hB_ev, sub_self]
    exact dvd_zero _
  have ht_bounds : ∀ t ∈ targets, t.2.2.1.length ≤ n ∧ (∀ c ∈ t.2.2.1, c < q) ∧
      t.2.2.2.length ≤ n ∧ (∀ c ∈ t.2.2.2, c < q) := by
    intro t ht
    have h := ht_all t ht
    exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
  have hfrob_res := frobStepLoop_sound hq_prime hq_lt hn2 hn100 hfPos_lt rfl
    (buildPowers q n (B ^ n) (B ^ (n - 2)) invFS fNeg x1 n 1) hM.1 hM.2.1 x1
    (fun j hj => by simpa using hM.2.2 j hj) hx1_frob n 1 B targets (le_refl 1) hB_lt hB_dvd0 ht_bounds hfrob
  have hf_eq_P : evalB q (n + 1) fFull = (OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q)) := by
    rw [map_P_eq n q (by omega) hn100 hq_pos hqB]
    exact evalB_add_B_pow hq_ge2 hqB hfPos_lt
  have hf_monic : ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))).Monic := by
    rw [← hf_eq_P, evalB_add_B_pow hq_ge2 hqB hfPos_lt]
    exact Polynomial.monic_X_pow_add (evalB_degree_lt q n fPos)
  have hf_deg : ((OMA.S_oeis_a224480.P n).map (Int.castRingHom (ZMod q))).natDegree = n := by
    rw [← hf_eq_P, evalB_add_B_pow hq_ge2 hqB hfPos_lt]
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt]
    · exact Polynomial.natDegree_X_pow n
    · rw [Polynomial.degree_X_pow]
      exact evalB_degree_lt q n fPos
  refine ⟨hq_prime, hq_bd, ?_⟩
  apply rabin_irreducible q _ hf_monic (by omega)
  · rw [hf_deg, ← hf_eq_P]
    simpa using hfrob_res.1
  · intro r hr_prime hr_dvd
    have hfs_primes : ∀ re ∈ targets.map (fun t => (t.1, t.2.1)), Nat.Prime re.1 := by
      intro re hre
      simp only [List.mem_map] at hre
      rcases hre with ⟨t, ht, rfl⟩
      exact (isPrimeFast_iff t.1 (ht_all t ht).1).mp (ht_all t ht).2.1
    have hr_dvd_prod : r ∣ prodPow (targets.map (fun t => (t.1, t.2.1))) := by
      rw [hf_deg] at hr_dvd
      rwa [hprod]
    obtain ⟨re, hre_mem, rfl⟩ := dvd_prodPow _ hfs_primes r hr_prime hr_dvd_prod
    simp only [List.mem_map] at hre_mem
    rcases hre_mem with ⟨t, ht, hre_eq⟩
    have ht1 : t.1 = re.1 := congrArg Prod.fst hre_eq
    rw [← ht1, hf_deg, ← hf_eq_P]
    exact hfrob_res.2 t ht

private abbrev Entry := Nat × Nat × List Nat × List (Nat × Nat × List Nat × List Nat)

private def chunk0 : List Entry := [
  (2, 5, [1], [(2, 1, [3], [4, 4])]),
  (3, 2, [0, 1], [(3, 1, [1], [1, 1])]),
  (4, 5, [1, 3, 1], [(2, 2, [3, 1, 4], [1, 2, 0, 3])]),
  (5, 2, [1, 1, 0, 1], [(5, 1, [1], [1, 0, 1, 1])]),
  (6, 59, [2, 58, 1, 57, 1], [(3, 1, [39, 38, 20, 16, 57], [1, 29, 36, 22, 33, 56]), (2, 1, [53, 19, 43, 19, 1], [12, 46, 39, 41, 26, 54])])
]

private lemma fst0 : chunk0.map Prod.fst = List.range' 2 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk0 : chunk0.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk1 : List Entry := [
  (7, 2, [1, 0, 1, 1, 0, 1], [(7, 1, [1], [1, 0, 1, 0, 1, 1])]),
  (8, 43, [7, 40, 2, 42, 1, 41, 1], [(2, 3, [0, 10, 30, 29, 3, 20, 30], [19, 16, 25, 31, 22, 25, 15, 23])]),
  (9, 13, [3, 7, 10, 2, 12, 1, 11, 1], [(3, 2, [5, 7, 11, 10, 1, 12, 2, 10], [8, 3, 0, 3, 6, 8, 12, 2, 12])]),
  (10, 3, [1, 2, 1, 0, 2, 2, 1, 1, 1], [(5, 1, [2, 2, 1, 1, 1, 2, 2, 2], [2, 2, 1, 2, 0, 0, 0, 0, 1]), (2, 1, [0, 1, 0, 2, 2, 0, 1, 2, 2], [2, 0, 1, 1, 0, 2, 2, 2, 0, 2])]),
  (11, 5, [4, 3, 0, 2, 2, 2, 4, 1, 3, 1], [(11, 1, [1, 4, 4, 0, 2], [3, 3, 2, 2, 3, 0, 3, 3, 0, 1, 3])])
]

private lemma fst1 : chunk1.map Prod.fst = List.range' 7 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk1 : chunk1.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk2 : List Entry := [
  (12, 67, [26, 46, 13, 57, 7, 64, 2, 66, 1, 65, 1], [(3, 1, [58, 37, 42, 47, 16, 9, 21, 26, 53, 25, 25], [36, 55, 5, 22, 4, 0, 54, 28, 15, 61, 63, 56]), (2, 2, [9, 11, 28, 56, 37, 50, 4, 10, 46, 7, 28], [33, 57, 34, 18, 66, 30, 27, 38, 11, 44, 22, 46])]),
  (13, 2, [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(13, 1, [1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1])]),
  (14, 5, [3, 2, 1, 4, 3, 0, 2, 2, 2, 4, 1, 3, 1], [(7, 1, [2, 4, 4, 4, 2, 1, 3, 3, 2, 2, 2, 1, 3], [0, 4, 1, 2, 3, 0, 0, 0, 0, 0, 2, 0, 3, 4]), (2, 1, [0, 0, 4, 0, 2, 2, 3, 4, 4, 3, 4], [3, 1, 4, 3, 3, 2, 4, 3, 2, 1, 2, 2, 2])]),
  (15, 2, [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(5, 1, [1, 0, 0, 0, 0, 0, 1, 1], [1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1]), (3, 1, [1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1], [1, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1])]),
  (16, 109, [18, 29, 53, 76, 26, 88, 13, 99, 7, 106, 2, 108, 1, 107, 1], [(2, 4, [48, 38, 73, 77, 22, 78, 90, 16, 107, 69, 96, 11, 40, 9, 64], [24, 65, 90, 89, 94, 35, 43, 50, 102, 78, 27, 25, 25, 62, 98, 54])])
]

private lemma fst2 : chunk2.map Prod.fst = List.range' 12 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk2 : chunk2.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk3 : List Entry := [
  (17, 43, [22, 41, 6, 10, 10, 26, 22, 13, 33, 7, 40, 2, 42, 1, 41, 1], [(17, 1, [7, 23, 6, 3, 8, 36, 38, 32, 35, 37, 21, 18, 37, 38, 15, 42], [34, 33, 28, 13, 22, 31, 10, 10, 3, 29, 8, 33, 18, 35, 31, 24, 3])]),
  (18, 157, [97, 121, 127, 77, 53, 124, 26, 136, 13, 147, 7, 154, 2, 156, 1, 155, 1], [(3, 2, [18, 148, 31, 123, 32, 61, 58, 147, 137, 50, 22, 64, 34, 13, 6, 6, 99], [63, 17, 103, 132, 48, 102, 66, 12, 144, 100, 99, 14, 113, 2, 89, 52, 51, 75]), (2, 1, [15, 35, 150, 53, 145, 32, 66, 21, 77, 81, 90, 96, 62, 136, 139, 43, 76], [40, 147, 50, 59, 45, 39, 1, 53, 69, 53, 65, 43, 139, 137, 74, 0, 89, 58])]),
  (19, 17, [2, 16, 11, 8, 5, 2, 1, 9, 13, 13, 7, 7, 14, 2, 16, 1, 15, 1], [(19, 1, [16, 8, 5, 10, 8, 6, 13, 1, 9, 11, 10, 8, 13, 11, 13, 9], [16, 16, 0, 16, 4, 6, 13, 16, 6, 14, 11, 2, 13, 9, 0, 4, 3, 8])]),
  (20, 3, [2, 2, 2, 2, 1, 1, 2, 0, 2, 0, 1, 2, 1, 0, 2, 2, 1, 1, 1], [(5, 1, [0, 1, 1, 1, 1, 2, 0, 0, 2, 0, 2, 1, 0, 2, 2, 1, 2, 0, 2], [2, 1, 1, 0, 0, 2, 0, 2, 0, 2, 1, 2, 2, 1, 1, 1, 2, 1, 2, 2]), (2, 2, [0, 2, 1, 1, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 2], [1, 1, 1, 1, 1, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 1, 1, 0, 0, 2])]),
  (21, 131, [22, 3, 38, 123, 69, 127, 51, 53, 98, 26, 110, 13, 121, 7, 128, 2, 130, 1, 129, 1], [(7, 1, [55, 54, 19, 113, 37, 69, 98, 62, 124, 1, 75, 128, 99, 37, 115, 93, 75, 29, 83, 77], [81, 10, 38, 118, 115, 109, 39, 121, 76, 67, 96, 44, 53, 66, 116, 59, 13, 102, 11, 90, 52]), (3, 1, [69, 20, 114, 66, 74, 69, 3, 60, 10, 110, 64, 48, 94, 98, 13, 89, 116, 102, 0, 44], [26, 63, 67, 71, 95, 37, 29, 97, 55, 69, 127, 71, 42, 48, 73, 104, 9, 63, 107, 83, 66])])
]

private lemma fst3 : chunk3.map Prod.fst = List.range' 17 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk3 : chunk3.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk4 : List Entry := [
  (22, 71, [13, 17, 30, 0, 41, 20, 56, 62, 53, 38, 26, 50, 13, 61, 7, 68, 2, 70, 1, 69, 1], [(11, 1, [63, 32, 48, 46, 18, 25, 69, 62, 12, 42, 61, 59, 9, 50, 46, 5, 42, 7, 49, 60, 48], [14, 21, 65, 46, 64, 19, 67, 23, 10, 63, 54, 16, 67, 19, 15, 34, 50, 30, 38, 9, 27, 17]), (2, 1, [17, 0, 33, 11, 0, 63, 37, 27, 33, 38, 28, 46, 69, 64, 55, 14, 18, 18, 67, 6, 52], [29, 24, 55, 32, 57, 49, 16, 11, 1, 69, 16, 53, 46, 21, 53, 23, 31, 23, 64, 15, 24, 7])]),
  (23, 2, [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(23, 1, [1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1])]),
  (24, 5, [1, 1, 4, 1, 2, 0, 4, 2, 2, 0, 3, 2, 1, 4, 3, 0, 2, 2, 2, 4, 1, 3, 1], [(3, 1, [2, 4, 4, 1, 4, 0, 4, 1, 1, 1, 1, 0, 4, 1, 1, 2, 1, 1, 3, 0, 0, 0, 2], [4, 4, 2, 4, 4, 4, 0, 4, 4, 4, 1, 3, 2, 3, 3, 0, 0, 0, 1, 3, 3, 1, 4, 1]), (2, 3, [2, 2, 1, 4, 0, 1, 3, 3, 0, 4, 4, 3, 2, 3, 1, 4, 0, 2, 0, 2, 4, 4, 1], [2, 4, 2, 2, 3, 2, 4, 3, 1, 3, 1, 1, 0, 2, 1, 2, 0, 3, 2, 2, 4, 0, 1, 2])]),
  (25, 137, [136, 107, 82, 53, 58, 116, 56, 117, 81, 127, 57, 53, 104, 26, 116, 13, 127, 7, 134, 2, 136, 1, 135, 1], [(5, 2, [110, 120, 63, 70, 102, 90, 92, 28, 114, 28, 111, 17, 109, 81, 88, 81, 36, 61, 34, 21, 56, 107, 66, 135], [39, 61, 92, 66, 104, 88, 110, 6, 70, 11, 44, 106, 62, 38, 5, 70, 30, 34, 128, 50, 38, 92, 67, 107, 31])]),
  (26, 293, [152, 246, 92, 59, 270, 115, 234, 231, 254, 100, 127, 213, 53, 260, 26, 272, 13, 283, 7, 290, 2, 292, 1, 291, 1], [(13, 1, [180, 86, 249, 106, 139, 17, 22, 58, 284, 227, 115, 5, 276, 243, 8, 63, 221, 241, 114, 249, 83, 289, 274, 214, 253], [176, 283, 104, 118, 132, 212, 237, 72, 2, 100, 226, 280, 151, 144, 115, 34, 136, 90, 181, 193, 130, 214, 113, 21, 87, 289]), (2, 1, [253, 96, 224, 232, 14, 62, 1, 226, 49, 171, 204, 209, 122, 137, 277, 251, 181, 54, 146, 175, 282, 35, 275, 133, 99], [235, 23, 86, 213, 269, 214, 44, 112, 32, 233, 100, 77, 67, 28, 213, 138, 147, 90, 84, 225, 73, 207, 52, 54, 188, 86])])
]

private lemma fst4 : chunk4.map Prod.fst = List.range' 22 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk4 : chunk4.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk5 : List Entry := [
  (27, 13, [6, 11, 12, 5, 4, 5, 3, 7, 9, 7, 2, 10, 11, 1, 6, 0, 5, 0, 3, 7, 10, 2, 12, 1, 11, 1], [(3, 3, [6, 6, 3, 5, 10, 9, 10, 2, 7, 9, 3, 2, 0, 4, 9, 8, 5, 9, 9, 11, 8, 11, 7, 3, 4], [11, 5, 10, 4, 2, 9, 4, 10, 2, 2, 5, 4, 4, 8, 9, 8, 3, 9, 3, 7, 2, 2, 3, 11, 7, 1, 8])]),
  (28, 47, [9, 27, 10, 9, 39, 40, 21, 35, 10, 21, 19, 42, 33, 14, 6, 14, 26, 26, 13, 37, 7, 44, 2, 46, 1, 45, 1], [(7, 1, [21, 17, 13, 33, 2, 30, 23, 9, 21, 39, 6, 39, 18, 31, 2, 19, 43, 39, 6, 39, 34, 45, 25, 26, 15, 8, 29], [37, 37, 38, 28, 32, 44, 21, 26, 15, 20, 30, 39, 42, 43, 6, 4, 12, 34, 14, 11, 42, 12, 41, 29, 27, 19, 20, 4]), (2, 2, [2, 23, 38, 33, 46, 27, 29, 45, 45, 9, 31, 12, 41, 37, 44, 18, 5, 24, 4, 34, 3, 44, 21, 6, 7, 44, 10], [11, 13, 38, 4, 37, 3, 12, 22, 33, 11, 35, 26, 44, 5, 28, 25, 16, 7, 28, 25, 6, 15, 25, 31, 28, 25, 21, 28])]),
  (29, 509, [425, 130, 283, 43, 0, 400, 337, 131, 254, 18, 154, 254, 316, 127, 429, 53, 476, 26, 488, 13, 499, 7, 506, 2, 508, 1, 507, 1], [(29, 1, [103, 141, 211, 29, 290, 395, 218, 128, 113, 203, 27, 194, 152, 142, 484, 485, 257, 133, 380, 59, 389, 95, 365, 24, 288, 421, 161, 484], [505, 47, 135, 252, 84, 149, 173, 429, 157, 98, 40, 94, 6, 498, 219, 11, 224, 230, 285, 64, 290, 222, 167, 244, 380, 9, 395, 154, 433])]),
  (30, 97, [76, 45, 52, 20, 89, 26, 11, 47, 82, 12, 42, 33, 60, 1, 30, 17, 53, 64, 26, 76, 13, 87, 7, 94, 2, 96, 1, 95, 1], [(5, 1, [77, 47, 11, 22, 57, 40, 67, 11, 8, 42, 19, 73, 50, 12, 77, 4, 90, 52, 27, 94, 15, 72, 66, 12, 40, 4, 28, 30, 34], [76, 40, 46, 38, 49, 63, 72, 36, 18, 82, 69, 95, 72, 12, 70, 90, 38, 77, 61, 11, 38, 38, 87, 57, 39, 14, 78, 46, 83, 6]), (3, 1, [60, 70, 54, 27, 12, 20, 26, 52, 88, 78, 45, 14, 30, 36, 78, 82, 50, 27, 90, 54, 66, 15, 23, 4, 62, 92, 2, 19, 70], [26, 80, 42, 74, 18, 8, 15, 9, 23, 67, 27, 75, 92, 37, 61, 3, 49, 36, 83, 66, 19, 94, 0, 65, 85, 37, 23, 43, 7, 34]), (2, 1, [44, 49, 67, 87, 11, 96, 19, 83, 22, 42, 52, 83, 80, 74, 75, 53, 89, 57, 94, 82, 47, 63, 57, 89, 1, 78, 70, 50, 72], [75, 80, 62, 51, 23, 72, 67, 89, 40, 51, 62, 69, 44, 65, 47, 40, 78, 88, 83, 1, 68, 85, 68, 62, 30, 13, 9, 36, 33, 20])]),
  (31, 137, [89, 9, 29, 133, 46, 64, 136, 107, 82, 53, 58, 116, 56, 117, 81, 127, 57, 53, 104, 26, 116, 13, 127, 7, 134, 2, 136, 1, 135, 1], [(31, 1, [15, 91, 1, 11, 41, 123, 16, 129, 35, 90, 38, 4, 70, 93, 60, 27, 69, 46, 57, 112, 91, 117, 13, 67, 58, 17, 118, 51, 136, 60], [39, 42, 69, 22, 37, 106, 6, 28, 46, 78, 126, 85, 31, 96, 103, 118, 130, 53, 50, 109, 109, 92, 127, 99, 100, 93, 21, 89, 5, 29, 27])])
]

private lemma fst5 : chunk5.map Prod.fst = List.range' 27 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk5 : chunk5.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk6 : List Entry := [
  (32, 79, [68, 4, 15, 16, 75, 74, 77, 71, 66, 39, 43, 26, 53, 40, 17, 44, 48, 78, 53, 46, 26, 58, 13, 69, 7, 76, 2, 78, 1, 77, 1], [(2, 5, [63, 35, 61, 73, 70, 51, 33, 55, 44, 42, 4, 71, 11, 39, 60, 21, 11, 49, 73, 75, 14, 64, 28, 21, 51, 29, 17, 27, 45, 56, 1], [48, 3, 2, 61, 51, 50, 75, 34, 41, 58, 62, 78, 71, 3, 67, 18, 35, 60, 53, 70, 32, 30, 4, 70, 69, 24, 12, 69, 69, 30, 64, 56])]),
  (33, 877, [101, 734, 316, 360, 800, 295, 541, 748, 822, 682, 55, 272, 113, 527, 522, 254, 684, 127, 797, 53, 844, 26, 856, 13, 867, 7, 874, 2, 876, 1, 875, 1], [(11, 1, [35, 468, 189, 526, 502, 646, 344, 198, 583, 177, 109, 848, 434, 327, 597, 519, 149, 715, 306, 800, 828, 674, 96, 523, 128, 768, 677, 458, 335, 507, 155, 52], [828, 752, 131, 419, 719, 215, 339, 32, 566, 287, 859, 533, 6, 492, 468, 771, 436, 752, 220, 323, 37, 292, 490, 239, 827, 607, 649, 836, 830, 409, 333, 323, 541]), (3, 1, [227, 484, 139, 356, 693, 546, 313, 312, 557, 699, 351, 647, 711, 343, 217, 93, 628, 159, 220, 176, 331, 166, 534, 141, 604, 314, 428, 829, 671, 428, 608, 766], [637, 533, 34, 736, 662, 832, 241, 700, 594, 283, 119, 317, 329, 801, 758, 649, 822, 29, 503, 150, 870, 456, 199, 272, 319, 608, 452, 498, 420, 748, 707, 638, 289])]),
  (34, 313, [281, 115, 141, 230, 0, 100, 177, 160, 125, 193, 245, 179, 210, 175, 214, 271, 254, 120, 127, 233, 53, 280, 26, 292, 13, 303, 7, 310, 2, 312, 1, 311, 1], [(17, 1, [154, 101, 96, 215, 200, 7, 128, 169, 159, 174, 22, 48, 196, 289, 192, 98, 83, 14, 97, 205, 168, 228, 126, 251, 300, 4, 129, 19, 7, 125, 205, 166, 274], [30, 312, 55, 26, 51, 300, 144, 34, 227, 243, 272, 25, 261, 246, 161, 267, 71, 158, 94, 69, 106, 197, 294, 48, 90, 169, 139, 185, 261, 217, 166, 44, 89, 292]), (2, 1, [205, 253, 192, 283, 154, 116, 296, 63, 89, 173, 193, 198, 277, 18, 146, 16, 301, 218, 181, 210, 306, 55, 115, 6, 187, 309, 98, 287, 88, 33, 94, 40, 126], [134, 165, 192, 157, 8, 45, 225, 239, 202, 136, 119, 114, 12, 36, 146, 230, 290, 281, 274, 253, 273, 310, 165, 294, 7, 221, 52, 157, 121, 38, 35, 27, 246, 270])]),
  (35, 13, [7, 0, 5, 11, 4, 9, 10, 3, 6, 11, 12, 5, 4, 5, 3, 7, 9, 7, 2, 10, 11, 1, 6, 0, 5, 0, 3, 7, 10, 2, 12, 1, 11, 1], [(7, 1, [6, 10, 10, 6, 0, 4, 8, 4, 3, 12, 1, 3, 10, 2, 6, 12, 3, 2, 5, 0, 8, 6, 7, 11, 5, 6, 2, 10, 0, 5, 12, 5, 5, 4], [9, 4, 4, 11, 8, 11, 5, 7, 7, 6, 0, 2, 10, 3, 6, 3, 1, 11, 9, 2, 4, 0, 7, 1, 4, 4, 7, 6, 9, 9, 1, 4, 11, 4, 12]), (5, 1, [7, 3, 8, 6, 0, 8, 7, 2, 12, 12, 6, 5, 10, 0, 1, 0, 2, 4, 3, 0, 11, 12, 7, 6, 4, 4, 3, 12, 1, 0, 1, 5, 2, 9], [7, 6, 4, 11, 8, 8, 6, 4, 3, 6, 10, 6, 3, 2, 9, 3, 2, 12, 10, 9, 0, 1, 0, 1, 11, 8, 1, 10, 11, 2, 3, 12, 9, 2, 10])]),
  (36, 41, [2, 1, 5, 35, 15, 20, 38, 4, 36, 28, 8, 4, 17, 23, 1, 15, 35, 14, 8, 12, 4, 2, 12, 8, 26, 20, 13, 31, 7, 38, 2, 40, 1, 39, 1], [(3, 2, [23, 26, 34, 14, 26, 32, 18, 33, 31, 36, 36, 22, 40, 16, 29, 24, 28, 14, 40, 40, 18, 19, 0, 6, 10, 28, 22, 16, 27, 31, 8, 30, 16, 22, 30], [14, 4, 29, 23, 14, 12, 21, 37, 1, 15, 29, 17, 12, 4, 3, 1, 18, 34, 10, 21, 20, 33, 5, 34, 7, 27, 19, 20, 24, 23, 3, 1, 31, 27, 2, 14]), (2, 2, [20, 32, 30, 40, 37, 19, 13, 3, 14, 19, 17, 3, 12, 0, 21, 40, 14, 9, 16, 40, 23, 22, 14, 34, 14, 13, 29, 7, 5, 4, 33, 30, 2, 13, 31], [17, 1, 39, 1, 10, 28, 33, 10, 10, 6, 14, 33, 18, 3, 8, 23, 37, 5, 37, 9, 35, 22, 5, 1, 33, 1, 2, 9, 9, 39, 34, 25, 29, 17, 8, 21])])
]

private lemma fst6 : chunk6.map Prod.fst = List.range' 32 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk6 : chunk6.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk7 : List Entry := [
  (37, 2, [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(37, 1, [1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1])]),
  (38, 151, [51, 53, 139, 134, 136, 34, 45, 88, 59, 143, 98, 47, 150, 61, 20, 113, 92, 142, 74, 98, 103, 109, 127, 71, 53, 118, 26, 130, 13, 141, 7, 148, 2, 150, 1, 149, 1], [(19, 1, [31, 20, 88, 105, 10, 28, 81, 94, 138, 89, 52, 99, 98, 41, 1, 9, 45, 121, 100, 89, 123, 93, 58, 10, 9, 147, 112, 21, 9, 118, 136, 37, 35, 103, 27, 27, 92], [150, 144, 76, 45, 49, 2, 117, 24, 98, 71, 138, 57, 89, 83, 85, 96, 39, 55, 138, 143, 39, 96, 52, 129, 16, 22, 30, 142, 126, 69, 123, 94, 135, 68, 85, 13, 150, 36]), (2, 1, [146, 54, 42, 144, 115, 2, 38, 43, 7, 43, 69, 51, 74, 149, 62, 33, 16, 54, 99, 68, 50, 105, 150, 25, 89, 6, 64, 47, 116, 55, 90, 144, 86, 42, 1, 17, 5], [27, 93, 25, 110, 78, 49, 9, 88, 34, 44, 79, 63, 114, 4, 6, 130, 83, 130, 71, 32, 139, 96, 92, 88, 31, 57, 95, 149, 116, 23, 45, 56, 67, 101, 101, 62, 127, 148])]),
  (39, 389, [351, 230, 341, 59, 217, 97, 251, 344, 345, 211, 86, 316, 39, 76, 327, 102, 246, 371, 14, 138, 34, 254, 196, 127, 309, 53, 356, 26, 368, 13, 379, 7, 386, 2, 388, 1, 387, 1], [(13, 1, [190, 182, 243, 98, 265, 282, 17, 22, 131, 251, 56, 63, 259, 258, 325, 242, 116, 53, 326, 360, 193, 36, 209, 348, 273, 108, 24, 388, 307, 362, 201, 199, 346, 78, 369, 132, 64, 307], [354, 340, 211, 18, 281, 305, 330, 54, 381, 135, 377, 273, 26, 82, 182, 254, 147, 82, 137, 355, 253, 101, 276, 243, 38, 78, 324, 62, 214, 261, 355, 216, 293, 8, 41, 134, 308, 63, 377]), (3, 1, [1, 204, 111, 186, 80, 304, 85, 151, 374, 370, 114, 127, 187, 119, 71, 287, 179, 383, 37, 325, 9, 31, 51, 3, 228, 275, 376, 266, 215, 258, 332, 102, 78, 146, 272, 65, 309, 6], [337, 71, 309, 101, 174, 37, 232, 83, 308, 347, 90, 159, 193, 292, 142, 268, 174, 149, 42, 201, 31, 94, 334, 161, 219, 215, 6, 337, 156, 129, 16, 166, 85, 20, 175, 134, 318, 62, 144])]),
  (40, 397, [97, 35, 166, 200, 303, 145, 351, 127, 138, 255, 136, 17, 100, 191, 369, 10, 54, 286, 355, 30, 130, 42, 254, 204, 127, 317, 53, 364, 26, 376, 13, 387, 7, 394, 2, 396, 1, 395, 1], [(5, 1, [64, 112, 262, 252, 382, 156, 293, 66, 110, 223, 385, 46, 76, 262, 7, 166, 106, 278, 254, 13, 176, 143, 196, 72, 236, 380, 331, 269, 70, 120, 44, 295, 311, 254, 131, 306, 221, 70, 128], [143, 370, 124, 127, 247, 84, 133, 83, 313, 370, 361, 384, 340, 311, 379, 241, 247, 191, 27, 292, 219, 265, 323, 197, 4, 6, 349, 232, 5, 265, 146, 304, 242, 1, 197, 94, 287, 107, 231, 53]), (2, 3, [73, 190, 224, 72, 240, 36, 38, 243, 110, 42, 78, 274, 22, 80, 251, 225, 291, 292, 328, 173, 122, 171, 188, 166, 115, 151, 301, 5, 229, 351, 122, 386, 124, 179, 383, 130, 76, 282, 363], [18, 123, 105, 287, 232, 314, 94, 253, 153, 83, 227, 218, 35, 162, 287, 366, 256, 164, 200, 172, 227, 43, 396, 96, 354, 100, 281, 38, 115, 11, 68, 134, 214, 306, 170, 190, 29, 58, 204, 11])]),
  (41, 277, [168, 14, 249, 173, 70, 183, 250, 250, 253, 217, 184, 171, 203, 16, 127, 147, 38, 220, 240, 41, 67, 250, 199, 254, 84, 127, 197, 53, 244, 26, 256, 13, 267, 7, 274, 2, 276, 1, 275, 1], [(41, 1, [237, 79, 199, 160, 100, 89, 55, 46, 244, 154, 261, 274, 263, 152, 1, 255, 246, 135, 136, 172, 101, 158, 216, 246, 46, 75, 177, 158, 186, 39, 138, 141, 43, 117, 21, 187, 254, 6, 205, 76], [209, 153, 79, 85, 54, 19, 233, 172, 62, 255, 172, 100, 84, 189, 221, 201, 103, 150, 124, 22, 84, 258, 175, 71, 29, 104, 246, 273, 178, 216, 255, 60, 143, 134, 126, 53, 183, 93, 40, 178, 165])])
]

private lemma fst7 : chunk7.map Prod.fst = List.range' 37 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk7 : chunk7.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk8 : List Entry := [
  (42, 7, [4, 6, 3, 6, 0, 5, 2, 2, 6, 2, 4, 0, 6, 6, 4, 5, 2, 0, 0, 2, 1, 6, 2, 2, 2, 3, 1, 4, 4, 2, 5, 0, 6, 4, 0, 4, 2, 6, 1, 5, 1], [(7, 1, [4, 4, 2, 5, 5, 6, 3, 2, 1, 0, 1, 6, 2, 5, 1, 5, 4, 4, 6, 2, 4, 0, 1, 1, 1, 3, 6, 3, 0, 3, 5, 6, 6, 4, 2, 4, 1, 3, 4, 1, 3], [6, 2, 4, 0, 3, 0, 4, 2, 3, 3, 4, 6, 3, 4, 4, 2, 2, 3, 0, 4, 6, 6, 1, 3, 6, 5, 0, 2, 4, 0, 1, 3, 6, 5, 6, 4, 2, 4, 3, 6, 3, 1]), (3, 1, [0, 0, 4, 4, 0, 2, 3, 3, 3, 0, 4, 4, 6, 5, 4, 4, 1, 6, 5, 4, 6, 6, 0, 2, 1, 0, 5, 2, 6, 6, 6, 3, 0, 4, 0, 6, 3, 6, 0, 6, 4], [5, 2, 3, 0, 1, 4, 3, 1, 6, 1, 5, 1, 5, 5, 5, 3, 0, 3, 4, 5, 0, 1, 6, 0, 2, 4, 5, 6, 4, 3, 5, 3, 3, 1, 4, 6, 0, 3, 2, 5, 2, 3]), (2, 1, [1, 3, 5, 5, 2, 6, 2, 3, 1, 1, 4, 0, 5, 3, 2, 3, 0, 3, 3, 5, 1, 3, 1, 4, 1, 2, 2, 5, 0, 5, 1, 3, 4, 4, 0, 6, 6, 1, 0, 5], [1, 0, 0, 3, 3, 0, 0, 4, 6, 6, 6, 2, 1, 6, 2, 1, 1, 1, 4, 3, 5, 1, 5, 6, 2, 6, 0, 1, 0, 1, 2, 3, 1, 1, 3, 6, 2, 3, 1, 2, 5])]),
  (43, 433, [340, 25, 375, 88, 145, 300, 313, 313, 402, 84, 76, 40, 320, 213, 158, 427, 9, 370, 334, 271, 33, 283, 102, 94, 78, 254, 240, 127, 353, 53, 400, 26, 412, 13, 423, 7, 430, 2, 432, 1, 431, 1], [(43, 1, [257, 247, 159, 155, 87, 345, 327, 264, 259, 17, 225, 233, 81, 320, 169, 244, 5, 42, 269, 163, 16, 323, 85, 159, 196, 289, 50, 211, 31, 53, 114, 368, 37, 26, 414, 243, 335, 334, 424, 370, 220, 365], [411, 79, 364, 289, 1, 25, 31, 224, 143, 237, 267, 163, 129, 33, 392, 194, 294, 52, 226, 391, 18, 348, 283, 142, 157, 419, 158, 26, 306, 163, 77, 271, 162, 302, 304, 115, 403, 154, 256, 41, 143, 44, 74])]),
  (44, 83, [36, 80, 24, 43, 14, 40, 15, 71, 60, 13, 70, 29, 82, 60, 5, 73, 29, 35, 70, 6, 29, 44, 70, 66, 29, 60, 5, 56, 44, 3, 53, 50, 26, 62, 13, 73, 7, 80, 2, 82, 1, 81, 1], [(11, 1, [41, 28, 43, 34, 11, 29, 72, 53, 75, 71, 82, 70, 68, 15, 60, 55, 1, 59, 18, 33, 29, 74, 55, 59, 14, 39, 18, 19, 54, 65, 22, 56, 10, 32, 20, 73, 20, 43, 54, 29, 36, 19, 6], [11, 9, 22, 6, 70, 11, 41, 12, 76, 18, 18, 56, 3, 42, 69, 41, 63, 46, 46, 72, 80, 33, 8, 48, 56, 32, 81, 8, 45, 61, 76, 12, 7, 50, 27, 50, 55, 69, 81, 15, 3, 29, 14, 47]), (2, 2, [53, 1, 81, 40, 56, 71, 0, 14, 21, 47, 70, 77, 63, 5, 78, 48, 70, 41, 62, 17, 5, 11, 3, 72, 66, 40, 22, 62, 33, 70, 81, 38, 31, 76, 30, 36, 14, 12, 1, 5, 54, 52, 9], [26, 11, 27, 82, 63, 69, 63, 81, 25, 31, 80, 78, 9, 59, 61, 65, 35, 47, 81, 73, 35, 69, 60, 42, 60, 67, 38, 14, 74, 2, 80, 25, 65, 24, 40, 71, 13, 13, 49, 17, 20, 16, 56, 64])]),
  (45, 107, [23, 37, 74, 28, 39, 54, 4, 14, 27, 66, 48, 102, 5, 70, 32, 50, 80, 12, 31, 104, 75, 82, 13, 79, 92, 99, 73, 40, 21, 20, 27, 53, 74, 26, 86, 13, 97, 7, 104, 2, 106, 1, 105, 1], [(5, 1, [31, 60, 77, 35, 57, 85, 26, 0, 46, 67, 32, 77, 54, 90, 75, 42, 13, 20, 21, 45, 43, 68, 5, 44, 99, 46, 74, 14, 47, 81, 95, 42, 75, 49, 87, 75, 56, 94, 85, 46, 89, 7, 97, 61], [67, 25, 60, 61, 57, 61, 94, 24, 77, 15, 93, 20, 49, 105, 22, 84, 75, 40, 27, 11, 3, 86, 48, 58, 58, 94, 12, 41, 64, 26, 80, 14, 103, 104, 61, 7, 72, 42, 71, 6, 106, 80, 63, 80, 86]), (3, 2, [82, 86, 58, 41, 74, 72, 27, 7, 91, 7, 50, 73, 27, 18, 23, 57, 49, 99, 73, 105, 87, 5, 31, 73, 72, 59, 56, 11, 80, 30, 22, 45, 85, 56, 59, 8, 43, 84, 50, 2, 3, 77, 73, 103], [15, 73, 14, 98, 66, 27, 86, 13, 9, 86, 3, 10, 6, 100, 65, 70, 17, 99, 40, 36, 17, 29, 92, 106, 21, 58, 13, 90, 4, 44, 16, 79, 45, 21, 76, 88, 22, 20, 102, 51, 70, 76, 53, 5, 93])]),
  (46, 179, [175, 60, 33, 102, 146, 6, 10, 73, 167, 153, 32, 3, 109, 127, 102, 123, 71, 68, 79, 166, 121, 17, 109, 91, 75, 131, 169, 3, 75, 165, 127, 99, 53, 146, 26, 158, 13, 169, 7, 176, 2, 178, 1, 177, 1], [(23, 1, [128, 116, 154, 105, 52, 83, 129, 100, 4, 121, 19, 164, 3, 143, 173, 41, 71, 5, 79, 14, 165, 142, 132, 102, 57, 108, 5, 73, 129, 12, 176, 22, 5, 168, 74, 96, 135, 78, 122, 138, 154, 108, 68, 68, 115], [109, 79, 111, 90, 122, 177, 79, 6, 173, 24, 136, 65, 173, 126, 76, 158, 95, 20, 154, 27, 1, 174, 6, 12, 177, 71, 56, 87, 55, 49, 101, 24, 156, 19, 156, 43, 13, 154, 108, 18, 160, 63, 117, 139, 131, 54]), (2, 1, [54, 160, 49, 145, 0, 87, 143, 84, 100, 146, 91, 92, 126, 125, 106, 68, 88, 152, 15, 137, 133, 145, 87, 67, 176, 36, 101, 45, 73, 30, 43, 130, 98, 86, 91, 73, 26, 144, 22, 178, 102, 175, 36, 77, 132], [84, 36, 46, 70, 164, 156, 168, 108, 155, 16, 7, 50, 167, 52, 159, 141, 133, 166, 9, 55, 145, 64, 16, 52, 95, 63, 151, 11, 105, 89, 88, 43, 81, 5, 13, 55, 130, 152, 170, 164, 85, 59, 12, 108, 128, 158])])
]

private lemma fst8 : chunk8.map Prod.fst = List.range' 42 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk8 : chunk8.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk9 : List Entry := [
  (47, 2, [1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(47, 1, [1], [1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1])]),
  (48, 283, [218, 253, 250, 179, 88, 261, 246, 172, 108, 251, 257, 232, 236, 124, 276, 97, 10, 73, 239, 268, 65, 6, 39, 116, 172, 282, 17, 85, 244, 211, 254, 90, 127, 203, 53, 250, 26, 262, 13, 273, 7, 280, 2, 282, 1, 281, 1], [(3, 1, [33, 221, 211, 175, 278, 21, 81, 49, 180, 178, 236, 116, 187, 150, 251, 127, 242, 214, 230, 103, 65, 11, 179, 155, 78, 193, 102, 209, 194, 229, 208, 205, 214, 131, 104, 18, 171, 197, 10, 210, 1, 182, 182, 210, 172, 127, 112], [0, 254, 158, 216, 27, 113, 150, 238, 192, 219, 212, 272, 233, 177, 255, 71, 128, 16, 239, 33, 254, 119, 78, 58, 2, 14, 45, 22, 75, 109, 71, 158, 21, 252, 131, 161, 32, 73, 214, 207, 187, 53, 167, 254, 66, 153, 134, 102]), (2, 4, [37, 199, 120, 154, 255, 22, 46, 192, 79, 13, 156, 121, 172, 10, 129, 154, 250, 14, 166, 123, 272, 70, 44, 78, 257, 253, 258, 200, 216, 229, 34, 131, 69, 88, 214, 18, 107, 135, 139, 262, 110, 187, 45, 136, 210, 130, 20], [123, 16, 205, 26, 247, 272, 15, 31, 107, 152, 167, 127, 249, 217, 9, 173, 136, 29, 88, 47, 202, 66, 9, 243, 243, 254, 188, 271, 63, 194, 43, 102, 6, 153, 16, 218, 203, 57, 42, 153, 0, 82, 145, 7, 225, 83, 245, 196])]),
  (49, 79, [66, 65, 51, 10, 38, 63, 54, 77, 62, 21, 10, 67, 4, 66, 17, 2, 6, 68, 4, 15, 16, 75, 74, 77, 71, 66, 39, 43, 26, 53, 40, 17, 44, 48, 78, 53, 46, 26, 58, 13, 69, 7, 76, 2, 78, 1, 77, 1], [(7, 2, [38, 46, 77, 23, 3, 23, 28, 59, 3, 6, 28, 57, 61, 75, 74, 32, 5, 26, 38, 9, 53, 18, 57, 78, 8, 73, 15, 66, 63, 28, 55, 5, 56, 4, 74, 20, 56, 10, 74, 38, 62, 63, 46, 29, 60, 27, 39], [78, 9, 8, 62, 54, 29, 47, 47, 8, 21, 12, 15, 55, 46, 29, 2, 16, 28, 46, 40, 45, 4, 7, 2, 21, 28, 35, 62, 38, 12, 9, 18, 66, 21, 76, 59, 28, 63, 40, 47, 67, 1, 37, 72, 71, 0, 75, 77, 66])]),
  (50, 67, [33, 35, 41, 21, 56, 64, 24, 45, 26, 32, 42, 14, 53, 24, 17, 35, 56, 17, 59, 15, 47, 16, 32, 18, 41, 55, 24, 43, 10, 40, 58, 47, 53, 8, 60, 54, 53, 34, 26, 46, 13, 57, 7, 64, 2, 66, 1, 65, 1], [(5, 2, [52, 14, 5, 30, 44, 58, 0, 0, 20, 61, 47, 61, 11, 2, 32, 2, 42, 33, 50, 42, 32, 50, 64, 40, 14, 2, 58, 46, 63, 5, 49, 46, 41, 33, 35, 60, 11, 21, 16, 1, 33, 2, 21, 62, 39, 51, 9, 64, 45], [41, 51, 56, 42, 5, 14, 6, 53, 19, 32, 14, 0, 21, 16, 20, 4, 63, 30, 58, 2, 12, 24, 36, 43, 18, 56, 24, 17, 8, 24, 10, 20, 0, 36, 59, 27, 58, 56, 45, 58, 61, 45, 59, 6, 18, 15, 35, 26, 54, 30]), (2, 1, [34, 45, 15, 57, 49, 55, 39, 25, 56, 60, 51, 41, 6, 17, 34, 48, 30, 31, 17, 17, 57, 64, 36, 14, 12, 65, 41, 3, 6, 43, 24, 40, 42, 32, 15, 2, 38, 19, 17, 59, 61, 22, 64, 42, 21, 6, 7, 58], [57, 3, 42, 8, 26, 46, 5, 0, 62, 37, 37, 38, 0, 50, 7, 60, 50, 16, 25, 50, 18, 51, 6, 34, 10, 20, 23, 38, 11, 11, 50, 24, 22, 4, 2, 38, 53, 60, 56, 44, 58, 19, 44, 23, 43, 48, 9, 16, 25])]),
  (51, 571, [562, 421, 449, 242, 331, 93, 557, 510, 394, 18, 22, 226, 258, 134, 500, 9, 29, 220, 439, 434, 373, 322, 125, 541, 71, 565, 434, 152, 14, 7, 378, 527, 216, 254, 378, 127, 491, 53, 538, 26, 550, 13, 561, 7, 568, 2, 570, 1, 569, 1], [(17, 1, [274, 40, 175, 228, 455, 562, 1, 136, 35, 566, 333, 423, 489, 462, 41, 384, 435, 487, 556, 308, 81, 392, 396, 331, 259, 364, 157, 345, 369, 133, 165, 232, 278, 169, 259, 446, 112, 238, 57, 568, 521, 314, 210, 503, 105, 304, 338, 95, 470, 270], [331, 273, 441, 501, 234, 81, 388, 151, 555, 460, 102, 509, 366, 72, 266, 25, 182, 314, 188, 136, 177, 47, 127, 378, 407, 405, 254, 45, 476, 467, 496, 245, 176, 227, 111, 385, 234, 393, 470, 224, 365, 494, 100, 291, 15, 201, 402, 464, 117, 561, 500]), (3, 1, [326, 198, 158, 29, 173, 434, 11, 482, 484, 403, 379, 501, 269, 137, 535, 274, 5, 20, 429, 16, 176, 178, 226, 417, 40, 104, 316, 504, 238, 98, 469, 9, 77, 387, 237, 2, 445, 411, 383, 28, 466, 43, 233, 349, 165, 3, 169, 466, 14, 413], [159, 33, 187, 463, 23, 176, 253, 117, 157, 268, 217, 35, 163, 562, 34, 19, 269, 225, 147, 0, 557, 259, 475, 344, 502, 376, 304, 424, 496, 407, 434, 22, 181, 481, 232, 54, 133, 455, 363, 185, 154, 337, 391, 545, 495, 49, 247, 5, 70, 56, 307])])
]

private lemma fst9 : chunk9.map Prod.fst = List.range' 47 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk9 : chunk9.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk10 : List Entry := [
  (52, 11, [3, 4, 9, 7, 6, 2, 3, 5, 9, 10, 2, 9, 2, 7, 10, 7, 9, 7, 6, 3, 8, 4, 7, 10, 6, 7, 7, 1, 5, 6, 5, 6, 10, 8, 1, 5, 6, 8, 9, 0, 4, 1, 2, 1, 7, 8, 2, 10, 1, 9, 1], [(13, 1, [10, 3, 8, 3, 0, 2, 4, 6, 6, 7, 4, 2, 0, 5, 5, 5, 5, 1, 3, 3, 4, 8, 5, 2, 8, 4, 7, 10, 4, 5, 5, 8, 5, 6, 0, 0, 5, 9, 3, 7, 8, 9, 7, 5, 10, 3, 6, 7, 1, 8, 8], [5, 10, 4, 3, 2, 10, 6, 6, 6, 4, 10, 4, 0, 1, 10, 9, 4, 8, 6, 7, 9, 6, 3, 3, 5, 9, 9, 10, 4, 0, 7, 3, 2, 3, 3, 2, 9, 10, 9, 7, 2, 10, 0, 3, 7, 1, 10, 6, 5, 6, 0, 4]), (2, 2, [7, 3, 5, 6, 5, 6, 8, 4, 2, 8, 5, 5, 9, 6, 5, 5, 2, 9, 10, 2, 5, 7, 0, 4, 7, 7, 0, 4, 10, 7, 7, 0, 2, 3, 3, 10, 7, 0, 4, 0, 3, 1, 10, 3, 0, 10, 7, 4, 4, 4, 8], [0, 9, 1, 8, 7, 6, 3, 9, 6, 6, 1, 4, 7, 1, 8, 3, 0, 9, 1, 8, 5, 8, 0, 1, 0, 9, 4, 2, 1, 6, 9, 1, 10, 6, 5, 10, 3, 6, 8, 0, 0, 8, 5, 6, 1, 1, 7, 1, 1, 4, 8, 5])]),
  (53, 463, [365, 370, 88, 295, 202, 280, 82, 222, 117, 266, 279, 297, 430, 122, 452, 400, 349, 382, 223, 322, 366, 354, 375, 12, 342, 170, 56, 40, 141, 121, 153, 223, 162, 64, 108, 254, 270, 127, 383, 53, 430, 26, 442, 13, 453, 7, 460, 2, 462, 1, 461, 1], [(53, 1, [43, 191, 354, 76, 52, 45, 290, 227, 87, 343, 59, 102, 163, 320, 153, 286, 135, 253, 352, 349, 130, 127, 446, 423, 418, 312, 292, 241, 13, 53, 257, 325, 31, 221, 253, 227, 41, 109, 405, 28, 160, 61, 18, 198, 145, 339, 9, 32, 334, 95, 23, 326], [312, 401, 439, 243, 323, 269, 205, 36, 314, 268, 385, 183, 318, 302, 81, 460, 282, 96, 68, 113, 105, 424, 188, 379, 410, 433, 249, 317, 405, 47, 213, 239, 434, 445, 374, 458, 96, 42, 218, 42, 443, 144, 241, 311, 239, 149, 107, 95, 420, 128, 436, 328, 417])]),
  (54, 43, [2, 9, 42, 8, 21, 42, 35, 5, 16, 25, 37, 42, 2, 4, 14, 39, 5, 22, 28, 0, 27, 14, 35, 40, 28, 4, 26, 1, 16, 6, 28, 21, 31, 10, 11, 32, 39, 22, 41, 6, 10, 10, 26, 22, 13, 33, 7, 40, 2, 42, 1, 41, 1], [(3, 3, [35, 21, 17, 11, 26, 31, 2, 24, 1, 27, 39, 19, 17, 27, 32, 9, 5, 36, 3, 26, 2, 24, 13, 17, 31, 4, 2, 31, 4, 42, 21, 36, 36, 13, 31, 34, 11, 23, 3, 19, 32, 5, 37, 31, 17, 5, 25, 3, 34, 30, 24, 20, 24], [12, 8, 9, 25, 14, 36, 27, 12, 8, 5, 28, 26, 2, 19, 17, 18, 8, 20, 41, 7, 4, 34, 2, 4, 1, 26, 9, 41, 2, 33, 23, 35, 33, 5, 28, 39, 20, 32, 15, 13, 35, 33, 36, 0, 1, 24, 22, 11, 3, 13, 1, 1, 10, 28]), (2, 1, [34, 10, 35, 27, 36, 22, 19, 10, 21, 36, 22, 35, 30, 21, 23, 8, 41, 30, 33, 24, 22, 32, 11, 5, 28, 3, 32, 11, 12, 4, 42, 5, 35, 2, 37, 22, 26, 39, 8, 10, 25, 13, 13, 2, 41, 14, 41, 18, 7, 36, 11, 1, 16], [27, 12, 41, 39, 27, 9, 20, 39, 13, 17, 11, 31, 3, 32, 4, 18, 30, 37, 17, 26, 24, 0, 4, 26, 22, 33, 37, 21, 18, 22, 39, 21, 19, 4, 35, 36, 22, 27, 35, 7, 11, 16, 42, 5, 6, 18, 26, 36, 8, 23, 18, 40, 27, 17])]),
  (55, 53, [39, 4, 51, 18, 8, 48, 18, 49, 20, 24, 44, 23, 4, 45, 16, 18, 16, 29, 48, 0, 17, 9, 31, 50, 33, 1, 37, 7, 15, 45, 41, 51, 50, 36, 31, 50, 16, 42, 19, 21, 26, 0, 20, 26, 32, 13, 43, 7, 50, 2, 52, 1, 51, 1], [(11, 1, [46, 2, 45, 17, 33, 33, 25, 18, 42, 11, 22, 20, 5, 43, 13, 8, 46, 25, 30, 9, 31, 20, 45, 51, 16, 51, 34, 8, 6, 20, 7, 34, 25, 1, 37, 3, 40, 27, 5, 40, 48, 35, 48, 23, 21, 20, 29, 31, 52, 50, 0, 7, 23, 35], [5, 40, 49, 51, 21, 26, 3, 27, 30, 30, 39, 38, 19, 25, 21, 27, 23, 20, 50, 25, 22, 49, 2, 46, 33, 43, 32, 0, 36, 28, 21, 20, 26, 49, 30, 24, 32, 42, 15, 17, 29, 41, 30, 16, 14, 23, 17, 7, 18, 43, 36, 37, 6, 19, 10]), (5, 1, [1, 2, 28, 29, 51, 45, 27, 40, 11, 46, 8, 52, 34, 43, 35, 33, 8, 38, 51, 36, 42, 3, 44, 7, 12, 6, 34, 10, 27, 27, 45, 51, 20, 34, 3, 23, 32, 43, 34, 30, 35, 45, 21, 44, 40, 16, 23, 23, 16, 40, 3, 30, 2, 19], [15, 49, 16, 36, 42, 13, 51, 37, 19, 6, 49, 47, 2, 3, 5, 42, 45, 22, 47, 41, 3, 51, 28, 49, 45, 6, 36, 29, 35, 14, 20, 31, 38, 0, 32, 23, 19, 35, 16, 3, 31, 3, 40, 37, 38, 14, 17, 35, 33, 22, 5, 48, 3, 14, 48])]),
  (56, 557, [486, 164, 187, 34, 345, 92, 357, 417, 275, 6, 523, 556, 300, 174, 126, 432, 509, 308, 432, 416, 386, 232, 526, 360, 510, 90, 325, 290, 236, 446, 120, 336, 208, 529, 35, 350, 527, 202, 254, 364, 127, 477, 53, 524, 26, 536, 13, 547, 7, 554, 2, 556, 1, 555, 1], [(7, 1, [21, 110, 443, 170, 124, 174, 475, 417, 13, 515, 348, 45, 61, 550, 441, 399, 499, 307, 17, 367, 327, 53, 18, 137, 59, 144, 32, 75, 27, 103, 15, 265, 157, 76, 241, 464, 382, 469, 202, 434, 406, 303, 440, 393, 186, 289, 458, 420, 408, 86, 94, 442, 108, 6, 417], [116, 306, 503, 258, 543, 226, 215, 462, 365, 260, 282, 129, 221, 277, 91, 7, 163, 78, 171, 145, 276, 1, 45, 154, 287, 169, 28, 238, 164, 374, 71, 202, 109, 520, 473, 471, 493, 424, 556, 98, 43, 331, 525, 326, 476, 178, 471, 382, 500, 178, 442, 142, 317, 353, 2, 316]), (2, 3, [16, 373, 204, 356, 91, 343, 208, 211, 110, 121, 490, 249, 69, 452, 409, 168, 80, 47, 231, 493, 509, 362, 532, 269, 115, 95, 185, 195, 191, 169, 44, 406, 221, 370, 53, 298, 389, 442, 48, 246, 329, 12, 427, 499, 320, 236, 420, 178, 33, 162, 153, 406, 516, 8, 129], [448, 349, 323, 56, 297, 298, 376, 34, 405, 447, 505, 393, 349, 553, 355, 164, 376, 229, 302, 451, 295, 217, 119, 404, 362, 530, 133, 383, 166, 545, 3, 204, 17, 109, 534, 179, 319, 433, 542, 363, 307, 538, 9, 183, 201, 52, 343, 185, 296, 535, 261, 142, 314, 378, 262, 139])])
]

private lemma fst10 : chunk10.map Prod.fst = List.range' 52 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk10 : chunk10.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk11 : List Entry := [
  (57, 547, [378, 441, 186, 21, 181, 416, 507, 227, 175, 520, 533, 113, 280, 228, 64, 530, 331, 198, 142, 50, 116, 497, 257, 188, 174, 286, 27, 188, 0, 426, 306, 210, 266, 248, 489, 55, 330, 527, 192, 254, 354, 127, 467, 53, 514, 26, 526, 13, 537, 7, 544, 2, 546, 1, 545, 1], [(19, 1, [305, 264, 98, 290, 273, 49, 233, 409, 179, 426, 241, 326, 0, 178, 497, 471, 342, 324, 297, 141, 413, 257, 515, 335, 394, 203, 275, 263, 119, 22, 413, 403, 192, 400, 398, 242, 483, 153, 361, 495, 148, 213, 371, 3, 531, 489, 78, 457, 457, 408, 472, 332, 407, 260, 70, 335], [273, 23, 423, 217, 463, 102, 16, 125, 138, 100, 76, 43, 378, 307, 296, 234, 482, 507, 521, 60, 113, 113, 227, 105, 81, 89, 161, 170, 429, 152, 54, 64, 344, 264, 519, 58, 463, 133, 517, 57, 282, 110, 223, 88, 477, 397, 391, 477, 129, 431, 170, 491, 381, 192, 55, 208, 236]), (3, 1, [106, 466, 414, 482, 265, 281, 254, 217, 250, 276, 427, 441, 291, 399, 185, 361, 28, 103, 204, 446, 305, 134, 428, 329, 236, 420, 270, 479, 407, 523, 237, 450, 537, 214, 198, 246, 61, 307, 397, 96, 31, 168, 199, 49, 241, 57, 122, 5, 425, 342, 433, 252, 442, 33, 279, 544], [475, 526, 286, 522, 275, 24, 183, 138, 15, 195, 77, 496, 260, 512, 52, 30, 250, 355, 457, 505, 245, 165, 209, 274, 19, 3, 405, 369, 534, 241, 73, 27, 265, 510, 352, 162, 195, 343, 339, 117, 252, 125, 292, 475, 412, 396, 159, 59, 519, 115, 455, 241, 283, 88, 168, 113, 130])]),
  (58, 73, [53, 51, 1, 16, 18, 31, 62, 52, 66, 38, 5, 0, 41, 66, 71, 44, 3, 39, 61, 33, 25, 8, 41, 30, 57, 20, 59, 58, 21, 51, 15, 21, 23, 14, 27, 53, 54, 39, 16, 10, 35, 26, 54, 66, 53, 40, 26, 52, 13, 63, 7, 70, 2, 72, 1, 71, 1], [(29, 1, [70, 66, 70, 35, 23, 55, 67, 46, 35, 58, 2, 8, 1, 63, 13, 62, 72, 49, 41, 44, 38, 33, 42, 38, 30, 69, 15, 32, 66, 1, 7, 12, 36, 28, 61, 47, 30, 8, 61, 23, 42, 15, 48, 38, 55, 46, 60, 7, 11, 40, 6, 62, 22, 30, 54, 69, 22], [57, 19, 15, 27, 55, 25, 16, 1, 65, 24, 72, 68, 25, 5, 22, 40, 59, 3, 62, 26, 8, 54, 41, 69, 13, 44, 55, 57, 69, 63, 35, 45, 15, 22, 21, 60, 8, 10, 3, 28, 41, 45, 19, 13, 11, 22, 42, 15, 34, 1, 22, 66, 20, 60, 42, 50, 9, 33]), (2, 1, [15, 48, 68, 49, 14, 12, 15, 29, 54, 0, 68, 54, 37, 59, 33, 48, 35, 38, 27, 42, 33, 60, 11, 72, 24, 71, 40, 7, 38, 33, 5, 26, 51, 14, 9, 35, 67, 51, 66, 38, 36, 14, 0, 42, 48, 49, 32, 18, 36, 57, 67, 29, 23, 72, 10, 33, 25], [40, 20, 35, 47, 26, 20, 19, 60, 55, 10, 48, 32, 25, 36, 19, 50, 45, 71, 11, 13, 29, 59, 1, 3, 38, 42, 61, 41, 39, 9, 58, 56, 56, 13, 64, 39, 33, 17, 8, 15, 13, 14, 52, 30, 24, 36, 71, 24, 60, 68, 69, 58, 42, 56, 58, 29, 14, 45])]),
  (59, 97, [56, 50, 77, 95, 94, 28, 79, 10, 56, 87, 94, 36, 63, 58, 59, 63, 41, 22, 64, 3, 59, 71, 0, 42, 23, 72, 68, 81, 63, 76, 45, 52, 20, 89, 26, 11, 47, 82, 12, 42, 33, 60, 1, 30, 17, 53, 64, 26, 76, 13, 87, 7, 94, 2, 96, 1, 95, 1], [(59, 1, [58, 48, 2, 51, 37, 72, 14, 62, 29, 58, 81, 70, 12, 5, 12, 34, 2, 19, 17, 72, 64, 71, 31, 25, 5, 77, 37, 40, 90, 14, 73, 69, 0, 90, 49, 9, 9, 27, 32, 68, 54, 23, 55, 21, 42, 90, 74, 96, 74, 4, 30, 28, 30, 10, 13, 50, 59, 30], [54, 79, 29, 73, 84, 10, 87, 26, 95, 90, 65, 11, 81, 26, 88, 87, 13, 51, 35, 24, 4, 5, 23, 27, 93, 67, 41, 3, 23, 61, 19, 49, 61, 81, 87, 26, 66, 33, 40, 55, 29, 3, 17, 64, 31, 41, 6, 31, 65, 76, 20, 78, 38, 65, 49, 81, 60, 70, 45])]),
  (60, 127, [23, 84, 18, 40, 21, 72, 49, 72, 10, 85, 46, 5, 27, 19, 97, 67, 111, 83, 89, 74, 59, 91, 43, 83, 7, 34, 66, 57, 74, 22, 48, 12, 24, 14, 53, 120, 23, 79, 6, 125, 19, 26, 0, 61, 0, 47, 53, 94, 26, 106, 13, 117, 7, 124, 2, 126, 1, 125, 1], [(5, 1, [108, 78, 52, 69, 103, 104, 34, 107, 64, 62, 54, 86, 94, 54, 0, 10, 107, 20, 82, 103, 3, 7, 122, 106, 83, 16, 5, 11, 32, 103, 4, 0, 30, 44, 48, 77, 111, 29, 125, 112, 79, 85, 114, 84, 46, 32, 105, 98, 22, 82, 78, 52, 82, 10, 116, 38, 67, 101, 20], [19, 22, 43, 81, 38, 8, 113, 33, 20, 23, 125, 85, 3, 15, 35, 89, 61, 113, 82, 38, 99, 106, 70, 124, 37, 98, 98, 75, 101, 116, 125, 16, 108, 118, 22, 4, 116, 37, 40, 81, 99, 15, 97, 17, 85, 36, 29, 112, 44, 122, 49, 46, 28, 44, 100, 122, 92, 34, 21, 76]), (3, 1, [105, 61, 73, 51, 18, 75, 5, 8, 87, 102, 57, 63, 77, 39, 27, 73, 47, 83, 79, 0, 46, 0, 6, 39, 42, 115, 39, 40, 110, 36, 35, 17, 102, 18, 40, 20, 109, 48, 121, 10, 34, 36, 58, 47, 66, 84, 18, 80, 110, 17, 99, 44, 5, 34, 78, 6, 117, 36, 109], [40, 69, 86, 100, 75, 60, 106, 110, 125, 29, 25, 121, 64, 32, 75, 97, 46, 46, 63, 5, 115, 20, 123, 18, 69, 28, 8, 105, 5, 53, 74, 109, 17, 3, 80, 99, 34, 39, 76, 13, 45, 108, 87, 66, 47, 44, 66, 44, 109, 79, 86, 14, 55, 117, 91, 103, 16, 11, 64, 91]), (2, 2, [58, 66, 71, 63, 37, 67, 13, 66, 60, 66, 63, 112, 122, 34, 78, 116, 13, 45, 58, 91, 110, 25, 116, 109, 44, 122, 112, 16, 52, 35, 14, 122, 47, 1, 57, 13, 65, 6, 5, 126, 85, 103, 99, 76, 78, 34, 114, 101, 83, 30, 35, 2, 29, 64, 119, 94, 116, 72, 126], [53, 86, 126, 15, 69, 39, 48, 21, 31, 30, 66, 95, 67, 61, 99, 50, 81, 70, 120, 67, 72, 94, 118, 1, 46, 122, 100, 13, 65, 125, 118, 49, 41, 14, 34, 57, 73, 55, 51, 100, 59, 42, 111, 42, 121, 5, 91, 87, 54, 114, 92, 22, 118, 40, 11, 103, 54, 76, 53, 115])]),
  (61, 97, [47, 6, 56, 50, 77, 95, 94, 28, 79, 10, 56, 87, 94, 36, 63, 58, 59, 63, 41, 22, 64, 3, 59, 71, 0, 42, 23, 72, 68, 81, 63, 76, 45, 52, 20, 89, 26, 11, 47, 82, 12, 42, 33, 60, 1, 30, 17, 53, 64, 26, 76, 13, 87, 7, 94, 2, 96, 1, 95, 1], [(61, 1, [51, 38, 89, 92, 89, 4, 35, 54, 78, 14, 75, 2, 36, 16, 55, 74, 33, 38, 92, 73, 14, 86, 26, 64, 27, 36, 1, 73, 13, 23, 9, 49, 23, 63, 35, 78, 58, 93, 89, 96, 69, 12, 74, 28, 27, 43, 27, 81, 31, 45, 28, 1, 17, 50, 75, 78, 23, 32, 61, 87], [47, 1, 84, 39, 27, 4, 87, 15, 23, 47, 71, 63, 4, 34, 76, 20, 57, 27, 64, 21, 68, 32, 43, 24, 65, 70, 18, 32, 60, 71, 41, 50, 87, 9, 77, 3, 17, 12, 37, 59, 64, 93, 31, 8, 23, 82, 25, 67, 26, 64, 89, 60, 33, 95, 39, 36, 68, 25, 31, 83, 61])])
]

private lemma fst11 : chunk11.map Prod.fst = List.range' 57 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk11 : chunk11.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk12 : List Entry := [
  (62, 61, [50, 38, 46, 25, 26, 36, 59, 22, 37, 51, 42, 4, 42, 54, 33, 39, 4, 40, 21, 2, 11, 36, 0, 3, 52, 9, 0, 16, 54, 7, 47, 29, 43, 58, 22, 29, 9, 36, 57, 9, 51, 29, 39, 11, 10, 51, 5, 42, 53, 28, 26, 40, 13, 51, 7, 58, 2, 60, 1, 59, 1], [(31, 1, [36, 16, 38, 3, 9, 1, 33, 30, 11, 32, 40, 26, 20, 5, 15, 40, 10, 19, 6, 60, 10, 41, 33, 45, 58, 49, 18, 11, 18, 59, 34, 31, 25, 40, 43, 20, 55, 35, 53, 56, 12, 17, 36, 2, 34, 16, 40, 19, 14, 34, 1, 18, 24, 34, 15, 12, 59, 38, 28, 44, 43], [50, 4, 43, 28, 21, 24, 33, 2, 16, 4, 58, 10, 24, 7, 36, 16, 58, 10, 40, 30, 33, 5, 44, 29, 32, 17, 51, 40, 31, 43, 1, 44, 20, 3, 57, 5, 50, 15, 3, 36, 60, 58, 29, 6, 44, 29, 33, 39, 43, 46, 20, 34, 41, 12, 21, 52, 25, 4, 23, 33, 25, 55]), (2, 1, [44, 15, 3, 5, 32, 6, 21, 27, 20, 35, 24, 45, 21, 40, 34, 15, 52, 46, 48, 58, 37, 3, 40, 2, 39, 6, 36, 26, 23, 36, 11, 21, 26, 3, 23, 34, 13, 41, 18, 58, 48, 43, 14, 4, 18, 0, 30, 45, 35, 29, 36, 2, 30, 33, 10, 49, 27, 4, 33, 2, 18], [8, 57, 21, 16, 37, 30, 44, 54, 38, 60, 1, 0, 57, 7, 49, 25, 22, 35, 48, 44, 30, 28, 48, 6, 49, 60, 1, 39, 30, 15, 0, 60, 51, 56, 16, 37, 50, 20, 36, 39, 45, 14, 6, 31, 49, 39, 40, 28, 15, 15, 50, 34, 51, 47, 22, 22, 32, 6, 0, 20, 20, 17])]),
  (63, 2, [0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(7, 1, [1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 1, 1], [0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 0, 1, 1]), (3, 2, [1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 1], [0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1])]),
  (64, 43, [34, 33, 32, 36, 23, 40, 26, 31, 33, 27, 2, 9, 42, 8, 21, 42, 35, 5, 16, 25, 37, 42, 2, 4, 14, 39, 5, 22, 28, 0, 27, 14, 35, 40, 28, 4, 26, 1, 16, 6, 28, 21, 31, 10, 11, 32, 39, 22, 41, 6, 10, 10, 26, 22, 13, 33, 7, 40, 2, 42, 1, 41, 1], [(2, 6, [22, 0, 34, 27, 14, 25, 8, 8, 1, 40, 35, 38, 1, 41, 41, 30, 15, 31, 34, 10, 4, 13, 40, 29, 41, 30, 8, 23, 39, 35, 23, 2, 14, 9, 5, 41, 41, 41, 41, 21, 6, 25, 23, 32, 31, 42, 16, 31, 30, 15, 34, 26, 35, 5, 34, 1, 8, 24, 13, 35, 7, 0, 3], [40, 8, 8, 16, 25, 41, 11, 0, 36, 7, 11, 10, 24, 22, 10, 37, 5, 17, 33, 21, 3, 12, 16, 40, 5, 23, 20, 19, 31, 23, 30, 16, 23, 31, 33, 2, 31, 37, 26, 17, 32, 13, 31, 42, 1, 42, 30, 22, 40, 28, 30, 7, 28, 4, 42, 19, 39, 28, 34, 42, 32, 17, 5, 42])]),
  (65, 983, [118, 12, 614, 71, 186, 575, 158, 122, 117, 223, 595, 362, 616, 83, 113, 772, 650, 751, 204, 680, 26, 460, 455, 656, 944, 712, 21, 699, 468, 635, 667, 356, 823, 802, 518, 553, 848, 6, 512, 218, 369, 470, 267, 166, 219, 527, 628, 254, 790, 127, 903, 53, 950, 26, 962, 13, 973, 7, 980, 2, 982, 1, 981, 1], [(13, 1, [145, 160, 833, 232, 422, 729, 71, 61, 864, 466, 865, 552, 239, 590, 90, 758, 680, 895, 875, 300, 82, 215, 343, 554, 887, 111, 287, 212, 113, 780, 823, 50, 682, 238, 586, 642, 768, 972, 214, 765, 552, 364, 312, 714, 460, 77, 573, 712, 324, 421, 540, 64, 475, 322, 965, 162, 698, 915, 895, 68, 708, 59, 833, 280], [45, 348, 130, 15, 394, 138, 207, 87, 176, 70, 512, 698, 387, 937, 641, 876, 629, 568, 902, 167, 512, 843, 937, 309, 100, 689, 835, 443, 622, 576, 856, 536, 386, 280, 411, 82, 609, 491, 407, 547, 77, 387, 235, 681, 678, 456, 970, 212, 513, 349, 65, 615, 972, 958, 80, 913, 844, 890, 290, 905, 910, 575, 7, 841, 545]), (5, 1, [399, 32, 293, 545, 900, 967, 589, 829, 673, 973, 412, 862, 29, 699, 644, 931, 177, 247, 405, 441, 784, 955, 793, 34, 905, 319, 427, 282, 215, 228, 833, 790, 199, 52, 641, 620, 20, 614, 784, 818, 841, 70, 8, 782, 127, 524, 150, 352, 61, 932, 967, 221, 20, 442, 732, 785, 45, 728, 28, 504, 763, 940, 785, 844], [279, 267, 794, 249, 132, 771, 503, 565, 745, 764, 809, 925, 234, 129, 657, 760, 819, 195, 722, 738, 110, 514, 326, 521, 267, 41, 565, 139, 316, 683, 905, 694, 254, 924, 537, 90, 89, 932, 604, 460, 693, 579, 253, 637, 287, 325, 616, 609, 276, 959, 500, 245, 168, 764, 577, 179, 110, 959, 478, 77, 959, 164, 629, 97, 159])]),
  (66, 1783, [235, 1355, 961, 1065, 1350, 1462, 674, 356, 168, 312, 708, 627, 1300, 23, 1321, 1463, 813, 1291, 796, 1390, 1363, 61, 1367, 1536, 1204, 1696, 845, 91, 1278, 1750, 535, 840, 157, 384, 828, 1773, 1766, 184, 121, 1563, 1567, 3, 653, 84, 1149, 1019, 527, 1428, 254, 1590, 127, 1703, 53, 1750, 26, 1762, 13, 1773, 7, 1780, 2, 1782, 1, 1781, 1], [(11, 1, [1060, 161, 403, 1619, 793, 584, 774, 1063, 1342, 421, 1617, 7, 131, 1688, 1414, 1282, 768, 688, 704, 608, 133, 1423, 793, 1600, 1384, 178, 1162, 1319, 1232, 892, 40, 895, 1247, 1394, 764, 434, 1159, 311, 545, 464, 1531, 751, 97, 178, 810, 926, 1109, 57, 474, 1072, 797, 171, 1205, 1531, 18, 1311, 483, 272, 1701, 792, 635, 744, 6, 25, 969], [1152, 1583, 1035, 1181, 140, 1211, 1178, 740, 56, 1721, 179, 1132, 1467, 158, 30, 1388, 1728, 931, 873, 772, 1155, 924, 1596, 1595, 1051, 1193, 1186, 1301, 411, 1279, 519, 1570, 1383, 1214, 1288, 1196, 1293, 16, 719, 1090, 1190, 866, 20, 644, 718, 778, 755, 36, 850, 756, 540, 236, 486, 705, 1414, 1550, 830, 862, 734, 931, 526, 746, 1433, 1330, 1597, 240]), (3, 1, [1629, 597, 1461, 850, 281, 502, 709, 832, 597, 503, 740, 1146, 1071, 501, 1266, 567, 401, 6, 1108, 58, 624, 216, 184, 1056, 639, 443, 1550, 605, 279, 1173, 635, 931, 383, 1770, 498, 166, 1748, 495, 1115, 191, 1173, 1510, 199, 1279, 1111, 135, 1650, 1563, 376, 280, 1346, 79, 1361, 1611, 638, 634, 1743, 1120, 235, 511, 1672, 713, 689, 97, 709], [161, 1138, 184, 1045, 430, 630, 540, 649, 287, 1232, 1312, 102, 1133, 915, 1077, 1179, 130, 115, 517, 60, 710, 1138, 1221, 743, 820, 104, 1151, 1050, 472, 476, 1054, 106, 484, 1461, 646, 277, 1503, 1534, 1095, 1621, 715, 468, 357, 1193, 1353, 732, 438, 1722, 1666, 1521, 446, 50, 702, 1219, 106, 691, 1203, 1021, 1753, 628, 542, 1674, 406, 820, 1019, 192]), (2, 1, [798, 1609, 1665, 97, 1019, 415, 1433, 877, 1564, 1498, 1706, 195, 1168, 1056, 1536, 1251, 295, 1030, 695, 1401, 1498, 51, 807, 346, 450, 1411, 290, 476, 316, 1467, 754, 1344, 1757, 1228, 774, 609, 1048, 1389, 797, 1343, 1297, 1460, 853, 482, 573, 628, 1641, 748, 0, 189, 839, 612, 645, 1090, 1400, 339, 797, 785, 1526, 1035, 409, 461, 1398, 1281, 711], [522, 1316, 712, 867, 1098, 1622, 1411, 1161, 553, 433, 1117, 1763, 153, 892, 957, 991, 1046, 493, 1756, 1012, 1686, 527, 1093, 1336, 328, 305, 352, 512, 249, 1718, 546, 1698, 973, 1386, 29, 898, 285, 152, 1468, 93, 1271, 975, 68, 675, 1735, 46, 318, 1095, 1443, 935, 1030, 124, 810, 1127, 321, 252, 963, 1104, 1167, 197, 881, 1062, 1354, 259, 1715, 299])])
]

private lemma fst12 : chunk12.map Prod.fst = List.range' 62 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk12 : chunk12.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk13 : List Entry := [
  (67, 157, [56, 93, 106, 19, 44, 112, 125, 83, 130, 104, 125, 51, 44, 44, 124, 34, 20, 126, 101, 153, 89, 66, 40, 90, 122, 66, 150, 155, 107, 37, 92, 44, 5, 108, 28, 142, 25, 83, 151, 143, 27, 109, 48, 81, 28, 50, 21, 56, 116, 97, 121, 127, 77, 53, 124, 26, 136, 13, 147, 7, 154, 2, 156, 1, 155, 1], [(67, 1, [133, 116, 135, 71, 22, 102, 131, 80, 142, 38, 41, 72, 137, 68, 5, 25, 121, 105, 52, 92, 5, 116, 147, 9, 15, 152, 18, 31, 32, 81, 37, 35, 89, 94, 126, 144, 100, 136, 12, 48, 145, 126, 67, 96, 37, 51, 13, 91, 37, 62, 156, 72, 90, 86, 156, 91, 71, 93, 141, 51, 56, 123, 35, 111, 66, 5], [127, 16, 143, 0, 117, 71, 51, 53, 61, 118, 152, 52, 82, 81, 78, 38, 14, 114, 14, 28, 50, 102, 59, 70, 154, 21, 135, 47, 123, 155, 22, 21, 41, 53, 126, 115, 154, 142, 130, 115, 91, 71, 82, 28, 39, 61, 70, 115, 48, 105, 46, 143, 9, 26, 52, 117, 137, 100, 138, 152, 130, 109, 144, 137, 52, 72, 145])]),
  (68, 23, [22, 21, 22, 3, 17, 14, 8, 8, 5, 1, 11, 11, 11, 7, 9, 2, 5, 3, 14, 13, 2, 17, 3, 5, 14, 1, 20, 16, 18, 4, 17, 15, 10, 4, 2, 19, 2, 15, 1, 7, 9, 8, 4, 2, 21, 3, 22, 18, 21, 13, 1, 14, 12, 12, 7, 13, 3, 2, 13, 13, 7, 20, 2, 22, 1, 21, 1], [(17, 1, [16, 20, 13, 14, 1, 10, 16, 12, 7, 11, 21, 22, 22, 5, 5, 20, 17, 1, 19, 4, 9, 20, 13, 22, 15, 3, 3, 13, 5, 3, 8, 14, 8, 16, 21, 16, 20, 22, 18, 3, 21, 1, 1, 17, 16, 13, 15, 5, 4, 1, 1, 8, 11, 21, 1, 14, 5, 6, 18, 14, 14, 22, 12, 20, 19, 15, 9], [9, 18, 8, 15, 8, 9, 18, 6, 21, 0, 9, 17, 12, 17, 16, 5, 17, 2, 2, 18, 4, 7, 5, 7, 1, 22, 22, 20, 12, 6, 1, 8, 1, 9, 2, 15, 13, 13, 11, 6, 19, 1, 7, 10, 14, 20, 13, 16, 0, 20, 15, 21, 22, 13, 12, 1, 21, 19, 12, 1, 18, 12, 10, 2, 18, 7, 0, 3]), (2, 2, [20, 12, 10, 9, 3, 9, 16, 15, 19, 4, 0, 9, 13, 1, 7, 12, 16, 22, 3, 19, 0, 13, 16, 8, 12, 16, 0, 3, 11, 17, 7, 22, 20, 5, 13, 14, 10, 22, 8, 5, 20, 1, 14, 22, 19, 7, 7, 19, 17, 9, 0, 6, 10, 3, 0, 15, 17, 1, 13, 0, 18, 5, 18, 11, 5, 2, 17], [12, 9, 4, 20, 8, 17, 4, 17, 8, 1, 17, 15, 4, 2, 9, 21, 14, 14, 1, 4, 6, 22, 19, 11, 5, 20, 1, 14, 18, 8, 8, 13, 5, 17, 17, 5, 20, 5, 20, 6, 11, 10, 0, 15, 4, 3, 11, 20, 5, 14, 14, 17, 16, 12, 11, 4, 12, 6, 18, 19, 1, 1, 14, 9, 20, 21, 17, 20])]),
  (69, 103, [19, 50, 13, 31, 25, 59, 90, 45, 14, 75, 85, 73, 92, 70, 55, 80, 20, 67, 50, 94, 36, 35, 6, 89, 53, 50, 74, 44, 77, 33, 53, 51, 78, 42, 77, 56, 31, 44, 0, 90, 102, 4, 64, 86, 42, 67, 52, 16, 60, 12, 57, 48, 13, 24, 23, 53, 70, 26, 82, 13, 93, 7, 100, 2, 102, 1, 101, 1], [(23, 1, [87, 62, 48, 73, 21, 70, 52, 100, 22, 19, 99, 82, 93, 47, 44, 102, 65, 39, 45, 34, 14, 68, 25, 37, 83, 76, 84, 101, 74, 66, 74, 99, 31, 96, 4, 94, 20, 92, 40, 46, 30, 71, 3, 21, 39, 8, 41, 86, 4, 94, 99, 59, 98, 39, 43, 61, 47, 58, 13, 83, 80, 96, 72, 30, 20, 77, 54, 29], [59, 85, 27, 85, 30, 99, 95, 79, 85, 59, 99, 87, 52, 43, 4, 29, 85, 25, 65, 74, 81, 24, 44, 26, 34, 5, 17, 21, 48, 14, 68, 53, 76, 17, 29, 35, 76, 87, 64, 76, 0, 16, 38, 45, 20, 21, 24, 25, 49, 21, 52, 4, 86, 33, 96, 15, 26, 12, 55, 65, 3, 78, 78, 31, 83, 85, 1, 82, 26]), (3, 1, [66, 9, 39, 2, 54, 82, 81, 58, 18, 53, 67, 11, 91, 17, 102, 31, 9, 50, 40, 71, 48, 59, 2, 97, 44, 41, 56, 35, 26, 43, 101, 53, 28, 62, 14, 12, 58, 74, 41, 7, 38, 95, 70, 8, 52, 61, 96, 73, 57, 23, 91, 2, 51, 49, 61, 75, 2, 86, 45, 95, 8, 0, 17, 93, 69, 32, 76, 100], [18, 99, 91, 42, 33, 70, 28, 97, 55, 42, 95, 49, 58, 97, 15, 18, 98, 94, 86, 42, 95, 15, 87, 63, 5, 9, 57, 62, 5, 18, 52, 15, 39, 83, 42, 100, 47, 25, 3, 99, 2, 52, 37, 67, 22, 101, 15, 41, 41, 37, 42, 28, 70, 13, 5, 4, 16, 32, 8, 38, 88, 90, 78, 52, 31, 43, 43, 70, 91])]),
  (70, 83, [82, 62, 38, 14, 76, 9, 49, 18, 25, 59, 9, 33, 48, 23, 62, 47, 22, 28, 66, 22, 51, 26, 15, 20, 77, 71, 36, 80, 24, 43, 14, 40, 15, 71, 60, 13, 70, 29, 82, 60, 5, 73, 29, 35, 70, 6, 29, 44, 70, 66, 29, 60, 5, 56, 44, 3, 53, 50, 26, 62, 13, 73, 7, 80, 2, 82, 1, 81, 1], [(7, 1, [68, 52, 1, 29, 63, 3, 56, 46, 23, 29, 82, 60, 19, 0, 72, 20, 48, 18, 80, 54, 57, 9, 42, 50, 15, 37, 48, 27, 42, 19, 57, 26, 6, 40, 21, 54, 60, 75, 71, 27, 57, 81, 67, 21, 11, 66, 44, 78, 1, 53, 1, 18, 66, 62, 25, 41, 65, 65, 50, 23, 70, 17, 49, 51, 1, 80, 68, 41, 43], [54, 15, 48, 42, 64, 76, 31, 30, 34, 5, 70, 59, 19, 27, 77, 58, 31, 44, 32, 17, 23, 63, 28, 35, 20, 45, 6, 67, 23, 59, 0, 62, 53, 78, 15, 10, 1, 14, 5, 77, 28, 11, 48, 35, 3, 7, 4, 64, 73, 29, 14, 15, 69, 20, 75, 60, 31, 59, 69, 42, 55, 11, 4, 15, 49, 31, 39, 3, 33, 24]), (5, 1, [37, 56, 43, 60, 18, 39, 11, 77, 41, 52, 27, 56, 41, 36, 40, 9, 21, 6, 62, 69, 1, 8, 39, 31, 15, 41, 36, 54, 2, 79, 63, 53, 25, 27, 48, 35, 12, 1, 69, 48, 2, 66, 55, 38, 55, 47, 66, 11, 13, 12, 61, 75, 77, 39, 75, 23, 43, 7, 73, 3, 54, 46, 7, 70, 3, 17, 7, 18, 55], [74, 64, 5, 68, 14, 65, 15, 77, 41, 47, 69, 78, 52, 36, 16, 68, 30, 8, 22, 40, 36, 0, 73, 66, 32, 31, 60, 48, 24, 27, 44, 62, 65, 21, 64, 12, 41, 2, 12, 25, 68, 27, 58, 46, 50, 74, 25, 5, 78, 38, 75, 12, 78, 16, 29, 71, 44, 31, 55, 60, 79, 78, 35, 76, 72, 73, 78, 78, 65, 80]), (2, 1, [46, 4, 38, 28, 26, 59, 59, 26, 8, 45, 82, 62, 38, 33, 14, 41, 5, 23, 58, 54, 60, 82, 69, 56, 74, 76, 24, 8, 56, 21, 19, 54, 13, 56, 36, 60, 60, 25, 20, 79, 51, 35, 80, 56, 24, 78, 49, 51, 62, 64, 71, 19, 4, 52, 0, 0, 50, 24, 61, 63, 2, 61, 7, 35, 69, 19, 45, 82, 60], [47, 1, 47, 28, 44, 14, 8, 38, 54, 15, 21, 52, 74, 42, 54, 56, 40, 9, 12, 37, 55, 6, 36, 46, 64, 10, 16, 70, 14, 76, 7, 8, 35, 68, 47, 77, 20, 50, 52, 76, 70, 43, 29, 56, 67, 60, 24, 0, 59, 59, 8, 18, 73, 45, 29, 47, 68, 39, 75, 34, 33, 33, 42, 30, 1, 9, 59, 16, 59, 59])]),
  (71, 293, [24, 67, 237, 84, 84, 38, 170, 286, 225, 67, 65, 43, 27, 272, 208, 224, 7, 191, 31, 128, 159, 16, 225, 102, 151, 148, 116, 86, 24, 82, 273, 45, 235, 185, 155, 94, 180, 142, 263, 38, 101, 15, 252, 271, 266, 152, 246, 92, 59, 270, 115, 234, 231, 254, 100, 127, 213, 53, 260, 26, 272, 13, 283, 7, 290, 2, 292, 1, 291, 1], [(71, 1, [105, 74, 226, 222, 270, 60, 216, 81, 68, 73, 101, 174, 221, 110, 130, 208, 95, 84, 169, 154, 48, 194, 138, 178, 4, 148, 61, 225, 32, 12, 179, 206, 235, 11, 279, 92, 235, 8, 270, 290, 184, 11, 279, 224, 109, 38, 193, 9, 269, 39, 112, 181, 32, 48, 194, 251, 229, 115, 292, 235, 244, 144, 52, 245, 181, 148, 108, 71, 53, 107], [290, 160, 292, 266, 277, 229, 115, 41, 242, 94, 13, 143, 11, 51, 69, 24, 271, 154, 135, 115, 74, 213, 236, 82, 188, 159, 144, 43, 149, 243, 147, 288, 46, 95, 143, 249, 162, 22, 129, 51, 56, 78, 162, 216, 121, 46, 34, 96, 173, 42, 33, 4, 237, 234, 79, 194, 29, 176, 141, 12, 147, 281, 82, 61, 192, 168, 112, 242, 172, 62, 272])])
]

private lemma fst13 : chunk13.map Prod.fst = List.range' 67 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk13 : chunk13.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk14 : List Entry := [
  (72, 103, [26, 65, 41, 19, 50, 13, 31, 25, 59, 90, 45, 14, 75, 85, 73, 92, 70, 55, 80, 20, 67, 50, 94, 36, 35, 6, 89, 53, 50, 74, 44, 77, 33, 53, 51, 78, 42, 77, 56, 31, 44, 0, 90, 102, 4, 64, 86, 42, 67, 52, 16, 60, 12, 57, 48, 13, 24, 23, 53, 70, 26, 82, 13, 93, 7, 100, 2, 102, 1, 101, 1], [(3, 2, [30, 39, 88, 88, 10, 93, 53, 93, 5, 60, 76, 65, 28, 94, 9, 5, 91, 4, 74, 6, 59, 85, 18, 88, 33, 92, 35, 64, 82, 13, 83, 76, 71, 71, 24, 81, 22, 102, 86, 4, 61, 63, 2, 53, 72, 31, 26, 3, 76, 69, 60, 74, 5, 30, 73, 21, 55, 5, 89, 28, 42, 65, 24, 89, 70, 7, 87, 73, 4, 91, 55], [98, 78, 57, 57, 20, 45, 89, 47, 28, 29, 45, 99, 12, 8, 1, 94, 95, 84, 9, 75, 65, 1, 53, 64, 1, 32, 91, 86, 89, 38, 9, 4, 83, 97, 62, 13, 3, 81, 75, 8, 36, 57, 99, 89, 20, 83, 67, 4, 18, 55, 58, 2, 19, 3, 30, 72, 75, 0, 74, 17, 24, 24, 41, 89, 14, 2, 71, 18, 93, 97, 6, 81]), (2, 3, [70, 89, 10, 25, 73, 25, 56, 24, 78, 35, 78, 54, 51, 65, 22, 71, 94, 7, 24, 54, 62, 89, 48, 62, 85, 86, 92, 55, 98, 9, 55, 18, 44, 60, 91, 75, 89, 15, 90, 46, 36, 58, 55, 30, 30, 12, 19, 46, 57, 18, 37, 16, 80, 65, 96, 11, 28, 47, 7, 81, 96, 14, 38, 93, 17, 57, 26, 36, 42, 33, 70], [9, 89, 29, 79, 37, 55, 20, 83, 101, 88, 46, 33, 34, 23, 0, 93, 45, 40, 68, 12, 85, 2, 24, 39, 16, 8, 24, 85, 53, 27, 12, 66, 99, 74, 64, 59, 53, 47, 38, 88, 16, 40, 39, 80, 9, 90, 39, 29, 12, 1, 94, 73, 81, 28, 10, 66, 57, 53, 53, 47, 9, 27, 100, 11, 71, 66, 85, 20, 75, 5, 57, 42])]),
  (73, 547, [322, 9, 419, 229, 511, 48, 318, 320, 137, 525, 61, 1, 38, 116, 64, 40, 378, 441, 186, 21, 181, 416, 507, 227, 175, 520, 533, 113, 280, 228, 64, 530, 331, 198, 142, 50, 116, 497, 257, 188, 174, 286, 27, 188, 0, 426, 306, 210, 266, 248, 489, 55, 330, 527, 192, 254, 354, 127, 467, 53, 514, 26, 526, 13, 537, 7, 544, 2, 546, 1, 545, 1], [(73, 1, [72, 82, 155, 282, 305, 187, 140, 200, 434, 327, 222, 303, 476, 326, 467, 422, 304, 71, 238, 348, 144, 21, 66, 262, 518, 529, 231, 438, 331, 22, 72, 225, 227, 130, 380, 72, 101, 207, 322, 198, 443, 507, 535, 329, 450, 380, 60, 29, 69, 464, 316, 85, 323, 322, 475, 410, 512, 307, 114, 383, 367, 536, 323, 161, 196, 96, 417, 26, 493, 370, 378, 348], [395, 213, 372, 274, 226, 143, 509, 371, 377, 391, 93, 393, 432, 495, 411, 286, 233, 338, 489, 63, 305, 214, 412, 334, 337, 197, 157, 130, 505, 27, 479, 331, 414, 513, 19, 159, 305, 428, 67, 433, 521, 117, 191, 126, 128, 15, 94, 508, 54, 518, 421, 33, 176, 271, 95, 58, 305, 72, 44, 454, 348, 376, 455, 17, 204, 226, 405, 516, 497, 249, 526, 524, 21])]),
  (74, 19, [10, 14, 3, 1, 1, 16, 16, 14, 5, 2, 4, 3, 13, 17, 6, 17, 13, 11, 2, 17, 11, 1, 18, 14, 2, 4, 9, 10, 8, 10, 9, 6, 0, 13, 0, 18, 1, 13, 14, 12, 2, 10, 6, 9, 1, 2, 8, 1, 3, 9, 4, 11, 9, 15, 14, 6, 7, 16, 13, 15, 15, 5, 7, 17, 13, 9, 7, 16, 2, 18, 1, 17, 1], [(37, 1, [10, 17, 2, 4, 11, 7, 13, 4, 15, 0, 2, 4, 10, 16, 15, 8, 11, 16, 8, 0, 14, 8, 9, 5, 18, 16, 10, 6, 1, 10, 17, 2, 1, 10, 6, 5, 18, 7, 10, 3, 16, 6, 0, 0, 13, 2, 6, 2, 2, 14, 8, 4, 18, 0, 12, 0, 3, 18, 16, 1, 17, 2, 1, 5, 10, 12, 11, 7, 10, 8, 15, 12, 17], [14, 5, 8, 10, 4, 7, 8, 0, 15, 11, 13, 0, 6, 10, 8, 7, 18, 1, 17, 12, 1, 14, 15, 12, 4, 16, 12, 12, 7, 12, 16, 8, 9, 11, 16, 15, 15, 13, 12, 0, 4, 3, 14, 7, 10, 3, 16, 12, 18, 11, 6, 2, 17, 10, 3, 0, 5, 12, 11, 14, 12, 11, 13, 18, 6, 17, 7, 11, 1, 13, 1, 1, 10, 3]), (2, 1, [14, 14, 14, 17, 3, 2, 4, 4, 7, 14, 5, 16, 9, 13, 11, 16, 4, 3, 10, 5, 15, 17, 14, 5, 12, 15, 15, 18, 0, 10, 8, 4, 11, 17, 13, 5, 18, 10, 4, 0, 5, 8, 18, 4, 8, 4, 11, 6, 5, 4, 18, 16, 10, 18, 4, 15, 3, 5, 8, 0, 8, 5, 16, 3, 5, 15, 18, 6, 14, 5, 5, 17, 7], [11, 12, 18, 1, 3, 14, 4, 17, 2, 5, 2, 16, 9, 13, 12, 1, 14, 13, 0, 7, 12, 2, 0, 16, 18, 8, 11, 15, 2, 9, 4, 8, 12, 7, 11, 17, 16, 15, 3, 9, 12, 5, 6, 10, 15, 0, 10, 9, 16, 5, 17, 18, 2, 9, 18, 3, 1, 14, 7, 9, 15, 3, 0, 2, 13, 16, 6, 2, 6, 13, 14, 12, 5, 12])]),
  (75, 3, [0, 0, 1, 2, 1, 0, 2, 2, 1, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 2, 2, 2, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 1, 1, 1, 0, 1, 0, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 0, 2, 0, 1, 2, 1, 0, 2, 2, 1, 1, 1], [(5, 2, [0, 2, 2, 2, 1, 2, 1, 1, 1, 0, 1, 2, 2, 1, 2, 2, 0, 1, 0, 2, 2, 2, 0, 1, 2, 1, 0, 1, 0, 0, 0, 0, 2, 1, 1, 2, 0, 1, 1, 0, 1, 1, 2, 0, 1, 2, 0, 1, 1, 0, 0, 1, 0, 2, 0, 1, 1, 0, 2, 0, 1, 1, 2, 0, 2, 2, 2, 1, 2, 1, 0, 1, 1], [1, 1, 0, 2, 0, 2, 2, 1, 1, 0, 2, 1, 2, 2, 0, 0, 2, 1, 1, 1, 1, 2, 1, 0, 2, 2, 1, 1, 2, 0, 0, 2, 0, 2, 2, 1, 0, 1, 2, 0, 2, 1, 1, 2, 2, 2, 1, 2, 0, 1, 2, 2, 1, 2, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 2, 1, 2, 1, 1, 1, 0, 2]), (3, 1, [0, 2, 0, 0, 0, 1, 1, 2, 2, 0, 0, 0, 2, 0, 0, 1, 1, 2, 1, 0, 2, 0, 0, 1, 0, 2, 1, 2, 2, 0, 0, 2, 1, 1, 1, 0, 1, 2, 0, 0, 1, 1, 2, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 2, 2, 0, 0, 0, 2, 2, 1, 2, 1, 0, 0, 0, 1, 0, 0, 2], [2, 2, 1, 1, 1, 0, 2, 2, 0, 0, 0, 0, 1, 2, 0, 2, 1, 1, 1, 2, 0, 2, 0, 2, 0, 2, 1, 1, 1, 0, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 0, 1, 0, 2, 0, 2, 0, 2, 1, 0, 0, 0, 2, 2, 1, 0, 1, 1, 2, 0, 1, 0, 0, 2, 0, 0, 0, 1, 1, 2, 0, 0, 2, 2])]),
  (76, 23, [14, 4, 0, 11, 11, 21, 15, 9, 22, 21, 22, 3, 17, 14, 8, 8, 5, 1, 11, 11, 11, 7, 9, 2, 5, 3, 14, 13, 2, 17, 3, 5, 14, 1, 20, 16, 18, 4, 17, 15, 10, 4, 2, 19, 2, 15, 1, 7, 9, 8, 4, 2, 21, 3, 22, 18, 21, 13, 1, 14, 12, 12, 7, 13, 3, 2, 13, 13, 7, 20, 2, 22, 1, 21, 1], [(19, 1, [16, 17, 12, 4, 6, 17, 2, 7, 17, 7, 10, 5, 2, 11, 19, 2, 11, 22, 8, 0, 2, 17, 6, 16, 19, 6, 7, 3, 19, 8, 9, 13, 11, 5, 22, 3, 22, 7, 10, 9, 18, 0, 13, 21, 17, 2, 0, 4, 6, 22, 8, 11, 5, 4, 11, 13, 17, 21, 2, 5, 7, 21, 19, 22, 13, 9, 2, 4, 7, 5, 3, 13, 6, 6, 8], [1, 6, 2, 0, 9, 1, 1, 13, 17, 17, 22, 12, 21, 10, 10, 22, 9, 18, 13, 11, 11, 12, 5, 19, 19, 17, 20, 18, 18, 2, 17, 14, 14, 12, 17, 20, 20, 4, 8, 2, 3, 13, 20, 13, 20, 7, 10, 0, 8, 2, 3, 1, 18, 3, 10, 12, 5, 7, 9, 13, 10, 19, 15, 5, 1, 15, 21, 6, 3, 21, 14, 13, 4, 15, 1, 8]), (2, 2, [0, 14, 11, 19, 4, 15, 14, 1, 7, 8, 21, 10, 16, 15, 15, 0, 20, 22, 17, 2, 5, 22, 2, 17, 2, 12, 21, 22, 7, 22, 18, 5, 8, 16, 7, 9, 8, 5, 19, 2, 21, 20, 12, 8, 5, 12, 4, 15, 11, 8, 18, 20, 20, 13, 4, 21, 20, 11, 17, 18, 19, 16, 11, 8, 7, 9, 22, 5, 13, 14, 10, 2, 22, 10, 19], [18, 9, 16, 7, 15, 10, 4, 0, 20, 8, 22, 22, 21, 10, 10, 0, 13, 17, 0, 0, 14, 18, 6, 5, 21, 22, 14, 1, 4, 7, 17, 0, 3, 1, 12, 22, 19, 3, 22, 7, 13, 1, 0, 12, 10, 10, 8, 17, 5, 13, 14, 14, 3, 12, 8, 22, 2, 12, 19, 5, 4, 3, 5, 8, 16, 10, 6, 2, 21, 5, 4, 3, 20, 0, 6, 13])])
]

private lemma fst14 : chunk14.map Prod.fst = List.range' 72 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk14 : chunk14.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk15 : List Entry := [
  (77, 137, [38, 104, 128, 123, 41, 56, 48, 46, 71, 65, 78, 88, 31, 17, 97, 20, 20, 68, 53, 15, 94, 33, 68, 4, 110, 113, 96, 85, 44, 43, 119, 12, 60, 49, 28, 127, 82, 35, 14, 19, 18, 96, 122, 136, 30, 60, 89, 9, 29, 133, 46, 64, 136, 107, 82, 53, 58, 116, 56, 117, 81, 127, 57, 53, 104, 26, 116, 13, 127, 7, 134, 2, 136, 1, 135, 1], [(11, 1, [54, 8, 91, 45, 47, 66, 134, 23, 66, 71, 44, 31, 121, 49, 61, 14, 83, 136, 42, 25, 9, 96, 61, 74, 84, 112, 118, 124, 35, 119, 23, 59, 75, 135, 124, 54, 21, 127, 8, 67, 10, 57, 27, 4, 21, 58, 32, 64, 37, 68, 129, 14, 99, 99, 130, 39, 115, 114, 117, 40, 30, 67, 51, 49, 99, 19, 84, 98, 51, 111, 106, 60, 118, 98, 114, 109], [52, 96, 70, 64, 18, 81, 125, 68, 13, 12, 0, 35, 95, 76, 65, 84, 37, 88, 128, 136, 4, 42, 67, 122, 131, 57, 92, 15, 68, 95, 6, 88, 38, 71, 65, 99, 125, 89, 2, 116, 121, 93, 49, 99, 16, 52, 27, 52, 119, 95, 8, 96, 50, 114, 100, 62, 12, 90, 25, 87, 119, 60, 89, 120, 5, 102, 75, 85, 22, 88, 89, 135, 20, 48, 66, 3, 132]), (7, 1, [116, 59, 99, 13, 40, 18, 18, 81, 16, 123, 120, 52, 17, 32, 99, 130, 93, 121, 37, 20, 136, 119, 1, 21, 103, 124, 1, 2, 53, 92, 67, 75, 40, 117, 110, 14, 42, 59, 101, 85, 49, 73, 60, 125, 108, 17, 122, 123, 79, 29, 65, 24, 10, 113, 7, 50, 36, 105, 121, 39, 37, 57, 51, 50, 82, 128, 55, 118, 117, 114, 42, 32, 127, 93, 35, 121], [103, 121, 127, 63, 92, 15, 33, 83, 61, 104, 107, 64, 103, 40, 30, 84, 67, 25, 5, 103, 131, 65, 39, 49, 131, 76, 49, 121, 16, 106, 12, 89, 78, 130, 105, 96, 94, 91, 108, 35, 123, 95, 45, 71, 26, 46, 49, 7, 31, 78, 83, 131, 98, 48, 127, 128, 62, 19, 135, 66, 72, 85, 0, 36, 50, 54, 32, 104, 127, 100, 85, 56, 40, 107, 60, 131, 108])]),
  (78, 3, [0, 1, 0, 0, 0, 1, 2, 1, 0, 2, 2, 1, 0, 1, 1, 2, 1, 2, 1, 0, 2, 1, 0, 1, 0, 2, 0, 1, 0, 2, 2, 2, 2, 0, 1, 0, 2, 1, 1, 1, 0, 0, 1, 2, 2, 2, 0, 1, 2, 1, 1, 1, 0, 1, 0, 2, 0, 1, 2, 2, 2, 2, 1, 1, 2, 0, 2, 0, 1, 2, 1, 0, 2, 2, 1, 1, 1], [(13, 1, [2, 1, 2, 1, 2, 2, 1, 1, 2, 1, 0, 2, 0, 1, 2, 1, 0, 1, 2, 1, 1, 1, 2, 0, 1, 1, 2, 2, 0, 0, 1, 1, 0, 1, 2, 0, 1, 1, 0, 2, 2, 1, 0, 2, 2, 2, 0, 1, 2, 1, 1, 1, 2, 2, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 2, 1, 0, 2, 2, 2, 1, 0, 2, 1, 1], [2, 0, 0, 2, 0, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1, 1, 2, 1, 2, 2, 2, 0, 1, 0, 1, 2, 0, 1, 0, 1, 1, 2, 1, 1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 1, 2, 2, 0, 1, 2, 0, 0, 0, 2, 2, 0, 1, 0, 1, 2, 2, 2, 1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 2, 2, 0, 0, 2]), (3, 1, [1, 1, 2, 2, 0, 1, 2, 2, 0, 1, 0, 1, 2, 1, 1, 1, 2, 2, 0, 2, 1, 2, 1, 2, 2, 2, 0, 0, 1, 0, 1, 0, 0, 2, 1, 2, 2, 0, 1, 2, 0, 1, 1, 2, 0, 1, 2, 1, 0, 0, 1, 0, 0, 1, 2, 1, 0, 2, 2, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 2, 1, 1, 2, 2, 2, 1, 0, 0, 2, 0, 2, 2, 2, 1, 2, 0, 2, 1, 0, 2, 2, 0, 1, 0, 0, 1, 2, 2, 0, 2, 1, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 2, 2, 1, 0, 1, 1, 1, 0, 1, 2, 1, 1, 1, 1, 0, 0, 1, 0, 2, 1, 2, 1, 2, 2, 1, 2]), (2, 1, [1, 0, 0, 2, 2, 0, 0, 2, 0, 1, 1, 2, 0, 1, 0, 1, 1, 2, 1, 2, 1, 1, 0, 1, 2, 2, 2, 2, 1, 2, 2, 0, 1, 2, 2, 0, 0, 0, 2, 0, 0, 1, 0, 2, 0, 0, 1, 1, 1, 0, 1, 1, 0, 2, 1, 1, 2, 0, 1, 0, 2, 0, 1, 0, 1, 1, 2, 2, 1, 2, 1, 2, 1, 0, 2, 2, 2], [1, 1, 0, 0, 0, 0, 1, 2, 2, 0, 1, 2, 0, 0, 2, 0, 2, 1, 1, 0, 0, 2, 1, 1, 2, 2, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 1, 2, 0, 2, 1, 2, 1, 0, 1, 1, 2, 2, 2, 2, 0, 1, 1, 2, 1, 0, 0, 0, 1, 0, 0, 0, 1, 2, 0, 1, 1, 0, 0, 2, 0, 1, 1, 2, 2, 2, 1, 1])]),
  (79, 211, [167, 95, 102, 177, 181, 39, 146, 129, 84, 161, 41, 209, 193, 70, 182, 169, 0, 170, 49, 169, 158, 183, 16, 8, 156, 97, 155, 41, 166, 17, 159, 90, 172, 108, 101, 99, 5, 60, 147, 92, 188, 120, 169, 193, 150, 181, 171, 17, 84, 163, 173, 58, 33, 69, 24, 115, 200, 94, 80, 105, 67, 43, 18, 127, 131, 53, 178, 26, 190, 13, 201, 7, 208, 2, 210, 1, 209, 1], [(79, 1, [162, 75, 67, 126, 16, 60, 108, 161, 54, 148, 208, 4, 33, 102, 120, 168, 138, 28, 123, 157, 16, 56, 42, 1, 210, 186, 0, 71, 104, 20, 30, 139, 195, 128, 24, 36, 155, 82, 1, 104, 72, 38, 87, 34, 46, 206, 123, 180, 65, 109, 91, 100, 24, 61, 9, 15, 8, 131, 89, 146, 178, 107, 160, 77, 112, 44, 142, 101, 87, 13, 140, 105, 150, 34, 153, 159, 171, 85], [5, 145, 131, 138, 188, 44, 72, 54, 34, 143, 131, 203, 130, 41, 27, 50, 46, 89, 161, 80, 171, 164, 76, 156, 28, 196, 116, 167, 119, 182, 85, 32, 85, 191, 53, 9, 153, 38, 138, 70, 99, 112, 182, 95, 81, 35, 99, 24, 198, 90, 172, 107, 191, 45, 136, 157, 74, 138, 153, 98, 143, 189, 39, 98, 161, 184, 206, 6, 188, 127, 85, 89, 162, 179, 131, 106, 9, 162, 149])]),
  (80, 1567, [989, 1326, 257, 1450, 151, 617, 311, 1310, 677, 1028, 938, 59, 783, 614, 129, 1146, 350, 1157, 1497, 1491, 877, 1369, 599, 1519, 506, 290, 1488, 572, 967, 1263, 23, 947, 548, 1154, 364, 832, 591, 1340, 934, 1321, 1417, 846, 1242, 262, 464, 1284, 149, 1146, 392, 587, 1224, 1374, 1417, 483, 432, 1138, 869, 1435, 1149, 803, 527, 1212, 254, 1374, 127, 1487, 53, 1534, 26, 1546, 13, 1557, 7, 1564, 2, 1566, 1, 1565, 1], [(5, 1, [313, 1075, 963, 40, 635, 543, 780, 438, 530, 1390, 697, 1237, 109, 930, 158, 1303, 505, 954, 965, 555, 835, 27, 619, 137, 363, 76, 1288, 1101, 956, 1322, 514, 701, 974, 209, 1515, 131, 493, 1551, 152, 383, 426, 138, 902, 1259, 897, 1063, 1550, 854, 478, 598, 674, 570, 14, 393, 1553, 394, 862, 1298, 483, 345, 1282, 1520, 767, 1246, 878, 1500, 1491, 1410, 1084, 466, 511, 216, 1324, 36, 394, 721, 904, 823, 689], [233, 393, 1531, 40, 1058, 686, 704, 186, 1339, 582, 1136, 492, 1356, 301, 678, 1413, 669, 1442, 286, 296, 489, 759, 933, 542, 131, 434, 1433, 1184, 234, 660, 673, 639, 230, 990, 221, 11, 108, 167, 1122, 1055, 730, 1239, 809, 663, 1012, 442, 340, 953, 629, 233, 1296, 53, 1433, 656, 873, 325, 1232, 1396, 916, 851, 702, 749, 467, 1019, 5, 1057, 742, 1305, 1283, 488, 605, 10, 1516, 1079, 1358, 331, 1278, 709, 400, 923]), (2, 4, [205, 591, 178, 1533, 289, 1487, 21, 916, 1056, 417, 255, 1513, 879, 1036, 1275, 160, 328, 1249, 1136, 1193, 870, 1544, 1557, 932, 127, 1191, 1450, 357, 177, 582, 445, 115, 797, 766, 404, 823, 1524, 1233, 1444, 934, 355, 544, 1122, 9, 34, 562, 364, 387, 1260, 723, 1556, 1520, 1295, 254, 1559, 721, 1423, 282, 1252, 1191, 777, 688, 1431, 1344, 1304, 922, 1266, 418, 291, 738, 877, 57, 618, 798, 1034, 1179, 709, 1339, 637], [821, 559, 1050, 910, 1004, 705, 1079, 22, 795, 1560, 682, 628, 573, 1275, 871, 860, 1526, 260, 298, 448, 1521, 773, 170, 1003, 927, 1083, 905, 1076, 1390, 1505, 383, 1360, 420, 1351, 670, 981, 382, 1432, 1110, 72, 893, 891, 1213, 1159, 1124, 759, 591, 89, 821, 1301, 861, 131, 1096, 1507, 1443, 535, 1217, 758, 1065, 1169, 462, 424, 1508, 710, 216, 1563, 803, 251, 1189, 1276, 1218, 956, 1085, 60, 1065, 333, 1216, 1230, 1193, 638])]),
  (81, 773, [251, 709, 424, 553, 205, 111, 455, 724, 273, 736, 3, 584, 617, 670, 158, 355, 119, 77, 16, 761, 687, 622, 170, 278, 503, 665, 558, 38, 223, 748, 288, 103, 48, 714, 584, 638, 636, 626, 607, 389, 595, 733, 235, 522, 595, 312, 20, 762, 180, 270, 125, 745, 370, 770, 378, 495, 302, 117, 620, 376, 9, 527, 418, 254, 580, 127, 693, 53, 740, 26, 752, 13, 763, 7, 770, 2, 772, 1, 771, 1], [(3, 4, [658, 292, 404, 681, 258, 320, 387, 293, 358, 6, 189, 451, 346, 674, 392, 685, 630, 31, 414, 481, 397, 678, 15, 528, 394, 492, 771, 434, 110, 701, 3, 449, 292, 83, 52, 586, 148, 537, 677, 675, 120, 351, 379, 30, 13, 387, 379, 443, 464, 359, 192, 251, 150, 573, 603, 216, 461, 12, 315, 202, 430, 587, 461, 138, 411, 244, 421, 21, 287, 563, 694, 307, 654, 217, 95, 666, 663, 387, 206, 278], [750, 543, 21, 398, 754, 686, 579, 707, 734, 14, 736, 507, 104, 278, 498, 50, 136, 198, 66, 282, 755, 432, 31, 409, 713, 214, 593, 315, 152, 609, 622, 240, 147, 159, 319, 264, 116, 747, 119, 561, 661, 472, 208, 750, 486, 342, 14, 261, 79, 719, 50, 385, 356, 625, 182, 425, 590, 168, 492, 670, 98, 371, 126, 597, 272, 436, 158, 653, 322, 307, 596, 674, 682, 73, 701, 507, 31, 726, 146, 698, 462])])
]

private lemma fst15 : chunk15.map Prod.fst = List.range' 77 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk15 : chunk15.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk16 : List Entry := [
  (82, 67, [18, 39, 23, 9, 48, 19, 57, 39, 34, 8, 31, 21, 2, 22, 48, 36, 12, 59, 15, 13, 26, 4, 64, 56, 33, 54, 27, 17, 10, 59, 2, 14, 33, 35, 41, 21, 56, 64, 24, 45, 26, 32, 42, 14, 53, 24, 17, 35, 56, 17, 59, 15, 47, 16, 32, 18, 41, 55, 24, 43, 10, 40, 58, 47, 53, 8, 60, 54, 53, 34, 26, 46, 13, 57, 7, 64, 2, 66, 1, 65, 1], [(41, 1, [21, 3, 61, 36, 60, 40, 36, 33, 28, 44, 1, 60, 52, 22, 30, 65, 41, 56, 56, 51, 37, 52, 65, 41, 33, 2, 24, 45, 45, 27, 63, 38, 1, 54, 62, 51, 66, 2, 66, 49, 28, 25, 22, 38, 30, 54, 56, 35, 34, 3, 33, 18, 16, 46, 28, 23, 25, 54, 25, 17, 32, 42, 18, 54, 3, 15, 26, 36, 7, 38, 63, 65, 12, 15, 20, 26, 5, 24, 7, 61, 23], [38, 43, 21, 63, 61, 64, 51, 63, 25, 60, 22, 58, 57, 47, 18, 49, 3, 21, 43, 8, 28, 16, 29, 6, 6, 37, 18, 22, 41, 34, 58, 17, 20, 39, 0, 28, 22, 10, 47, 22, 55, 31, 65, 38, 17, 15, 66, 65, 66, 3, 57, 42, 23, 48, 60, 45, 14, 11, 54, 54, 29, 29, 25, 46, 8, 9, 1, 60, 49, 21, 44, 47, 9, 60, 2, 31, 12, 10, 28, 43, 33, 54]), (2, 1, [40, 50, 2, 36, 45, 33, 45, 41, 53, 34, 23, 57, 57, 65, 32, 22, 33, 63, 46, 18, 21, 53, 3, 27, 66, 36, 41, 3, 52, 23, 17, 59, 35, 26, 53, 24, 40, 42, 30, 3, 62, 50, 0, 5, 46, 17, 34, 24, 2, 39, 49, 51, 1, 58, 18, 34, 20, 23, 32, 66, 9, 22, 27, 65, 26, 17, 9, 59, 63, 26, 47, 2, 2, 3, 26, 46, 17, 24, 34, 52, 39], [46, 56, 48, 9, 62, 57, 41, 0, 5, 7, 50, 10, 41, 5, 62, 46, 47, 20, 0, 8, 49, 17, 19, 0, 63, 2, 31, 37, 1, 8, 33, 59, 30, 20, 21, 56, 57, 33, 36, 18, 4, 13, 18, 19, 11, 10, 16, 8, 13, 44, 12, 17, 17, 41, 0, 60, 24, 63, 31, 51, 64, 37, 34, 24, 62, 7, 42, 4, 54, 56, 36, 17, 44, 39, 55, 34, 6, 65, 61, 17, 45, 32])]),
  (83, 457, [203, 400, 181, 380, 52, 65, 277, 376, 83, 386, 303, 455, 173, 405, 315, 18, 234, 432, 254, 149, 352, 239, 352, 440, 335, 68, 107, 148, 225, 170, 340, 13, 145, 162, 385, 410, 165, 309, 307, 278, 17, 15, 80, 136, 327, 44, 298, 27, 95, 289, 356, 70, 388, 312, 132, 308, 417, 106, 93, 151, 129, 235, 150, 70, 102, 254, 264, 127, 377, 53, 424, 26, 436, 13, 447, 7, 454, 2, 456, 1, 455, 1], [(83, 1, [178, 46, 452, 189, 289, 375, 70, 12, 371, 292, 13, 448, 279, 355, 220, 5, 395, 328, 433, 46, 83, 60, 319, 400, 383, 429, 236, 214, 52, 102, 129, 248, 179, 335, 229, 333, 290, 220, 383, 451, 450, 315, 450, 96, 136, 356, 175, 269, 85, 350, 318, 70, 120, 3, 42, 392, 196, 376, 170, 288, 134, 441, 173, 44, 370, 234, 71, 138, 127, 331, 398, 53, 251, 8, 272, 203, 420, 200, 371, 327, 147, 129], [26, 35, 425, 221, 323, 67, 302, 402, 179, 64, 4, 152, 363, 446, 218, 392, 184, 102, 33, 12, 374, 51, 64, 321, 397, 350, 199, 250, 49, 341, 380, 227, 306, 263, 295, 381, 317, 157, 404, 96, 330, 376, 350, 13, 20, 145, 317, 55, 222, 414, 202, 123, 445, 217, 128, 333, 409, 369, 370, 149, 417, 221, 432, 56, 62, 401, 153, 426, 371, 147, 435, 335, 4, 418, 224, 12, 432, 38, 6, 51, 228, 312, 235])]),
  (84, 229, [175, 222, 25, 79, 137, 115, 74, 7, 162, 158, 147, 24, 188, 142, 183, 130, 158, 127, 172, 40, 65, 102, 51, 185, 5, 185, 15, 193, 141, 26, 191, 151, 11, 219, 23, 126, 222, 170, 72, 47, 171, 56, 12, 19, 34, 211, 168, 85, 4, 196, 63, 54, 192, 5, 33, 167, 56, 205, 95, 101, 146, 133, 4, 152, 69, 103, 25, 36, 127, 149, 53, 196, 26, 208, 13, 219, 7, 226, 2, 228, 1, 227, 1], [(7, 1, [189, 174, 118, 14, 158, 131, 145, 23, 157, 44, 205, 88, 150, 145, 44, 0, 82, 10, 138, 190, 210, 5, 98, 17, 129, 214, 33, 37, 135, 166, 83, 154, 168, 56, 112, 115, 92, 213, 35, 5, 62, 35, 211, 23, 196, 17, 12, 173, 45, 172, 92, 126, 14, 128, 48, 37, 159, 45, 42, 167, 222, 26, 65, 95, 148, 44, 102, 199, 90, 19, 57, 74, 190, 83, 12, 173, 84, 157, 15, 186, 202, 33, 6], [201, 207, 19, 158, 226, 143, 70, 172, 186, 49, 90, 102, 136, 169, 189, 13, 226, 218, 215, 76, 204, 128, 121, 97, 75, 118, 157, 119, 51, 21, 20, 225, 148, 76, 143, 133, 65, 123, 117, 22, 20, 151, 53, 60, 179, 151, 199, 182, 41, 207, 24, 139, 26, 130, 188, 168, 94, 140, 170, 137, 142, 214, 186, 138, 107, 150, 139, 183, 11, 219, 210, 212, 11, 167, 31, 154, 83, 125, 75, 210, 170, 115, 0, 132]), (3, 1, [192, 187, 202, 180, 70, 206, 179, 86, 111, 175, 33, 148, 100, 28, 197, 158, 132, 48, 136, 10, 44, 57, 139, 99, 76, 99, 197, 56, 179, 156, 210, 28, 110, 114, 26, 202, 7, 211, 146, 174, 43, 141, 4, 196, 160, 13, 113, 45, 6, 117, 44, 114, 40, 1, 188, 51, 199, 121, 28, 177, 107, 197, 164, 148, 207, 224, 121, 134, 220, 143, 110, 217, 48, 170, 105, 140, 143, 114, 183, 93, 220, 127, 3], [198, 133, 187, 90, 23, 65, 181, 68, 68, 81, 140, 138, 40, 149, 19, 59, 24, 59, 219, 76, 76, 155, 60, 25, 98, 81, 174, 224, 106, 127, 83, 70, 76, 211, 116, 1, 13, 67, 78, 62, 174, 166, 150, 11, 161, 137, 17, 103, 92, 153, 32, 217, 53, 73, 147, 86, 12, 71, 123, 155, 156, 137, 70, 137, 53, 84, 216, 211, 7, 5, 147, 184, 52, 49, 54, 11, 22, 205, 209, 161, 45, 35, 37, 129]), (2, 2, [192, 198, 171, 198, 193, 172, 53, 15, 3, 85, 48, 63, 31, 170, 203, 106, 12, 118, 22, 139, 18, 163, 120, 103, 71, 11, 40, 98, 208, 135, 12, 111, 4, 62, 201, 161, 186, 211, 181, 101, 187, 93, 13, 134, 206, 116, 207, 147, 34, 171, 150, 58, 193, 139, 135, 2, 223, 70, 150, 42, 204, 15, 119, 41, 206, 95, 57, 187, 53, 39, 95, 5, 61, 36, 100, 21, 81, 156, 33, 10, 122, 73, 169], [198, 85, 34, 171, 168, 147, 208, 113, 24, 177, 69, 159, 217, 155, 216, 213, 114, 181, 204, 201, 41, 217, 211, 43, 88, 23, 160, 31, 40, 9, 208, 203, 132, 149, 71, 27, 19, 173, 18, 215, 74, 22, 125, 177, 193, 210, 227, 76, 66, 81, 39, 39, 19, 118, 38, 62, 213, 24, 227, 183, 174, 195, 203, 160, 77, 135, 173, 9, 80, 16, 63, 3, 78, 41, 69, 221, 201, 207, 211, 109, 160, 123, 31, 112])]),
  (85, 2, [1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1], [(17, 1, [1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 1], [0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 1]), (5, 1, [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1])]),
  (86, 457, [344, 321, 264, 203, 400, 181, 380, 52, 65, 277, 376, 83, 386, 303, 455, 173, 405, 315, 18, 234, 432, 254, 149, 352, 239, 352, 440, 335, 68, 107, 148, 225, 170, 340, 13, 145, 162, 385, 410, 165, 309, 307, 278, 17, 15, 80, 136, 327, 44, 298, 27, 95, 289, 356, 70, 388, 312, 132, 308, 417, 106, 93, 151, 129, 235, 150, 70, 102, 254, 264, 127, 377, 53, 424, 26, 436, 13, 447, 7, 454, 2, 456, 1, 455, 1], [(43, 1, [423, 53, 17, 236, 266, 263, 120, 353, 31, 372, 136, 308, 29, 201, 294, 322, 32, 88, 243, 177, 350, 278, 107, 238, 189, 325, 233, 188, 347, 452, 22, 82, 396, 207, 212, 294, 88, 170, 228, 21, 58, 394, 3, 56, 397, 427, 398, 10, 301, 229, 406, 98, 377, 35, 256, 148, 177, 156, 12, 31, 87, 225, 182, 107, 357, 27, 82, 241, 378, 324, 172, 203, 255, 213, 319, 186, 379, 165, 378, 86, 140, 156, 204, 118, 276], [417, 387, 250, 398, 292, 310, 428, 90, 151, 269, 404, 189, 64, 427, 163, 213, 372, 446, 16, 5, 90, 20, 165, 184, 415, 212, 96, 48, 318, 414, 149, 151, 206, 127, 77, 239, 73, 449, 456, 62, 162, 309, 57, 338, 297, 283, 221, 243, 369, 82, 79, 440, 344, 228, 220, 114, 21, 323, 347, 433, 301, 89, 360, 275, 450, 156, 94, 317, 357, 347, 261, 289, 45, 194, 116, 188, 212, 104, 360, 160, 4, 171, 455, 239, 147, 233]), (2, 1, [285, 48, 201, 382, 58, 354, 4, 293, 353, 291, 39, 452, 24, 160, 220, 27, 86, 303, 119, 34, 41, 173, 370, 125, 433, 449, 27, 78, 59, 163, 154, 363, 279, 187, 139, 183, 144, 218, 117, 9, 262, 67, 212, 68, 234, 359, 136, 120, 232, 231, 134, 212, 285, 175, 171, 424, 423, 57, 272, 431, 221, 191, 330, 109, 328, 377, 281, 260, 189, 358, 308, 129, 99, 368, 385, 446, 362, 287, 34, 365, 178, 218, 38, 384, 89], [184, 27, 68, 405, 220, 284, 45, 440, 336, 79, 265, 432, 269, 298, 36, 252, 51, 22, 427, 235, 164, 107, 255, 310, 205, 221, 31, 231, 324, 155, 145, 160, 57, 283, 37, 392, 188, 171, 11, 42, 18, 428, 164, 316, 346, 400, 358, 125, 170, 86, 33, 80, 334, 298, 121, 439, 80, 75, 257, 221, 98, 389, 89, 306, 340, 168, 348, 27, 452, 164, 158, 29, 413, 338, 284, 175, 184, 237, 252, 234, 163, 87, 16, 436, 447, 163])])
]

private lemma fst16 : chunk16.map Prod.fst = List.range' 82 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk16 : chunk16.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk17 : List Entry := [
  (87, 691, [147, 428, 288, 103, 546, 577, 234, 27, 21, 303, 274, 514, 346, 202, 108, 415, 332, 610, 181, 418, 545, 352, 652, 186, 161, 17, 417, 357, 620, 535, 688, 624, 595, 464, 62, 515, 224, 399, 605, 496, 541, 259, 658, 91, 95, 25, 95, 497, 21, 216, 342, 106, 614, 612, 237, 599, 663, 359, 30, 454, 249, 296, 583, 363, 374, 458, 618, 527, 336, 254, 498, 127, 611, 53, 658, 26, 670, 13, 681, 7, 688, 2, 690, 1, 689, 1], [(29, 1, [129, 32, 111, 314, 247, 550, 251, 542, 218, 530, 180, 63, 491, 480, 236, 434, 72, 646, 277, 145, 374, 608, 510, 629, 408, 18, 67, 82, 556, 273, 334, 684, 378, 545, 456, 12, 669, 268, 277, 130, 447, 671, 589, 284, 373, 191, 577, 686, 74, 359, 21, 106, 81, 556, 477, 576, 52, 586, 378, 370, 182, 440, 49, 471, 43, 136, 637, 642, 227, 165, 177, 152, 190, 212, 393, 100, 323, 152, 395, 392, 578, 135, 326, 216, 302, 563], [94, 299, 76, 13, 349, 550, 561, 681, 504, 541, 94, 386, 232, 456, 437, 216, 97, 602, 11, 74, 569, 407, 525, 553, 108, 385, 666, 674, 455, 62, 349, 80, 632, 425, 379, 171, 651, 138, 546, 334, 557, 571, 273, 309, 397, 82, 204, 331, 590, 506, 411, 205, 55, 230, 136, 350, 636, 231, 32, 600, 616, 251, 212, 601, 152, 24, 677, 235, 173, 59, 150, 498, 524, 337, 381, 410, 238, 253, 577, 196, 196, 132, 185, 225, 445, 591, 479]), (3, 1, [233, 610, 622, 189, 124, 334, 664, 424, 43, 304, 73, 515, 36, 555, 272, 105, 34, 57, 434, 462, 255, 99, 541, 1, 97, 565, 257, 98, 332, 407, 307, 172, 146, 476, 335, 200, 74, 410, 620, 45, 413, 488, 447, 215, 26, 328, 6, 427, 665, 2, 96, 244, 195, 333, 409, 490, 596, 443, 682, 181, 215, 411, 152, 16, 172, 160, 27, 418, 164, 512, 145, 486, 656, 481, 609, 504, 286, 480, 403, 312, 490, 370, 24, 524, 39, 144], [646, 190, 686, 622, 353, 155, 17, 165, 291, 403, 140, 451, 407, 116, 667, 415, 359, 556, 579, 17, 120, 152, 102, 546, 124, 649, 23, 579, 188, 83, 340, 460, 4, 439, 225, 245, 89, 270, 573, 127, 412, 598, 430, 114, 453, 160, 177, 215, 359, 284, 429, 249, 373, 505, 683, 182, 152, 35, 327, 657, 422, 234, 426, 315, 306, 657, 399, 533, 555, 276, 607, 242, 666, 97, 434, 402, 419, 50, 201, 374, 277, 680, 501, 200, 131, 132, 368])]),
  (88, 2087, [201, 47, 1456, 667, 435, 1144, 2002, 598, 487, 579, 740, 783, 756, 730, 1968, 219, 255, 2044, 1260, 670, 751, 601, 1891, 1037, 1981, 1065, 1693, 587, 1977, 919, 1391, 18, 908, 188, 1197, 143, 26, 734, 354, 819, 1980, 2014, 2017, 1949, 1380, 538, 1185, 758, 1476, 1130, 1240, 425, 709, 1636, 1308, 22, 968, 1592, 205, 833, 384, 996, 959, 611, 349, 388, 1149, 1323, 527, 1732, 254, 1894, 127, 2007, 53, 2054, 26, 2066, 13, 2077, 7, 2084, 2, 2086, 1, 2085, 1], [(11, 1, [781, 955, 1598, 916, 861, 864, 1826, 1633, 1710, 211, 1502, 1085, 1859, 492, 160, 445, 1407, 133, 1620, 1508, 1749, 1782, 839, 118, 1717, 89, 442, 790, 350, 257, 1299, 1010, 654, 975, 148, 1120, 1933, 568, 1642, 842, 506, 122, 1245, 1126, 1003, 869, 284, 1235, 699, 1159, 2018, 82, 182, 996, 444, 384, 795, 1012, 1433, 1104, 385, 958, 939, 818, 1419, 1722, 1248, 1614, 650, 981, 1390, 1749, 1040, 707, 2020, 574, 1704, 1177, 13, 775, 1628, 1648, 986, 357, 1906, 882, 311], [2043, 27, 707, 1912, 297, 414, 1924, 896, 939, 823, 1820, 62, 191, 1974, 542, 501, 203, 1779, 1359, 1225, 1867, 2005, 431, 1502, 593, 115, 671, 2020, 313, 966, 2039, 1744, 1793, 1346, 379, 1890, 1277, 943, 247, 1672, 503, 1256, 1261, 587, 1930, 1564, 643, 1305, 1029, 238, 1499, 1818, 77, 1526, 9, 1477, 1116, 421, 782, 1942, 1833, 729, 1951, 854, 1922, 176, 540, 580, 1289, 631, 1526, 468, 696, 1300, 1824, 234, 1386, 372, 223, 1076, 1273, 519, 55, 1245, 1197, 1169, 1368, 150]), (2, 3, [1175, 196, 558, 73, 1357, 731, 1696, 1567, 194, 1131, 433, 649, 1603, 783, 1663, 1996, 437, 516, 1969, 43, 1783, 1423, 457, 1379, 516, 1061, 1502, 1906, 1643, 518, 259, 967, 591, 798, 186, 1452, 1618, 1404, 788, 234, 492, 70, 544, 878, 1819, 1899, 161, 2055, 1021, 971, 341, 538, 278, 975, 656, 963, 1627, 927, 1236, 1560, 68, 373, 1349, 1703, 1067, 1260, 1817, 788, 711, 701, 448, 713, 380, 614, 1427, 268, 2034, 1170, 135, 383, 1604, 278, 326, 1316, 2003, 27, 717], [1102, 331, 1129, 1005, 883, 1311, 635, 1468, 19, 2048, 1893, 1552, 608, 92, 1110, 1504, 1045, 1761, 353, 1898, 1768, 902, 1578, 928, 488, 1803, 1591, 521, 230, 1436, 161, 1446, 1470, 893, 9, 528, 1976, 1097, 1519, 515, 1477, 1641, 2025, 376, 66, 567, 1456, 1193, 1649, 707, 291, 691, 1365, 1741, 35, 897, 568, 219, 613, 1952, 1662, 143, 1664, 1666, 9, 607, 1295, 579, 859, 1333, 255, 662, 178, 573, 1302, 1562, 1221, 523, 1662, 56, 1903, 1030, 654, 1403, 1613, 425, 623, 1688])]),
  (89, 1361, [481, 598, 1338, 820, 871, 1122, 869, 681, 357, 193, 973, 135, 115, 494, 823, 141, 1114, 403, 407, 961, 551, 1160, 1023, 676, 712, 321, 312, 1341, 1145, 651, 439, 1073, 400, 649, 357, 837, 1318, 1226, 786, 65, 1048, 443, 412, 532, 265, 938, 1341, 1228, 31, 541, 1268, 1179, 223, 723, 356, 135, 1197, 1334, 138, 25, 469, 1292, 814, 1050, 520, 1075, 1023, 1149, 597, 527, 1006, 254, 1168, 127, 1281, 53, 1328, 26, 1340, 13, 1351, 7, 1358, 2, 1360, 1, 1359, 1], [(89, 1, [860, 148, 153, 901, 240, 543, 128, 174, 655, 1170, 672, 684, 196, 1062, 553, 577, 412, 800, 1112, 115, 677, 305, 1189, 407, 291, 836, 1090, 562, 1048, 991, 205, 516, 1018, 882, 504, 318, 503, 847, 1247, 499, 1042, 1353, 952, 94, 1142, 245, 374, 265, 950, 905, 378, 1225, 443, 1088, 1234, 1260, 48, 955, 618, 716, 12, 810, 1009, 687, 972, 777, 781, 152, 509, 123, 2, 312, 74, 1310, 947, 390, 44, 856, 245, 953, 922, 159, 1040, 918, 662, 822, 49, 1126], [257, 609, 457, 135, 185, 1351, 861, 419, 150, 41, 527, 219, 1310, 1017, 1041, 842, 313, 539, 680, 950, 985, 574, 756, 429, 1174, 566, 562, 216, 995, 665, 1159, 411, 348, 359, 242, 314, 309, 1002, 463, 1336, 777, 658, 1074, 199, 1059, 356, 865, 234, 804, 1235, 104, 228, 115, 1143, 1225, 963, 445, 103, 897, 1064, 222, 303, 619, 32, 973, 358, 66, 269, 954, 333, 363, 710, 808, 731, 15, 525, 713, 1172, 673, 511, 1161, 481, 112, 86, 372, 811, 705, 1131, 916])]),
  (90, 337, [76, 158, 59, 103, 39, 243, 120, 95, 282, 161, 196, 230, 288, 170, 192, 167, 35, 160, 226, 263, 316, 238, 286, 330, 324, 232, 306, 180, 298, 174, 163, 44, 290, 202, 284, 17, 267, 177, 225, 80, 121, 291, 113, 193, 215, 95, 247, 140, 328, 120, 206, 160, 233, 188, 120, 261, 112, 171, 104, 150, 246, 313, 35, 62, 78, 144, 77, 323, 138, 247, 190, 319, 254, 144, 127, 257, 53, 304, 26, 316, 13, 327, 7, 334, 2, 336, 1, 335, 1], [(5, 1, [223, 206, 241, 203, 107, 82, 202, 259, 133, 99, 301, 57, 196, 183, 12, 90, 59, 166, 131, 300, 252, 308, 105, 290, 195, 328, 210, 172, 6, 232, 182, 319, 240, 218, 241, 97, 89, 13, 256, 75, 334, 174, 246, 200, 57, 227, 171, 188, 211, 31, 39, 316, 41, 96, 122, 195, 164, 322, 49, 31, 235, 40, 268, 303, 40, 184, 174, 90, 91, 105, 311, 155, 198, 336, 139, 20, 133, 152, 253, 110, 90, 197, 245, 75, 53, 236, 144, 149, 147], [310, 312, 153, 202, 110, 25, 171, 15, 96, 260, 295, 239, 300, 321, 336, 290, 275, 246, 241, 32, 123, 115, 244, 39, 242, 117, 324, 192, 192, 219, 22, 192, 106, 214, 180, 25, 31, 38, 46, 219, 259, 141, 56, 54, 122, 128, 27, 295, 1, 190, 231, 89, 25, 241, 39, 19, 219, 305, 166, 227, 212, 33, 191, 116, 302, 54, 28, 262, 96, 135, 9, 209, 94, 9, 261, 237, 293, 195, 302, 225, 257, 308, 120, 332, 224, 96, 29, 117, 203, 23]), (3, 2, [50, 40, 259, 130, 171, 229, 256, 245, 318, 230, 185, 123, 107, 167, 103, 24, 304, 290, 307, 64, 142, 325, 234, 306, 156, 95, 147, 45, 238, 310, 250, 88, 232, 312, 122, 157, 37, 197, 285, 113, 10, 320, 260, 226, 212, 300, 301, 252, 122, 177, 61, 319, 1, 226, 281, 158, 91, 226, 26, 27, 87, 186, 307, 296, 60, 183, 161, 270, 321, 121, 4, 294, 99, 265, 274, 286, 259, 147, 9, 295, 37, 281, 60, 35, 286, 186, 31, 268, 334], [49, 179, 106, 237, 86, 257, 243, 299, 36, 69, 326, 318, 43, 250, 327, 159, 311, 212, 96, 114, 127, 173, 87, 206, 17, 301, 304, 124, 336, 51, 159, 304, 86, 133, 229, 234, 293, 90, 144, 103, 183, 302, 249, 28, 276, 291, 106, 228, 179, 323, 47, 162, 208, 166, 81, 331, 284, 35, 194, 285, 288, 138, 249, 230, 74, 269, 327, 260, 110, 120, 223, 174, 175, 102, 229, 84, 233, 309, 1, 336, 322, 327, 236, 67, 253, 86, 77, 6, 148, 222]), (2, 1, [158, 211, 298, 39, 42, 172, 200, 5, 105, 252, 323, 192, 95, 196, 181, 303, 181, 326, 130, 288, 145, 315, 255, 267, 234, 92, 88, 319, 306, 169, 59, 96, 200, 41, 114, 12, 316, 137, 138, 94, 195, 171, 124, 68, 37, 55, 117, 300, 154, 4, 293, 326, 135, 318, 125, 193, 199, 275, 285, 288, 128, 142, 254, 115, 97, 59, 63, 314, 249, 94, 323, 239, 45, 19, 323, 141, 331, 228, 163, 264, 165, 113, 324, 187, 231, 71, 203, 50, 120], [336, 260, 125, 235, 164, 16, 12, 267, 213, 111, 170, 253, 132, 325, 311, 71, 236, 134, 267, 327, 23, 158, 152, 12, 147, 76, 22, 88, 28, 115, 77, 134, 22, 35, 329, 20, 30, 279, 131, 303, 258, 133, 13, 90, 223, 227, 86, 255, 59, 218, 139, 258, 131, 22, 277, 311, 197, 82, 281, 107, 93, 69, 330, 50, 215, 306, 30, 58, 22, 230, 109, 17, 280, 322, 115, 35, 6, 212, 304, 32, 220, 202, 241, 210, 59, 304, 181, 130, 61, 32])]),
  (91, 1787, [1609, 1073, 694, 731, 378, 114, 497, 155, 1053, 1310, 1421, 1462, 409, 488, 1609, 148, 1703, 114, 316, 719, 1372, 535, 1737, 1150, 926, 746, 186, 840, 408, 646, 1438, 1580, 620, 1581, 1669, 1401, 479, 1353, 235, 25, 441, 532, 412, 671, 1775, 1671, 289, 334, 1240, 82, 1350, 416, 1615, 234, 687, 43, 1180, 1712, 544, 720, 66, 1718, 220, 97, 1583, 1559, 11, 649, 88, 1149, 1023, 527, 1432, 254, 1594, 127, 1707, 53, 1754, 26, 1766, 13, 1777, 7, 1784, 2, 1786, 1, 1785, 1], [(13, 1, [1384, 1118, 671, 11, 1550, 1690, 1263, 321, 497, 1206, 86, 486, 1522, 686, 899, 87, 992, 1673, 525, 522, 1503, 1429, 1654, 665, 958, 157, 950, 1081, 1570, 247, 363, 1409, 646, 1197, 528, 33, 887, 1245, 83, 1003, 1320, 1124, 12, 157, 1637, 1654, 1188, 1449, 1021, 57, 207, 1020, 1594, 368, 992, 56, 1456, 1611, 608, 1534, 1779, 478, 12, 1316, 287, 642, 314, 1246, 1433, 679, 242, 91, 1086, 531, 750, 1354, 1534, 1313, 1330, 296, 317, 699, 527, 1502, 1497, 1431, 754, 1593, 695, 1667], [1695, 1567, 469, 80, 855, 888, 598, 1542, 905, 1189, 1490, 1034, 380, 1173, 1711, 137, 1729, 1371, 745, 670, 497, 514, 592, 776, 1051, 93, 466, 275, 378, 1302, 820, 70, 501, 1583, 83, 699, 1051, 370, 948, 703, 1598, 177, 453, 1594, 1115, 1608, 489, 253, 211, 992, 1417, 261, 1417, 1550, 122, 1078, 1546, 1490, 953, 1136, 1714, 1033, 960, 1563, 510, 1369, 925, 809, 1121, 539, 1755, 1200, 94, 582, 41, 754, 1781, 1242, 1240, 829, 608, 1758, 183, 126, 1335, 1411, 1206, 243, 293, 1148, 1102]), (7, 1, [1084, 205, 1240, 807, 1535, 1145, 515, 1611, 1241, 1632, 228, 1431, 957, 94, 1334, 1115, 669, 428, 380, 278, 1478, 608, 976, 604, 172, 96, 1156, 1595, 252, 138, 310, 218, 539, 86, 684, 1229, 1147, 1415, 23, 296, 567, 23, 619, 1382, 974, 935, 1127, 504, 1040, 1082, 1435, 934, 1676, 205, 387, 588, 1729, 746, 1763, 1126, 1131, 1053, 1073, 477, 1774, 733, 825, 908, 1420, 843, 1351, 1398, 1675, 965, 1184, 1470, 1570, 132, 1729, 1354, 1666, 739, 39, 910, 260, 1768, 1285, 789, 788, 1132], [259, 1675, 520, 1722, 1373, 994, 28, 1125, 306, 486, 890, 1591, 1176, 390, 1002, 293, 1741, 1317, 1407, 839, 754, 968, 1584, 1610, 1582, 648, 1118, 524, 271, 331, 676, 506, 209, 1418, 1399, 340, 1036, 129, 544, 58, 1564, 777, 416, 373, 1649, 1259, 1062, 289, 723, 187, 1099, 1013, 584, 1299, 417, 1730, 1546, 423, 1319, 223, 149, 940, 1618, 211, 345, 1354, 446, 201, 152, 736, 987, 484, 1664, 1624, 1148, 632, 1589, 976, 1496, 958, 1036, 573, 1603, 4, 1780, 927, 605, 372, 1065, 52, 1159])])
]

private lemma fst17 : chunk17.map Prod.fst = List.range' 87 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk17 : chunk17.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk18 : List Entry := [
  (92, 521, [256, 194, 420, 60, 326, 167, 195, 68, 188, 190, 200, 396, 241, 44, 368, 520, 352, 99, 225, 480, 87, 168, 280, 319, 47, 356, 9, 348, 129, 270, 427, 230, 71, 87, 262, 328, 76, 380, 257, 304, 414, 127, 264, 176, 466, 15, 450, 455, 473, 317, 26, 254, 290, 152, 346, 484, 503, 375, 413, 441, 516, 499, 238, 288, 399, 463, 444, 84, 352, 385, 107, 278, 6, 166, 254, 328, 127, 441, 53, 488, 26, 500, 13, 511, 7, 518, 2, 520, 1, 519, 1], [(23, 1, [199, 335, 44, 253, 234, 231, 321, 293, 57, 422, 58, 31, 419, 53, 110, 279, 144, 295, 41, 444, 395, 257, 408, 455, 285, 492, 191, 259, 127, 50, 118, 354, 464, 266, 329, 205, 139, 273, 228, 455, 369, 125, 161, 232, 228, 150, 152, 441, 350, 503, 377, 353, 186, 492, 206, 389, 117, 517, 424, 436, 359, 182, 378, 296, 430, 1, 224, 330, 76, 219, 90, 18, 78, 35, 92, 362, 352, 471, 299, 295, 152, 466, 236, 506, 413, 449, 339, 241, 123, 139, 489], [24, 400, 62, 511, 314, 377, 173, 39, 328, 141, 175, 76, 464, 165, 43, 495, 421, 135, 173, 332, 310, 67, 59, 181, 80, 487, 221, 430, 82, 497, 99, 373, 214, 206, 159, 338, 243, 249, 287, 16, 463, 128, 121, 105, 99, 137, 190, 329, 18, 312, 362, 266, 478, 340, 202, 183, 258, 111, 1, 83, 235, 479, 106, 69, 69, 351, 459, 54, 161, 104, 186, 135, 149, 489, 34, 419, 470, 43, 494, 511, 22, 44, 283, 114, 159, 285, 468, 520, 432, 18, 68, 324]), (2, 2, [27, 160, 464, 52, 506, 459, 59, 277, 95, 168, 25, 226, 302, 115, 96, 391, 321, 186, 258, 251, 62, 63, 429, 259, 286, 308, 306, 45, 367, 370, 54, 155, 147, 61, 325, 172, 122, 195, 303, 223, 50, 46, 230, 385, 121, 339, 151, 508, 487, 196, 196, 137, 212, 434, 299, 252, 246, 477, 113, 41, 386, 158, 469, 280, 462, 301, 383, 7, 513, 14, 229, 199, 174, 92, 120, 300, 124, 258, 516, 365, 275, 484, 4, 112, 253, 183, 291, 56, 447, 430, 77], [273, 388, 117, 316, 302, 285, 399, 195, 208, 275, 5, 386, 473, 135, 297, 251, 399, 486, 292, 190, 466, 88, 235, 86, 211, 48, 511, 133, 268, 282, 15, 503, 210, 185, 388, 437, 409, 238, 392, 110, 32, 514, 163, 244, 106, 311, 502, 513, 86, 387, 269, 370, 439, 79, 20, 176, 336, 258, 81, 255, 498, 408, 256, 130, 109, 296, 202, 22, 59, 110, 328, 480, 382, 199, 452, 56, 204, 248, 171, 117, 519, 241, 207, 362, 57, 117, 213, 73, 269, 150, 398, 305])]),
  (93, 3433, [3369, 2134, 1276, 1548, 2173, 3142, 2034, 2552, 2197, 2014, 574, 2658, 1749, 1871, 2827, 538, 2827, 1089, 897, 3018, 844, 574, 519, 1055, 1342, 1867, 3291, 765, 724, 3256, 1190, 1314, 2316, 1432, 2091, 2266, 2016, 3031, 1162, 1396, 2536, 3086, 2988, 875, 1504, 635, 3172, 2583, 626, 2301, 2627, 316, 1242, 3356, 502, 3186, 1729, 132, 337, 581, 1157, 907, 443, 2564, 1302, 520, 2947, 1700, 3303, 2436, 1734, 1149, 2669, 527, 3078, 254, 3240, 127, 3353, 53, 3400, 26, 3412, 13, 3423, 7, 3430, 2, 3432, 1, 3431, 1], [(31, 1, [2398, 3024, 2496, 1817, 505, 844, 1439, 634, 2832, 2523, 2441, 1550, 644, 1397, 3360, 2838, 3385, 1155, 2534, 1379, 3069, 3171, 1526, 2620, 535, 415, 933, 3297, 3174, 2267, 2336, 3285, 1413, 1486, 3272, 1472, 3399, 2643, 1814, 2298, 2586, 442, 1977, 1390, 2531, 362, 115, 874, 1970, 1289, 857, 101, 3111, 1918, 2586, 2395, 2284, 495, 546, 497, 1395, 2347, 970, 1703, 2553, 611, 3055, 3141, 0, 1723, 705, 1015, 1583, 2159, 345, 2870, 1569, 1394, 1733, 2120, 3022, 1234, 2963, 2793, 764, 219, 985, 559, 2187, 433, 1237, 1421], [3370, 2853, 1749, 1282, 2147, 3333, 1334, 653, 704, 2212, 1319, 2169, 1901, 355, 813, 3309, 2931, 1117, 1251, 17, 2842, 964, 1639, 185, 1980, 788, 699, 3353, 1488, 872, 2593, 2072, 1757, 1603, 2397, 2542, 2626, 748, 910, 1570, 3347, 1799, 1626, 3310, 2175, 2534, 2805, 3332, 964, 720, 1091, 2930, 971, 1593, 622, 243, 1541, 1515, 1811, 3010, 2274, 1780, 3264, 1015, 1252, 1294, 1144, 1380, 1180, 2094, 1572, 2135, 3367, 1339, 3235, 239, 2028, 1250, 684, 679, 1513, 1453, 3194, 2266, 2820, 2843, 1202, 334, 3017, 887, 2057, 1705, 1749]), (3, 1, [1802, 2468, 3418, 1727, 2611, 2145, 921, 294, 2827, 3319, 1956, 1672, 2193, 228, 2363, 2531, 840, 2513, 1051, 2984, 1827, 1522, 262, 1453, 1821, 960, 2142, 421, 852, 1773, 3405, 1506, 659, 1412, 1789, 3396, 262, 2824, 1251, 3113, 2155, 469, 957, 2902, 757, 821, 1113, 2421, 2799, 2199, 3043, 2536, 1105, 2029, 3234, 240, 648, 815, 2931, 2199, 2789, 586, 272, 2660, 3135, 193, 1787, 1030, 1864, 3114, 1799, 1995, 197, 3248, 1955, 3138, 2319, 1827, 2409, 99, 864, 1052, 2152, 1335, 1464, 1603, 149, 1628, 3227, 182, 764, 2666], [2095, 2007, 2031, 394, 914, 3168, 1031, 2349, 2890, 3130, 322, 827, 479, 3251, 1431, 652, 67, 2848, 1529, 3071, 2587, 34, 3309, 1511, 1981, 1808, 965, 1720, 1506, 58, 466, 1312, 1257, 1978, 1186, 2486, 2773, 1931, 3096, 1986, 2411, 2149, 3162, 1578, 2215, 2263, 2262, 174, 116, 1232, 138, 497, 502, 3027, 3240, 3004, 1377, 76, 2271, 441, 831, 3400, 3242, 123, 3305, 3024, 1834, 2657, 560, 524, 2810, 2198, 1127, 1124, 563, 1505, 815, 1891, 146, 2260, 3330, 1642, 2468, 3298, 3324, 2937, 1798, 2415, 2348, 613, 3219, 2829, 206])]),
  (94, 419, [10, 255, 12, 305, 92, 76, 106, 216, 170, 274, 388, 261, 175, 168, 76, 55, 329, 339, 77, 41, 248, 330, 27, 395, 266, 242, 413, 25, 317, 75, 284, 82, 362, 57, 356, 287, 82, 146, 130, 351, 166, 139, 244, 415, 195, 418, 18, 112, 263, 376, 270, 91, 284, 404, 206, 386, 294, 400, 288, 125, 78, 294, 365, 52, 117, 59, 344, 190, 105, 208, 341, 396, 311, 74, 108, 64, 254, 226, 127, 339, 53, 386, 26, 398, 13, 409, 7, 416, 2, 418, 1, 417, 1], [(47, 1, [209, 0, 378, 409, 358, 68, 342, 205, 359, 306, 233, 77, 182, 5, 206, 273, 337, 401, 189, 360, 239, 97, 348, 363, 377, 42, 374, 322, 193, 18, 140, 84, 163, 208, 277, 303, 222, 287, 35, 125, 121, 141, 135, 316, 174, 348, 281, 154, 40, 377, 58, 30, 74, 22, 194, 245, 241, 181, 47, 252, 395, 36, 51, 84, 6, 384, 368, 289, 318, 338, 7, 199, 89, 100, 227, 344, 357, 329, 158, 8, 182, 348, 33, 38, 344, 71, 376, 83, 216, 276, 355, 44, 298], [260, 396, 293, 193, 353, 158, 139, 189, 355, 333, 323, 241, 397, 335, 167, 120, 302, 186, 278, 140, 150, 32, 81, 130, 147, 200, 299, 364, 382, 53, 166, 258, 56, 173, 92, 251, 215, 6, 338, 134, 23, 385, 65, 150, 133, 236, 252, 1, 335, 378, 302, 41, 291, 252, 136, 41, 251, 325, 345, 81, 267, 0, 337, 140, 249, 101, 349, 282, 227, 238, 103, 399, 6, 339, 186, 57, 360, 260, 88, 119, 114, 335, 316, 327, 184, 244, 60, 121, 98, 183, 216, 4, 173, 383]), (2, 1, [376, 210, 290, 46, 239, 152, 364, 289, 302, 392, 22, 311, 28, 14, 259, 115, 12, 102, 122, 316, 378, 236, 285, 347, 410, 370, 210, 318, 401, 183, 369, 9, 363, 24, 64, 41, 12, 270, 331, 376, 279, 223, 323, 312, 160, 227, 226, 396, 80, 220, 12, 324, 271, 340, 15, 238, 198, 169, 56, 410, 94, 108, 357, 351, 192, 157, 111, 84, 60, 150, 41, 369, 132, 54, 33, 127, 182, 390, 234, 224, 206, 114, 330, 332, 206, 81, 75, 253, 304, 222, 359, 265, 99], [142, 201, 151, 182, 177, 134, 10, 416, 341, 315, 216, 223, 185, 143, 307, 224, 271, 333, 136, 104, 76, 69, 81, 102, 140, 13, 100, 309, 101, 411, 54, 204, 180, 169, 344, 256, 330, 370, 310, 326, 22, 230, 199, 119, 302, 276, 266, 117, 183, 218, 348, 23, 364, 53, 393, 85, 256, 63, 305, 250, 308, 134, 350, 93, 328, 242, 397, 91, 181, 412, 47, 257, 135, 86, 324, 83, 76, 193, 9, 7, 108, 12, 220, 211, 317, 403, 266, 5, 137, 410, 10, 373, 219, 121])]),
  (95, 383, [239, 171, 234, 67, 54, 205, 229, 299, 221, 128, 46, 270, 28, 229, 71, 17, 17, 152, 87, 19, 153, 331, 213, 16, 267, 180, 306, 147, 144, 9, 259, 37, 91, 203, 196, 95, 290, 23, 218, 46, 341, 316, 236, 0, 200, 166, 219, 10, 120, 169, 220, 271, 150, 202, 214, 104, 210, 147, 364, 2, 187, 161, 302, 328, 200, 182, 223, 95, 308, 154, 267, 138, 216, 0, 2, 144, 28, 254, 190, 127, 303, 53, 350, 26, 362, 13, 373, 7, 380, 2, 382, 1, 381, 1], [(19, 1, [274, 72, 77, 341, 251, 145, 82, 153, 142, 223, 29, 3, 113, 183, 246, 115, 206, 152, 108, 318, 63, 92, 223, 204, 27, 296, 178, 71, 233, 235, 31, 207, 267, 75, 225, 135, 346, 70, 2, 183, 345, 170, 121, 242, 223, 81, 162, 274, 3, 15, 8, 150, 154, 219, 209, 323, 370, 240, 180, 237, 150, 241, 94, 153, 189, 355, 122, 247, 207, 175, 233, 350, 205, 335, 135, 206, 79, 313, 346, 333, 67, 261, 360, 59, 42, 125, 115, 239, 237, 42, 361, 350, 38, 196], [273, 179, 205, 58, 276, 315, 255, 155, 352, 308, 168, 364, 185, 55, 34, 145, 319, 299, 189, 3, 184, 217, 296, 37, 256, 81, 323, 378, 54, 244, 371, 209, 65, 289, 288, 77, 149, 332, 134, 93, 262, 259, 33, 14, 218, 225, 155, 75, 67, 266, 232, 337, 283, 41, 254, 319, 208, 180, 25, 198, 347, 89, 137, 302, 332, 366, 134, 134, 309, 217, 323, 207, 242, 40, 63, 129, 101, 145, 240, 261, 105, 104, 317, 365, 58, 322, 169, 362, 124, 284, 38, 340, 251, 358, 308]), (5, 1, [323, 241, 164, 148, 107, 281, 19, 273, 103, 203, 85, 167, 22, 241, 332, 237, 48, 166, 308, 143, 20, 304, 21, 242, 292, 335, 265, 306, 154, 266, 66, 201, 204, 58, 275, 97, 187, 332, 207, 163, 202, 328, 79, 20, 114, 189, 124, 142, 255, 289, 355, 76, 204, 78, 34, 176, 233, 79, 322, 89, 299, 358, 323, 106, 234, 11, 173, 262, 305, 13, 197, 340, 143, 106, 15, 318, 59, 210, 174, 51, 316, 144, 323, 199, 219, 220, 126, 236, 326, 161, 131, 290, 257, 275], [80, 133, 179, 99, 163, 22, 194, 319, 339, 8, 127, 120, 362, 341, 183, 126, 21, 211, 326, 161, 92, 244, 139, 293, 136, 290, 302, 192, 326, 46, 16, 191, 131, 293, 362, 21, 12, 90, 95, 135, 23, 158, 234, 363, 335, 138, 29, 129, 179, 247, 353, 1, 298, 184, 286, 160, 306, 67, 304, 296, 81, 174, 120, 305, 327, 24, 148, 199, 263, 172, 367, 43, 243, 326, 175, 361, 248, 178, 306, 117, 332, 170, 141, 0, 350, 352, 125, 280, 123, 57, 111, 257, 37, 19, 257])]),
  (96, 2579, [2518, 1934, 1967, 369, 1039, 2234, 2555, 1774, 2425, 2271, 2028, 1710, 468, 426, 1512, 1023, 1531, 792, 1279, 2072, 2459, 1526, 534, 726, 2491, 429, 1975, 1313, 2058, 1427, 1960, 2220, 473, 2144, 573, 329, 1135, 641, 1439, 624, 1448, 2132, 969, 2552, 158, 2495, 1475, 1365, 1199, 880, 1648, 1857, 986, 793, 298, 1897, 870, 1624, 2421, 1402, 629, 1446, 411, 1276, 2547, 2219, 2530, 2190, 503, 385, 2554, 1595, 2436, 880, 1149, 1815, 527, 2224, 254, 2386, 127, 2499, 53, 2546, 26, 2558, 13, 2569, 7, 2576, 2, 2578, 1, 2577, 1], [(3, 1, [971, 2558, 259, 405, 691, 1586, 1459, 2116, 1589, 1502, 1854, 1979, 529, 1164, 1750, 838, 2510, 1828, 1013, 707, 1405, 825, 107, 86, 1054, 1180, 2082, 794, 785, 1560, 1527, 1528, 1559, 1304, 1970, 1764, 459, 1868, 1062, 908, 2252, 1556, 1935, 420, 18, 2094, 222, 844, 306, 623, 1916, 1340, 1166, 1175, 584, 759, 1592, 524, 1819, 1445, 334, 757, 1111, 2018, 2425, 198, 1644, 389, 2139, 531, 2315, 1525, 1311, 2578, 1059, 2229, 1904, 2496, 2096, 343, 2175, 2434, 1898, 944, 2273, 2397, 2240, 1244, 660, 2109, 2351, 1549, 2241, 2533, 1367], [1570, 2338, 2339, 1747, 236, 1900, 1786, 1252, 2540, 1991, 2415, 2272, 2068, 1910, 1919, 2369, 1531, 1527, 536, 1531, 1421, 2272, 946, 460, 1896, 2274, 1975, 2202, 1197, 2170, 204, 1293, 464, 279, 821, 2303, 827, 1065, 1201, 392, 2576, 2330, 995, 2578, 955, 958, 1835, 1230, 148, 2422, 1225, 1706, 2283, 85, 1159, 737, 1552, 1034, 2211, 4, 581, 230, 2091, 1698, 732, 88, 2492, 826, 2565, 1658, 1211, 2497, 852, 336, 132, 1834, 673, 2027, 2263, 1318, 2256, 1782, 996, 2185, 1717, 1466, 1473, 1098, 2034, 1508, 1236, 837, 626, 609, 949, 932]), (2, 5, [1672, 2426, 1778, 2149, 2079, 1999, 1623, 2272, 2517, 2189, 1188, 238, 1562, 1776, 2135, 1519, 1560, 263, 1742, 2174, 947, 2084, 1973, 1259, 1394, 1401, 782, 2040, 647, 1493, 479, 1695, 239, 1489, 925, 2407, 1146, 107, 1229, 1836, 1030, 1902, 2059, 327, 1374, 633, 895, 1984, 1606, 1703, 2400, 850, 237, 806, 2053, 1632, 1023, 585, 1267, 1974, 2336, 1383, 184, 1456, 1640, 1235, 2139, 824, 2443, 491, 1172, 1193, 484, 1720, 644, 441, 424, 484, 1825, 827, 1890, 1490, 590, 1978, 829, 1969, 1030, 528, 186, 503, 590, 1659, 1323, 974, 686], [1213, 1302, 2002, 833, 1026, 1398, 1496, 1133, 996, 1468, 445, 158, 1529, 1363, 1130, 1993, 1663, 1931, 1257, 921, 2111, 1580, 1923, 1690, 2542, 1897, 966, 1039, 896, 754, 2381, 541, 753, 857, 343, 1124, 1589, 173, 2481, 818, 2049, 416, 56, 587, 2166, 2508, 878, 2569, 1556, 221, 1222, 523, 1607, 2463, 1674, 2384, 2574, 198, 1324, 945, 539, 161, 843, 1703, 2556, 804, 585, 2346, 352, 611, 387, 2148, 1903, 2355, 1241, 2437, 693, 1029, 2038, 1614, 2244, 1094, 2520, 1817, 1236, 1385, 1714, 640, 784, 2001, 1853, 1887, 1479, 2574, 2182, 2371])])
]

private lemma fst18 : chunk18.map Prod.fst = List.range' 92 5 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk18 : chunk18.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private def chunk19 : List Entry := [
  (97, 43, [34, 33, 29, 33, 24, 41, 16, 13, 10, 6, 26, 19, 5, 12, 5, 39, 2, 13, 42, 31, 36, 27, 26, 7, 38, 28, 33, 22, 7, 7, 2, 6, 22, 34, 33, 32, 36, 23, 40, 26, 31, 33, 27, 2, 9, 42, 8, 21, 42, 35, 5, 16, 25, 37, 42, 2, 4, 14, 39, 5, 22, 28, 0, 27, 14, 35, 40, 28, 4, 26, 1, 16, 6, 28, 21, 31, 10, 11, 32, 39, 22, 41, 6, 10, 10, 26, 22, 13, 33, 7, 40, 2, 42, 1, 41, 1], [(97, 1, [6, 19, 1, 28, 0, 37, 28, 9, 18, 12, 38, 13, 21, 35, 15, 19, 6, 13, 17, 29, 27, 4, 6, 18, 12, 28, 14, 41, 31, 8, 40, 3, 1, 42, 30, 17, 24, 7, 31, 7, 34, 37, 29], [4, 31, 6, 2, 15, 5, 28, 19, 6, 39, 38, 12, 5, 5, 23, 9, 13, 13, 27, 13, 32, 6, 8, 19, 22, 32, 27, 39, 7, 15, 21, 34, 1, 11, 22, 18, 38, 12, 38, 7, 29, 3, 24, 1, 32, 18, 15, 34, 0, 30, 17, 25, 9, 16, 25, 27, 34, 4, 17, 18, 7, 25, 40, 5, 10, 33, 28, 8, 25, 35, 28, 12, 18, 21, 9, 6, 6, 19, 5, 38, 16, 23, 10, 4, 31, 2, 32, 7, 20, 39, 16, 22, 24, 13, 20, 34, 14])]),
  (98, 97, [53, 80, 29, 7, 56, 61, 27, 16, 9, 16, 96, 90, 75, 66, 24, 22, 12, 40, 61, 29, 58, 31, 45, 18, 36, 89, 33, 44, 64, 90, 24, 85, 26, 63, 49, 36, 52, 47, 6, 56, 50, 77, 95, 94, 28, 79, 10, 56, 87, 94, 36, 63, 58, 59, 63, 41, 22, 64, 3, 59, 71, 0, 42, 23, 72, 68, 81, 63, 76, 45, 52, 20, 89, 26, 11, 47, 82, 12, 42, 33, 60, 1, 30, 17, 53, 64, 26, 76, 13, 87, 7, 94, 2, 96, 1, 95, 1], [(7, 2, [32, 11, 20, 79, 5, 23, 34, 88, 42, 86, 10, 78, 21, 88, 9, 87, 29, 73, 4, 80, 34, 62, 35, 33, 33, 70, 50, 17, 46, 19, 86, 44, 60, 68, 66, 1, 95, 80, 58, 64, 4, 89, 86, 45, 20, 92, 87, 75, 53, 25, 70, 4, 20, 21, 49, 67, 34, 42, 65, 91, 68, 84, 32, 66, 0, 86, 96, 55, 62, 12, 15, 77, 48, 66, 84, 87, 17, 23, 23, 38, 90, 80, 55, 81, 48, 15, 78, 75, 40, 29, 57, 74, 62, 21, 25, 83, 60], [87, 19, 87, 59, 28, 23, 46, 17, 51, 38, 11, 4, 6, 81, 80, 15, 19, 59, 93, 8, 11, 94, 9, 37, 83, 7, 74, 77, 2, 84, 26, 60, 59, 48, 7, 72, 44, 16, 8, 28, 38, 14, 39, 40, 32, 53, 36, 49, 2, 66, 5, 51, 13, 40, 36, 15, 48, 22, 76, 11, 90, 76, 91, 30, 11, 39, 73, 44, 6, 56, 33, 46, 84, 67, 50, 45, 11, 70, 45, 27, 54, 15, 31, 74, 77, 64, 3, 58, 82, 65, 26, 57, 58, 20, 41, 20, 48, 95]), (2, 1, [71, 90, 40, 4, 15, 20, 20, 67, 50, 86, 80, 36, 82, 47, 28, 11, 29, 31, 54, 4, 70, 46, 26, 54, 36, 90, 33, 58, 57, 22, 16, 84, 94, 93, 21, 66, 52, 39, 58, 11, 47, 13, 44, 15, 29, 84, 25, 89, 9, 12, 20, 59, 58, 90, 59, 70, 19, 86, 1, 80, 10, 47, 18, 6, 7, 64, 94, 40, 55, 47, 29, 6, 82, 15, 64, 38, 3, 6, 17, 31, 86, 56, 31, 83, 95, 41, 94, 47, 96, 95, 88, 81, 56, 49, 10, 28, 29], [51, 15, 76, 96, 65, 42, 31, 29, 46, 71, 72, 73, 35, 7, 49, 89, 17, 43, 87, 43, 19, 85, 78, 19, 89, 65, 49, 81, 53, 52, 31, 1, 9, 12, 64, 78, 57, 57, 68, 81, 11, 37, 89, 65, 31, 50, 60, 81, 5, 41, 72, 46, 54, 38, 93, 76, 49, 82, 80, 58, 76, 67, 95, 47, 0, 25, 91, 77, 32, 29, 83, 73, 10, 16, 59, 61, 6, 33, 37, 20, 58, 25, 21, 24, 9, 80, 69, 45, 38, 24, 57, 11, 52, 63, 73, 37, 60, 53])]),
  (99, 2111, [323, 1226, 942, 1999, 1747, 344, 959, 260, 1457, 1083, 1940, 266, 1135, 1265, 1493, 1376, 595, 668, 1093, 1968, 1802, 1849, 1662, 1067, 1663, 818, 1639, 1126, 1651, 339, 1734, 129, 1127, 709, 248, 1192, 637, 230, 480, 615, 1466, 810, 723, 222, 1673, 1288, 471, 1816, 686, 1059, 1697, 336, 1393, 1342, 425, 948, 1874, 334, 406, 679, 510, 110, 2010, 300, 1277, 132, 838, 416, 2000, 2052, 1025, 264, 1092, 911, 659, 325, 412, 1149, 1347, 527, 1756, 254, 1918, 127, 2031, 53, 2078, 26, 2090, 13, 2101, 7, 2108, 2, 2110, 1, 2109, 1], [(11, 1, [1156, 492, 575, 968, 640, 734, 584, 2073, 602, 761, 1442, 325, 1843, 1379, 231, 406, 283, 1162, 932, 1813, 1482, 1924, 175, 1892, 1557, 976, 478, 2065, 933, 1268, 159, 655, 566, 450, 1384, 660, 1628, 893, 1460, 2034, 697, 1196, 1740, 832, 1749, 75, 1716, 145, 1975, 889, 2085, 1047, 1975, 60, 232, 259, 1326, 1657, 366, 1069, 1080, 1865, 1712, 5, 726, 428, 1006, 334, 1142, 843, 229, 1756, 1688, 79, 878, 817, 641, 705, 260, 1104, 1431, 661, 561, 1266, 1184, 19, 2052, 2036, 211, 1911, 427, 631, 60, 2068, 1757, 856, 108, 1130], [133, 1453, 536, 1600, 1274, 851, 304, 61, 59, 1838, 837, 215, 1026, 1946, 866, 1802, 767, 391, 420, 965, 1518, 233, 740, 720, 1456, 194, 2036, 1840, 1439, 2055, 1695, 368, 938, 661, 1145, 2053, 2013, 2005, 879, 1394, 1948, 686, 1524, 1514, 594, 996, 637, 1611, 495, 500, 1018, 1219, 496, 2029, 631, 370, 1013, 787, 1194, 197, 490, 62, 531, 524, 519, 396, 1707, 1762, 200, 902, 664, 1072, 807, 1237, 265, 567, 498, 182, 659, 1629, 1216, 1589, 338, 1660, 1310, 277, 1030, 1293, 2110, 1176, 572, 1225, 1037, 146, 1570, 928, 765, 1090, 841]), (3, 2, [2071, 496, 891, 78, 536, 1688, 347, 1558, 581, 328, 1977, 1421, 606, 606, 549, 850, 1679, 1667, 848, 1147, 998, 1365, 1919, 364, 1574, 1681, 1780, 946, 198, 846, 1602, 2028, 1933, 210, 894, 2027, 1390, 1803, 1100, 1552, 664, 661, 898, 264, 1420, 1353, 731, 1453, 814, 463, 1649, 1948, 783, 2000, 364, 489, 359, 1259, 2005, 465, 1346, 943, 1237, 1360, 1161, 724, 1706, 1557, 962, 411, 369, 566, 1987, 913, 1874, 704, 23, 942, 2059, 753, 2083, 1347, 850, 1850, 1498, 925, 664, 269, 647, 515, 1636, 472, 2013, 802, 1129, 1443, 1748, 1465], [265, 594, 627, 956, 1915, 254, 1461, 278, 152, 2079, 103, 1294, 1784, 651, 1250, 499, 27, 1843, 138, 891, 28, 749, 1134, 838, 1139, 286, 1314, 587, 333, 1775, 1071, 1501, 1534, 8, 1943, 1551, 2020, 128, 1752, 405, 536, 442, 168, 1283, 780, 2031, 946, 1978, 425, 1580, 431, 570, 2068, 1369, 1796, 762, 1663, 94, 306, 1170, 200, 1064, 1625, 1034, 52, 2062, 1459, 842, 1298, 637, 1071, 633, 1920, 859, 2053, 1231, 955, 37, 1482, 96, 431, 1252, 1149, 917, 1827, 1755, 464, 1175, 938, 40, 1157, 1965, 1609, 705, 16, 1089, 1498, 1908, 621])]),
  (100, 263, [48, 175, 94, 200, 21, 34, 223, 65, 168, 34, 21, 254, 213, 136, 52, 97, 129, 231, 63, 169, 91, 127, 40, 182, 250, 111, 221, 193, 35, 72, 262, 36, 260, 198, 104, 75, 247, 192, 46, 233, 143, 155, 136, 83, 219, 43, 240, 136, 4, 262, 234, 208, 17, 105, 234, 259, 166, 161, 177, 110, 10, 97, 79, 150, 239, 247, 212, 74, 51, 40, 18, 180, 36, 12, 136, 119, 69, 142, 97, 25, 1, 171, 254, 70, 127, 183, 53, 230, 26, 242, 13, 253, 7, 260, 2, 262, 1, 261, 1], [(5, 2, [3, 78, 64, 161, 144, 82, 37, 249, 213, 76, 37, 188, 106, 112, 100, 53, 131, 154, 161, 6, 121, 63, 161, 244, 249, 207, 165, 231, 120, 138, 136, 82, 152, 188, 226, 201, 205, 9, 168, 53, 70, 164, 15, 224, 137, 29, 233, 101, 26, 39, 95, 114, 209, 96, 122, 61, 66, 162, 256, 206, 80, 137, 42, 258, 142, 259, 252, 210, 196, 62, 91, 77, 18, 123, 173, 182, 37, 25, 91, 113, 67, 102, 154, 129, 215, 49, 40, 141, 59, 129, 140, 258, 168, 138, 144, 235, 208, 41, 79], [56, 27, 52, 0, 146, 5, 94, 102, 149, 193, 112, 173, 25, 212, 181, 44, 149, 223, 233, 39, 262, 136, 203, 1, 13, 65, 224, 207, 93, 157, 0, 162, 167, 169, 211, 86, 216, 15, 209, 15, 174, 72, 103, 171, 228, 259, 235, 158, 247, 51, 163, 258, 147, 37, 182, 164, 51, 192, 250, 75, 245, 68, 205, 8, 46, 120, 76, 31, 15, 171, 157, 16, 209, 74, 258, 16, 142, 25, 183, 214, 114, 85, 227, 152, 109, 226, 222, 171, 207, 2, 34, 22, 238, 124, 178, 85, 23, 82, 158, 129]), (2, 2, [31, 249, 18, 149, 178, 177, 244, 256, 10, 44, 236, 129, 181, 85, 241, 52, 217, 165, 237, 143, 86, 133, 191, 200, 29, 262, 190, 78, 7, 175, 177, 132, 92, 240, 195, 102, 30, 9, 101, 179, 4, 141, 128, 199, 199, 144, 60, 123, 142, 200, 191, 203, 120, 258, 113, 147, 106, 92, 242, 232, 46, 145, 3, 137, 126, 255, 173, 133, 251, 188, 236, 9, 32, 127, 8, 245, 153, 11, 193, 230, 66, 114, 9, 0, 36, 62, 228, 138, 107, 196, 175, 5, 68, 213, 27, 28, 66, 260, 196], [66, 175, 252, 26, 26, 89, 150, 162, 39, 204, 72, 244, 39, 235, 34, 201, 107, 113, 151, 121, 102, 141, 133, 99, 221, 50, 165, 155, 100, 247, 86, 6, 107, 0, 135, 55, 83, 192, 77, 60, 232, 164, 167, 44, 87, 52, 61, 42, 48, 48, 42, 252, 218, 190, 134, 228, 255, 25, 145, 150, 46, 71, 118, 23, 171, 258, 144, 14, 219, 44, 171, 261, 77, 200, 194, 109, 111, 172, 92, 24, 236, 139, 181, 57, 104, 253, 22, 118, 108, 81, 213, 260, 72, 196, 152, 144, 173, 49, 119, 93])])
]

private lemma fst19 : chunk19.map Prod.fst = List.range' 97 4 := rfl
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private lemma chk19 : chunk19.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
  decide

private lemma find_in_chunk (xs : List Entry) (start len n : Nat)
    (hf : xs.map Prod.fst = List.range' start len)
    (hc : xs.all (fun e => checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2) = true)
    (hn1 : start ≤ n) (hn2 : n < start + len) :
    ∃ e : Entry, e.1 = n ∧ checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2 = true := by
  have hi : n - start < (xs.map Prod.fst).length := by rw [hf, List.length_range']; omega
  have hi' : n - start < xs.length := by simpa [List.length_map] using hi
  have hr : n - start < (List.range' start len).length := by rw [List.length_range']; omega
  let e : Entry := xs[n - start]
  have he1 : e.1 = n := by
    have hL : (xs.map Prod.fst)[n - start] = e.1 := by simp [e]
    have hR : (List.range' start len)[n - start] = n := by
      rw [List.getElem_range']; omega
    have hLR : (xs.map Prod.fst)[n - start] = (List.range' start len)[n - start] := by
      simp only [hf]
    omega
  exact ⟨e, he1, List.all_eq_true.mp hc e (List.getElem_mem hi')⟩

private lemma main_impl : OMA.R_oeis_a224480_R1.H1 := by
  intro n hn1 hn100
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    refine ⟨2, Nat.prime_two, by decide, ?_⟩
    have hP1 : (OMA.S_oeis_a224480.P 1).map (Int.castRingHom (ZMod 2)) = X := by
      simp only [OMA.S_oeis_a224480.P, Finset.Icc_self, Finset.sum_singleton, pow_one,
        Nat.sub_self, pow_zero, mul_one, Polynomial.map_add, Polynomial.map_X,
        Polynomial.map_natCast, eq_intCast, Int.cast_natCast]
      have hp0 : Nat.nth Nat.Prime 0 = 2 := by rw [Nat.nth_prime_zero_eq_two]
      rw [hp0, ← Polynomial.C_eq_natCast, show ((2 : ℕ) : ZMod 2) = 0 from by decide,
        map_zero, add_zero]
    exact hP1 ▸ Polynomial.irreducible_X
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨e, he1, he_chk⟩ : ∃ e : Entry, e.1 = n ∧ checkEntry e.1 e.2.1 e.2.2.1 e.2.2.2 = true := by
      if h0 : n < 7 then exact find_in_chunk chunk0 2 5 n fst0 chk0 hn2 h0
      else if h1 : n < 12 then exact find_in_chunk chunk1 7 5 n fst1 chk1 (by omega) h1
      else if h2 : n < 17 then exact find_in_chunk chunk2 12 5 n fst2 chk2 (by omega) h2
      else if h3 : n < 22 then exact find_in_chunk chunk3 17 5 n fst3 chk3 (by omega) h3
      else if h4 : n < 27 then exact find_in_chunk chunk4 22 5 n fst4 chk4 (by omega) h4
      else if h5 : n < 32 then exact find_in_chunk chunk5 27 5 n fst5 chk5 (by omega) h5
      else if h6 : n < 37 then exact find_in_chunk chunk6 32 5 n fst6 chk6 (by omega) h6
      else if h7 : n < 42 then exact find_in_chunk chunk7 37 5 n fst7 chk7 (by omega) h7
      else if h8 : n < 47 then exact find_in_chunk chunk8 42 5 n fst8 chk8 (by omega) h8
      else if h9 : n < 52 then exact find_in_chunk chunk9 47 5 n fst9 chk9 (by omega) h9
      else if h10 : n < 57 then exact find_in_chunk chunk10 52 5 n fst10 chk10 (by omega) h10
      else if h11 : n < 62 then exact find_in_chunk chunk11 57 5 n fst11 chk11 (by omega) h11
      else if h12 : n < 67 then exact find_in_chunk chunk12 62 5 n fst12 chk12 (by omega) h12
      else if h13 : n < 72 then exact find_in_chunk chunk13 67 5 n fst13 chk13 (by omega) h13
      else if h14 : n < 77 then exact find_in_chunk chunk14 72 5 n fst14 chk14 (by omega) h14
      else if h15 : n < 82 then exact find_in_chunk chunk15 77 5 n fst15 chk15 (by omega) h15
      else if h16 : n < 87 then exact find_in_chunk chunk16 82 5 n fst16 chk16 (by omega) h16
      else if h17 : n < 92 then exact find_in_chunk chunk17 87 5 n fst17 chk17 (by omega) h17
      else if h18 : n < 97 then exact find_in_chunk chunk18 92 5 n fst18 chk18 (by omega) h18
      else exact find_in_chunk chunk19 97 4 n fst19 chk19 (by omega) (by omega)
    have hres := checkEntry_sound e.1 e.2.1 e.2.2.1 e.2.2.2 he_chk
    rw [he1] at hres
    exact ⟨e.2.1, hres⟩

end OeisA224480R1H1

theorem OMA.solution : OMA.R_oeis_a224480_R1.H1 :=
  OeisA224480R1H1.main_impl
