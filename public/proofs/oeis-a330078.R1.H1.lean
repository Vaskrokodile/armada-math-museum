import OMAReductions.R_oeis_a330078_R1

namespace OMA

open OMA.S_oeis_a330078

private def mask20k : Nat := (1 <<< 20001) - 1

private def geomDoubleClip (m20k p : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let x := geomDoubleClip m20k p j
    (x ||| (x <<< (p <<< j))) &&& m20k

private lemma testBit_mask20k (n : Nat) (hn : n ≤ 20000) :
    mask20k.testBit n = true := by
  unfold mask20k
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

private lemma testBit_geomDoubleClip {p j n : Nat} (hp : 0 < p) (hn : n ≤ 20000) :
    (geomDoubleClip mask20k p j).testBit n = true ↔ p ∣ n ∧ n < p * 2 ^ j := by
  induction j generalizing n with
  | zero =>
    simp only [geomDoubleClip, pow_zero, Nat.mul_one]
    rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl; exact ⟨dvd_zero p, hp⟩
    · rintro ⟨hd, hlt⟩
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · rfl
      · exact absurd (Nat.le_of_dvd hn0 hd) (by omega)
  | succ j ih =>
    unfold geomDoubleClip
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_mask20k n hn, eq_self_iff_true, and_true]
    rw [Nat.testBit_or, Bool.or_eq_true, ih hn]
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    have hshift : p <<< j = p * 2 ^ j := by rw [Nat.shiftLeft_eq]
    rw [hshift]
    constructor
    · rintro (⟨hd, hlt⟩ | ⟨hle, hbit⟩)
      · exact ⟨hd, lt_of_lt_of_le hlt (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))⟩
      · have hsub : n - p * 2 ^ j ≤ 20000 := by omega
        obtain ⟨hd, hlt⟩ := (ih hsub).mp hbit
        have hdv : p ∣ n := by
          have : n = (n - p * 2 ^ j) + p * 2 ^ j := by omega
          rw [this]
          exact dvd_add hd (dvd_mul_right p _)
        refine ⟨hdv, ?_⟩
        rw [pow_succ, ← Nat.mul_assoc]
        omega
    · rintro ⟨hd, hlt⟩
      by_cases hlt1 : n < p * 2 ^ j
      · exact Or.inl ⟨hd, hlt1⟩
      · right
        have hle : p * 2 ^ j ≤ n := by omega
        refine ⟨hle, (ih (by omega)).mpr ⟨?_, ?_⟩⟩
        · exact Nat.dvd_sub hd (dvd_mul_right p _)
        · rw [pow_succ, ← Nat.mul_assoc] at hlt
          omega

private def primes141 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]

private def primes141QJ : List (Nat × Nat) :=
  [(2,14), (3,13), (5,12), (7,12), (11,11), (13,11), (17,11), (19,11), (23,10), (29,10), (31,10), (37,10), (41,9), (43,9), (47,9), (53,9), (59,9), (61,9), (67,9), (71,9), (73,9), (79,8), (83,8), (89,8), (97,8), (101,8), (103,8), (107,8), (109,8), (113,8), (127,8), (131,8), (137,8), (139,8)]

private def compMaskAux (m20k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (q, j) :: xs, acc =>
    compMaskAux m20k xs (acc ||| (((geomDoubleClip m20k q j) <<< (2 * q)) &&& m20k))

private def compMask : Nat := compMaskAux mask20k primes141QJ 0

private lemma testBit_compMaskAux (xs : List (Nat × Nat)) (acc n : Nat)
    (hpos : ∀ qj ∈ xs, 0 < qj.1) (hn : n ≤ 20000) :
    (compMaskAux mask20k xs acc).testBit n = true ↔
      acc.testBit n = true ∨
        ∃ qj ∈ xs, 2 * qj.1 ≤ n ∧ qj.1 ∣ n ∧ n < qj.1 * 2 ^ qj.2 + 2 * qj.1 := by
  induction xs generalizing acc with
  | nil => simp [compMaskAux]
  | cons qj xs ih =>
    rcases qj with ⟨q, j⟩
    have hq : 0 < q := hpos (q, j) (List.mem_cons_self ..)
    have hpos_xs : ∀ p ∈ xs, 0 < p.1 := fun p hp => hpos p (List.mem_cons_of_mem _ hp)
    simp only [compMaskAux]
    rw [ih _ hpos_xs]
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true,
      testBit_mask20k n hn, eq_self_iff_true, and_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((ha | ⟨hle, hb⟩) | ⟨p, hp, hres⟩)
      · exact Or.inl ha
      · right
        refine ⟨(q, j), List.mem_cons_self .., hle, ?_, ?_⟩
        · obtain ⟨hd, _⟩ := (testBit_geomDoubleClip hq (by omega : n - 2 * q ≤ 20000)).mp hb
          have : n = (n - 2 * q) + 2 * q := by omega
          rw [this]
          exact dvd_add hd ⟨2, by ring⟩
        · obtain ⟨_, hlt⟩ := (testBit_geomDoubleClip hq (by omega : n - 2 * q ≤ 20000)).mp hb
          dsimp only
          omega
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hres⟩
    · rintro (ha | ⟨p, hp, hres⟩)
      · exact Or.inl (Or.inl ha)
      · rcases List.mem_cons.mp hp with rfl | hp'
        · dsimp only at hres
          refine Or.inl (Or.inr ⟨hres.1, (testBit_geomDoubleClip hq (by omega)).mpr ⟨?_, by omega⟩⟩)
          exact Nat.dvd_sub hres.2.1 ⟨2, by ring⟩
        · exact Or.inr ⟨p, hp', hres⟩

private def hasSmallDiv (q : Nat) : Nat → Bool
  | 0 => false
  | d + 2 =>
    match (q % (d + 2) == 0), Nat.blt (d + 2) q with
    | true, true => true
    | _, _ => hasSmallDiv q (d + 1)
  | 1 => false

private lemma not_prime_of_hasSmallDiv (q k : Nat) (h : hasSmallDiv q k = true) : ¬ q.Prime := by
  induction k with
  | zero => simp [hasSmallDiv] at h
  | succ k ih =>
    cases k with
    | zero => simp [hasSmallDiv] at h
    | succ d =>
      unfold hasSmallDiv at h
      split at h
      · next h1 h2 =>
        have hdvd : d + 2 ∣ q := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
        have hlt : d + 2 < q := Nat.blt_eq.mp h2
        intro hp
        rcases hp.eq_one_or_self_of_dvd (d + 2) hdvd with h0 | h0 <;> omega
      · exact ih h

private def checkAllPrimes141 : Bool :=
  (List.range 142).all fun q =>
    match Nat.blt q 2, primes141QJ.any (fun p => (p.1 == q) && Nat.blt 20000 (p.1 * 2 ^ p.2)) with
    | true, _ => true
    | _, true => true
    | false, false => hasSmallDiv q q

private lemma checkAllPrimes141_ok : checkAllPrimes141 = true := by decide +kernel

private lemma primes141QJ_pos : ∀ qj ∈ primes141QJ, 0 < qj.1 := by decide +kernel

private lemma primes141_complete {q : Nat} (hq : q.Prime) (hle : q ≤ 141) :
    ∃ j, (q, j) ∈ primes141QJ ∧ 20000 < q * 2 ^ j := by
  have hc := List.all_eq_true.mp checkAllPrimes141_ok q (List.mem_range.mpr (by omega))
  have h2 : Nat.blt q 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; have := hq.two_le; omega
  rw [h2] at hc
  cases heq : primes141QJ.any (fun p => (p.1 == q) && Nat.blt 20000 (p.1 * 2 ^ p.2))
  · rw [heq] at hc
    exact False.elim (not_prime_of_hasSmallDiv q q hc hq)
  · obtain ⟨⟨q', j⟩, hp, hcond⟩ := List.any_eq_true.mp heq
    rw [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hcond
    rcases hcond with ⟨rfl, hbig⟩
    exact ⟨j, hp, hbig⟩

private lemma compMask_false_prime {p : Nat} (hp2 : 2 ≤ p) (hle : p ≤ 20000)
    (hmask : compMask.testBit p = false) : p.Prime := by
  by_contra hnp
  have hqp : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqdvd : p.minFac ∣ p := Nat.minFac_dvd p
  have hqsq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hqle : p.minFac ≤ 141 := by nlinarith
  have h2q : 2 * p.minFac ≤ p := by
    have hp_gt : p.minFac < p :=
      lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hqp))
    obtain ⟨c, hc⟩ := hqdvd
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hc; omega
      · simp at hc; omega
      · omega
    nlinarith
  obtain ⟨j, hmem, hbig⟩ := primes141_complete hqp hqle
  have htrue : compMask.testBit p = true := by
    unfold compMask
    rw [testBit_compMaskAux primes141QJ 0 p primes141QJ_pos hle]
    right
    refine ⟨(p.minFac, j), hmem, h2q, hqdvd, ?_⟩
    dsimp only
    omega
  rw [htrue] at hmask
  exact Bool.false_ne_true hmask.symm

-- primes141Mask soundness
private def primes141Mask : Nat :=
  primes141.foldl (fun acc p => acc ||| (1 <<< p)) 0

private def checkP141Mask (cm p141m : Nat) : Bool :=
  Nat.blt p141m (2 ^ 142) &&
  (List.range 142).all fun p =>
    (p141m.testBit p) == (Nat.ble 2 p && !(cm.testBit p))

private lemma checkP141Mask_ok : checkP141Mask compMask primes141Mask = true := by decide +kernel

private lemma primes141Mask_sound {p : Nat} (hbit : primes141Mask.testBit p = true) :
    p.Prime ∧ p ≤ 141 := by
  have hc := checkP141Mask_ok
  unfold checkP141Mask at hc
  rw [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hc
  rcases hc with ⟨hlt, hall⟩
  have hple : p < 142 := by
    by_contra hge
    have hge' : 142 ≤ p := Nat.le_of_not_lt hge
    have hpow : primes141Mask < 2 ^ p :=
      lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hge')
    have hf : primes141Mask.testBit p = false := Nat.testBit_lt_two_pow hpow
    rw [hf] at hbit
    exact Bool.noConfusion hbit
  have hpcond := hall p (List.mem_range.mpr hple)
  rw [beq_iff_eq, hbit, eq_comm, Bool.and_eq_true] at hpcond
  rcases hpcond with ⟨h2, hcm⟩
  rw [Nat.ble_eq] at h2
  simp only [Bool.not_eq_true'] at hcm
  exact ⟨compMask_false_prime h2 (by omega) hcm, by omega⟩

-- ============================================================================
-- List H & Pairwise Sum Engine
-- ============================================================================

private def rowQ (a : Nat) : List Nat → ℚ
  | [] => 0
  | b :: bs => 1 / ((b : ℚ) - (a : ℚ)) + rowQ a bs

private def listH : List Nat → ℚ
  | [] => 0
  | a :: rest => rowQ a rest + listH rest

private lemma rowQ_append (a : Nat) (xs ys : List Nat) :
    rowQ a (xs ++ ys) = rowQ a xs + rowQ a ys := by
  induction xs with
  | nil => simp [rowQ]
  | cons b xs ih => simp only [List.cons_append, rowQ, ih, add_assoc]

private lemma rowQ_eq_sum (a : Nat) (bs : List Nat) (hnodup : bs.Nodup) :
    rowQ a bs = ∑ b ∈ bs.toFinset, 1 / ((b : ℚ) - (a : ℚ)) := by
  induction bs with
  | nil => simp [rowQ]
  | cons b bs ih =>
    obtain ⟨hb_not, hnd⟩ := List.nodup_cons.mp hnodup
    have hmem : b ∉ bs.toFinset := by simpa using hb_not
    rw [rowQ, ih hnd, List.toFinset_cons, Finset.sum_insert hmem]

private def pairsSet (s : Finset Nat) : Finset (Nat × Nat) :=
  (s ×ˢ s).filter (fun p => p.1 < p.2)

private lemma pairsSet_insert (a : Nat) (s : Finset Nat) (ha : ∀ b ∈ s, a < b) :
    pairsSet (insert a s) = s.image (fun b => (a, b)) ∪ pairsSet s := by
  ext ⟨x, y⟩
  simp only [pairsSet, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
    Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨⟨hx, hy⟩, hxy⟩
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · omega
      · left; exact ⟨y, hy, rfl⟩
    · rcases hy with rfl | hy
      · exfalso; exact absurd (ha x hx) (by omega)
      · right; exact ⟨⟨hx, hy⟩, hxy⟩
  · rintro (⟨b, hb, hpair⟩ | ⟨⟨hx, hy⟩, hxy⟩)
    · cases hpair
      exact ⟨⟨Or.inl rfl, Or.inr hb⟩, ha y hb⟩
    · exact ⟨⟨Or.inr hx, Or.inr hy⟩, hxy⟩

private lemma pairsSet_disjoint (a : Nat) (s : Finset Nat) (ha : ∀ b ∈ s, a < b) :
    Disjoint (s.image (fun b => (a, b))) (pairsSet s) := by
  rw [Finset.disjoint_left]
  intro ⟨x, y⟩ hx1 hx2
  simp only [Finset.mem_image] at hx1
  simp only [pairsSet, Finset.mem_filter, Finset.mem_product] at hx2
  obtain ⟨b, _, hpair⟩ := hx1
  cases hpair
  exact absurd (ha a hx2.1.1) (by omega)

private lemma listH_eq_sum (ds : List Nat) (hsort : ds.Pairwise (· < ·)) :
    listH ds = ∑ p ∈ pairsSet ds.toFinset, 1 / ((p.2 : ℚ) - (p.1 : ℚ)) := by
  induction ds with
  | nil => simp [listH, pairsSet]
  | cons a rest ih =>
    obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hsort
    have ha_fin : ∀ b ∈ rest.toFinset, a < b := fun b hb => ha_lt b (List.mem_toFinset.mp hb)
    rw [listH, ih hrest, rowQ_eq_sum a rest hrest.nodup, List.toFinset_cons]
    rw [pairsSet_insert a rest.toFinset ha_fin]
    rw [Finset.sum_union (pairsSet_disjoint a rest.toFinset ha_fin)]
    congr 1
    rw [Finset.sum_image]
    intro x _ y _ hxy
    exact (Prod.mk.inj hxy).2

private lemma H_eq_listH (n : Nat) (ds : List Nat) (hsort : ds.Pairwise (· < ·))
    (hset : ds.toFinset = n.divisors) :
    H n = listH ds := by
  rw [listH_eq_sum ds hsort, hset]
  rfl

-- Pure-Nat Early-Break PairSum
private def pairSumRowEarly (B M cap a : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | b :: bs, acc =>
    let diff := b - a
    match Nat.blt B diff with
    | true => acc + cap * (bs.length + 1)
    | false => pairSumRowEarly B M cap a bs (acc + (M + diff - 1) / diff)

private def pairSumEarlyAux (B M cap : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | a :: rest, acc => pairSumEarlyAux B M cap rest (pairSumRowEarly B M cap a rest acc)

private lemma inv_le_ceil_div {M d : Nat} (hM : 0 < M) (hd : 0 < d) :
    (1 : ℚ) / (d : ℚ) ≤ (((M + d - 1) / d : Nat) : ℚ) / (M : ℚ) := by
  have hM_pos : (0 : ℚ) < M := Nat.cast_pos.mpr hM
  have hd_pos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  rw [div_le_div_iff₀ hd_pos hM_pos, one_mul]
  have hnat : M ≤ ((M + d - 1) / d) * d := by
    have h1 : M + d - 1 < ((M + d - 1) / d) * d + d :=
      @Nat.lt_div_mul_add (M + d - 1) d hd
    omega
  exact_mod_cast hnat

private lemma rowQ_le_cap {B M cap a : Nat} (_hM : 0 < M)
    (hB : ∀ x, B < x → (1 : ℚ) / (x : ℚ) ≤ (cap : ℚ) / (M : ℚ))
    (bs : List Nat) (hgt : ∀ b ∈ bs, a + B < b) :
    rowQ a bs ≤ ((cap * bs.length : Nat) : ℚ) / (M : ℚ) := by
  induction bs with
  | nil => simp [rowQ]
  | cons b bs ih =>
    have hb : a + B < b := hgt b (List.mem_cons_self ..)
    have hrest : ∀ y ∈ bs, a + B < y := fun y hy => hgt y (List.mem_cons_of_mem _ hy)
    have h1 : (1 : ℚ) / ((b : ℚ) - (a : ℚ)) ≤ (cap : ℚ) / (M : ℚ) := by
      have hcast : ((b : ℚ) - (a : ℚ)) = ((b - a : Nat) : ℚ) := by
        have : a ≤ b := by omega
        exact (Nat.cast_sub this).symm
      rw [hcast]
      exact hB (b - a) (by omega)
    have h2 := ih hrest
    rw [rowQ, List.length_cons, Nat.mul_succ, Nat.cast_add]
    rw [add_div]
    linarith

private lemma pairSumRowEarly_sound {B M a : Nat} (hM : 0 < M) (bs : List Nat) (acc : Nat)
    (hsort : bs.Pairwise (· < ·)) (halt : ∀ b ∈ bs, a < b) :
    (acc : ℚ) / (M : ℚ) + rowQ a bs ≤
      (pairSumRowEarly B M ((M + B) / (B + 1)) a bs acc : ℚ) / (M : ℚ) := by
  induction bs generalizing acc with
  | nil => simp [rowQ, pairSumRowEarly]
  | cons b bs ih =>
    obtain ⟨hb_lt, hrest_sort⟩ := List.pairwise_cons.mp hsort
    have ha_b : a < b := halt b (List.mem_cons_self ..)
    have h_diff_pos : 0 < b - a := by omega
    unfold pairSumRowEarly
    dsimp only
    by_cases hbig : B < b - a
    · have hblt : Nat.blt B (b - a) = true := Nat.blt_eq.mpr hbig
      rw [hblt]
      have hgt_all : ∀ y ∈ b :: bs, a + B < y := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have := hb_lt y hy'; omega
      have hcap : ∀ x, B < x → (1 : ℚ) / (x : ℚ) ≤ (((M + B) / (B + 1) : Nat) : ℚ) / (M : ℚ) := by
        intro x hx
        have hle : (1 : ℚ) / (x : ℚ) ≤ 1 / ((B + 1 : Nat) : ℚ) := by
          apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos B))
          exact_mod_cast hx
        exact hle.trans (inv_le_ceil_div hM (Nat.succ_pos B))
      have hrow := rowQ_le_cap hM hcap (b :: bs) hgt_all
      simp only [List.length_cons, Nat.cast_add, Nat.cast_mul] at hrow ⊢
      rw [add_div]
      linarith
    · have hblt : Nat.blt B (b - a) = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [hblt]
      have hterm : (1 : ℚ) / ((b : ℚ) - (a : ℚ)) ≤
          (((M + (b - a) - 1) / (b - a) : Nat) : ℚ) / (M : ℚ) := by
        have hcast : ((b : ℚ) - (a : ℚ)) = ((b - a : Nat) : ℚ) := (Nat.cast_sub ha_b.le).symm
        rw [hcast]
        exact inv_le_ceil_div hM h_diff_pos
      have halt' : ∀ y ∈ bs, a < y := fun y hy => halt y (List.mem_cons_of_mem _ hy)
      have hrec := ih (acc + (M + (b - a) - 1) / (b - a)) hrest_sort halt'
      rw [rowQ]
      push_cast at hrec ⊢
      rw [add_div] at hrec
      linarith

private lemma pairSumEarlyAux_sound {B M : Nat} (hM : 0 < M) (ds : List Nat) (acc : Nat)
    (hsort : ds.Pairwise (· < ·)) :
    (acc : ℚ) / (M : ℚ) + listH ds ≤
      (pairSumEarlyAux B M ((M + B) / (B + 1)) ds acc : ℚ) / (M : ℚ) := by
  induction ds generalizing acc with
  | nil => simp [listH, pairSumEarlyAux]
  | cons a rest ih =>
    obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hsort
    rw [listH, pairSumEarlyAux]
    have h1 := pairSumRowEarly_sound (B := B) hM rest acc hrest ha_lt
    have h2 := ih (pairSumRowEarly B M ((M + B) / (B + 1)) a rest acc) hrest
    linarith

-- ============================================================================
-- Prime & PM Sieve Soundness (Covers 10,168 / 14,960 integers)
-- ============================================================================

private lemma H_prime_lt {p : Nat} (hp : p.Prime) (hp3 : 3 ≤ p) : H p < ((p.divisors.card : Nat) : ℚ) := by
  have hpne : p ≠ 1 := hp.ne_one
  have hds : ([1, p] : List Nat).Pairwise (· < ·) := by simp [hp.one_lt]
  have hset : ([1, p] : List Nat).toFinset = p.divisors := by
    rw [hp.divisors]
    ext x
    simp
  rw [H_eq_listH p [1, p] hds hset]
  simp only [listH, rowQ, add_zero, hp.divisors, Finset.card_pair hpne.symm, Nat.cast_ofNat]
  have hpm1 : (2 : ℚ) ≤ (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ p := by exact_mod_cast hp3
    linarith
  have h1 : (1 : ℚ) / ((p : ℚ) - 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpm1
  linarith

private def primeMask : Nat := mask20k ^^^ compMask

private lemma primeMask_sound {n : Nat} (hn1 : 5040 < n) (hn2 : n ≤ 20000)
    (hbit : primeMask.testBit n = true) : H n < ((n.divisors.card : Nat) : ℚ) := by
  unfold primeMask at hbit
  rw [Nat.testBit_xor, testBit_mask20k n hn2, Bool.true_xor, Bool.not_eq_true'] at hbit
  exact H_prime_lt (compMask_false_prime (by omega) hn2 hbit) (by omega)

-- Pure-Nat Bit Unpackers
private def readPairs8_4 : Nat → Nat → List (Nat × Nat) × Nat
  | 0, b => ([], b)
  | k + 1, b =>
    let p := b &&& 255
    let b1 := b >>> 8
    let e := b1 &&& 15
    let (xs, b') := readPairs8_4 k (b1 >>> 4)
    ((p, e) :: xs, b')

private def readList8 : Nat → Nat → List Nat × Nat
  | 0, b => ([], b)
  | k + 1, b =>
    let x := b &&& 255
    let (xs, b') := readList8 k (b >>> 8)
    (x :: xs, b')

private def unpackPMJAux : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | k + 1, b =>
    let p := b &&& 16383
    let b1 := b >>> 14
    let j := b1 &&& 15
    (p, j) :: unpackPMJAux k (b1 >>> 4)

private def unpackPMJ (b : Nat) : List (Nat × Nat) :=
  unpackPMJAux (b &&& 4095) (b >>> 12)

private def unpackFacsAux : Nat → Nat → List (Nat × List (Nat × Nat))
  | 0, _ => []
  | k + 1, b =>
    let n := b &&& 32767
    let b1 := b >>> 15
    let nf := b1 &&& 15
    let (facs, b2) := readPairs8_4 nf (b1 >>> 4)
    (n, facs) :: unpackFacsAux k b2

private def unpackFacs (b : Nat) : List (Nat × List (Nat × Nat)) :=
  unpackFacsAux (b &&& 4095) (b >>> 12)

private def unpackSmoothAux : Nat → Nat → List (Nat × Nat × List (Nat × Nat) × List Nat)
  | 0, _ => []
  | k + 1, b =>
    let n := b &&& 32767
    let b1 := b >>> 15
    let bTag := b1 &&& 7
    let b2 := b1 >>> 3
    let nf := b2 &&& 15
    let (facs, b3) := readPairs8_4 nf (b2 >>> 4)
    let nl := b3 &&& 127
    let (lo, b4) := readList8 nl (b3 >>> 7)
    (n, bTag, facs, lo) :: unpackSmoothAux k b4

private def unpackSmooth (b : Nat) : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmoothAux (b &&& 1023) (b >>> 10)

-- Precomputed PM primes [(p, j)] where p in [149..9973] and 20000 < p * 2^j
private def primesPMJBlob : Nat :=
  0xa6f529bbca6dd29b54a6cb29b24a6c329acca6ad29a7ca69b29a3ca68329a04a67b299bca66929994a6592994ca64b298fca63b298d4a6292989ca6152983ca60b29814a5f9297dca5e129764a5cf29734a5bd296c4a5ab2967ca59d2965ca59329634a581295cca54f2952ca543294f4a5312949ca5192944ca50729404a4fb293dca4f52937ca4dd29364a4d729334a4cb29314a4bb292d4a4af29284a49b29214a47f291f4a479291aca4672917ca44d2910ca441290f4a42929064a4172902ca40528fe4a3f328fbca3e328f74a3d528f24a3c528efca3b128eb4a3a728e54a38f28e0ca36b28d8ca35928d4ca35128d14a33528ccca32f28ca4a32728c2ca30928c0ca2f728bb4a2e528b84a2db28af4a2b728a8ca29f28a74a29128a1ca285289fca275289cca2672898ca24f2892ca239288c4a22b28894a2212886ca20f28824a203287eca1f5287c4a1e928794a1dd2875ca1c728704a1b5286cca1af28684a19728654a185285f4a1732857ca15b28564a14f28524a141284d4a11328434a0ff283eca0ef283b4a0e72838ca0c52830ca0b9282c4a0ab28284a089281f4a077281a4a0652818ca05f28144a04d2811ca033280b4a0292809ca01d2806ca01127ffc9ff327fac9fe727f849fd327eec9fb527ebc9fa527e749f9927e5c9f9127e149f7b27dd49f6727d449f4b27d249f3927c6c9f0f27c349f0127bf49ef727bbc9ee327b749ecb27b1c9ec527b049ebb27ab49ea127a549e8f27a249e71279b49e4f279349e49278f49e2f278ac9e252785c9e132782c9e07278049df9277d49de12776c9dd7277149db7276cc9da7276949d9f276649d95276249d87275f49d7b275d49d71275a49d63275749d532752c9d41274fc9d39274d49d23274849d1b274249cf9273cc9ce1273249cb7272d49ca52728c9c99272349c8b272049c73271549c4f2712c9c45270f49c33270b49c2b2709c9c192704c9c0926fdc9bef26f649bd726f449bc526efc9ba726e749b9126e0c9b7f26dcc9b6b26d949b5926d549b4f26d1c9b4126cec9b3726cc49b2f26c949b2326c149aff26bec9af326b8c9ad726b549acf26b249ab926ac49aad26aac9aa726a4c9a8926a1c9a7d269ec9a6b269a49a51269349a3f268d49a2f268b49a23268849a17268449a052680c99fd267b499db2673c99c7266d499b1266ac99a92668c99992665c99932660499792656c9951265249945264cc99312646c9915263f498f5263ac98e52637c98d92635c98d12631c98c1262e498b3262b498a726274989b2623c9885261fc987d261dc98712619c98552613498492610c983b260dc98352607498132601c97ff25fd497f325fa497e125f5497cb25f2497bf25ee497b325e94979f25e6c979525e34977b25ddc976325d74974125ccc972725c8c970f25c2496f925bdc96ed25bac96e525b8496db25b6496d325b3c96c325af496b525abc96a925a7c969725a4c9675259bc966d259a496552593c9645258f49639258cc96252586c96192585496132583c96092581c95f72575c95cd2571495c1256ec95b52566c959725644958f2560c957f255f4956b2559c95652557c95492550c9541254f49537254ac952925494951f2545c95112542c95052539c94e32535494cb252f494b7252c494a12527c9499252349475251c4946f251ac9459251349445250ec9433250bc94212506c93ff24fe493f324fb493eb24f7c93d924f5493c324eec93af24e7c939d24e4c939124e2cd38734e04d37b34db4d36934d9cd35d34d5cd34f34d24d34534d0cd33734cb4d32734c64d30d34c1cd2fd34b7cd2d134b34d2c134afcd2b934ad4d2b334abcd29734a3cd27d349e4d273349c4d25f3494cd24734904d237348c4d22b348a4d2233487cd21d34834d1fb347d4d1ef3479cd1d734744d1c53470cd1ab3469cd1a534684d19b34634d18334604d16f345a4d1633457cd1593451cd145344e4d12d3449cd1153442cd105343f4d0f3343c4d0e734324d0c1342ecd0b1342bcd0a53428cd09d3424cd0913421cd085341ecd079341ccd06934144d03f340f4d039340acd02534084d01f3403cd00333ff4cffb33fbccfe933f64cfd333f44cfbb33ed4cfb333eb4cfa733e8ccfa133e54cf7f33daccf6733d6ccf5933d4ccf4f33d34cf4733d0ccf3133ca4cf2533c5ccf0d33c2ccf0733be4ceef33bb4cedb33b54ced133b0cceb933adcceb133a6cce9533a3cce87339f4ce75339c4ce6b33974ce593395cce4b338ecce35338bcce2733884ce1d3385cce09337fccdfd337cccde733794cddb33754cdd333734cdc93371ccdbd336dccdab3368ccd8d3362ccd8733614cd81335e4cd6933554cd4f334fccd3d334b4cd2b33484cd1f3344ccd0f3340ccd01333ecccf7333c4cceb33394cce33331cccbb332e4ccb5332cccc9d33254cc9133224cc83331dccc73331b4cc613317ccc5b33104cc31330bccc2533044cc0b3301ccbfb32fd4cbe932f84cbdd32f3ccbcb32f0ccbb932edccb9b32e64cb9332e34cb8932deccb6f32d94cb5d32d5ccb5132d1ccb3f32cb4cb2932c8ccb1b32c54cb1132c0ccaf332bc4caed32b9ccae532b64cacf32b04cabd32ad4caab32aa4ca9f32a64ca9732a4cca8b32a14ca81329fcca7b329d4ca6f3299cca6332984ca5732924ca3d328e4ca3132884ca1f3284cc9fd327dcc9f5327bcc9eb3278cc9d93271d09ad426a509a34266d098f426250985425dd0971425ad095f4256509554253d094d425250943424d5092f424ad09254248d091d4241d0905423e508f5423bd08e94238508dd4236d08cb4230d08bf422f508ad42295089f4226d0883421c508694217d085d421650853421450841420fd0833420a508274208d082142055080f4201507f741fb507eb41f8507db41f4d07cf41f3507c941f0d07bb41ed5079f41e75078d41e2d077941dcd076d41d85075741d55075141d3d074b41d15073741c9d071f41c4d070941bf506fb41bdd06f141b7d06d941b4d06cd41b1506bb41ae506ad41a8d06a141a75068541a0d067f419e506654196d06554194d064d41925064741905063d418bd062b4188d061f4185d0611418350607417ed05f34179d05db4175505d14173d05cb4172505bf416cd05ad416ad05a74167d05994165505934163d0581415dd056541575055741545052f414a505274146d05174145505114142d05094140d04ff413f504eb5138544d55133d44cd5131d44c1512f544b1512a544a35127544935122d4481511fd44695118d445d51155444f5112544455110d443f510b5442751095441b51065440f51025440750ff543fb50fd543f150f9543df50f5d43d150f2d43c750ee543b350eb543a950e85439750e3d438b50ddd437350dc5436d50d7d435b50d65435550d1d433d50ced433750cd5432b50ca5431d50c4d430550c0542f950bd542ef50b9d42e350b7542d750b3d42c550af542b350aad42a550a85429550a4d428d50a1d428350a054277609ad826960995825f60965825760945824b60905823b608e58233608b5822360875820b6082581fd607dd81f3607ad81e76077d81d36073d81cd6072581c1606ed81b7606c581af6069581a3606658191606358185605fd817b605d5816f6059d816160575815b60545814b604f58139704ddc13370495c11b70465c1157043dc10d7041dc101703edc0f1703bdc0e970395c0e37037dc0d37031dc0c570305c0bf702d5c0b3702b5c0a77028dc09d8025e00954ab

private def primesPMJ : List (Nat × Nat) :=
  unpackPMJ primesPMJBlob

private def checkPrimesPM (cm : Nat) : Bool :=
  primesPMJ.all fun pj =>
    Nat.ble 149 pj.1 && Nat.ble pj.1 9973 && Nat.blt 20000 (pj.1 * 2 ^ pj.2) && !(cm.testBit pj.1)

private lemma checkPrimesPM_ok : checkPrimesPM compMask = true := by decide +kernel

private def pmMaskAux (m20k : Nat) : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (p, j) :: xs, acc => pmMaskAux m20k xs (acc ||| geomDoubleClip m20k p j)

private def pmMask : Nat := pmMaskAux mask20k primesPMJ 0

private lemma testBit_pmMaskAux (ps : List (Nat × Nat)) (acc n : Nat) (hn : n ≤ 20000)
    (hvalid : ∀ pj ∈ ps, pj.1.Prime ∧ 149 ≤ pj.1 ∧ pj.1 ≤ 9973) :
    (pmMaskAux mask20k ps acc).testBit n = true →
      acc.testBit n = true ∨ ∃ p, p.Prime ∧ 149 ≤ p ∧ p ≤ 9973 ∧ p ∣ n := by
  induction ps generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons pj ps ih =>
    rcases pj with ⟨p, j⟩
    intro h
    have hpv := hvalid (p, j) (List.mem_cons_self ..)
    have hps := fun x hx => hvalid x (List.mem_cons_of_mem _ hx)
    rcases ih (acc ||| geomDoubleClip mask20k p j) hps h with ha | hfound
    · rw [Nat.testBit_or, Bool.or_eq_true] at ha
      rcases ha with hacc | hg
      · exact Or.inl hacc
      · obtain ⟨hdvd, _⟩ := (testBit_geomDoubleClip (by omega : 0 < p) hn).mp hg
        exact Or.inr ⟨p, hpv.1, hpv.2.1, hpv.2.2, hdvd⟩
    · exact Or.inr hfound

private lemma primesPMJ_valid : ∀ pj ∈ primesPMJ, pj.1.Prime ∧ 149 ≤ pj.1 ∧ pj.1 ≤ 9973 := by
  intro pj hmem
  have hc := List.all_eq_true.mp checkPrimesPM_ok pj hmem
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨h149, h9973⟩, _⟩, hcm⟩
  rw [Nat.ble_eq] at h149 h9973
  simp only [Bool.not_eq_true'] at hcm
  exact ⟨compMask_false_prime (by omega) (by omega) hcm, h149, h9973⟩

private def divListAux (n : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | d + 1, acc =>
    if n % (d + 1) == 0 then divListAux n d ((d + 1) :: acc)
    else divListAux n d acc

private lemma divListAux_spec (n k : Nat) (acc : List Nat) (hn : 0 < n)
    (hacc_sort : acc.Pairwise (· < ·)) (hacc_gt : ∀ x ∈ acc, k < x)
    (hacc_mem : ∀ x, x ∈ acc ↔ k < x ∧ x ∣ n) :
    (divListAux n k acc).Pairwise (· < ·) ∧
    (divListAux n k acc).toFinset = n.divisors := by
  induction k generalizing acc with
  | zero =>
    refine ⟨hacc_sort, ?_⟩
    ext x
    rw [divListAux, List.mem_toFinset, hacc_mem x, Nat.mem_divisors]
    constructor
    · rintro ⟨hx0, hdvd⟩; exact ⟨hdvd, Nat.ne_of_gt hn⟩
    · rintro ⟨hdvd, _⟩
      have hxpos : 0 < x := Nat.pos_of_dvd_of_pos hdvd hn
      exact ⟨hxpos, hdvd⟩
  | succ k ih =>
    unfold divListAux
    by_cases hdvd : n % (k + 1) = 0
    · rw [if_pos (beq_iff_eq.mpr hdvd)]
      apply ih ((k + 1) :: acc)
      · exact List.pairwise_cons.mpr ⟨fun y hy => hacc_gt y hy, hacc_sort⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_of_lt (hacc_gt y hy'))
      · intro x
        rw [List.mem_cons, hacc_mem x]
        constructor
        · rintro (rfl | ⟨hx, hd⟩)
          · exact ⟨by omega, Nat.dvd_of_mod_eq_zero hdvd⟩
          · exact ⟨by omega, hd⟩
        · rintro ⟨hx, hd⟩
          by_cases hxeq : x = k + 1
          · exact Or.inl hxeq
          · exact Or.inr ⟨by omega, hd⟩
    · have hfalse : (n % (k + 1) == 0) = false := beq_false_of_ne hdvd
      rw [if_neg (by rw [hfalse]; exact Bool.false_ne_true)]
      apply ih acc hacc_sort
      · intro y hy; exact lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_of_lt (hacc_gt y hy))
      · intro x
        rw [hacc_mem x]
        constructor
        · rintro ⟨hx, hd⟩; exact ⟨by omega, hd⟩
        · rintro ⟨hx, hd⟩
          have hne : x ≠ k + 1 := by
            rintro rfl
            exact hdvd (Nat.mod_eq_zero_of_dvd hd)
          exact ⟨by omega, hd⟩

private lemma divListAux_props (m : Nat) (hm : 0 < m) :
    (divListAux m m []).Pairwise (· < ·) ∧ (divListAux m m []).toFinset = m.divisors :=
  divListAux_spec m m [] hm List.Pairwise.nil (fun _ h => by simp at h)
    (fun x => by simp only [List.not_mem_nil, false_iff, not_and]; intro hlt hdvd; exact absurd (Nat.le_of_dvd hm hdvd) (by omega))

private lemma coprime_card_divisors_mul {a b : Nat} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  have hab : (a * b).divisors = (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨hdvd, hnz⟩
      have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d ha
      have hcop1 : (d / d.gcd a).Coprime (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hd1 : d.gcd a ∣ a := Nat.gcd_dvd_right d a
      have hd_g : d.gcd a ∣ d := Nat.gcd_dvd_left d a
      have hdiv_dvd : d / d.gcd a ∣ b := by
        have h1 : (d / d.gcd a) * d.gcd a ∣ ((a / d.gcd a) * b) * d.gcd a := by
          rw [Nat.div_mul_cancel hd_g]
          calc d ∣ a * b := hdvd
            _ = ((a / d.gcd a) * d.gcd a) * b := by rw [Nat.div_mul_cancel hd1]
            _ = ((a / d.gcd a) * b) * d.gcd a := by ring
        exact hcop1.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg_pos h1)
      have hd2 : d.gcd b ∣ b := Nat.gcd_dvd_right d b
      have hsub1 : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd (Nat.div_dvd_of_dvd hd_g) hdiv_dvd
      have hdvd_prod : d ∣ d.gcd a * d.gcd b := by
        calc d = d.gcd a * (d / d.gcd a) := (Nat.mul_div_cancel' hd_g).symm
          _ ∣ d.gcd a * d.gcd b := Nat.mul_dvd_mul_left _ hsub1
      have hcop_g : (d.gcd a).Coprime (d.gcd b) := hcop.coprime_dvd_left hd1 |>.coprime_dvd_right hd2
      have hprod_dvd : d.gcd a * d.gcd b ∣ d :=
        hcop_g.mul_dvd_of_dvd_of_dvd hd_g (Nat.gcd_dvd_left d b)
      exact ⟨d.gcd a, d.gcd b, ⟨⟨hd1, ha.ne'⟩, ⟨hd2, hb.ne'⟩⟩, (Nat.dvd_antisymm hdvd_prod hprod_dvd).symm⟩
    · rintro ⟨x, y, ⟨⟨hx, _⟩, ⟨hy, _⟩⟩, rfl⟩
      exact ⟨Nat.mul_dvd_mul hx hy, Nat.mul_ne_zero ha.ne' hb.ne'⟩
  rw [hab, Finset.card_image_of_injOn, Finset.card_product]
  intro ⟨x1, y1⟩ h1 ⟨x2, y2⟩ h2 heq
  simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
  have hx12 : x1.Coprime y2 := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
  have hx21 : x2.Coprime y1 := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
  have hx1_dvd : x1 ∣ x2 := hx12.dvd_of_dvd_mul_right ⟨y1, heq.symm⟩
  have hx2_dvd : x2 ∣ x1 := hx21.dvd_of_dvd_mul_right ⟨y2, heq⟩
  have hx : x1 = x2 := Nat.dvd_antisymm hx1_dvd hx2_dvd
  subst hx
  have hxpos : 0 < x1 := Nat.pos_of_dvd_of_pos h1.1.1 ha
  have hy : y1 = y2 := Nat.eq_of_mul_eq_mul_left hxpos heq
  subst hy
  rfl

private lemma checkPMOne_sound {m p : Nat} (hm1 : 1 ≤ m) (hm134 : m ≤ 134)
    (hp : p.Prime) (hp149 : 149 ≤ p) :
    let dsM := divListAux m m []
    let dsFull149 := dsM ++ dsM.map (· * 149)
    let bound := pairSumEarlyAux 20001 10000 ((10000 + 20001) / 20002) dsFull149 0
    bound < 2 * dsM.length * 10000 →
    H (p * m) < (((p * m).divisors.card : Nat) : ℚ) := by
  intro dsM dsFull149 bound hbound
  have ⟨hdsM_sort, hdsM_set⟩ := divListAux_props m hm1
  have hdsM_mem : ∀ d ∈ dsM, 1 ≤ d ∧ d ≤ m ∧ d ∣ m := by
    intro d hd
    have hmem : d ∈ m.divisors := by rw [← hdsM_set]; exact List.mem_toFinset.mpr hd
    rw [Nat.mem_divisors] at hmem
    exact ⟨Nat.pos_of_dvd_of_pos hmem.1 hm1, Nat.le_of_dvd hm1 hmem.1, hmem.1⟩
  have hpm_cop : p.Coprime m := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have := Nat.le_of_dvd hm1 hdvd
    omega
  have hpm_card : (p * m).divisors.card = 2 * dsM.length := by
    have hcop_card : (p * m).divisors.card = p.divisors.card * m.divisors.card :=
      coprime_card_divisors_mul hp.pos hm1 hpm_cop
    rw [hcop_card, hp.divisors, Finset.card_pair hp.ne_one.symm, ← hdsM_set,
      List.toFinset_card_of_nodup hdsM_sort.nodup]
  -- Both dsM ++ dsM.map (· * p) and dsM ++ dsM.map (· * 149) are strictly sorted
  have h_map_sort : ∀ q, 0 < q → (dsM.map (· * q)).Pairwise (· < ·) := by
    intro q hq
    rw [List.pairwise_map]
    exact hdsM_sort.imp fun hab => Nat.mul_lt_mul_of_pos_right hab hq
  have h_cross : ∀ q, 149 ≤ q → ∀ a ∈ dsM, ∀ b ∈ dsM.map (· * q), a < b := by
    intro q hq a ha b hb
    rcases List.mem_map.mp hb with ⟨d, hd, rfl⟩
    have ha_le := (hdsM_mem a ha).2.1
    have hd_pos := (hdsM_mem d hd).1
    nlinarith
  have h_full_sort : ∀ q, 149 ≤ q → (dsM ++ dsM.map (· * q)).Pairwise (· < ·) := by
    intro q hq
    exact List.pairwise_append.mpr ⟨hdsM_sort, h_map_sort q (by omega), h_cross q hq⟩
  have h_pm_set : (dsM ++ dsM.map (· * p)).toFinset = (p * m).divisors := by
    ext x
    rw [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset,
      List.mem_map, Nat.mem_divisors]
    constructor
    · rintro (hx | ⟨d, hd, rfl⟩)
      · have hdv := (hdsM_mem x hx).2.2
        exact ⟨dvd_mul_of_dvd_right hdv p, by nlinarith⟩
      · have hdv := (hdsM_mem d hd).2.2
        rw [Nat.mul_comm d p]
        exact ⟨Nat.mul_dvd_mul_left p hdv, by nlinarith⟩
    · rintro ⟨hdvd, hnz⟩
      by_cases hpx : p ∣ x
      · obtain ⟨d, rfl⟩ := hpx
        right
        have hdm : d ∣ m := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
        have hd_mem : d ∈ dsM := by
          rw [← List.mem_toFinset, hdsM_set, Nat.mem_divisors]
          exact ⟨hdm, Nat.ne_of_gt hm1⟩
        exact ⟨d, hd_mem, Nat.mul_comm d p⟩
      · left
        have hcop_px : p.Coprime x := hp.coprime_iff_not_dvd.mpr hpx
        have hxm : x ∣ m := hcop_px.symm.dvd_of_dvd_mul_left hdvd
        rw [← List.mem_toFinset, hdsM_set, Nat.mem_divisors]
        exact ⟨hxm, Nat.ne_of_gt hm1⟩
  have hHpm : H (p * m) = listH (dsM ++ dsM.map (· * p)) :=
    H_eq_listH (p * m) _ (h_full_sort p hp149) h_pm_set
  -- Compare listH (dsM ++ dsM.map (· * p)) ≤ listH (dsM ++ dsM.map (· * 149))
  have hrow_map1 : ∀ (a : Nat) (bs : List Nat), a < 149 → (∀ d ∈ bs, 0 < d) →
      rowQ a (bs.map (· * p)) ≤ rowQ a (bs.map (· * 149)) := by
    intro a bs ha hbs
    induction bs with
    | nil => simp [rowQ]
    | cons d bs ih =>
      have hdpos := hbs d (List.mem_cons_self ..)
      have h149_pos : (0 : ℚ) < ((d * 149 : Nat) : ℚ) - (a : ℚ) := by
        have : a < d * 149 := by nlinarith
        have hlt : (a : ℚ) < (d * 149 : Nat) := by exact_mod_cast this
        linarith
      have hle : ((d * 149 : Nat) : ℚ) - (a : ℚ) ≤ ((d * p : Nat) : ℚ) - (a : ℚ) := by
        have : d * 149 ≤ d * p := Nat.mul_le_mul_left d hp149
        have hle' : ((d * 149 : Nat) : ℚ) ≤ (d * p : Nat) := by exact_mod_cast this
        linarith
      have hterm := one_div_le_one_div_of_le h149_pos hle
      have hrest := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, rowQ]
      linarith
  have hrow_map2 : ∀ (d : Nat) (bs : List Nat), (∀ b ∈ bs, d < b) →
      rowQ (d * p) (bs.map (· * p)) ≤ rowQ (d * 149) (bs.map (· * 149)) := by
    intro d bs hbs
    induction bs with
    | nil => simp [rowQ]
    | cons b bs ih =>
      have hdb := hbs b (List.mem_cons_self ..)
      have h149_pos : (0 : ℚ) < ((b * 149 : Nat) : ℚ) - ((d * 149 : Nat) : ℚ) := by
        have : d * 149 < b * 149 := by nlinarith
        have hlt : ((d * 149 : Nat) : ℚ) < (b * 149 : Nat) := by exact_mod_cast this
        linarith
      have hle : ((b * 149 : Nat) : ℚ) - ((d * 149 : Nat) : ℚ) ≤
          ((b * p : Nat) : ℚ) - ((d * p : Nat) : ℚ) := by
        have h1 : (b - d) * 149 ≤ (b - d) * p := Nat.mul_le_mul_left (b - d) hp149
        have hsub1 : (b - d) * 149 = b * 149 - d * 149 := Nat.sub_mul b d 149
        have hsub2 : (b - d) * p = b * p - d * p := Nat.sub_mul b d p
        rw [hsub1, hsub2] at h1
        have hle1 : d * 149 ≤ b * 149 := Nat.mul_le_mul_right 149 hdb.le
        have hle2 : d * p ≤ b * p := Nat.mul_le_mul_right p hdb.le
        have hq : ((b * 149 - d * 149 : Nat) : ℚ) ≤ ((b * p - d * p : Nat) : ℚ) := by exact_mod_cast h1
        rw [Nat.cast_sub hle1, Nat.cast_sub hle2] at hq
        exact hq
      have hterm := one_div_le_one_div_of_le h149_pos hle
      have hrest := ih (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, rowQ]
      linarith
  have hlist_map2 : ∀ (bs : List Nat), bs.Pairwise (· < ·) →
      listH (bs.map (· * p)) ≤ listH (bs.map (· * 149)) := by
    intro bs hbs
    induction bs with
    | nil => simp [listH]
    | cons d bs ih =>
      obtain ⟨hd_lt, hrest⟩ := List.pairwise_cons.mp hbs
      simp only [List.map_cons, listH]
      have h1 := hrow_map2 d bs hd_lt
      have h2 := ih hrest
      linarith
  have hlist_app : ∀ (as bs : List Nat), (∀ a ∈ as, a < 149) → (∀ b ∈ bs, 0 < b) →
      bs.Pairwise (· < ·) →
      listH (as ++ bs.map (· * p)) ≤ listH (as ++ bs.map (· * 149)) := by
    intro as bs has hbs hsort_bs
    induction as with
    | nil => simp only [List.nil_append]; exact hlist_map2 bs hsort_bs
    | cons a as ih =>
      simp only [List.cons_append, listH, rowQ_append]
      have h1 := hrow_map1 a bs (has a (List.mem_cons_self ..)) hbs
      have h2 := ih (fun x hx => has x (List.mem_cons_of_mem _ hx))
      linarith
  have hH_le_149 : H (p * m) ≤ listH dsFull149 := by
    rw [hHpm]
    exact hlist_app dsM dsM (fun a ha => by have := (hdsM_mem a ha).2.1; omega)
      (fun b hb => (hdsM_mem b hb).1) hdsM_sort
  have hps := pairSumEarlyAux_sound (B := 20001) (M := 10000) (by decide) dsFull149 0 (h_full_sort 149 (by decide))
  simp only [Nat.cast_zero, zero_div, zero_add] at hps
  have hboundQ : ((bound : Nat) : ℚ) / (10000 : ℚ) < ((2 * dsM.length : Nat) : ℚ) := by
    have hlt : ((bound : Nat) : ℚ) < ((2 * dsM.length * 10000 : Nat) : ℚ) := by exact_mod_cast hbound
    push_cast at hlt ⊢
    linarith
  rw [hpm_card]
  linarith

private def checkPMOne (m : Nat) : Bool :=
  let dsM := divListAux m m []
  let dsFull := dsM ++ dsM.map (· * 149)
  let bound := pairSumEarlyAux 20001 10000 ((10000 + 20001) / 20002) dsFull 0
  Nat.blt bound (2 * dsM.length * 10000)

private def checkAllPM : Bool :=
  (List.range 134).all fun i => checkPMOne (i + 1)

private lemma checkAllPM_ok : checkAllPM = true := by decide +kernel

private lemma pmMask_sound {n : Nat} (hn1 : 5040 < n) (hn2 : n ≤ 20000)
    (hbit : pmMask.testBit n = true) : H n < ((n.divisors.card : Nat) : ℚ) := by
  unfold pmMask at hbit
  rcases testBit_pmMaskAux primesPMJ 0 n hn2 primesPMJ_valid hbit with h0 | ⟨p, hp, hp149, hp9973, hdvd⟩
  · simp at h0
  · obtain ⟨m, hm⟩ := hdvd
    subst hm
    have hm1 : 1 ≤ m := by
      rcases m with _ | m
      · simp at hn1
      · omega
    have hm134 : m ≤ 134 := by nlinarith
    have hc := List.all_eq_true.mp checkAllPM_ok (m - 1) (List.mem_range.mpr (by omega))
    have hm_eq : m - 1 + 1 = m := by omega
    rw [hm_eq] at hc
    dsimp only [checkPMOne] at hc
    rw [Nat.blt_eq] at hc
    exact checkPMOne_sound hm1 hm134 hp hp149 hc

-- ============================================================================
-- Factorization & Divisor Cardinality Soundness
-- ============================================================================

private def checkFacs (p141m prev n : Nat) : List (Nat × Nat) → Bool
  | [] => n == 1
  | (p, e) :: rest =>
    Nat.blt prev p && p141m.testBit p && Nat.blt 0 e &&
      ((n % (p ^ e)) == 0) && checkFacs p141m p (n / (p ^ e)) rest

private def divCountFacs : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (_, e) :: rest, acc => divCountFacs rest (acc * (e + 1))

private lemma divCountFacs_mul (facs : List (Nat × Nat)) (acc : Nat) :
    divCountFacs facs acc = acc * divCountFacs facs 1 := by
  induction facs generalizing acc with
  | nil => simp [divCountFacs]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    rw [divCountFacs, divCountFacs, ih (acc * (e + 1)), ih (1 * (e + 1))]
    ring

private lemma checkFacs_sound {prev n : Nat} {facs : List (Nat × Nat)}
    (h : checkFacs primes141Mask prev n facs = true) :
    0 < n ∧ n.divisors.card = divCountFacs facs 1 ∧ (∀ d, d ∣ n → d ≤ prev → d = 1) := by
  induction facs generalizing prev n with
  | nil =>
    rw [checkFacs, beq_iff_eq] at h
    subst h
    refine ⟨by decide, by simp [divCountFacs], fun d hd _ => Nat.eq_one_of_dvd_one hd⟩
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    rw [checkFacs, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.blt_eq, Nat.blt_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hprev, hbit⟩, he0⟩, hmod⟩, hrest⟩
    have hp : p.Prime := (primes141Mask_sound hbit).1
    have hdvd_pe : p ^ e ∣ n := Nat.dvd_of_mod_eq_zero hmod
    have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
    have hn_eq : p ^ e * (n / p ^ e) = n := Nat.mul_div_cancel' hdvd_pe
    obtain ⟨hm_pos, hm_card, hm_min⟩ := ih hrest
    have hnp_dvd_m : ¬ p ∣ (n / p ^ e) := by
      intro hpd
      have := hm_min p hpd (le_refl p)
      exact hp.ne_one this
    have hcop : (p ^ e).Coprime (n / p ^ e) :=
      Nat.Coprime.pow_left e (hp.coprime_iff_not_dvd.mpr hnp_dvd_m)
    have hn_pos : 0 < n := by rw [← hn_eq]; exact Nat.mul_pos hpe_pos hm_pos
    have hpe_card : (p ^ e).divisors.card = e + 1 := by
      rw [Nat.divisors_prime_pow hp e, Finset.card_map, Finset.card_range]
    have h_card : n.divisors.card = divCountFacs ((p, e) :: rest) 1 := by
      rw [← hn_eq, coprime_card_divisors_mul hpe_pos hm_pos hcop, hpe_card, hm_card,
        divCountFacs, divCountFacs_mul rest (1 * (e + 1))]
      ring
    refine ⟨hn_pos, h_card, ?_⟩
    intro d hd hdle
    have hcop_dpe : d.Coprime (p ^ e) := by
      apply Nat.Coprime.pow_right e
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hpd
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · simp at hd; omega
      · exact absurd (Nat.le_of_dvd hdpos hpd) (by omega)
    have hdm : d ∣ (n / p ^ e) := by
      rw [← hn_eq] at hd
      exact hcop_dpe.dvd_of_dvd_mul_left hd
    exact hm_min d hdm (by omega)

-- ============================================================================
-- Pure-Math Odd (d ≤ 10) & Coprime-6 (d ≤ 16) Soundness (1,210 ints)
-- ============================================================================

private def oddRowBound : Nat → Nat → ℚ
  | _, 0 => 0
  | t, k + 1 => 1 / (2 * ((t : ℚ) + 1)) + oddRowBound (t + 1) k

private def oddListBound : Nat → ℚ
  | 0 => 0
  | k + 1 => oddRowBound 0 k + oddListBound k

private lemma rowQ_odd_le (a t : Nat) (bs : List Nat) (ha : (a + 2 * t) % 2 = 1)
    (hbs : ∀ b ∈ bs, b % 2 = 1) (hsort : bs.Pairwise (· < ·)) (hgt : ∀ b ∈ bs, a + 2 * t < b) :
    rowQ a bs ≤ oddRowBound t bs.length := by
  induction bs generalizing t with
  | nil => simp [rowQ, oddRowBound]
  | cons b bs ih =>
    obtain ⟨hb_lt, hrest⟩ := List.pairwise_cons.mp hsort
    have hb_gt : a + 2 * t < b := hgt b (List.mem_cons_self ..)
    have hb_odd : b % 2 = 1 := hbs b (List.mem_cons_self ..)
    have hstep : a + 2 * (t + 1) ≤ b := by omega
    have hpos : (0 : ℚ) < 2 * ((t : ℚ) + 1) := by positivity
    have hle : 2 * ((t : ℚ) + 1) ≤ (b : ℚ) - (a : ℚ) := by
      have hcast : (2 * (t + 1) : ℚ) = ((2 * (t + 1) : Nat) : ℚ) := by push_cast; ring
      have hba : (2 * (t + 1) : ℚ) ≤ ((b - a : Nat) : ℚ) := by exact_mod_cast (by omega : 2 * (t + 1) ≤ b - a)
      have hsub : ((b - a : Nat) : ℚ) = (b : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
      linarith
    have h1 : (1 : ℚ) / ((b : ℚ) - (a : ℚ)) ≤ 1 / (2 * ((t : ℚ) + 1)) :=
      one_div_le_one_div_of_le hpos hle
    have h2 := ih (t + 1) (by omega) (fun x hx => hbs x (List.mem_cons_of_mem _ hx)) hrest
      (fun x hx => by have := hb_lt x hx; omega)
    rw [rowQ, List.length_cons, oddRowBound]
    linarith

private lemma listH_odd_le (ds : List Nat) (hsort : ds.Pairwise (· < ·)) (hodd : ∀ d ∈ ds, d % 2 = 1) :
    listH ds ≤ oddListBound ds.length := by
  induction ds with
  | nil => simp [listH, oddListBound]
  | cons a ds ih =>
    obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hsort
    have ha_odd := hodd a (List.mem_cons_self ..)
    have h1 := rowQ_odd_le a 0 ds (by simpa using ha_odd) (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
      hrest (fun x hx => by simpa using ha_lt x hx)
    have h2 := ih hrest (fun x hx => hodd x (List.mem_cons_of_mem _ hx))
    rw [listH, List.length_cons, oddListBound]
    linarith

private lemma oddListBound_lt {k : Nat} (hk1 : 1 ≤ k) (hk10 : k ≤ 10) : oddListBound k < (k : ℚ) := by
  interval_cases k <;> norm_num [oddListBound, oddRowBound]

private lemma H_lt_card_of_odd_le10 {n : Nat} (hn_pos : 0 < n) (hn_odd : n % 2 = 1)
    (hcard : n.divisors.card ≤ 10) : H n < ((n.divisors.card : Nat) : ℚ) := by
  let ds := divListAux n n []
  have ⟨hsort, hset⟩ := divListAux_props n hn_pos
  have hlen : ds.length = n.divisors.card := by
    rw [← hset, List.toFinset_card_of_nodup hsort.nodup]
  have h1_pos : 1 ≤ ds.length := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩⟩
  have hodd_ds : ∀ d ∈ ds, d % 2 = 1 := by
    intro d hd
    have hmem : d ∈ n.divisors := by rw [← hset]; exact List.mem_toFinset.mpr hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hmem).1
    by_contra heven
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := dvd_trans h2d hdvd
    omega
  rw [H_eq_listH n ds hsort hset]
  have hle := listH_odd_le ds hsort hodd_ds
  have hlt := oddListBound_lt h1_pos (by omega : ds.length ≤ 10)
  rw [hlen] at hle hlt
  linarith

-- Coprime-6 divisor sum bound (d ≤ 16)
private def c6RowBound : Nat → Nat → ℚ
  | _, 0 => 0
  | off, 1 => 1 / ((off : ℚ) + 2)
  | off, k + 2 => 1 / ((off : ℚ) + 2) + 1 / ((off : ℚ) + 6) + c6RowBound (off + 6) k

private def c6ListBound : Nat → ℚ
  | 0 => 0
  | k + 1 => c6RowBound 0 k + c6ListBound k

private lemma rowQ_c6_le (a off : Nat) : (bs : List Nat) →
    (a + off) % 2 = 1 → (a + off) % 3 ≠ 0 →
    (∀ b ∈ bs, b % 2 = 1 ∧ b % 3 ≠ 0) →
    bs.Pairwise (· < ·) → (∀ b ∈ bs, a + off < b) →
    rowQ a bs ≤ c6RowBound off bs.length
  | [], _, _, _, _, _ => by simp [rowQ, c6RowBound]
  | [b], ha2, ha3, hbs, _, hgt => by
    obtain ⟨hb2, hb3⟩ := hbs b (List.mem_cons_self ..)
    have hlt := hgt b (List.mem_cons_self ..)
    have hstep : a + off + 2 ≤ b := by omega
    have hpos : (0 : ℚ) < (off : ℚ) + 2 := by positivity
    have hle : (off : ℚ) + 2 ≤ (b : ℚ) - (a : ℚ) := by
      have hba : ((off + 2 : Nat) : ℚ) ≤ ((b - a : Nat) : ℚ) := by exact_mod_cast (by omega : off + 2 ≤ b - a)
      have hsub : ((b - a : Nat) : ℚ) = (b : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
      push_cast at hba; linarith
    simp only [rowQ, List.length_singleton, c6RowBound, add_zero]
    exact one_div_le_one_div_of_le hpos hle
  | b0 :: b1 :: bs, ha2, ha3, hbs, hsort, hgt => by
    obtain ⟨hb0_lt, hrest1⟩ := List.pairwise_cons.mp hsort
    obtain ⟨hb1_lt, hrest2⟩ := List.pairwise_cons.mp hrest1
    have ⟨hb0_2, hb0_3⟩ := hbs b0 (List.mem_cons_self ..)
    have ⟨hb1_2, hb1_3⟩ := hbs b1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hgt0 := hgt b0 (List.mem_cons_self ..)
    have hgt1 := hgt b1 (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have hb0_b1 : b0 < b1 := hb0_lt b1 (List.mem_cons_self ..)
    have hma : (a + off) % 6 = 1 ∨ (a + off) % 6 = 5 := by omega
    have hmb0 : b0 % 6 = 1 ∨ b0 % 6 = 5 := by omega
    have hmb1 : b1 % 6 = 1 ∨ b1 % 6 = 5 := by omega
    have hstep0 : a + off + 2 ≤ b0 := by omega
    have hstep1 : a + off + 6 ≤ b1 := by
      rcases hma with hma | hma <;> rcases hmb0 with hmb0 | hmb0 <;> rcases hmb1 with hmb1 | hmb1 <;> omega
    have hpos0 : (0 : ℚ) < (off : ℚ) + 2 := by positivity
    have hpos1 : (0 : ℚ) < (off : ℚ) + 6 := by positivity
    have hle0 : (off : ℚ) + 2 ≤ (b0 : ℚ) - (a : ℚ) := by
      have hba : ((off + 2 : Nat) : ℚ) ≤ ((b0 - a : Nat) : ℚ) := by exact_mod_cast (by omega : off + 2 ≤ b0 - a)
      have hsub : ((b0 - a : Nat) : ℚ) = (b0 : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
      push_cast at hba; linarith
    have hle1 : (off : ℚ) + 6 ≤ (b1 : ℚ) - (a : ℚ) := by
      have hba : ((off + 6 : Nat) : ℚ) ≤ ((b1 - a : Nat) : ℚ) := by exact_mod_cast (by omega : off + 6 ≤ b1 - a)
      have hsub : ((b1 - a : Nat) : ℚ) = (b1 : ℚ) - (a : ℚ) := Nat.cast_sub (by omega)
      push_cast at hba; linarith
    have ht0 := one_div_le_one_div_of_le hpos0 hle0
    have ht1 := one_div_le_one_div_of_le hpos1 hle1
    have hrec := rowQ_c6_le a (off + 6) bs (by omega) (by omega)
      (fun x hx => hbs x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
      hrest2 (fun x hx => by have := hb1_lt x hx; omega)
    simp only [rowQ, List.length_cons, c6RowBound]
    linarith

private lemma listH_c6_le (ds : List Nat) (hsort : ds.Pairwise (· < ·))
    (hc6 : ∀ d ∈ ds, d % 2 = 1 ∧ d % 3 ≠ 0) :
    listH ds ≤ c6ListBound ds.length := by
  induction ds with
  | nil => simp [listH, c6ListBound]
  | cons a ds ih =>
    obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp hsort
    have ⟨ha2, ha3⟩ := hc6 a (List.mem_cons_self ..)
    have h1 := rowQ_c6_le a 0 ds (by simpa using ha2) (by simpa using ha3)
      (fun x hx => hc6 x (List.mem_cons_of_mem _ hx)) hrest (fun x hx => by simpa using ha_lt x hx)
    have h2 := ih hrest (fun x hx => hc6 x (List.mem_cons_of_mem _ hx))
    rw [listH, List.length_cons, c6ListBound]
    linarith

private lemma c6ListBound_lt {k : Nat} (hk1 : 1 ≤ k) (hk16 : k ≤ 16) : c6ListBound k < (k : ℚ) := by
  interval_cases k <;> norm_num [c6ListBound, c6RowBound]

private lemma H_lt_card_of_c6_le16 {n : Nat} (hn_pos : 0 < n) (hn2 : n % 2 = 1) (hn3 : n % 3 ≠ 0)
    (hcard : n.divisors.card ≤ 16) : H n < ((n.divisors.card : Nat) : ℚ) := by
  let ds := divListAux n n []
  have ⟨hsort, hset⟩ := divListAux_props n hn_pos
  have hlen : ds.length = n.divisors.card := by
    rw [← hset, List.toFinset_card_of_nodup hsort.nodup]
  have h1_pos : 1 ≤ ds.length := by
    rw [hlen]
    exact Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, Nat.ne_of_gt hn_pos⟩⟩
  have hc6_ds : ∀ d ∈ ds, d % 2 = 1 ∧ d % 3 ≠ 0 := by
    intro d hd
    have hmem : d ∈ n.divisors := by rw [← hset]; exact List.mem_toFinset.mpr hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hmem).1
    constructor
    · by_contra heven
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
      have h2n : 2 ∣ n := dvd_trans h2d hdvd
      omega
    · intro h3d
      have h3n : 3 ∣ n := dvd_trans (Nat.dvd_of_mod_eq_zero h3d) hdvd
      omega
  rw [H_eq_listH n ds hsort hset]
  have hle := listH_c6_le ds hsort hc6_ds
  have hlt := c6ListBound_lt h1_pos (by omega : ds.length ≤ 16)
  rw [hlen] at hle hlt
  linarith

-- FastOdd / FastC6 checkers & mask lemmas
private def checkOddEntry (p141m : Nat) (n : Nat) (facs : List (Nat × Nat)) : Bool :=
  (n % 2 == 1) && Nat.ble (divCountFacs facs 1) 10 && checkFacs p141m 0 n facs

private def checkC6Entry (p141m : Nat) (n : Nat) (facs : List (Nat × Nat)) : Bool :=
  (n % 2 == 1) && !((n % 3 == 0)) && Nat.ble (divCountFacs facs 1) 16 && checkFacs p141m 0 n facs

private lemma checkOddEntry_sound {n : Nat} {facs : List (Nat × Nat)}
    (h : checkOddEntry primes141Mask n facs = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  rw [checkOddEntry, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨hodd, hdc⟩, hfacs⟩
  obtain ⟨hn_pos, hcard, _⟩ := checkFacs_sound hfacs
  exact H_lt_card_of_odd_le10 hn_pos hodd (by rw [hcard]; exact hdc)

private lemma checkC6Entry_sound {n : Nat} {facs : List (Nat × Nat)}
    (h : checkC6Entry primes141Mask n facs = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  rw [checkC6Entry, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', beq_iff_eq, Nat.ble_eq] at h
  rcases h with ⟨⟨⟨hodd, hmod3⟩, hdc⟩, hfacs⟩
  have hn3 : n % 3 ≠ 0 := by intro heq; rw [heq] at hmod3; simp at hmod3
  obtain ⟨hn_pos, hcard, _⟩ := checkFacs_sound hfacs
  exact H_lt_card_of_c6_le16 hn_pos hodd hn3 (by rw [hcard]; exact hdc)

-- ============================================================================
-- Smooth Entry (lo + hiDivsAux + EarlyBreak) Soundness (3,582 ints)
-- ============================================================================

private def checkLo (n prev : Nat) : List Nat → Bool
  | [] => true
  | d :: ds => Nat.blt prev d && Nat.blt 0 d && Nat.ble (d * d) n && ((n % d) == 0) && checkLo n d ds

private def hiDivsAux (n : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | d :: ds, acc =>
    let q := n / d
    if Nat.blt d q then hiDivsAux n ds (q :: acc) else hiDivsAux n ds acc

private def buildFull (n : Nat) (lo : List Nat) : List Nat :=
  lo ++ hiDivsAux n lo []

private lemma checkLo_sound {n prev : Nat} {lo : List Nat} (h : checkLo n prev lo = true) :
    lo.Pairwise (· < ·) ∧ ∀ d ∈ lo, prev < d ∧ 0 < d ∧ d * d ≤ n ∧ d ∣ n := by
  induction lo generalizing prev with
  | nil => simp
  | cons d ds ih =>
    rw [checkLo, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      Nat.blt_eq, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hprev, hdpos⟩, hsq⟩, hmod⟩, hds⟩
    obtain ⟨hsort, hmem⟩ := ih hds
    refine ⟨List.pairwise_cons.mpr ⟨fun x hx => (hmem x hx).1, hsort⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨hprev, hdpos, hsq, Nat.dvd_of_mod_eq_zero hmod⟩
    · have := hmem x hx'
      exact ⟨by omega, this.2.1, this.2.2.1, this.2.2.2⟩

private def maxOf : List Nat → Nat
  | [] => 0
  | [x] => x
  | _ :: xs => maxOf xs

private lemma le_maxOf (xs : List Nat) (h : xs.Pairwise (· < ·)) : ∀ x ∈ xs, x ≤ maxOf xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil =>
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      simp [maxOf]
    | cons b bs =>
      obtain ⟨ha_lt, hrest⟩ := List.pairwise_cons.mp h
      intro x hx
      have hsub := ih hrest
      rcases List.mem_cons.mp hx with rfl | hx'
      · have hle := hsub b (List.mem_cons_self ..)
        have hab := ha_lt b (List.mem_cons_self ..)
        simp only [maxOf]
        omega
      · simp only [maxOf]
        exact hsub x hx'

private lemma maxOf_mem_sq (n : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x * x ≤ n) :
    maxOf xs * maxOf xs ≤ n := by
  induction xs with
  | nil => simp [maxOf]
  | cons a xs ih =>
    cases xs with
    | nil => simpa [maxOf] using h a (List.mem_cons_self ..)
    | cons b bs =>
      simpa [maxOf] using ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma hiDivsAux_sound {n maxLo : Nat} (lo acc : List Nat)
    (hlo_sort : lo.Pairwise (· < ·))
    (hlo_prop : ∀ d ∈ lo, 0 < d ∧ d * d ≤ n ∧ d ∣ n ∧ d ≤ maxLo)
    (hmax_sq : maxLo * maxLo ≤ n)
    (hacc_sort : acc.Pairwise (· < ·))
    (hacc_prop : ∀ q ∈ acc, 0 < q ∧ q ∣ n ∧ maxLo < q ∧ ∀ d ∈ lo, n / d < q) :
    (hiDivsAux n lo acc).Pairwise (· < ·) ∧
    (∀ q ∈ hiDivsAux n lo acc, 0 < q ∧ q ∣ n ∧ maxLo < q) := by
  induction lo generalizing acc with
  | nil =>
    exact ⟨hacc_sort, fun q hq => let h := hacc_prop q hq; ⟨h.1, h.2.1, h.2.2.1⟩⟩
  | cons d ds ih =>
    obtain ⟨hd_lt_ds, hds_sort⟩ := List.pairwise_cons.mp hlo_sort
    have ⟨hd_pos, hd_sq, hd_dvd, hd_max⟩ := hlo_prop d (List.mem_cons_self ..)
    have hds_prop : ∀ x ∈ ds, 0 < x ∧ x * x ≤ n ∧ x ∣ n ∧ x ≤ maxLo :=
      fun x hx => hlo_prop x (List.mem_cons_of_mem _ hx)
    unfold hiDivsAux
    dsimp only
    by_cases hlt : d < n / d
    · have hblt : Nat.blt d (n / d) = true := Nat.blt_eq.mpr hlt
      rw [if_pos hblt]
      have hnd_eq : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hq_dvd : n / d ∣ n := Nat.div_dvd_of_dvd hd_dvd
      have hq_pos : 0 < n / d := by omega
      have hq_max : maxLo < n / d := by
        by_cases hdeq : d = maxLo
        · rw [← hdeq]; exact hlt
        · have : d < maxLo := lt_of_le_of_ne hd_max hdeq
          have h1 : d * maxLo < maxLo * maxLo := Nat.mul_lt_mul_of_pos_right this (by omega)
          have h2 : d * maxLo < d * (n / d) := lt_of_lt_of_le h1 (by omega)
          exact Nat.lt_of_mul_lt_mul_left h2
      have hq_lt_acc : ∀ x ∈ acc, n / d < x :=
        fun x hx => (hacc_prop x hx).2.2.2 d (List.mem_cons_self ..)
      have hacc_sort' : (n / d :: acc).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨hq_lt_acc, hacc_sort⟩
      have hacc_prop' : ∀ q ∈ n / d :: acc, 0 < q ∧ q ∣ n ∧ maxLo < q ∧ ∀ d' ∈ ds, n / d' < q := by
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · refine ⟨hq_pos, hq_dvd, hq_max, ?_⟩
          intro d' hd'
          have ⟨hd'_pos, _, hd'_dvd, _⟩ := hds_prop d' hd'
          have hd_d' : d < d' := hd_lt_ds d' hd'
          have hd'_eq : d' * (n / d') = n := Nat.mul_div_cancel' hd'_dvd
          have hq'_pos : 0 < n / d' := Nat.div_pos (by nlinarith) hd'_pos
          have h1 : d * (n / d') < d' * (n / d') := Nat.mul_lt_mul_of_pos_right hd_d' hq'_pos
          have h2 : d * (n / d') < d * (n / d) :=
            calc d * (n / d') < d' * (n / d') := h1
              _ = n := hd'_eq
              _ = d * (n / d) := hnd_eq.symm
          exact Nat.lt_of_mul_lt_mul_left h2
        · have hprev := hacc_prop q hq'
          exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, fun d' hd' => hprev.2.2.2 d' (List.mem_cons_of_mem _ hd')⟩
      exact ih (n / d :: acc) hds_sort hds_prop hacc_sort' hacc_prop'
    · have hblt : Nat.blt d (n / d) = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
      rw [if_neg (by rw [hblt]; exact Bool.false_ne_true)]
      exact ih acc hds_sort hds_prop hacc_sort
        (fun q hq => let h := hacc_prop q hq; ⟨h.1, h.2.1, h.2.2.1, fun d' hd' => h.2.2.2 d' (List.mem_cons_of_mem _ hd')⟩)

private def bTagVal : Nat → Nat
  | 0 => 5
  | 1 => 10
  | 2 => 20
  | 3 => 60
  | _ => 20001

private def checkSmoothEntry (p141m n bTag : Nat) (facs : List (Nat × Nat)) (lo : List Nat) : Bool :=
  checkFacs p141m 0 n facs && checkLo n 0 lo &&
    let ds := buildFull n lo
    let dc := divCountFacs facs 1
    let B := bTagVal bTag
    (ds.length == dc) &&
      Nat.blt (pairSumEarlyAux B 10000 ((10000 + B) / (B + 1)) ds 0) (dc * 10000)

private lemma pairSum_lt_card {B n dc : Nat} {lo : List Nat}
    (hds_sort : (buildFull n lo).Pairwise (· < ·))
    (hset : (buildFull n lo).toFinset = n.divisors) (hlen : (buildFull n lo).length = dc)
    (hlt : pairSumEarlyAux B 10000 ((10000 + B) / (B + 1)) (buildFull n lo) 0 < dc * 10000) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  have hcard : n.divisors.card = dc := by
    rw [← hset, List.toFinset_card_of_nodup hds_sort.nodup, hlen]
  have hps := pairSumEarlyAux_sound (B := B) (M := 10000) (by decide) (buildFull n lo) 0 hds_sort
  simp only [Nat.cast_zero, zero_div, zero_add] at hps
  have hq : ((pairSumEarlyAux B 10000 ((10000 + B) / (B + 1)) (buildFull n lo) 0 : Nat) : ℚ) / 10000 < (dc : ℚ) := by
    have hltQ : ((pairSumEarlyAux B 10000 ((10000 + B) / (B + 1)) (buildFull n lo) 0 : Nat) : ℚ) < ((dc * 10000 : Nat) : ℚ) := by
      exact_mod_cast hlt
    push_cast at hltQ ⊢
    linarith
  rw [H_eq_listH n (buildFull n lo) hds_sort hset, hcard]
  linarith

private lemma checkSmoothEntry_sound {n bTag : Nat} {facs : List (Nat × Nat)} {lo : List Nat}
    (h : checkSmoothEntry primes141Mask n bTag facs lo = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  rw [checkSmoothEntry] at h
  dsimp only at h
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  rcases h with ⟨⟨hfacs, hlo⟩, hlen, hb⟩
  obtain ⟨hn_pos, hcard, _⟩ := checkFacs_sound hfacs
  obtain ⟨hlo_sort, hlo_mem⟩ := checkLo_sound hlo
  have hmax_sq : maxOf lo * maxOf lo ≤ n := maxOf_mem_sq n lo (fun d hd => (hlo_mem d hd).2.2.1)
  have hlo_prop : ∀ d ∈ lo, 0 < d ∧ d * d ≤ n ∧ d ∣ n ∧ d ≤ maxOf lo := by
    intro d hd
    have hd_info := hlo_mem d hd
    exact ⟨hd_info.2.1, hd_info.2.2.1, hd_info.2.2.2, le_maxOf lo hlo_sort d hd⟩
  have ⟨hhi_sort, hhi_prop⟩ := hiDivsAux_sound lo [] hlo_sort hlo_prop hmax_sq List.Pairwise.nil (fun _ hx => by simp at hx)
  have hds_sort : (buildFull n lo).Pairwise (· < ·) := by
    unfold buildFull
    apply List.pairwise_append.mpr ⟨hlo_sort, hhi_sort, ?_⟩
    intro d hd q hq
    have h1 := (hlo_prop d hd).2.2.2
    have h2 := (hhi_prop q hq).2.2
    omega
  have hsub : (buildFull n lo).toFinset ⊆ n.divisors := by
    intro x hx
    rw [List.mem_toFinset] at hx
    unfold buildFull at hx
    rw [List.mem_append] at hx
    rw [Nat.mem_divisors]
    rcases hx with hx_lo | hx_hi
    · exact ⟨(hlo_mem x hx_lo).2.2.2, Nat.ne_of_gt hn_pos⟩
    · exact ⟨(hhi_prop x hx_hi).2.1, Nat.ne_of_gt hn_pos⟩
  have hset : (buildFull n lo).toFinset = n.divisors := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [List.toFinset_card_of_nodup hds_sort.nodup, hlen, hcard]
  exact pairSum_lt_card hds_sort hset hlen hb

-- ============================================================================
-- Bitmask Collector (Decouples per-chunk checking from coverage OR mask)
-- ============================================================================

private def setBitsAux {α : Type} (f : α → Nat) : List α → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => setBitsAux f xs (acc ||| (1 <<< f x))

private lemma testBit_setBitsAux {α : Type} (f : α → Nat) (xs : List α) (acc n : Nat) :
    (setBitsAux f xs acc).testBit n = true →
      acc.testBit n = true ∨ ∃ x ∈ xs, f x = n := by
  induction xs generalizing acc with
  | nil => intro h; exact Or.inl h
  | cons x xs ih =>
    intro h
    rcases ih (acc ||| (1 <<< f x)) h with ha | ⟨y, hy, hfy⟩
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at ha
      rcases ha with hacc | ⟨hle, hbit1⟩
      · exact Or.inl hacc
      · rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hbit1
        exact Or.inr ⟨x, List.mem_cons_self .., by omega⟩
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hfy⟩

-- ============================================================================
-- Concrete Verified Datasets & Final Theorem
-- ============================================================================

private def fastOddBlob : Nat :=
  0xa788b8859ce1313511d10d39c1a2da27a206737ac5844a4414e6d691790194da918b10d10b39b4a31223a20a736645ac494414e6a98a189d8829cd3512912510d39a1227a226222733dc58447441ce6758bf88f8829cce5903199c62a629e2067335c564444434e66a91a88394ccf18b12f1033991e31221a2167321c5ac4f440ce63e89290b94c7514f11310d398722a625e20a730c449447c444e6158b08a18819cc291591491033984627a23a2167300c4ec4bc41ce5e98958948859cbc111f4052975e28642252e8c5244d4414e5c890e88b94b8f28b196f231225e20672dd456447c41ce5b88b689d8819cb5d16711110b3967a28625220e72c745644ac414e55f89a90994abd12f12510b395722e241a52a644ec44c444e5388b38928829ca6f18b189294c630623a20a728cc56451c40ce50689788f8869c9fd16b13b103393f629224a20e7276c59444442ce4e38b389e8819c9a113b11d10b3930a28e26a20a725fc4ac45c44ce4b39448c95118310d10b3925a49e2065248c594494414e47e91e882948ad15911310b3915229e25e20a722148a442ca41d8c58898839c83716513d1033906630625e2067209c52445c42ce4128b6906947f517f11d10538fde28e24a20e71f544bc45c444e3e489e8958839c7b915311110d38f4e43e22651d4c5644a4414e3a289288e8889c74113d11710d38e7e2ce27620671cdc62444c41ce3968c58c19472117111710738e2226a60e51c0c54c52440ce3808bf8868859c6f116111110b38db623a80a51b345ac834a35189a88f8859c69915911d10738d2629222621a719bc54c47c41ce32d89e89d8829c64b17113510338c5e28e22e216718ac62460ca30d8b08928829c61918b12b10338c1625222e226717f45fc4bc40ce2f98ac8a18819c5e116513b10338baa2a625620a716d4894434a2c289d8958839c55f14313510538ab62c227a2067155c4bc474434e29b9099039451915314710338a1e3122562067142462c5fca27a89d88b8869c4e913d211289ba2da22e20e7123451c44c434e2408b888f8829c46b13d129107388c625624a2167117453c444434e21989a8978839c41d1831131073881e2ce41a50ffc8ec414a1fe8c48bf943f718b305287be28624a20e70f2454c44c42ce1e18b689a8819c3b312b11f10d3876221a61650e5c53c52440ce1ca8b588b8839c34b16113b1033862250630c245244bc414e1818a788f8839c2f7189305285ca26a22622270b7c62c4a440ce16488f88e8899c2b916520d2855a27642250a6c54c4a4414e13b8b589a8819c27514f12b105384b225e4265091c50c45c42ce11b89d8948839c22513511d10b384163062562067080c5b447c414e0ff8bf8898839c1fb189129103383a62a623a20e7074453c51c40ce0dd8c5905941b312b1171113835aa0e3069c4a449442ce0978a38978829c12d153143103382562b22222167040c8ac80ca0808c18bf940fd16b11f105381922ce22e20e7031c62482ca0608a18898869c0a518b1111073813a25223e21a7022c53c44c42ce03f8ac8928829c05111f2172801e2c241a500245c4474414e0008bf8958819bfff16713510337ff230660a4ffdc87c4449fe88c48888839bfaf15913d10337f3e2ca22e20e6fe144ac474434dfa98a78948829bf4312511711337e5227a26a20a6fc945c443442cdf8f8a48888869bf0527f17e0225e60e4fbe460c4a440cdf788b289a8819bebb14f11d10737d4a25222e2226fa7c4bc47c42cdf4d92488193e7318b11710537ce243a2264f9ac59c47c414df2e89a8958839be5117112f10337c7a29e2862066f81c5fcc149f018c190593deb13511710d37bce29223e20e6f7845b4474414dede89e8928839bdb718911710537b162b22762066f62450c4bc414dec08c58b893d5b14912b10537a9e28e22221a6f52c59447c414de9389d89a8829bd1360517a122fe2522066f41458445c41cde808c18888839bce516d10d10b379c629228e2066f2f44ac84c9e518a98888859bca116b11d105379363122e24f1e48bc41c9e3389488e8869bc6113d11710b3789231624a2066f1145844d440cde1f8a388f8839bc2f30d107278262da25e2066f0245fc82c9e038a98928829bbfb11d217277da26a4224ef545ac43442cdde288f88e8889bbb313b1251073776228e25620a6ee8452444c42cddcc89a8948839bb6b189125103376ce2a627a2066ed544bc44c444dda68c58b693b2f2292032763248e2064ec4c5fc44441cdd848b58978819baef13d11310d375b630622e20a6eb6489442c9d698ac90693ac116111f105375762e222620e6ead44bc47442cdd488a48948829ba7516711d105374ae3122da4e9544ec45c42cdd2789288f8869ba3f18b16b2743228e2262166e7dc52447441cdcf18a18888869b9d7183171273a62524264e74453c44442cdcda8959839399d311103273262ce21a2166e62454c4ec40cdcb18a48a18819b95112b11f10b3728e3122d64e50c594474414dc9aa058b93114f1251053722e2fe22e20a6e4345c44ac40cdc7889d8898869b8ed147129105371b630624a2066e33450c47c41cdc658b38978819b8bb16d1131073714224a22e2226e20c53c4f440cdc3c8b28868859b86b14711d1073709a28625620a6e11445d0149c138bf8b89380f13d12f10536ffe2b222e20e6dfe462c59c9bf690e888937d918316d26f8e28e2862066defc5944bc40cdbd08b58898839b79721120726ea22b226a2066dd1c4bc4ac41cdba18b89829372d18916726e3e2fe24a2066dc44584474414db78894983936ef16d12b10336dda25e22e21a6db948d44149b6e8c58b2936d715320d26d963062d64db0450c44c42cdb598a789d8819b69f12911f10b36d3a24a23a21a6d9f45c44a440cdb258958898889b64116110d10b36c5e27625e20a6d8a45fc5b49b098c48b29360d16b12b10336bd62b223e20a6d78c50c4a4414dad389a8928839b59f12b11d10b36b2a2ce22620e6d60c5844bc40cdab68b89059356914911110b36aa62da60a4d4e450c47441cda908bf8b59351512f21126a1e23e22e2266d3ac524494414da608c18b3934b512f129107369623162c24d2ac4f4444434da549218819349b1711111073690e2ca22620e6d1e44d445c42cda308b68948819b45f16b3052687e2a622e20e6d0cc5244f440cda178929099342d14f20d2684e3122c24cfa459c4ac40cd9f38a38888859b3dd1291131113677627a23e20e6ced460c59499d790b902933a918b1131053672a2a626a2066ce345b482c99c28b58948819b3691471251053669e27a25620a6ccec4d444c434d9918bf8b39331912911d10b3662e27622221a6cbbc5944ac40cd9728c48898829b2d71711171053658628e27a2066cb045b444441cd9558b59059329322b1072651e31623e2066c9fc5244ec40cd93c8ac88e8829b269161113107364ca2ce60a4c92c54c47c414d92089588b8869b23917f1652643627623e20e6c80c9c458f089e8898859b1cd18911f1033638a2d622220e6c6f456443442cd8db8a788b8839b1af1831612634624a60e4c64c4ec4ac414d8c688e88b8899b181167129103362fa31621a20e6c5a4594c1498a889288f8859b14914713b1033622e29e26a2066c4445644bc40cd8828b88928819b0ff16d117105361ee2862222166c3c45844ac40cd87089e8948829b0d921f10d2619a31221a20e6c2cc59c82c985789a8978829b0a71831131053613a2564224c22c5944a440cd8438a18928829b06b13d11d107360be3162b24c14c4ac4a441cd81a8a49069303113b11310b3605644a4064c0845fc584980f8b88b69301d16b1171053602228627a2066bf944a445c434d7f18b38888839afe114f11f10535faa2ca4164bef462456497d08c188f8819af9712f12510735f1a62e2be1c584c1497ae88f88b8889af5916d12510335e8627625220a6bcfc62c47440cd79e8b88b592f3b17f11310535e422a623a20a6bc0c59444441cd779a0388292ee514720d25dbe27623a20e6bb2449444c444d7578b08948819ae9b18310d10735d2231223a2066ba3c4bc45c42cd7399368ae6916b12510335cca22680a4b98c54c43442cd72e8a189d8819ae5312921125c922ce22e20a6b91456444c41cd71e8c58888829ae2717f11f10335c4624a23a2166b86c8a441c96fb8a488b8839ade916120b25bb226a22221a6b70454c4bc40cd6db88f88e8869ada716d16b25b1e3062b24b62c624444414d6be8b88b392d7716511710535abe25e22621a6b5645244d440cd6ab8bf8868839ad2516111110735a2e3162a64b4444d447c41cd6768ac8958819acd914f11d1053597e4d62b2e459c49440cd6548a388b8839aca71711652592a27a2222166b23c60c47440cd64289a8958829ac83189153258d623a22e2226b12c50c834961d8a488f8829ac3317f1592584e29e21a2166b08451c4d440cd60c89e8928829ac1518b403257f62da2ce4af6c59449440cd5e588f90992bb723d103257362c222e20a6ae4c53c4bc40cd5c18958928839ab81183111105356fe2b260a4add462500c95ac89a8898859ab4512511710d3566e2fe23a2066aca48bc41495928a98898839ab1f13b11110b356322d62ce4ac345b459495808a388f8829aafd30d105255d231629e4ab945c458495688ac8948819aac321d10d2556a27624a20a6aa8c4ac45c42cd53f8c18a992a79135129105354e231229e4a91c5ac594951b89e89d8819aa2d17f1111053545628622e20e6a88c56482c95088b08928819aa0f13511d1073540e2e222620a6a7bc54c4ac40cd4e98c58858839a9cf1252112538a28626a2066a67447cc1c94c4888a029298112b11310d352fa25224a20e6a5ec60d00c94b99338a971159111107352be29223a20a6a5645b458494a690f8859294b18910b1073526a2fe2a64a4b45c447c40cd4868a78898839a90b11d213251ca4762064a32c52443442cd4638b38b2928a312f11110d3512628623e20a6a2445ac58494458a99829288712911710b3510a2da22620a6a1cc60c53c943689e9069284514711d1053506e29225e2066a0d45fd00c94178b88868839a82b15911710534ff62a625220669f8499453ec89788f8839a7d714f12b10334f9e2d622620a69ed451c43442cd3d48c58a4927a316d11f10334f3225222621a69e3c4bc4ac414d3bc8c18858839a76717115924e9242e22649d0c54c82c939d8bf8a79273111f11311134e3a28e25e20669c6c62452493888b38b09270713b20d24de62d623e20669b7c474c1c936d8b68868839a6bf13511110b34d6e23e23a21669a8456449440cd34b8a98888839a69514f30524d2631628e49a345c447440cd3338978898859a65f13d11710734cba26a24a20a6993459458493228b38898829a63917f10b10734c662d621a20e6982462451c92ff8a78948819a5f514311d10534be629222620e697b45b456492f289e89a8819a5e312f12910534b462e222220a6961459444c414d2bd8c588b8819a57722510724ade28621a216695b459c47c40cd2b58c18a49255b14f20b24aae2a622e20a695244bc47441cd2a28b58ac9253312b11110d34a3e27622e20e6946c5b447440cd28589e88f8829a4ef189117103349da28625e2066939c51c44c41cd2718a48958819a4c92611498229e22220e692e459447c40cd25889d89a8819a4a5171153249462ce21a20e6927447444c444d24b89288b8859a49112b11f107348e661620e4919462c50c92308b588e8819a45d183147248aa2fe292490dc47c45c434d21a8b68888829a43121d10b2484645620a4907458444c414d1ff8a98928819a3fd16510d107347ce31228648f6c59c56491e78a38958819a3c71714032478227623e20a68ee449444c434d1d98a4982923a516b1111053470e29e22e20a68df44a4444434d1b28b68a9923571831171033469e31621a20a68d2c84c81491a08b088f8819a33d17f1472467242e22248c84594564918e8958898859a31b149129103346262ce23a20668c0447c844917f89a906922fd17114f245be28622620e68b3c624434414d16489488f8839a2c116b1532456228e60a48aac4f4474414d1468a49059228116d403244fa2c221a20e689ec4ac4a4414d1378978888859a25516511d103344a63062864892453c49440cd1208bf88b8819a23b1671111053446628e252206688744ac47441cd10c89e8868859a21317110b107343fa25e24a20a687dc52444441cd0f788e88b8869a1df16b403243b643e4064872450c4ac40cd0e18b08ac921b916d14f2434627a25e2066866451c82c90c78b28888829a18912911310b342f227623a20a685ac59c54c90b289a88b8839a15518310d105342862fe286484f462c4f4908f8ac8898829a10716b14f2420a28e22220e6840458447440cd07b89d8868859a0f5235103241d645220a4835452445c414d0658b68858839a0c91651532417e23a422482f450cc14905b8c489e920a51674032412e25223a20e6820c4ec4bc40cd03f88b9099206f20d207240b22b223e206681545fc434414d01f8b88a4920391611111053406a286252206680c45ac42c41cd01789a88f8829a01718b13b240122ca80647fd4494444434cff88a388b88299fe516714f23f9221a80a47ef44f444c41ccfd88a190591fab14912510333f4e2b221a20e67e8c6244ec8fc98b08a991f7312b11110b33ed224a23e20e67d745c451c8fab8c189e91f3716514f23e5628622220e67c945b45248f8a89589288299f1312f20d23e0e2ce21620e67bec62c44c40ccf7992c89ef111730723da22a622620a67b3451c49440ccf6489e89588199ebd16140323d6227622620e67a9c47c45c42ccf518b58a491e8318911310333d022e222e206679d459442c41ccf308bf89e91e4315911d10333c7e2da28e478ec49444c42ccf1a8c189d91e3115311f10333c4e28622e20a678644d4474414cf0289488888599df316114f23bde23e22621a677a462c42c414ceee89e98291dc913b12b10333b762d628e476b44a4494414ced089a88688599d9b17114323b2643a406476444bc45c41ccec78ac88888299d8d15310d10733b0231221620a675bc5b445c40cceb08b38a491d5f12511d10733aae29e22620a675444f44a440ccea78bf89d91d4513512f10333a622c221620e674b460c44c40cce958a189288199d0d11711311133a0a2b22a64736c5ac45c40cce6b89e90591cd513b3052399e2ca2924733462c4d48e638a788f88199cb317110d1053396223a22e216672a459c51c8e488b68a191c8712f11f105338ea25641a4718c6244d48e2e89e88888399c5b13b129103338b22fe2262066711c8448148e1c8a988e88199c351594032385230621620a6709501c40c8e118a788688399c15165147238062d62864700447444c434cdfd89d90591be31671171033378631622220666ec45b4434414cdd68b08a491ba91531111053371e26a22620e66e2456453c8dbb89d88888399b6d13d117105336ce31222220666d2c5fc42c414cda48b288b88199b3916b10d1053365630626a46c7c52444c414cd8b89490691b1112b1171073361624a22221666c1c59c50c8d7a8b889e91aed253135d22c228e46b9c85c4348d6e885a0291adb14f11d103335b262626b2c56442c41ccd6288f88888699ac32251052357a26a25620666ad44bc474414cd4f8c590391a9b14911f1033350a27622e20a66a044f449440ccd398b28a191a6f147113105334b22fe26a4692c87c41c8d238a9a0191a4312f10d10b3348229e22220a668ec62481c8d1c8b388688299a271611171033344a306222206668645c44ec8d0589588f88299a0930b105233fe2da27a467e445c8448cfb8a4886883999f322f103233c626a60a4678451c47c40ccce589488b883999c930d1032337e2ca21a20a6669600c4cd08a98a79199d13b1251033332a31625e466145ac4f48cbf89a89488199977113307232ea2c22864658c5645248cb088f8898859994f17f1111033329a28e21a20e664f45c444c40ccc948c48979192716d13b2323e30640e4644c4d482c8c8688e8888869990914f403231fe2a621620e663dc50c44c414cc6e89488f882998d314911d1033319e2b228e462bc5ac4ec8c5489a888883998a316110d1053314223e23a20e6625459c4f48c458929069186d12f113107330d649e261844ac474414cc2d8a188f8819985717f2072309e2e221620a6611c5b444c40ccc228a48888829983d14711d103330422ca27a4604460c4bc8c068958868859980515911710332ffa42622245fe45ac44c40ccbe98a1886883997d113511710532f9e29e21620e65f0c59c4ec8bde897895881997af11d11310b32f5a2a629245eac51c444414cbc98b68858829976b17113522eca31625645d645fc4bc8ba88ac8a19174b16513b22e8e24a22e20e65d144a4474414cb9c9059039172916113d22e3a29280645c6454c51c8b828c48959170321d10722dfe2d621620a65bf44d449440ccb7d897982916f316711310332dde25221a21665b9c444c1c8b638a188e881996c521710b22d7623e22221665a944f444c414cb518ac8868829969912f12910332d2a2da26a45a4453c5248b438b88888819968316511310332cfa28e806459dc49447c414cb338a988b8819965f16113b22cb625622620e6595c62c4a48b218a18888829963f12f20b22c6e22e22621a658c44f447c40ccb148b589a9162716710b10532c423062564580452442c41ccafa8c4894915f114f14722bd227622620a657944bc44441ccaec8a98a1915b916d11110332b6e2ca21620a656cc4f443441ccad7915881915ab17120722b422c22262066566444c8448ab989d88f8819956f14710b10732ab62fe2564555459c4d48aa98b58888819955112911310732a9a29e22e2066552c5644f48a9a8a1a019153311d11110b32a5e31621a206654b44bc45c414ca8e8a98868829951312b305229fe306252453ec4ec43441cca7c89288e882994f5165135229d231221a2066537c5b481c8a6e8b0885882994d7249129a22e225e452fc4f447440cca5d8a78a1914ad12510d10b32956256252206652a459c44440cca428ac89d9148316b207228f623e41a451dc4bc49440cca308bf8949145712b20b228a627a22220a6510452451c8a1f8a1885883994271651111033283e31624a4505c5844d48a0a8a78868829940f13b11d1033281a25260a450145b44bc8a01895888883993fd18310d103327ea22e22221a64f6c56444c40cc9e88c4892913cd15313d2278e2ce40e44edc8a440c89d9923893b1425

private def fastC6Blob : Nat :=
  0x978889029ce0712510b20739bce42621620a7363c4f4434814e6b88b88839029cd3f11f10d20739a4625621a20e20a931b451c42c814e62288b9058839cc191291132053982622e41a20a72fac53c81c414e5cd88e889883882a4b5513b10d205395ce22e22240e72b5c5b441c814e541889886885883a4a4b10b3071053936242221a20a7258447c82c414e4a18b58839029c92512910d107105491be42e20e20a7214c47443481ce41488f888883882a480d14310b20538ff225622240a71d8c4bc42c41c41523578b38839029c66914920710538bba21a21660a7174c47c45c814e2d0889888885882a456516510720538a1624a22640a7129c47482c414e2448948889029c411147207105387e623a22220e20a90d9c4d4434814e1a4888886885883a42791611072053849e24a21a20e20a9070c4f442c814e0c388f8859039c14511d1172053824622620e60a703c44ac42c41c415205588b886885882a403d1432071053803e27621640a6fd8444c82c41cdf6e8899068829beb721110b10537c2e22622240e6f74c4a442c41c4151ed48928889029bd6d11d10b20737a1e2b220e40a6f35c45c44c41c4151ddf8978869029bbab20b3052762a27a40e20a6e98444441cc14dd0d88f8899029b98511710d2073727626a21640a6e3bc54c41c814dc5e89d9038829b87711120b1073707e22241a20a6e07449442c41c4151bd288f886883882a371912b10d20536d2e22e41620a6d96c53c41c814db0088e8899029b5cf11711110710546aea22621a21620a8d4444a4434814da0688e886883882a338b11f111205366ee41a21620e6cb544d481c414d95c8978859029b27d149107205363ce42620e20a6c56c51c41c814d84488b8859039b06d11d1112053604a22221a21620a8bdec44c43481cd7a38928869029aef911f10b10710545d3e25621640a6b8c450c41c814d6e68979038829acfb11320b105359ce21a20e60a6b1bc44c44441c41516148948859029ac0b11d10b1071054573a21a41620e6ac0c45c44c814d5568888869039aa4d13d1072053536625640e20a6a49c45c43441c415147089d8839029a85511120b1053505a22621640e6a00449442c814d3df9088838829a78311f10d20534eb625240e20a69cf445c444814d3178858839829a59911d10d205349a241a21620a6913c4d441c814d21d8888859039a3cb125207105346d222e21620e20a88a5c44c43441c41510e29839029217f11f10b2053429a25e20e40a6808444c444814cfc588e88590299f2710d20b10533d7222221a20e20a878dc47c81c414ced589588390299d6511710d20533a6622621620e20a8724c4a441c814ce0388e90388299bc110d10b207336be22221620e20a8664449441c814cca588b885902998b511310d2053303e40e60a45fb483441c414cb8d88b9038829960311110d20532b2a23e20e40a654c444c42c814ca3488e883902993d3095

private def fastOddData : List (Nat × List (Nat × Nat)) :=
  unpackFacs fastOddBlob

private def fastC6Data : List (Nat × List (Nat × Nat)) :=
  unpackFacs fastC6Blob

private lemma fastOdd_ok :
    (fastOddData.all (fun e => checkOddEntry primes141Mask e.1 e.2)) = true := by decide +kernel

private lemma fastC6_ok :
    (fastC6Data.all (fun e => checkC6Entry primes141Mask e.1 e.2)) = true := by decide +kernel

private def fastOddMask : Nat := setBitsAux Prod.fst fastOddData 0

private def fastC6Mask : Nat := setBitsAux Prod.fst fastC6Data 0

private lemma fastOddMask_sound {n : Nat} (hbit : fastOddMask.testBit n = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  unfold fastOddMask at hbit
  rcases testBit_setBitsAux Prod.fst fastOddData 0 n hbit with h0 | ⟨e, he, rfl⟩
  · simp at h0
  · exact checkOddEntry_sound (List.all_eq_true.mp fastOdd_ok e he)

private lemma fastC6Mask_sound {n : Nat} (hbit : fastC6Mask.testBit n = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  unfold fastC6Mask at hbit
  rcases testBit_setBitsAux Prod.fst fastC6Data 0 n hbit with h0 | ⟨e, he, rfl⟩
  · simp at h0
  · exact checkC6Entry_sound (List.all_eq_true.mp fastC6_ok e he)

private def g0Blob : Nat :=
  0x6c3624120c060402205c4c0c408c97d63d3219140a050402011227a40a40464bea180c08060403020181008a17f103402345f4118e8a88c7874543c38281c18140c0804808e8838828818812b2f949c684e4834241a18120c080604023883480c808d17c44c402826201413100a08050402011c22620ac0468be01f188f8e07038201008911f207202325ef12cb46c643c24140c044902a81912f768a845c5842302e2c1816100c080604024045c42c40cc09197b83315110703010c42220e20660bdaa5149282010086129125202325ed0f078503c30281814100c080460b2882881901222f5888442208040218564444808c97a4373219160b0a0502011241640a20464bd1241f9c1b181512100e0d8c0a89080706048403830201810098107303502365e81049c7c3c34140c04408f886882881a12f3a726a4c260c060402204d444c40c4090979a3d210b0903010c27a21640660bcb9d1a0e8d0806840201008a11d10d402325e410cb478483c282418140c080460a1882901881222f1c582c160804021862442c808c978c3129150703010c25240e20660bc5970b810084183117102305e2918ac8c705038281c141008046095883882901222f08766644220c060402204ec44440c40909782402f2010080402011025ee0444bc01f0f81008416111f102305df93508a89c8468585438342c1c180c080480868858838818812b2eec984c260804021853c44c808c9774451d170903010c23a22e40660bb9a59e1918140f0c8c0a080786050403028201810094305103402365dc128d8946c4824180c08045092a018811a2ed470381c100e080402205ac41cc08c9768492902010829225220460bb11f9c96918a898784838281808c113107105203445d8510b088805844402c201008046088885a811a2ec082685c342e281a140a0804023045c4344148091175c3d310e0702010c27a40e20460bad24120c0906048403020181008c153203302345d60e874080420b388e881182eac664e36221a12060220444434c0cc974f472a1c150e0c0706040302011828e20e20640488ba6201f18100f8c08060403020181008e11f103602345d0118c88c88644438281c1408046088883902881222e7c84786e6c5a5848423c362c28241e181614120c0a080604026042c414c0c8092173438351c100e08070402011426a20e80468b982297158b830181008812b117103102425cb930e4d09c9868604c34302018100c08048089886881981232e5096321e0a06021853c81440cc17253f2f2a15120e0907060302011825e20e40620488b91251412900a080504028201008c125105502345c8110e8cc8874443018100c0804608e888881901222e38906052483024201812100c080604023c4a480d008d97103b3219140a050402011227640a40464b8621960b05840201008814310b302325c20b43c24140c0430c1882901982e0e7c4c3e26140a04022047c44c41440909702402e201710080402011222f00444b801b0d8904830181008816d303102325bf918f0e0c4a8a08c78706054503c383028201c1814100c0804c103882881981242df068341a080402185c4434808c96f44221160b06030201102b221620620484b7922998b888782818088117111105103425ba4fc7c6c54241c0c04408f883981992dc6743a040210594474408c16e23d302018100c0806040302011827a206a0468b702616130e0b098705838201008c11310b107202445b712d04c8b49c786864483c34282418140c08049086902901881232db48856442210080402204ac444c08c96d84a2502010829e24a20460b6b170b81008417f117102305b48ec842c240c04309d885901982da29250282014100a08040228524415008d16d02a150e07060302011031620e20620484b67241b120d8c0906048403020181008e603302245b20dcd4582c28140804409a885882881212d8c7c5e3e080402184bc47c808c96c4403834201c1a100e0d08070402011c21a20ec0468b602394810084147129102305af8f078503c30281814100c080460b0882881901222d7872664c44262422120c0604023044c44480c409116b646230e0a07050201102a620e20a20484b59211816108c0b0806058403020181008f20b103402365ac0b4ac6c3c24140c044095882981992d5a7464503a322814100a08040230474814c08d16a8453f2e2a241c1715120e0c090706040302012422e20e4064048cb521d98870381008613b207102305a591088504428141008044908882901192d286c3624120c060402205acc0c408c96924c261310080402011042680444b48259b91908c8a8785838281808c10b107205103445a3d28d09c9468343018100c08046092886881901222d1870381c100e0804022059c41cc08c96883e1f060302010c43e20620464b43160b058201008618310b202325a110cac080420a1895881182d04908078605a5048403c302824201e181412100c0a080604026041480dc08e16802a150e07060302011031220e20620484b3d19170c8b85028100881173051023259d88868443408043088906881182ce48474423a2c2416120c0604023047442c80c4091166e4629231c140e0a07050402011825220e20a40488b361e9781008413d12f102305998fcc49c5434241c0c044886903901992cca6c6a48362418120c08060402304d4c0c808d165c4137342c281a16140d0b0a08050402012021a21620a6048cb2c1687848281808617f10520330594d10e0ccc0a88870605444403830201c18100c0804a088883881a01232ca07c5c3e2e100804022047c45cc08c96484b3c3932261e1914130f0c0a0605040302012422640a2064048cb2225128b07058381008812510b1071024259090080402010080438acb01112c80924e341a0c0604022052443440c4090963e482418120c090806040302011829e40660468b1c1d188e8e07038201008911d2072023258d11ca0504028201410080450a3882a011a2c60845856422c18160c08060402304ac42c40c8091162c463f362d2a231e1b15120f0e0a090706050302012820e20a8062048cb131a0d068201008616d10d202325890ecc0806040302018100c0804609d881a811a2c40664a221206021849444480cc161d452e2917060302011025222e20620484b0d1c0e07040382010088165107302325861049c743c34140c04408e886882881a12c2e6432140a0402185c4814408c96124422110402010c2a622240464b061c908d89858481808811310b30332582cf87c6838341c0804408f886883881212c14785e503c30281e1814100c0a08060402404bc41440cc0919608402c2016100b080402011421720444b0021950e0a87060383020181008c1431071032024457f0e874080420b088e881182bf4965a321e120a06022101480c895f94a262513080402011024a22660464afc1a8100832351022057c920d8d0c09c906c686048403430242018100c0804a086981a011b2be07a5c2e080402184f445c808c95ec42373322211e16110f0b0a06050302012022221620a206204acaf51f8a848381808615910720330579d18e0c8a08c80706450403828201c141008049083902a811b2bc08256341a140a0402204ac434414409095d6451b170903010c22ea0640aea960b058201008617f10b202325750e4c4a898544c381c180c08046089903881881222ba47c785a483e3c28241e1814120c0a080604024847c41480c809195cc27210d0b03010c41a21620660ae4a2149108840201008812911130232572100e8c080746040302018100c0804708e881b011a2b805c2e2c1604021845c82c408c95be3523150f070503011026a20e20a20684ade9a0d068201008616b10d2023256f0d86c4824180c080440b3981881192b74502814100a0804022062c414c08c95b84a32251e190f0a06050302011824a40a20620488ad7249309820100861491132023256b0ecbc0804209d897881182b5490847e705854484238302c2a241c181612100e0c080604026042c41c80cc09215a847271a0d060302011028e21a20620484ad116948d87848281808812910530332567d188c38281c14080440a7883882881212b348a78605c503c302e28201e1814100c0a080604025045c41440d009195903e1f0201082b223e20460ac71a9a0d06840201008813510d302325620e898744c28140804408e889882881212b0c886c66484436242218120c080604023c44500c808d9584402b20100804020110256e0444ac0150a870383018100881831071031024255f8dcc8b06458502c281410080460859829011a2af85e4e1a120602184bc43480cc157b432902010828625220460abb1e968f0907850483028181008c13d1052031024455c8e0c4704038201c1008045183a01122ae07e3a362a120e06022047441cc0cc956928140a08050402011031220a60464ab421108b05830181008815310b10310242559928941008042912901102ac892321e0a06021852481440cc95632e2217110e0702011022e22220e20484ab1241c981312100c0989080604840302018100921132035023655811904f0d0a89c8c78706854503c383430281c1814100c0804c0868838828819012c2aa87c583e2c2016100804022847c42d008c9550361b120906030201102ca60620464aa71d178e8201008612f11d202325530c8642814080430b6902881192a946e5a421e16120a06022482c41480cc954544402822201411100a08050402011c22220ac0468aa018928a838180861252071033054fc9868584c342c08044089886885881212a7470381c100e0804022058441cc08c95383b2e170402010c27622e40464a9a180c08060403020181008a1711034023454c0fcaca8544838241c180c08046095883901881222a5472261e0a06021884c41440cc1527422c2921160c0b06040302011825221620640488a921a100d0806840201008920d502225480d4cc8844180c0804409a888881881212a3c924a040210524494408c151a483c36322d28241e1b191814120f0c0a09080605040302013040a60660470a8c23930982010086147113202325450f8e87c74180c0804408f88e881881212a248c6e62462c1c16140e0a04023042c81c4144091150e452e271a17120d09060302011822e21a40620488a83201c1815100e0c0a880706040383020181009210710380236540110884410080430a78889011929f87a582c1610080402204f442cc08c94f8432814100a08050402011428620a80468a781c979309830181008812f1131031024253b8d0683410080430b38869011929d87e665a462a221e120e0a06023044441c41480d114eb32190a0502010c2d640a20464a73211b108d8b090584830181008c10b503102345388f078503c30281814100c080460ac8828819012229b8745c3a2e100804022047445cc08c94d82a150e0706030201102fe20e20620484a6b1f158f8201008612b11f20232535104a468342814080440948868828812129a490604a483024201812100c080604023c49480d008d94d047190f0503010c28e40a20660a66960b058201008630b20222533118e0a0988c70504c3828201c1410080480898838829812329908a422e2a160e06022045c42c41c40d094c1402010080402010e2a6c0444a601d968f0907850483028181008c13b1052031024452f910d0cc9c8868604434302018100c08048088886881981232970723e261206021847c44c80cc14b5353219140a050402011226a40a40464a5a1f9b1895120e0d8a89070604838302018100922073032023652b0b85c28140804310b8828811929544c2604021062c44c408c14a2423c37302c2821201e181614100f0c0b0a080605040302013021620a206a0490a501d0e8d07068381008811d10d107102425278f8887c4428140804408f88888288121292c825a4e361e1a120a06022843441500cc9491382f1c100e08070402011425e20e80468a4824120c0906048403020181008c1492033023452211c94080420a389288118290c68341a08040218594434808c948446322a231e19150f0e0a0706050302012020e60a2062048ca41201490080402010088129702225200d4842c240c04309a8859019828fe7a560402104f44ac408c147e45392e2617130c06040302011822e22620640488a3e140a050402820100881831053023251e0d86c4824180c080440b09818811928ec885844382c221c160e0804023044442c41c809114743018100c080604030201142da20680468a381f8a84838180861531072033051b50c9c6834180c080440a18868818812128d478745a483c3a28241e1814120c0a080604024847441480c809194644221160b060302011029e21620620484a2f1f1c150f8e0c0a8706040383020181009011f107103302465160984c080420c48898811828ac66442422120c0604022484480c408d1452413432281a1914100d0a08050402011e21a40a80468a28170b810084171117102305138d4c4381c0804309a90388118289476582c1610080402204ec42cc08c9448392715130d0703011022621a20e20684a21a4201b1812100d8c090806048403020181009240360226510118948c705038281c1410080460928838829012228788a5a322e1e120a06022445c81480cc9437372f160b0a0502011025e21620a20484a19221311098888040201008a1131114023450c0fca8a4544838241c180c0804609488390188122285c743a040210564474408c142a3c2b281e18140f0c0a080605040302012025620a2066048ca141c17100e0b880704038201008c117107502345080c8642814080430b390288119283c8468584e4842342c241a1816120c080604024843442c80c8091941c3e1f0201082a623e20460a0d18918a878382818088307105103325064c06040302018100c080450b5881a011a2820726c5a4c3c3626241e14120c0a0604024044c414c0c4091940a3d2a1c150e0c0706040302011827a20e20640488a022014100a080504028201008b105a02245000dc847c3c2c140c04408f885882881a127f68e4830241812100c080604023051c80cc08d13f846230e0a070502011029220e20a204849fb2297128b8301810088125117103102424fc8e8b07458402c20100804508e885a011927e07e362a120e06021c41d80c893ef443c3332221e1914110f0c0a0605040302012422240a2064048c9f61c1a188e0d070684038201008c10d207302344fa10c984c10080430a18899011927c86a6040302018100c08060402304d440d408d13e02d0f090503010c2e220a406609ee9f148f8201008612911f202324f7108a8845854382c1c180c080461058838818812227b4502814100a080402205fc414c08c93d8362f241b120c0906040302011825e606404689ea1d9581008413b12b102304f49049c78683c342818140c0804610688288188122279c6e5c582e2c2816140a0804023045c42c414809113c4402010080402010e29ec04449e013098703810086213107102304ef8c8642814080430b290288119277466423622161206022044442cc0cc93b93a1d060302010c43a206204649db1a0d068201008616110d202324ed12b

private def g0Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g0Blob

private lemma g0_ok :
    (g0Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g1Blob : Nat :=
  0x7a760402104f44ec408c1c1e4221160b06030201102da21620620484e0d1f1d0f8e840201008811f11d302327060ccbc44240c04309788890198382e7e726c544c362a26241c120e0c0604024044c41cc0c40919c0e4a250201082c224a20460e0527229a17138d0c0b86860403020181009011710d10330246702100e080704038201c1008045883d011238009a423e2a160e06022047c42c41c40d09bf9352d1b0f090503011026a20a60664df9a4988703810086149207102306fc904dcc8686458342c2814080460868859028812237dc985e4c2610080402204bc44cc08c9be85446443c332a23221e1c1514110f0e0c0a070605040302013022220e20a206404b0df2299581008415312b102306f88f49c34240c04309e8869019837c2a474523a0c060402204a447440c40909bde3e2e1f170a0502011023e22e20a20484ded28a4211b1612108d8c0b090605848403020181009410b403302366f612ce4644c3c140c0440899828819937aa68341a08040218624434808c9bd4502814100a0805040201142b220a80468de81f8a8483818086171107203306f3ce07038201c10080440bf8839811937909e5a3c241e14120c0a0604023053c41480c40911bc626221613110b02011022622221620484de125201812900c08060403020181008e125103602346f010cd4080420a189a88118377c8e643228140a0804022451c814808c9bbc4e2a271a150e0d07060302011841a20e20620488ddd1b959087858281808812b10b105103426edd34b8b0705c58382c1c100804608b8858839012237587876503c30281e1814100c0a08060402404ec41440cc0919ba83d3a1d0402010c27a23a40464dd21b0d89048301810088183303102326e8910d0888068444034201008046088886a811a37408c461c140e0a04022059441c41440909b9e4c3e39261f130c06040302011823e22620640488dce21108b05830181008816b10b103102426e595120fce0c4c0a8907060544840383024201c18100c0804b903901a011b3720a45652080402184ac4a4808c9b8c4b322f1e190f0a06050302011825e40a20620488dc5288e8d8481808611d503206e1d4100dcb0a0805850402c2820141008048085882b811b37008a665c442e2422120c0604023045c44480c40911b7e4323150f070503011028620e20a20684dbda51312898502810088125113105102426dd91c842c240c0430a38859019836ea9c82786c685a4e483c363428241e1a1814120c0a0806040260434414c0c80919b6c3a1d160b02010c23a41620460db51c948984818086129113203306d8d24c0806040302018100c080460a4881a811a36c07c3e0402105c447c408c1b5e4422110402010c2ce22240464dae231c1914118e0c8a070504038282010090107305302366d6108d4b08458302c18100c0804609a8858819012236a87e4a362a120e06022049441cc0cc9b514c2e26171310080402011422e22680464da824120c0906048403020181008c161203302346d210080402010080438b6b01113680965a3e321e120a06022447c81480cc9b3f532a1c150e0c070604030201182a620e20640488d9e291491088502810088129111105102426ce90cd068342010080440a1886981193670a26c563624120c060402284ad00c408d1b363b02010647620440d99281e1d18140f0e8c0a08078605040302820181009411d105103402466cc11cc4381c080430a390388118365c945e4a080402184bc494808c9b2c3d392613060302011027a22620620484d9527960b05840201008814f10b302326ca0c8642814080430c590288119364c7c70403e38201c100e0804023047c41d408d1b204e271a0d06030201102b221a20620484d8f2219910c08860403020181008c211103302346c61351908fcdcb4a88c84785854483c382c28241c18140c0804c0858838829018812b362498684c3834261c1a0e0804023044c43441c80911b044840363024201b1812100c09080604030201246070044cd8018978a8381808612f207103306bf4ec9c34240c04309d8869019835ee74443a221c0e04022047444441c40909af64b453c322e1e1917140f0c0a0605040302012422e40a2064048cd7a1c90898581808611320b103306bc504d4683428140804409a8868828812135d4a470545238302a1c18100e0c08060402404a441c40cc0919ae851332d1b110f090503011422220a80664d72a51f128f830181008812511f103102426b8940aca08050402820141008046095882a811a35c088442208040218594444808c9ad43f15090703010c2da20e40660d69a7211a181613908d0c0b080686058403020181009410d10b103402466b4124bc080420a489788118359c8c624638281c140e0a08040230c1c414808d1acc361b120906030201102fe60620464d65190c8502810086189205102326b090080402010080438b5b0111358076743a080402184ec474808c9abc4c483c392d2826241e181413120f0c0a09080605040302013022620a40660490d5c219991088301810088143111103102426ac8f4e0704038201c100804509e883a011a35608a42362e161206022045c42cc0cc9aaf4b41272319150f0d070503011821a20e40a20688d549f1b960f8b0a0585028201008c11f10b105202446a911cc0806040302018100c080460a3881a811a354068341a0804021860c434808c9a9c4a2e2517080402011024a22e60464d4c2914810084153129102306a5944fcd8a890706c54483830241c18100c08049083a819011b3528a0886450443228222014100a0804023c444815008d1a904221160b06030201102ce21620620484d47279581008414f12b102306a29188c38281c14080440b088388288121350c9c744e3a34241a120c0604023047443480c40911a8240352010080402011026ae0444d401c998a8988838180881131111071034269fcf078503c30281814100c080460b88828819012234f89a7058382c1c16100e0804023082c41cc08d1a7848302f241812100c090806040302011e25e4068046cd381b949087858281808812910b1051034269b530984c10080430ac8899011934d88a625c542e2a1c0e0c0604023045c81c40c40911a6a4134281a140d0a08050402011841a20a60468d341f0f81008416d11f1023069992cd8c8b4786c64483c282418140c080481829818811b34bc7e2a120e0602185ac41c80cc1a554a251a0e0d0702011024a21a20e20484d27222119961211108b090886058483020181009211110b203202466930e87420100804310e98111349076724c260c060402204ec44c40c40909a4652290402010a45240440d222823201e1c18151411900f0e0c0a8a080787060504038302820181009c10710510360248690124b85c10080430a488b9011934787a6e2c16140a0402204f442c41440909a364e342b271a0d0c06040302011825621a20640488d1a21990c8a0502820100891432052023268b1348474542c1c0c04408e885883881a13456907c6c483e3630241812100c080604024047cc0cc08d9a284c2c26201613100b0804020118226216a0468d101f9a950a89070483830181008c1351072031024468592c643c140c0430ac9028819834268e5e04021051c4bc408c1a123018100c0806040302011431620680468d081d170e8b850281008811d117105102426838e49c6c4c34240c04408988698199341a84422c160c0604022059442c40c40909a0a443831221c110e08070402011822240e60468d04251e1692920f0a09078605048302820181009212510520320246681100d080684034201008045086c811134008c644c4632261c140e0a04023044c41c814409119fa5136291b1209060302011425280620468cf928140a080504028201008a1531054023467c13ca8705438301c18100c080460a78838819012233d87c3e0402105ac47c408c19ea43210b0903010c28621640660cf4a7209993910f0d0887868503028181009011110d1051031025667992114c0b89080605c484030242018100c0804908b901a811b33c09a562c1c160e0402204ac42c41c409099de3f312d231b150f09070503011840e20a60668ceba61d1c930e898603020181008c11d113103202446750ece0704038201c100804509d883a011a33a068341a080402185fc434808c99cc4b423c37322c28211e191816140f0c0b0a080605040302013021640a2066048cce4221108820100861611112023267110080402010080438b3b011133807a6c48362418120c08060402304f4c0c808d19bc4a250201082b224a20460cdd2317918e0a070503828201008c12f1071052024466d0ccac44240c0430958889019833665c342e2c1a1604022045c43442c409099b23018100c0806040302011431220680468cd81f1a8f8201008613511f2023266b124b478483c282418140c080460a488290188122335486621c0e04021850c81c408c19a65029282014100a08050402011825220aa0468cd0229c8b89878281808811711310510342666ce874080420b888e8811833349c907e7068544e483834302a241c1a1812100e0c080604026043441c80cc091999832190a0502010c30640a20464ccb1e0f0a0786050302820181008c16d10510320244663130ac984c201008044095889981193310846c42362c2416120c0604023082cc0c408d1986472e170402010c28e22e40464cc22220199811100c088806040302018100901111037023666012cb474643c24140c04488e9029019932fa94584a2c2016100804022849442d008c9970463e2a231f1e150f0e0a0706050302012023e20e20a206204accb7209a190d0c8a0685028201008c10d305202346590e4984c4824180c080449099018811a32c47470403a38201c100e0804023047441d408d19603b37160b0a0502011027621620a20484cad1f8a848381808616710720330656514bcb85c180c0804409788b8818812132aca090786c605a50483c36302824201e181412100c0a080604026441500d008e19504f2902010829e25220460ca727138d06830181008815310d1031024265293508c4b0a88470585438302c1c18100c080490859038819012332887a6a0402104f44d4408c1942402010080402010e2cac0444ca0262213110a098885028201008c1131111052024464f12cc8ac78643c2818140c080460959028818812232647c683e34201a100804022847c435008c993046382e28231c17140e0a0807050402012022e20e20a6048cc94251d128e830181008812511d10310242649904dcb49c843c342c24140c046086885882901a23246866040302018100c080604023050c40d408d19203f36332a221b1512110e0907060302012022220e6062048cc8d24960b05840201008814910b30232646098684c340804308990688118322c783c281e18140c0a08060402305ac41440c80911914451f170903010c23e22e40660c88a4120c0906048403020181008c159203302346420f48c543c1c140c04409e883882881a1320a84422c160c0604022058442c40c4090990250403228201914100a08050402011c40b00448c80271a14938d068603020181008c12910d1032024463f0b85c080420c588b8811831f4885e442210080402204bc444c08c98f8472d1e120f0a0906050302011828e20a40620488c7b1f0f81008416711f1023063c930e4e0c0a8987060544c403830201c18100c0804a089883881a012331e0746e583a2c2816140a0804023047442c414809118ec4b3319110f0503011022260a20664c739d9b120d89060483020181008c13b3032023463911904c48c683834281c14080460869038828812231c494564a080402184ac494808c98dc3f15090703010c2ca20e40660c6d9e1a940f0c0a07860504030282018100901351051033024663608858442c080431088858811831ac6432140a0402185fc814408c98ce452e170c06040302011242e20640468c6617968d87848281808812f105303326324f4d0683420100804409e8869811931909084806058484240302c2420181612100c080604025442c80d808d98c0381c0e0807040201102e220e60464c5c1c9289848180861251132033062dd10f8cc887c443018100c0804608f888881901223168743a0402105b4474408c18b2312b150703010c25640e20660c58a7940a080504028201008a14f1054023462c138d89c6c68483424180c08046086a818811a315c9a522c1c160e0402204a442c41c409098aa4c26130402010c2a622640464c52170b8100841891171023062792d18fcf0c8b4a8908c7870645450483c383028241c1814100c0804d883902901901243138865e04021050c4bc408c189a342c1a160d0b0402011221a41640464c4a251291088502810088125111105102426248c06040302018100c080450c1881a011a31208a4e2e2a1a0e06022045c43441c40d09887492b02010829225620460c431994888481808612911120330620500e0c480704038201c1008046103b8112310084726e4c423c2c261e16140c0a0604024044c42c41440c4095987e483a36241d1b18120c090806040302012023a6066046cc3c1f0f81008416511f1023061d910b8885c444020100804508b888a011a30e05a1e120a06021862c41480cc186f3b3502010827626a20460c37190c85028100865051022261a91cb0582c2010080440a38859811930d09c82786860504e403c343028201e1a1814100c0a080604026043441440d409198604d3f211b150b090703011421620e80664c2ea61493098402010088129113302326161188c38281c14080440ac8838828812130ac96321e0a06021854c81440cc18513d332211060302011027a22220620484c27251c15128e0c0a8706040383020181009012510710330246612114d8b8b4786c5c483c282418140c0804808b882981881233084804020100804021c585808898403a1d0201082d623a20460c1f211796108b060583020181008c12f10b1032024460f0d49c34240c04309a8869019830727c64503e322814100a0804023047c814c08d18383b23150f070503011027620e20a20684c19a41815920c090806048403020181008f12b2034023660c110d08870684438341c1008046088886883901223058783c281e18140c0a080604023059c41440c809118243f312a15120e0907060302011860e40620468c0f1990888581808611120b10330606cb43c24140c0430c488290198302a865c2e0804021850c45c808c98144e271a0d060302011029e21a20620484c0926a31c1b9614118e0b0a080705850403828201009410b10710540246604130e4d898906c4c48302418100c08047889a019011b30189664523c321e140c0a060402304a481440c409118063a351d0402010c26a23a40464c022018100c08060403020181008c103b022460012894080420a9892881182ffc847c423e2c2416120c0604023047c42c80c409117fa3b341a0d080402011027621a60464bfc24950e0a87060383020181008c149107103202445fd12110f0ccb4a0908878605048443c302824201814100c0804c088882901981242fd05c4c2e261c0e04022045c44c41c409097e62c160b0402010c31621640464bf21f8a8483818086161107203305f7d04bc6834281408044097886882881212fbc8e5604021051c4ac408c17da3725210f0b0503011024a21620a20684bec9c0e0704038201008816d107302325f612b

private def g1Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g1Blob

private lemma g1_ok :
    (g1Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g2Blob : Nat :=
  0xaa8c624644221c140e0a04023044481c4144091208a4b2d25190f090503011224a40a40665042a49c93098301810088149113103102428209410500d0a080685040342820141008048086882b811b4100a89a847e6c5854484238362c2a241c1816120e0c080604026042c41cc0c8091a07c433e1f0402010c28623e4046503a2393868481808614710d2033081cd4cc86450281410080448a99029011940d8887a442210080402204f4444c08ca0684f23150f070503011029e20e20a206850339d0e8d0b068581008811d10d10b10242819928e09480704038201c1008046092883a811a40c0984c26080402185b444c808ca05c52290201082ca2522046102d2d24229e171694120f0c0b8a0907860504840302820181009811710520330246816160bcb058402c201008045097885a011940a09c6a684e341a180c08060402304d443440c8091204c57391d130f0503011023a22620a20685024a89b19910d890884830181008c11150310234811918ec8c705038281c14100804609d883882901224088ac80605640302018100c08060402384ac40d808d20403f15090703010c30620e4066101ea5a11b99108f0c8b07858503028181009010b3051031024680e8f8987c4c381c0804408f88988388121406ca050282014100a0804022859c415008d2030473a1d0402010c28e23a404650161e968d87848281808813d1053033280ad50e0c4a87060543830201c18100c080481838819811b40508858442c22160804022444482c808ca0243c1e140f0c0a0605040302011831220a2064048900e2990858481808615310b2033080653cd068342010080440a7886981194030944a0c0604021889440c408ca01645331715110703011022e22220e20685009a6241c9b1813120d8c09890806048403020181009411330340236804148c8a4a0645028201410080460949029811a4010804020100804021f4084a0005a4e46413f2d2a27231e1a15120f0e0d0a090706050302013021a20e20a406204acfff2c970b82010086159117202327ff16108f8b0847c6058302c2018100c0804808f885881981233ff0ae745e3a0c060402204bc47440c40909ff249381c100e08070402011429220e80468ff8258c878281808616d205103307fbd0cf4080420a189e881183fdcac564c26140a0402204ac44c41440909fea4d35160e0b0702011026a21620e20484ff12aa8221e19981411100f0c0a08880786050403028201810098111105103502467f80e49c844c342c0c044089886885881a13faea854382a1c180e0c080604023058441c40c80911fd4453b2e17060302011027622e20620484fe7251b96128b0a0585028201008c12510b105202447f312090604830242018100c080460b89019811a3f90a6621c0e04021854c81c408c1fc64c26130402010c2d622640464fe2201008040201008717f602227f00fcac6c54241c0c044095883981993f7e7c3e04021060c47c408c1fba463a3828231d1c140e0a0807050402012023a20e20a6048cfdc292114908b090584830181008c12910b203102447ed938d0c09c68604034302018100c08047906881a011b3f606a6622120602184d444480cc1fad5a514b3c36322d241e1b1914120f0c0a090605040302012e40a8064046cfd22c1716100b8b0805840201008c11710b502347e811ce4984c180c080440a3889881881213f3c884438221c0e0804022484441c808c9f9c571f1d0903010c23e23a40660fcda69b9891908a8785838281808c10b207105103447e5558bcac1008043097895901193f28a050282014100a08040228594415008d1f9045271b170d0903011022e21a60664fc4a51281008416d125102307e09512100fce0c0a890807060544840383024201c18100c0804c083901b811b3f00743a04021062c474408c1f7e413e341f1a140d0a050402011823e21a20a40488fbe27999108830181008814f111103102427de930d4984c20100804409a889981193ef0847a58422c18160c08060402304f442c40c80911f7446322e2319170e0a070502011822e20e40a20488fb9219e140f0c0a0786050403028201810090143105103302467da0e4bc4c240c043097889901983ecaa46252381c0e080402244a481c808c9f644e271a0d06030201102ce21a20620484fb1249b8b05850281008814910b105102427d792c643c140c0430b5902881983eb28876442210080402204ec444c08c9f5851211b0b0903010e216c0644fa9ac968f0907850483028181008c159105203102447d296134e0d0b070685838342c201c1008048086885883981233e90ae8a745c3a2e180c080604023047445c40c80911f443f15090703010c2fe20e40660fa0a8201914100c8a080504028201008e305602247d0158f8ac7c180c0804409588f881881213e7c82524e1e1a0a0602204a443441440d09f3b4a483625241b18120c090806040302012024a6066046cf9c2a979108850281008812f111105102427cd90884582c180c08044185881881193e64a8988c7872544c463c382a28261e1c18140e0c0a080604026044c41c41440c80959f2c53302018100c080604030201182a6206a0468f901d968d87848281808813b105303327c753910d0cc9c908868484434302418100c08049088886901901233e28a4520402105844a4408c1f1247381c100e08070402011428e20e80468f88259a990f0c878503028181008c135205103102447c38e874080420c488e881183e144c2c261604021884c42c408c9f06513f36312a1b15120e0907060302011e40e80620468f81201f100f88040201008911f802227c01145c3c140c04310b882881983dfe827a341a140a0402204f443441440909efa585048423c37302d2c2824211e18161412100f0c0b0a09080605040302013c21620a40680490f78251281008416b125102307bb95c9c7454341c0c04408e886883881a13ddaac5c562e10080402204ac45cc08c9ee846230e0a07050201102e220e20a20484f73219d81008414313b102307b8954cc7c443c140c04408f888882881a13dc298684c403426201a100804023044c435408d1ee04f3219140a050402011229e40a40464f6e2a1c17950e0c0a8706040383020181009012f107103302467b6110e88874444020100804508e888a011a3da0926c48362418120c0806040230524c0c808d1ecc4e271a0d06030201102ca21a20620484f63259f96918c8a8784838281808c107305203347b0cf87c080420bf88f881183d84a480605240302018100c08060402384a440d808d1ec045392e2617131209060302011822e22640620488f5d1e0f0a0786050302820181008c183105103202447ad13508cca88884585444382c1c180c080480888858838818812b3d5c904830241812100c08060402305b480cc08d1ea84a35250402010c26a24a40464f5228231c189411900e0a08070504038282010092207105502367a810c9c34240c0430a1886901983d3eb0582c16100804022056442cc08c9e98573a362d1e1d1b120f0a0906050302012023a20a6062048cf4b26130982010086167113202327a5158ac6838341c08044095886883881213d249e42161206021853c42c80cc1e8d55442e221714110a050402011822e22220a40488f462a1f9f15120f8e0a890706048383020181009211f107203202467a111cdc582c2814080440a3885882881213d04807a402010080402204f5c0889e80331b110903010c42260640f3da99781008415312f1023079e9392d04f0d0c8a09c78686460503c343028201814100c0804c086902881981233cf06a622a0e0602184d481c40cc1e6f522926130a0502011025222620a20484f37211d96108b060583020181008c13b10b1032024479b0e07038201c10080440c5883981193cd0a2906c604840363024201812100c080604024940d40899e602e1a170d02010c22e41a20464f2f219d0e8201008614311d2023279712918a8948c78543c38281c18140c080480928838828818812b3cb4a050282014100a08040228584415008d1e50372f210f0b0503011025e21620a20684f25a6221c9993110c09888604030201810090113111103302467920f8c87c6428140804408f982881193c8c7e52362a120e0602204a441cc0cc9e4558402c2016100b0804020116416c0448f202798870381008614f2071023078f958f0b4ac907850483c3028241814100c08049095882901901233c78926a0402105244d4408c1e3a544538302e2a1c181715100e0c080706040302012822e20e2068048cf18258c87828180861672051033078b53908d89c846c685848342c24180c08048086885981881223c54744c3a261c0e04022047444c41c40909e22522f290402010c25e25240464f0e24120c0906048403020181008c16b2033023478613518dcc8b08c70645850382c281c141008049085883902901233c2894684a34201a1008040228494435008c9e1051392d1b130f090503011422620a80664f079f0f840201008621f302227820fcf4a8544838241c180c0804609e883901881223c0c884422080402185c4444808c9e0450403c3028201e1814100f0c0a080605040302012820a2072046cf00261309820100861651132023277f0e07038201c10080440c4883981193bf08276341a140a0402204ec43441440909df64736241b120c0906040302011828e60640468efa24918a8783828180881491071051034277c514945c240c04309288b901983bd6ae847458423a302c1816100c080604024047442c40cc0919de8562b0201082b225620460ef32aa5999916910f0c89088785048302818100921112052031024677895138d0c4a89c7068543834301c18100c08049086903881901233bb886724c260c0604022050c44c40c40909dd6532e170402010c2a622e40464eea241a98120c090806048403020181008f135203402367741188c38281c14080440b6883882881213b9ca47c523e0c060402204a447c40c40909dca4d3f21150b090703011241620e40664ee3a512810084167125102307718f078503c30281814100c080460bf882881901223b8888807044403822201c100e0804023844441d808d1dc051362f1b1209060302011425e80620468edf2096938786848281808920d1052033276d54130c8a09864504c402820141008047889902a011a3b60743a04021060c474408c1dae49341a0d080402011029221a60464ed422a11b97108f0b8b07858503028181009011710b1051031025676993cc0806040302018100c080460a7881a811a3b40722a260e06021884c41c40cc1d9d4b190f0503010c2ca40a20660ecbab16158b0805840201008a12b10b402347641389c6834180c080440b0886881881213b1c7c7a3e080402184f447c808c9d8c5448463f3c38362d2a2824231e1c1b181514120f0e0c0a0908070605040302014020e20a60660490ec4201d9008040201008813b7022276012910cc9488443018100c08046092888881901223af89a622c1c160e04022042cc1c408c9d7a522e2917080402011025222e60464ebc209d1a0e8d0a0685028201008c11d10d1052024475d1447c6c240c04308fa81903ada8e6a04021051c4d4408c1d664c42392c2624211613120c0b090604030201242262164064048ceb2281794100a080504028201008c12f1055023475808868443408043108886881183ab46c3624120c0604022062cc0c408c9d5243381c100e08070402011428620e80468ea81f0f8b0581008611f20b1023075392cf0c87864503c30281814100c08047a028819011b3a987e66622a22120e06022444481c80cc9d4946230e0a07050201102d620e20a20484ea12724201a181392100d0c09080686048403020181009510d20360236750158e8ac74180c0804409588e881881213a74aa886e5850442c28221614100a0804024044442c414c0919d38542a1c150e0c070604030201182b220e20640488e9a25128100841651251023074c94cb478483c282418140c080460a9882901881223a5ca452341c1a0e0402204a443441c40909d264221160b06030201102e221620620484e9123918a87838281808814710710510342747d4514d8b8906c5c48302418100c0804788ba019011a3a389870624c38261c100e0804023044c81cc08d1d1849332211060302011029222220620484e8b1e81008323d10220744940f8f0c0a07c786050403c3028201814100c0804a08f882881a01233a206858342c1a160804022483442c808c9d0c3f3b2a15120e0907060302011827620e40620488e85279781008414f12f1023074092cdcb4846c643c2c24140c0460859029819a3a028074403a20100804022447600889d004635231c140e0a07050402011826a20e20a40488e7e24120c0906048403020181008c1672033023473e110884410080430b68889011939e89c82724e4c3c34261e1a140c0a0604024044c43441440c40959cf22e170e0702010c42e20e20460e77251914128c8a0504028201008c1252053023473a0d86c4824180c080440c49818811939ccac56080402148ac80881ce455331d110f0503011023a22220a20684e71aa26a11c18161510900e0c0b0a88070605840383020181009810b1071035024673811cd068342010080440a38869811939b0a4785a52483c28241e1814120c0a08060402484a441480c80919cd43e221f110e0702011023e22220e20484e692613098201008616111320232733144fc9c6c5434241c0c045086883a01993996866e2c16140a04022050c42c41440909cca3a1d0201082fe23a20460e6328201714100b8a080504028201008e117105602347300e4ac4c240c043095889901983972968c646254463c322a1e1c140e0c0a0604024881c81440c40919cb6484436333024221b181211100c09080604030201282226068046ce581c0e070403820100881831073023272a138d0bc9c68343018100c0804609788688190122394894844a422c2416120c0604023049442c80c40911c9e3d3c281e18140f0c0a080605040302012027a20a2066048ce4c1f1d8f8201008613b11f20232725114d4b85c180c0804409a88b881881213924aa564422140a0402204ac44441440909c8e543f3a2a241d1c15120e0c090706040302012423a20e4064048ce4629960b05840201008815310b30232722124c86450281410080448a4902901193908a4520402105644a4408c1c824c40393026201813100c08060403020120226206e046ce4019939088868581808811110d10b1034271f544d8b4786c483c282418140c08047082b018811a38f4a08c8270685046383428201c1a14100e0a0804025043441c41500919c704422110402010c2d622240464e36258c87828180861612051033071ad2090604830242018100c080460b29019811a38d09e5c2e0804021853c45c808c9c64423c372c211e16140f0c0b0a0605040302012441620a2064048ce2e271f138f8d090684830181008c11f10d20310244715928c49470381c10080448929039011938a874643a32140a040220474c14408c9c52453f2d2317150f09070503011822e20e20a40688e26a3999108830181008814711110310242712934bc58382c1c0804409788588388121388c866c48362418120c080604023050cc0c808d1c44402010080402010e2e2c0444e201a0d068201008618b10d2023270f124842c240c0430a4885901983876a870565438302a1c18100e0c08060402404ac41c40cc0919c384c2614130a050402011242620a40464e1a2916148b0805840201008a12910b4023270c1049c943c34140c044092886882881a1385e8c461c140e0a04022059c41c41440909c2a44352211080402011026a22260464e142825a41e1918169412100f0c8c0a090807860504840302820181009b2052035023870812b

private def g2Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g2Blob

private lemma g2_ok :
    (g2Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g3Blob : Nat :=
  0x9c7a684e341a180c08060402304f443440c8091252c474302010828e28620461295291d148e840201008812911d3023294a184c4381c080430b0903881194a44c0b090846c605848424036302c2420181612100c080604026042cc0d408da5205f4c32261914130a050402011822660a4046928e2f1781008416512f10230945950a8705438301c18100c080460b8883881901224a289282341a140a0402205244344144090a5125d3e33221f121109060302011823e22240620489287279e140f0c0a078605040302820181009014f105103302469421449c6c34240c043886b01914a0ab85c2e0804021859c45c808ca5044a40252010080402011224b004452802694908a858381808812910b1071034293fd6ce0d070683834201c10080461068839811a49f0a6724c260c0604022054c44c40c4090a4f656372c2b16140b0a050402011825621620a4048927a2211088201008618b1112023293b1692d18fcd8c8b4a88c786c6454483c3828241c18140c0804c0839029818812349d4a0765040282014100a080402304ec415408d24e04e4227211a160d0b060302011821a4162062048926f2a999288878281808812511110510342936d64d4080420ac89a8811849b4904830241812100c080604023060c80cc08d24d8522e29170a0502011025222e20a2048526b261f130f8988040201008a11f11340232934160b0582c2010080440b5885981194990c0a880706260544038302a201c18100e0c080604025481c40d808da4c05f39372d21130f0b090503011822621620a4068925eaf1917940c8a0504028201008c12f2053023492e12894080420bf89288118496caea2746c483a362418120c080604023c47500c808d24b44d3d160e0b0702011027a21620e20485259130d098681008621310d1023092a9711510ccb888605c44302018100c0804808b8888819812349508c864638281c140e0a0804023050c41c414809124a44b190f0503010ca0a2064124fab1581008416d12b1023092791d08b08458302c18100c080460a3885881901224938b4a09c90827868605a504e483c34302824201e1a181412100c0a080604027843441480d00922490553732221916110b0a0502011822221640a2048924329261c9493098603020181008c129113103202449211648c543c1c140c0440ac883882881a14902928040201008040220525c088a4803a2e1d170e0702011023a22e20e2048523d1e99888481808613d1112033091d560d4b058402c20100804509a885a011948e0a8947e544a48382a241c18120e0c080604024849441c80c8091a46c4f3b02010829e27620461235221108820100861891112023291914514b46c5c3c24140c04508b882a019948c6c06040302018100c080604023058440d408d24605f46312623130e0a070502011822640e20a2048922f2f2117908b090584830181008c12f10b203102449169752cf8f0c87c7864503c30281814100c0804908f9028819012348a8a67038201c100e0804022854c41d008d24505c2e170402010c2ca22e404652262b241b15920d8c0906048403020181009012b3033023691216d38cca89c8868544438341c180c080480888868838818812a4884a0807450403a282014100a08040238474415808d24404c3d2613080402011027a2266046521c2d168f0907850483028181008c1671052031024490d948a4080420b88948811848647e62362a120e060220c1cc0c8a42d59341a0d08040201102b221a604652142519128c85028100881253051023290891088804440201008044908a811148408a865c2e0c0604022050c45c40c4090a41e4f270d0903010c29e21a4066120dac2a26a3211e1c1b96151411908f0e0c0b0a8a07870605850403830282018100a010b10710510330258906144e4d8986c4c4824180c08046089a818811a48248e82341a140a04022051c4344144090a40e4b2d29190f090503011225240a40665204ab9d1a8e830181008813511d103102429019812100c0908060484030242018100c08048901d01134800bc625e381c0e080402244bc81c808ca3fc5d211f1b0b0903011023e216606651fba71d9a138d068603020181008c13b10d103202448fd158ac080420b58958811847e4b8a0645c50322e282014100a0804023c45c815008d23f0493f2a15120e0907060302011829220e406204891f72616130b09858201008911320b202328fb148e0a480704038201c1008046094883a811a47c0b4aa88786c665a48443c362824221e1814120c0a0806040260444414c0c8091a3dc45391715130703011022e22620e206851eca51f128f840201008812511f302328f610884582c180c080440c58858818812147ac8c461c140e0a04022060c41c4144090a3d2412f270f0d0503011025e21a20a206851e6a79d0e8201008614f11d202328f3150a8705438301c18100c080460b6883881901224788b080685840342c201a16100804023843442d808d23c04b3d321e190f0a06050302011827a40a206204891df24120c0906048403020181008c17f203302348ee15cfcb48c74543c241c140c04608e883882901a2475ea66e2c16140a04022054c42c4144090a3aa4e36271b1a120d09060302011841a606204691d32fa8261e1c981413100f0c0a09880786050403028201810098113105103502468e8178bc080420b089788118473cac6a56080402184d44ac808ca39c5d3e312a1f150e07060302011823e40e206204891cd222191088402010088143111302328e61711508b8b090845c5848302c2418100c0804908b885901901234728a494524a0c060402204a449440c4090a38e5b46413432231c1a19140e0d0a07050402012421a20e40a4048d1c62d168f0907850483028181008c165105203102448e091d0080402010080440a3b811147009a762c1c160e0402204ec42c41c4090a37e5933221106030201102b2222206204851bb259b908c87858281808920b205103328dcd514520fce0d8c0a890706c60544840383024201c18100c0804c883a01a011b46e0b0582c16100804022059c42cc08ca3683935130903010c26a226406611b3a49f0f8201008614911f202328d715d38e8d09c74686034302018100c0804808e8868819812346b0865a361e120a06022050c414c0cca3554c4426221c13110e070402011822622220e404891aa21108b05830181008818910b103102428d4940a0504028201410080450b8882a011a46a0ac8c5654463c2a1e1c140e0c0a060402404ac41c41440c4095a3464a3d250402010c27a24a404651a21d99888481808613b111203308d0d7900c0bc806040302018100c08047097881b011a4680a46e58522c2816140a080402304a442c4148091233c5c38312e1c170e08070402011822e40e6046919c2a9a91088502810088135111105102428cc96d34fc9c8454342c241c0c046086885883901a246629e724c260c0604022053c44c40c4090a32e5a4b483c322d28241e191814120f0c0a09080605040302013060a4066046d19428928d84818086125503208c7cf8e87c7428140804408f88e88288121463ca854382a1c180e0c08060402305ac41c40c8091231c43020106486204411892c222119981611108c0b088806058403020181009411110b103402468c41391504b89c78685c3c342818140c0804808b8868828818812b461498764c2610080402204ec44cc08ca3083d31150703010c27a40e20661183a99b120d89060483020181008c153303202348c11411900e0a08c807050403828201c141008049083882c011b4600944a2c1604021849482c408c22fa473f2a15120e0907060302011828e20e406204891792b1a158d0806840201008a12b10d402328bc148a4080420b68948811845d49a74583a382c1c160e0804023047442c41c809122e45e2f26130a0502011025e22620a204851712ea41f1812100f8c090806048403020181009211f203502368b81552ccc8c6454443c1c140c046088883902881a245bab85c2e0804021858445c808ca2dc5b311a0e0d0702011021a60e2046516b2d28a11b9b16908f0d8b090785850483028181009410b105403102468b3910884410080430c1888901194598927a0402105244f4408c22ca5438352a1c18150e0c080706040302012026a20e2066048d16422958b8481808612b117203308b1564c86450281410080448ac902901194588804020100804021c62d8088a2c04e4c39342726241a13120d0c0906040302012422621a4064048d15e23118705038281008817f107105102428ae960b0582c2010080440b28859811945707e5e362a120e0602204bc41cc0cca2b3504a3c3028251e1814100f0c0a080605040302012824a20a2068048d1582b9d19910e890884830181008c11d111203102448aa8f87c6858342c0804408f886885881214544ac5604021059c4ac408c229a52483629241b18120c09080604030201202526066046d14c259d990f0c878503028181008c13b205103102448a493ce0704038201c10080450a7883a011a4520868458422c18160c080604023050c42c40c8091228c5544413428221a14110d0a08050402012022221a20a604891442f178201008522f202208a1174e47c4c3c140c04408f889882881a14506b88a80605c40302e2018100c080604024045c40dc08da2805a54463f3c312d2a24231e1c1514120f0e0c0a09070605040302013640e20a4064049113a261d130e8988040201008a11d1134023289c1389c6834180c080440b88868818812144dcb242161206021856442c80cc226b4a2522110e0702011024a22220e20485133239f0f8201008614711f2023289916140dcc8b0a080645850402c2820141008049085902a811b44c0a66a04021054c4d4408c225e341a0d0402010c61a4044512a241e98120c090806048403020181008f13d2034023689413508e4a8988458544c382c1c180c080480898858838818812b449496825a4e36321e1a120a060230434814c0cd224752290201082d6252204611232b22199591088603020181008c12b1111032024489110080402010080438c4b011144809278503c30281e1814100c0a080604024052441440cc091a2383f15090703010c31620e4066111aa319118c8705038281008a1074051023288b944d8906c48302418100c080463819011244586e6a421e160a0602204d442c41440d0a2295d3e2f1f060302011025e23e206204851132e2617130b8a0985028201008c1171131052024488916d5138e0d0c0a89c807068605440383430201c18100c0804c086883881a8123444094764a080402184ec494808ca21c5a2d1e120f0a090605030201182c220a4062048910d2c988703810086159207102308848e4cc6c4c44240c044089888981994422a050282014100a080402285b4415008d22105323150f07050301102a620e20a20685105ac24211612108c0b090605848403020181009220b2033023688210d0468342814080440a188688288121440c888044402220100804022844640892200574b3c3a321e1d19140f0c0a0605040302012423a40a2064048d0fe229f9b17150d8b8a8907048383018100901171073031024687d948d4a4100804309a8949011943e89e6e2c16140a04022053c42c4144090a1f2562b0201082ca256204610f7231f1c14118f8e0a07050403828201009011f1071053024687a0ecc4541c0c04309d9038819843c2aa66443c221e140c0a0604023084441440c409121de4c392618130c08060403020118426206604690ec239e81008414713d10230875939289c9468483424180c080460928869018812243a4a854382a1c180e0c080604023059c41c40c809121cc5c2f2e17080402011025e22e604650e421108b05830181008818310b10310242871969412100f0d8c0b4a09080786c605048403c302824201814100c0804e082981b011c4380884422080402185fc444808ca1bc53341a0d08040201102a621a604650dc1f8a84838180861891072033086dd2d14645c3c140c04408b982881994362b09a706258382c201c16100e0804023c42c81d008d21b03327110d03010c22241a206610d59f0f81008418b11f1023086a924ec080420a489d88118434cae423a36161206022047442cc0cca1a552462a29231e150f0e0a0706050302012025220e20a206204ad0d117110b8b088581008811711110b10242866958c8aca0645028201410080460959029811a4330984c26080402185c444c808ca18c5136351b1209060302011426a806204690c5251d128e840201008812511d302328621390904f0dcd0b09c84786858503c34302c281814100c0804c0868858828819012b430886804020100804022050dc088a1805448443f38332a24221c181512110e0c09080706040302013022220e4066048d0bc28140a080504028201008a16b1054023485c17114f8b87c5c3018100c0804608f88b8819012242d8b65e341c1a0e0402204bc43441c4090a16a5a4b39322d261e1913120f0a0906050302012422640a4062048d0b32692908a858381808812510b10710342858d64c0806040302018100c080460ac881a811a42c0924e1a1206021852443480cc215d463d231c140e0a07050402011827a20e20a404890ae2c160b05840201008816110b3023285613cd8906c48302418100c080460a79819011a42a8a4685234201a10080402284a4435008ca150573a312a1d150e07060302011823a40e206204890a7239e140f0c0a07860504030282018100901471051033024685215908ac8458482c24180c080460958859018812242849880704c403826201c100e0804023844c41d808d21404a2e25170a0502011024a22e20a2048509f289f96918d8a8784838281808c1071055033484e5389c6834180c080440b688688188121426caa886444322822140a08040230444c14808d2134483b30241812100c090806040302011e2764068046d0981f0f81008418911f1023084b914a45c240c04309488b90198424ea854382a1c180e0c080604023059441c40c809121245035282014100a08050402011826a20aa0469090258c878281808617120510330846d3518dc8c58382c281c140804610588388288122422c92743a08040218524474808ca1145333221106030201102a6222206204850892e170b8804020100882174022284416c9c7c54341c0c04408f886883881a1421eb4785e5a483c28241e1814120c0a08060402484bc41480c8091a10c41321a190d0a0502011241a40a204650812c2120181610900c0b0806058403020181009210b10380236840148a4080420b38948811841fc867e542a241c120e0c0604023050c41c80c409120fa4c4a392625130c06040302011824a2262064048907a221f110f8888040201008a11f1114023483c158c4ac70381c10080448959039011941d8a29c906c684e48363430241a1812100c080604025043500cc08da0e8453d2e17060302011027a22e206204850712a9b999690888785848281808c11110b10520344837ce87428140804310e8828811941b4a8a0968c787064605450463c3832302a28201e1c1814100e0c0a080604027841c81440d009220d026221a13110d02011022622221a2048506720959387868281808812b10d1051034283050080402010080438c1b0111418084422c160c060402205fc42c40c4090a0be3f39311513090703011222640e4066505da39d81008414713b1023082e93cd4080420a789a88118416cb6685c38342e1c1a0e0804023045c43441c809120b45a3e362d1f1e1b120f0a0906050302012023e20a6062048d0592c9781008415912f1023082b94910cca488443018100c08046094888881901224158944a0402105c4494408c20aa584c372c28261614130b0a08050402012022621620a6048d0542ba41d1812100e8c090806048403020181009211d20350236828114845c2c0c04308b90588198413a9c4e341a0c060402205ac43440c4090a09a562b0201082c22562046104b1e0f0a0786050302820181008c18b1051032024482512b

private def g3Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g3Blob

private lemma g3_ok :
    (g3Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g4Blob : Nat :=
  0xce68341a100804022059c434c08ca9d8665a55463f332d2a23221e1512110f0e0a090706050302013022220e20a406204ad4eb329a81008416513510230a7495ca474240c04309488e90198539ac8643228140a080402245ac814808ca9cc5d451f170f0503011023e22e20a206854e3b1a8a11b1612108d8b0906058483020181009210b50320236a711389c6834180c080440c488688188121537cc4621c0e0402185b481c408c29ba593c281e18140f0c0a08060504030201202b220a2066048d4dc2e1d170e8b88040201008a11d11740232a6c184dc582c2814080440b088588288121535ca854382a1c180e0c08060402305fc41c40c809129ac4f2d1b0f090503011029e20a606654d4ab1f158f840201008812b11f30232a6a14904d0a46850342814100804609488688290122534872664226221606022044c44442c40d0a9a349020106492204414d1302524181292100c090806048403020181009212520350236a6812d1cc878643c2818140c080460a3902881881225334b0582c161008040220c2cc088a9985b3f27150d090703011241a20e406654cbafa826231c1413118e0a098807050403828201009411310710540246a641351508b8a8845c5854382c1c180c0804808b8858838818812b5304a6804020100804022054dc088a9805e2f0201082e225e204614bf2d1e1d96920f0a09078605048302820181009213b10520320246a5f15cf4e874180c0804409e88e8818812152eccc9c886866604e44343022201a18100c080604025044443440d0091a9706523150f07050301102ca20e20a206854b6ae9f1c930f898904830181008c11f11320310244a5a990d4c8a06450282014100804609a9029811a52d0c64216120602185ac42c80cc29614f4302010829e286204614ad312a241f9c1b1895120e0d8c0a89070604840383020181009820730330236a56128946858342c080440928868858812152acb85c2e28140a0804022485c414808ca95456522b290603020110256252206204854a92597968c87848281808912f20520332a53d30984c10080430c5889901195288c0b0a08480786e60585042403c302c28201e181614100c0a080604027042c41440d8092294045331b17110903011022e2226066549ead9d1a0e8e0d0706838201008c11d10d10720244a4f17ce4944c3c140c044092889882881a15262aa887c443e2822140a0804023047c4444148091292c5a514e41362d271e1b1a120f0d0a0906050302012821a20a8062048d4912f1c17900e080704038201008c12f10750234a4815c84742c0c04308e90588198523e929060483024201812100c080604023c52480d008da9104a47250402010c28e24a4046548633199108830181008816711110310242a42994d068342010080440b2886981195210b2760402105644ec408c290664544b463c322a231e1c1915140f0e0c0a070605040302013020e60a2064048d4822920149008040201008912980222a4018d08d48458482c24180c0804609a8859018812251fcac7a56080402184f44ac808ca8fc5c4c45392e261817130c0806040302012022e2262066048d47c3118870381008616b20710230a3d940a0504028201410080450c1882a011a51e07c3e341a04021847c834408c28ee6136241b120c090604030201182c2606404694762c26a21c16110e0b08870584038201009011110b10730244a3a180c0806040302018100c080460b6881a811a51c0a67e542a241c120e0c0604023054c41c80c409128da553329110f0503011025222220a2068546ba7219a138d068603020181008c14310d10320244a3517cdcc89864584c2c2814080460898859028812251a4a25636120602184ad40c828d15a57483c3a2d28241e1d1814120f0c0a09080605040302013023a20a4066048d46423988a8381808614720710330a3157928bc94180c080440978928818812151847a7226120602184f444c80cc28bf4f422c21160c0b06040302011829e2162064048945e258c878281808618b20510330a2e57550f8e0c0a87c706054403830201c18100c0804a08f883881a01235160a4520402105fc4a4408c28ae59270d0903010c2b221a40661456a613098201008618911320232a2b158ac582c0804309590588118514ccc88664844242218120c080604023884480c808d28a4645041343228201a1914100d0a08050402012421a40aa046d4502e170b8201008617111720232a2718d34fcdcb48c846c543c2c241c140c048085883882981a25136c46a62381c0e080402244d481c808ca894583b2c16100b0804020114276216804654482da71c9513930d0a89870683830181009011310d10710310256a21954f4884428140804409e888882881215104c0a290806c604840363024201812100c080604025100dc089a880494702010829228e2046143f25231c1412918e0a07050403828201009012510710530246a1e15ccc7454441c0c04408e888883881a150e2b4968a645c5a3c322e241e14120c0a0604024845c81480c4091a86e5e372f2c16140b0a050402011825e21620a404894322622131110098888040201008c11311150234a18104d49c3c34140c04409a886882881a150bea8a47e545248382a241c18120e0c08060402484a441c80c8091a85c593a1d0402010c2b223a4046542a2e928f8481808612511f20330a14d5940f0c0aca0786050403c3028201814100c0804a095882881a012350a09a862c1c160e04022050c42c41c4090a84e5c40382e201c17100e08070402011c22e20ec046942032999108830181008816511110310242a0f990c86450281410080448b3902901195078c6b09c908468584e484234302c241a181612100c080604026043442c80cc091a838533e1f0402010c2a623e4046541a31231895118f0a8787050383028181009030710510310246a0c92894080420c589288118505cc26a0402105844d4408c282a4b190f0503010c31240a20661411b018100c08060403020181008c16b10350234a0813d0468342814080440a788688288121503cae76743a0c060402204ec47440c4090a81a5f5a4c3c39362d26241e1b1413120f0c0a090605040302013022620a6064048d40a2199888481808614311120330a02d48c8a464281408044094982881195014a87a705438302a1c18100e0c08060402404f441c40cc091a8085e2f0201082da25e20461403282014100a080504028201008c105b0224a00158ac8844381c08044095888883881214ff4ba847c6e423e3c2c1e16140c0a0604024047c42c41440c4095a7f6484730241812100c090806040302011e28e4068046d3f824a3118e0a070503828201008c149107105202449fb1389c6834180c080440c1886881881214fd4b8948a5c4a2e180c080604023049445c40c809127e4583a2c201d16100b080402011823a216a04693f0289f9b150d8a89070483830181008e107603102349f7991552d10f0ccc8a08878646050443c3028201814100c0804c088902881981234fb0c642161206021859c42c80cc27d5625b3834311c1a100e0d08070402011e21a40e804693e830918a878382818088161107105103429f25310c984c2010080440a1889981194f90ae4e3a361a12060220474434c0cca7c3604035302018100c0806040302011c26a206c04693e02d168f0907850483028181008c171105203102449ee948f8a47c20100804409488f981194f705c44342e221a04022045c4444344090a7b6544d422c2a211c16150e0c0b0706040302012441620e2064048d3da28140a080504028201008a17f105402349ec17920d8bc906c604830242018100c080480979819811b4f508c7464463a321c140e0a04023047441c814409127a6563b2b0402010c276256404653d22c9c93098301810088159113103102429e8914fcc45c54241c0c04488b903901994f3e9c8278684e3c34281e1a18140c0a080604024883441440c8091a79c4a2502010831224a204613cd299e81008415313d102309e39452cb46c643c24140c045182a01914f1ab8b06e5c58502e2c281614100a0804024045c42c414c091a7884f402010080402011029ee04453c026130e09870382010089213107202329df16c9c9454341c0c044092886883881a14eeac8643228140a08040224594814808d27746342363322211b1612110b0906030201202222166062048d3b931188703810086167207102309db95ce8743018100c0804490e8819011a4ed8767226120602184ec44c80cc276961341a0d08040201102c221a604653b429148301810086229103102329d991c08041923881104ec4c0b4a8a0908c7e7870605a54504846403c38302a2824201e1c181412100e0c0a080604029041c41480d4092276049452e17060302011029222e206204853ad2f9a93098502810088135113105102429d58f4dc843c2c140c04409e885882881a14ea294884a4422201008040228494445008d2750564e2b271a120d09060302011825621a406204893a72f1781008416b12f102309d292d0cc878643c2818140c080460a1902881881224e84baa27c6c483e362418120c080604023c47d00c808d273c584c4239302c2621181613100c0b080604030201282262162068048d3982a9d9108850281008813b111105102429cb970b85c10080430b688b901194e587e6a362a120e0602204d441cc0cca7215b4d464137231a160e0d0b0a070502012021a21620e20a204a938d24120c0906048403020181008c18b203302349c615d14745c3c140c04408e88b882881a14e2aa47a52080402184f44a4808ca714645032281914100a08050402011a80a804493883190858481808616510b203329c3d895110ccc4a88870544438301c18100c08049088903881901234e18b4946c5a4a3c36241e14120c0a06040240494414c0c4091a706604e40343027201a18100d0c0806040302012421a2070046d3801f170f8b870381008811f117107102429bf958e8ac7420100804409588e981194df0be967246322a261e0e0a06023044c41c81440d126f759381c100e0807040201142b220e804693782f1a978201008613512f202329bb144a46c240c043094a81904dd6a678503c30281e1814100c0a080604024054c41440cc091a6e84c26130402010c30622640465372279f950a89070483830181008c14f107203102449b895504ccb49c443c3424140c046088886882901a24db2b0582c1610080402205c442cc08ca6d84746231c140e0a07050402011828e20e20a4048936a2e24229b1817120d8c0b8908060484030201810094117303402369b4134ac84542c1c0c044095885883881a14d9a928844221008040220524444c08ca6c85229160b02010c2524162046136128201f14100f8a080504028201008e11f105602349b015ce8e498744c4824180c0804608e889901881224d7c94864a0804021850c494808ca6bc543b382a1c18150e0c080706040302012027620e2066048d35c27138d06830181008817f10d103102429ac98d692d08f0dcc8b4b0908478645850483c302c28241814100c0804d885902901901244d58c4621c0e04021859481c408ca6aa6133221106030201102c2222206204853532b17158b850281008812b117105102429a8980c0806040302018100c080460b3881a811a4d40a27a6c3624120c060402284f500c408d269a5f4c413428261a14130d0a08050402012022621a20a6048934c2f231795118f0a8787050383028181009012f107105103102569a39149c845c342c0c04408b886885881a14d16904830241812100c080604023062480cc08d268855443a221d14110a050402011823a22220a404893422e9f1a8f830181008813511f103102429a09613500e0b080705840382c201c1008048085883b811a4d00925a361e120a060220524414c0cca67f4331150703010c28640e2066133cae170b8201008616b1172023299d12898944c381c08044092889883881214ce4a4a0786052503c3028201e1814100c0a08060402504a441440d0091a6705b544e3f36342a27241c1b1a15120e0d0c090706040302013021a20e6064048d33211088100843111022099892c643c140c0430c1902881984cc2b45a3c241e14120c0a060402305b441480c40912652564c392b26130c060403020118256226206404893261d0e8d0681008611d20d1023299298d44846c2c240c044105a01914c92c48c70646250463832281c14100e0a0804024881c814c08da64847452e17060302011028e22e20620485323279f0f8201008614f11f2023299114cec080420a989d881184c84c09088806660484440302422201812100c080604025444480d808da6405937160b0a050201102b221620a2048531f24a18100841491431023098d978d0bc684034201008045097886a01194c60b09484584a42302c1816100c080604024049442c40cc091a6285d3f2d231f150f09070503011823e20e20a40689312a81e94100a080504028201008c13d10550234988148a48844381c08044094888883881214c3cb86a5c2e10080402204d445cc08ca6184e4b4132271e1a190f0d0a06050302012021a60a2062048d30b1c8d898481808621330320984d5d50e8e0c0a874706054403830201c18100c0804a08e883881a01234c20766e421e160a0602204ec42c41440d0a60746230e0a070502011031620e20a2048530122978b8481808612f117203309805310098804c40201008045089c81114c0088685844342c221a160804023044443442c809125fc5a51483c362d28241e1b1814120f0c0a09080605040302013020aa066046d2fc2b1581008417112b1023097d94c9c34240c0430a9886901984bdec49a847e6254422c2a241c16120e0c0604024842c81c80c4091a5e6613219140a05040201122c240a404652f23018100c08060403020181008c1651035023497812894080420c1892881184bbcbeaa72664c443c26221e140c0a0604024044c44441440c409525da5e2f0201082ce25e204612e92c281b96140b0a08058504028201008f20b10540234974148eca4100804309d894901194b98965a56321e120a0602244ac81480cca5cb5d4e3e34271f1a180d0c0806040302012023e21a2066048d2e42e2a23229e1715118f0e0b8a8a0787060503830282018100981171071051032025696f15c9474240c04309288e901984b728e884422100804022051c444c08ca5b84c26130402010c2fe226404652da242198120c090806048403020181008f1432034023696c16cd46838341c0804409a886883881214b5ca27e66362a22120e06022844441d00cca5a74f3d02010829e27a204612d324a116108b060583020181008c14910b103202449690e49c4c340c043089906881984b42ac70564038201c100e080402304ac41d408d25a05a2d1e120f0a090605030201182d620a406204892cf299d0e8201008615311d2023296712904d09468503428141008046092886882901224b285c4c2e2c261604022045c44c42c4090a58e5936241b120c090604030201182b2606404692c61f0f850281008621f10510232962988c470381c1008044203901114b08c242161206021858442c80cca58360504b403c323028201e191814100f0c0a080605040302013040a206e046d2c0292714938d090684830181008c12910d2031024495e960b0582c2010080440b6885981194af08c461c140e0a04022062441c4144090a5765e44332f22110c06040302011825e222206404892ba23968d8784828180881471053033295c5513120fce4e0a898907060544c48383024201c18100c0804c089883901981234ad0ae84746e423c3a2c1e16140c0a0604024047442c41440c4095a5625c342e201a17100d080402011822e21aa04692b0289d9b0d8904830181008a13b4031023495596d04c49c8c543c341c140c046086903882881a24aa69a7c583e382c1c160e0804023047c42c41c8091254c564a2b25060302011025624a206204852a52d1e1a96920f0a090786050483028201810092135105203202469510cc84442c0c043108885881984a8296321e0a0602185fc81440cc2535452e171209060302011242e406204652992aa823221c1411910e0a08880705040382820100941111071054024694c12b

private def g4Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g4Blob

private lemma g4_ok :
    (g4Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g5Blob : Nat :=
  0xac5604021062c4ac408c2eb2534830241812100c090806040302011e2a64068046d758339d0e8201008616711d20232bab178bc080420bf897881185d44cc9c6c664e44363424221a120c06040240444434c0c40912e9e5447382a1c18150e0c080706040302012028e20e2066048d74c2ca181008415914310230ba592cd4b4643c24140c04489a902901995d2aca760402105944ec408c2e8e4a2e25170e0702011024a22e20e204857451c90898581808621310b10330ba2544fcc46c54241c0c044903a81915d06c0ba807c60403e302018100c080604024047c40dc08dae80645546443223221c1914110e0a07050402012422220e40a4048d73e209e9387868281808813d10d10510342b9dd48e8a47428140804409488e882881215ce4d8c6b4b09084786e6c5a585048423c36302c28241e18161412100c0a080604028042c414c0cc0922e686a3835201c100e08070402011826a20ea04697302e2b2297158b8603020181008c12b11710320244b971a48c543c1c140c0440b8883882881a15cb2c49a622c1c160e04022482c81c408cae52684e4c39343027261a1813100d0c0806040302012822621a2068048d72827a5990f0c878503028181008c14f20510310244b9297950fcbca8907054483830241c18100c08049097883901901235c88a09480504a40282014100a08040238494415808d2e40613d0201082c227a2046171d332ba21d19910e8c08860403020181009011d11110330244b8e16d19048c683834281c1408046106883882881225c6ca2926c3624120c0604022852500c408d2e3265270d0903010c2ca21a40661714b02924181492100c090806048403020181009212920350236b88190ecc8a06450282014100804609d9029811a5c308a72362e261206022045c44cc0ccae1758432c16100b0804020114286216804657082d168f0907850483028181008c18310520310244b8394d1c080420a98a3881185c14ac560402106244ac408c2e06634d3f332115110b090703011822221620e40689702afa61f130f8a0985028201008c11f11310520244b8117100b8805c4020100804508bc81115c00743a1c0e04021887441c408c2dfe6c36241b120c090604030201182da606404696fe359b8b05850281008816b10b10510242b7e9a928d494180c0804409a892881881215becd2c4a8a08c787062605450463c38302a28201e1c1814100e0c0a080604027881c41440d00922df068341a0d08040201102e221a604656f42f19178c850281008812f30510232b7996508b08458302c18100c080460ac885881901225bc8aea25a3a361e120a06022847441500ccade16739261306030201102ce226206204856ef2d95938a868381808812b10d10710342b76d995514ccb888785c443c2818140c0804808b8888828818812a5ba4a452342c1a160402204a443442c4090adce5d3f3e362a1f1b15120e0907060302012023e20e6062048d6e3329d0e8201008616511d20232b7111cdc843c2c140c0440a3885882881a15b86c0807a6040302018100c08060402384f440d808d2dc0584d4c382c261c16130e0b08070402012022621620e604896dc322d2725a09e1a191693920f0d0c8a0907868605048302820181009b10d20520320246b6d15910ac884440201008045095888a011a5b609e944a0804021853c494808cadac5f3929130f0503011025222620a206856d2ae170b8201008617f11720232b6918d08ec8458482c24180c0804609d885901881225b44a0925040282014100a08040230524415408d2da0542a1c150e0c0706040302011831620e206404896ce3628a41b18120d8c090806048403020181009260340226b64188c48844381c08044088983881195b1c8a4e2e1a06021845c83440cc2d8d6a37352c16140b0a050402011826a21620a404896c62ba19d0e830181008814311d10310242b62978f8bc7c20100804409788f981195b10d27e5a4a462a1e120e0a06023049441c41480d12d87685b403834201c1a100e0d08070402012021a20ee04696c02923948201008614712920232b5f184f0a07860503c3028201814100c080480b0882881981235af05c2e2c1604021885c42c408cad76664c4439332624221312110c090604030201242262224064048d6b62ea58f8c878281808811f30510332b5a54d188c705038281c1410080460a9883882901225ac8c0b08460584240302c201816100c080604024882c40d408dad604f31150703010c29e40e206616aead2b1b16958f0d8907850483028181009012b10530310246b5699140e8c8a074645040282014100804788e902a011a5aa07c443e2c221604022047c44442c4090ad4a5c5448453f382e2a241c181715120e0c09080706040302013022e20e4066048d6a42f9e9309850281008813d11310510242b5198d449c846c342c240c045086885a01995a7eae723a2a260e06022047444c41c40d0ad3359411a0d0a050201102b221a20a20485699311d988e07038201008913b20720232b4b17948bca4180c08044097894881881215a54aa885044282214100a08040230844414c08d2d286b36241b120c090604030201182d660640469692351a81008416d13510230b4893098804c40201008044909a81115a40d29a968c846e645446423c322c2a1e1c16140e0c0a0604026042c41c81440c4095ad1e684e4a3427251a180d0c0806040302012024a21a2066048d68c339c0e080704038201008a16710740234b4413d24080420a78a4881185a1cba7c3e180c080604022487c40c808d2d0c3f3d1b15090703011027a20e60665684ac160b05840201008818310b30232b42198cc8844180c080440b8888881881215a0cac86560804021850c4ac808cad04605a5048403c302d2824201e181412100f0c0a09080605040302013620a4070046d680329c9309830181008816511310310242b3e950a8705438301c18100c080460c48838819012259e882764e1e1a0a0602204ec43441440d0acf15147361b1209060302011428e80620469677322e19170c8b8a05028201008c11730520234b3b110d08868443410080448889069011959c8c6ae84745848423a2c241816120c080604024847442c80c8091acdc5246382928231c140e0a0807050402012025220e20a6048d66c2aa599968d8c8887848281808c11120530334b34d28f8947c28140804409288f88288121599cbc7a5e080402184f44bc808caccc625b4e3f312a271a15120e0d0907060302012421a40e4062048d665219c898481808614311320330b3054d14b85c180c080440a988b88188121597cd4906c6a483630241812100c08060402404d4c0cc08dacb8613b0201082c22762046165b34918a87838281808816d10710510342b2d5a1614104dcd0b0a068585040342c282014100804a086885882a01235960ba523e120602184a447c80cc2caf562b26130e0702011025622620e204856572d168f0907850483028181008c17f10520310244b29999815110e0ccc0a8888070605444403830201c18100c0804c088883881a81235940a25e36120602184bd40c82c9d5c3e2e1f1710080402011423e22e80465648322fa6259e1c9914130f0c8c0a09878605040302820181009811320510330246b22148a4080420c589488118590c9a94584a382c1c160e0804023049442c41c80912c845940201008040201102b2e04456402aa19108850281008814311110510242b1f93924d09c68343018100c080460a48868819012258f8c68a6e5a422e1e16120a06023045c42c41480d12c794f4830241812100c090806040302011e29e4068046d6382f178b0581008612f20b10230b1b988e8e0c4747038201c100804608e9039811a58d05c4c342e261a04022045c44c4344090ac625047282014100a08050402011828e20aa04696302c2b211615908c0b06058403020181009012b10b10330246b161849c34240c0430b08869019858aaba7c7a3e0c060402204f447c40c4090ac526a350201082d626a2046162734ad2a28a31f9e1b169512118f0e0d8a8a090787060504838302820181009e10710540320248b131a0d068342010080440b6886981195890ce6e2c16140a04022059c42c4144090ac4260403b302018100c0806040302011c276206c04696203325199291090884830181008c12511120310244b0e934c484542c1c0c04408598388199586eb8a48a5c522e180c08060402304a445c40c80912c3465381c100e0807040201142ca20e804696182ba7209d138f0e8d07868503028181009011d10d10510310256b0b990c86450281410080448b8902901195848a6884422100804022054c444c08cac186342393626211b1613120b0906030201202262166062048960b2d9f1a0f8e0d0706838201008c11f10d10720244b0517940f0c0bca0786050403c3028201814100c0804a097882881a01235820664e221a06021884443440cc2c076246312e23170e0a070502011822e40e20a204896032b1581008418312b10230b0096100b08058402c201008045885d01125800a886705438302a1c18100e0c080604024050c41c40cc091abf85d211f0b03010c23e416206615fab09d0e8201008616111d20232afd1692cc8b47864483c282418140c08047a029018811a57e498944c4a2620100804022849444d008d2bf04d49160e0b0702011029221620e204855f5351a8201008523520220af91a48c543c1c140c0440b5883882881a157c6a4520402106244a4408c2be268604e483634302724201b1a1812100d0c090806040302013021a606a046d5f02e1e970b840201008813d11730232af615cac74240c04309588e9019857aeccaa8884786e665844423c2c28221e1816140c0a080604026044442c41440c8095abd44f4702010829e28e204615e92c9f950a89070483830181008c15910720310244af397cec984c28140804409d889882881215794a65a361e120a06022054c414c0ccabc56450464038322823201c1914100e0a0807050402012a20e40ac046d5e02d94938a868381808812910d10710342aee58c842c240c0430b8885901985766bc5e44221c0e0402204bc44441c4090abb25641342b1a140d0a050402011825621a20a404895d628a29b170d8b8904830181008c11750310234aea960b0582c2010080440bf885981195750c4a8987262544c382a261c180e0c080604024844c81c40c8091aba44933110903010c292222406615d0aead241f1e1694120f8f0c0a0907860504840302820181009811f10520330246ae6139089c846858342c180c08046106885881881225724a4885244222010080402284a4445008d2b903f3b1b15090703011027620e606655c7b02ba01d18100e8c08060403020181009011d10370234ae0170b8b05c582c100804488b9059011956f8d28c6a54463c2a1e1c140e0c0a060402404d441c41440c4095ab7a68341a0d08040201102d621a604655bc339b120d89060483020181008c16730320234add14d0c080420a98a18811856e4a050282014100a0804022862c415008d2b706633221106030201102da222206204855b72fa09c9693898786848281808c11310d10520344adad94dc582c2814080440b28858828812156cc8a2e2a0e06021885c41c40cc2b655b3d1a0e0d0702011027a21a20e204855af3225a51e19128f0c8a0786050302820181009212520510320246ad713124984c2010080440a48899811956b0ac560c060402188ac40c408cab565e3b2f0402010c27625e404655aa31ac2a26a4211f9c18161512108e0c0b0a890807060584840383020181009e10b10720340248ad41391cd09c68343018100c080460a3886881901225688c4621c0e0402185c481c408c2b425a52362d291e1b120f0a0906050302012025220a6062048d59f2e998f8a888381808811f11110710342aced3d188c705038281c1410080460a7883882901225668c2724c260c0604022058444c40c4090ab324337210f0b0503011028621620a20685597aaa099110d0c8886850281008c11110d20510244aca981714114f0c0b8a08078605c50403c3028201814100c0804c08b882881a81235640b27c3e0804021856447c808cab1c694b3f312d2319150f09070503011c40e40a40669588b41a9a0d0806840201008a13510d40234ac417d30e89874504c2814100804608e889882901225618cca290886c664844363024221812100c080604025044500cc08dab0856402b20100804020112257004455802a150e0a87060383020181008c18310710320244abf19160dcc8b0a06458502c28201410080480859829811a55f0bc9c5e4e34241a120c060402304bc43480c40912af66325211b0b0903011024a21660665576a921948201008614312920232abb098884c44080430899088811955ccb47a785a483c28241e1814120c0a08060402484f441480c8091aae4623831201c100e08070402011860ea04495702e9f1d8f830181008813b11f10310242ab7914d45c240c04309a88b9019855b6aa6656221e0a0602204ac44441440d0aad5573f3a362a1d1b15120e0907060302012023a20e6062048956928140a080504028201008a18910540234ab414d08b08458302c18100c080460a9885881901225598944a1008040218894c088aac84b49321e190f0a06050302011829240a206204895632e2217110e0b8887038201008c11711110720244ab1181312100e4c0989080604c484030242018100c0804a889901b011b5580a25a361e120a060220415c0c8aab74d47160e0b0702011028e21620e2048555b2b1581008417f12b10230aaa9a16d51391904f0e0d0a8a09c8c7870686054503c38343028201c1814100c080500868838828819812c5550ce6a04021059c4d4408c2aa66633221106030201102d6222206204855512c1f16100f8b0805840201008c11f10b50234aa8194d8906c48302418100c080460b29819011a5538a4524c261c0e0402204a444c41c4090aa9a5e3a2f1d080402011025e23a6046554c27a2970b830181008814f11710310242aa5990c86450281410080448b6902901195528c6b4846e5a423c2c241e1614120c0a0604024882c41480c4091aa8a5d271f1b0d0903011023e21a60665540aaa822201411100a08880504028201009011110570234aa018928c4a89454381c180c080460929038818812254fcae963a321e0a060220474c1440ccaa7b4c342c261a16130d0b0402011822621a2164048953a309c0e080704038201008a16110740234a9c11ccc44240c0430a38889019854deb27a0402105644f4408c2a6a4d2f21150b0703011025e21620e20685534ae1d970b840201008813b11730232a9a1450cd86c4824180c080450a1a018811a54cc8c7c64463e321c140e0a04023047c41c81440912a6260302018100c080604030201182e2206a04695301d110e8b088581008811d11110b10242a979389c6834180c080440c58868818812154b4aca87e565448382a241c18120e0c08060402484ac41c80c8091aa545f39261e130f0a06050302011842620a206204895272c29211614908c0b06058403020181009012910b10330246a921a100d080684034201008045906b01125480ce462a1e0e0a06022059c41c41440d0aa3f6644353322110c06040302011826a2222064048951e2f17970b850281008812f11710510242a8e929249410080430a4892901195468c8b4a09690786c64605a50483c3632302824201e181412100c0a0806040278814c0d008e2a304c472613080402011028e226604655143190858481808616d10b20330a89d4d0468342814080440a988688288121544cbaae7c743e3a180c080604023047c47440c80912a24624d4637312c231c16140e0b0a07050402012421640e20a4048d50e289f9c8d8a89848381808a11310740332a855713914d0b89c90685c4834302418100c0804908b886901901235418c0a8807060544038302a201c18100e0c080604025041c40e408daa0056322b190a0502011025660a204654ff27a21108840201008814f11130232a7e148a4080420c18948811853ecb676341c1a0e0402204ec43441c4090a9f2583d2c16100b080402011427a216804654f824988a8381808614920710330a7ad28e8947428140804409288e8828812153d496826e4e42321e1a160a06023043442c81440d129e55043282014100a08050402011828620aa04694f02f261c9793098603020181008c12f11310320244a7712b

private def g5Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g5Blob

private lemma g5_ok :
    (g5Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g6Blob : Nat :=
  0xac9a5856382c1c160e080402304ac42c41c809133bc69625a463f36312d2a231e1b15120f0e0a090706050302013040e20a6062048d9d7392ba61d1c930e8c09860403020181009011d11310330246cea1c49c34240c0430b888690198674ae076704038201c100e080402304ec41d408d33a06f332515110703011024a22220e206859ccb41a0d06840201008817f10d30232ce61751cf87c180c080440a388f88188121672ca45c522e1c0e0402204a445c41c4090b3926e6458504b423c3732302c28211e19181614100f0c0b0a080605040302013c21640a206804919c830a21108840201008816111130232ce219d0080402010080440b3b811167009c4e341a0c06040220c3440c408cb37e6c483d36241b18120c090806040302012027a6066046d9bc2ca5128201008615912520232cdd18d34fce484544c2c241c0c046089885883901a266debc8c705e504638281c14100e0a080402404bc41c414c091b3686656332b221211090603020118256222406204899b32e1a17160d0b8b06858201008c11710d10b20244cd9180c0806040302018100c080460c4881a811a66c0d47c6a3e10080402204d447cc08cb3585a493c2d241e14120f0c0a090605040302012429220a4064048d9aa3121988e07038201008914320720232cd31950468342814080440b2886882881216694d29646322a1e0e0a06022841d01440ccb34551361b12090603020113006204459a12928201494100a080504028201008e12910560234cd014d3c080420a98a7881186674ba5e3e120602184bc47c80cc3339725f45392e261e17130f0a06050302012022e22620a206204a999b389d0e8201008617111d20232ccd1c1a16d513920fce0d0c0a89c9070686054484038343024201c18100c0804f086883901a01246660c8643228140a0804022460c814808cb32c6f4a3b25060302011027624a2062048599530968d87848281808816110530332cc9db9553518dc8c885844382c281c14080480888858838828812a6644b2622a0e06021856481c40cc331b6d3c281e18140f0c0a08060504030201202da20a2066048d98c2b2615930988040201008a12b11340232cc41b18d08d8b090846c5848302c2418100c080491059819011b6618bc5e04021062c4bc408c330a4341270f0d0503011028621a20a20685984ae23970b840201008814711730232cc2199811100ccc08880604440302018100c08049088881c011b6600d67a0402105ac4f4408c32fe5a574b3a322d1e1d19120f0a0906050302012423a40a4062048d97d28a29f8d8b8a848381808a11710740332cbc5a948d4a4180c0804409a8948818812165dc9e6e421e160a06022053c42c41440d0b2eb623126130e0702011022660e204659752c251612900b0805840201008c12510b50234cb81a5755118f8f0a88c7c787054503c3830281c1814100c0804c08f8838828819012b65b8aa665a221e120a06022484441480ccb2cd6864413432281a19140d0a08050402012021a60a6046996430a181008416114310230cb19c930e498904c48302418100c080471099019011a6588b292040210564524408c32c270403a38201d1c100e08070402011c23a20ec04699603793928d868481808812510d30332caedb8ecdcb058502c2814100804609d885882901226568ce7e542a241c120e0c0604023059c41c80c409132b25e5c452f2e170c06040302011825e22e206404899563190858481808618310b20330caa5b18169454120f0d8c0b4a09080786c605048403c302824201814100c0804f082a01a811c65407c4c3e2c261604022047c44c42c4090b29e524f290402010c29e2524046594e33199108830181008817f11110310242ca692918c8948c6438281c140804609288390288122652ca69c684e341a180c080604023054c43440c809132946258544d4238312c2a211c1816150e0c0b080706040302013021640e2066048d944351e9a8201008613d13520232ca11950080402010080440b2b81116500b68e341c1a0e04022051c43441c4090b27a5f554c442826221413110a08050402012022622220a6048993c349f9694918a8784838281808c12910710520344c9cd14cc845c442c0c04408b888885881a164cec8ac967864563c32281e18140c0a08060402484ac81440c8091b264683e34201f1a100d080402011823e21aa0469930389c9309830181008817111310310242c949c1714118e0b8a08c705c50403828201c14100804a08b883882a012364a0a26a36120602184d540c8324f5e2f02010831225e2046192737aba51d128e8603020181008c12511d10320244c931b98d69390904dcb49c84786858483c342c282418140c0804c0868858829018812b648cc086806040302018100c080604023850c40d808d32406d3b0201082da2762046191f36332a221f9b199512110e0d8a89088706048383020181009811110730320246c8d16124b058402c2010080450a4885a0119646098684c34261a0804022444c834808cb22c6b3c281e18140f0c0a08060504030201202d620a2066048d9143118870381008618320710230c8997514f8b87c5c4824180c0804608f88b901881226444b65e4e2a1a0e0602204bc43441c40d0b21f6a35160b02010c26a4162046190d2fa59c968d8c8987848281808c11320530334c864e888746844340804408e888886881216424b29060483024201812100c080604023c56480d008db21069463d2a231e150f0e0a0706050302012027a20e20a206204ad90530a116108b060583020181008c16110b10320244c811914100c8a0806450402820141008047902c81126400a29e6c3624120c0604022853d00c408d31fe68524e3429271a180d0c0806040302012025221a2066048d8fc2b9f988e8a848381808911d20720332c7d570b85c10080430c588b9011963e8bc885e44222010080402284bc445008d31f0534d160e0b070201102a621620e204858f72d239e16920f0a09078605048302820181009214710520320246c7b19cf87c10080430b388f9011963c8c656423616120602204ac42cc0ccb1e37060544c3938302a26201c181513100e0c080706040302013022620e206a048d8f037a2928b878281808812511710510342c775b960e8dcb0a07458502c282014100804808e8858829812263b0da4e1a120602185b443480cc31d166554b3332221e19110f0a06050302012022260a2062048d8e736241d9b120d8c0906048403020181009013b30330236c721896d1904d0c48c7068503834281c141008049086903882901236388be864c26140a04022050c44c4144090b1ba564a2b25080402011025624a604658dc329f950a89070483830181008c16510720310244c6d9a940f0d4c0a0786050403c3028201814100c0804a09a882881a012363608858442c22160804022484442c808cb1ac523e291f0a0502011025223e20a204858d334a69b91908a8785838281808c20b10710510344c6855d24e874180c080440a488e88188121633cc8643228140a080402245fc814808cb19c5333110903010c2a6222406618cdae22970c0b860403020181008c21710330234c6617968d8bcb4786c483c282418140c08048097882981881236324d07a6834201a10080402284f4435008cb1904b4127190f0d0503011241a40a206658c1b1b02c24212018161210900c0b09080605848403020181009810b20370236c6010cfc6c54241c0c0440a18839819962eee07038201c100e080402285c441d008d31706f4a392625131209060302011824a226406204898b7371b99170c8b8b05850281008c11710b20510244c5a9997510f8cc887c6044302018100c0804808f8888819812262d0da743a080402185b4474808cb1646256312b2a150e07060302011825640e206204898b1282794100a080504028201008c14f10550234c581651c080420ac8a38811862bcd8a29c6c684e483634241a18120c080604024843540c808db15c524d2c291c160e0b070402011825221620e404898aa229e8b8481808613d11720330c54dacec080420b589d8811862a4a6984c26100804022054c44cc08cb148571d0f0503010c43a20a206618a3b51a9108870381008813511110710242c519850468342814080440b0886882881216284b85c2e0804021862445c808cb13c69645a544b48463f3c38322d2a2824231e1c19181514120f0e0c0a0908070605040302014820e40a4066049189c1c999389888681808811311110d10342c4d5790cbc10080430a18979011962687c743e3a1c0e04022047c47441c4090b12a6858342c1a160d0b080402011821a416604698942aa52212910a0885028201008c12511110520244c49180c0806040302018100c080460c1881a811a6240c64216120602185fc42c80cc311d673d0201082ce27a2046188b2da7229715138d0b8a870683830181009011710d10710310254c4395924ac10080430a4895901196218baa25a3e361e120a06022847c41500ccb10b66523329221211090603020118252222406204898813831201c18900e080704038201008e20780224c401b97d3108f0e4dcb098847858504c3c302c281814100c0804c0898858828819012b61f8d8ae90746c60483a363024201812100c0806040250474c0d008db0f0653e1f0402010c2ca23e404658763593868481808616b10d20330c39d7110b888805c444020100804608b888a811a61c0b45a3c241e14120c0a0604023062c41480c409130de6a3b350402010c27626a4046586e25128d0681008612520d10230c36978bc984c381c080440978898838812161acc8643228140a080402254148088b0d458472c16100b080402011428e2168046586834aa9998918a8887838281808c11120710510344c33d24e44c240c0430a48899019861869e04020c93c408830c26860504e41403c34302827201e1a1814100f0d0c0a080605040302013821a20a206c049186031a8a6a11f9b15108d8b0a8907058483830181009410b10740310246c2e958e8ac7428140804409588e88288121616ca498524c262010080402284a444d008cb0b05d433e1f060302011028623e206204858572ca3118e0a070503828201008c15910710520244c2b14d2cc878643c2818140c080460a9902881881226144c4621c0e0402185fc81c408c309e66443d3322110c06040302011827a2222064048984e2b93908e868581808811d10d10b10342c265bd5128e0c0a894706054403830201c18100c0804a092883881a01236120dc6e2c16140a0402205c442c4144090b08e6d39261306030201102da22620620485845362e2d229e1b1716920f0d8b8a09078605048302820181009811710530320246c211850080402010080440b0b81116100d6743a080402185ac474808cb07c554922110a0502011029222220a2048583d2f2c211796108c0b06058403020181009012f10b10330246c1e1a938d49c68483424180c0804609a8869018812260e4c8a07c64503e32282014100a0804023c47c815008d307051331b110903010e222c0645834b4a31d95118f0a8787050383028181009013b10710510310256c199815920c0ac908060484030242018100c08049095901a811b60c0d0b6887068443834221c1a100e0804024044443441cc0913058634b372d21190f0b090503011821660a4066982bae9c8f8a898381808811f11310710342c1459cf0a07860503c3028201814100c080480b3882881981236090ae8e743a0c0604022051c47440c4090b0425f4132261a19130d0a0502011822621a40a2048981f312a1f9895120e0a890706048383020181009230720320236c0f19908cc888458442c180c0804608890588188122606cb45a3c241e14120c0a0604023062441480c4091302a5c432e17080402011028622e6046581427a71a138d068603020181008c14f10d10320244c09194f4080420b289e881186044dcb0a09a8c706e58504640382c28201c1614100e0a0804026042c41c4154091b0205e2f02010830625e2046180d3628a6241c9b13120d8c098906048403020181009411340330236c06191492cf0c8a47864503c30281814100c08049094902881901236018ac56342c1a160402204ac43442c4090b00a6a3a351d080402011026a23a60465804302018100c08060403020181008d103c0224c001a56d04fcb49c8c6c543c34241c140c048086883882981a25ffaa6944a0804021854c494808caffc59452e1706030201102b222e206204857fd31aea11f1612108f8b0906058483020181009211f10b20320246bfd098884c4408043109888881195fe4d0766834201a10080402284ec435008caff0572f1d0903010c25e23a406617f5aa249c150e0c0a8706040383020181009014910710330246bfa17ce4ac4c3c140c044095889882881a15fbec48c646246321c140e0a04023081cc14408d2fda4d3521150b0703011026a21620e206857e9b32d2aa824221e1998169412110f0c0a09088807860504840302820181009e11110520340248bf417130b898705c4c381c100804608b889883901225f98b0582c16100804022062c42cc08cafc8613f2a15120e090706030201182c220e406204897df2f209a178d0a0685028201008c12f10d10520244bef114ec5c240c04309d88b901985f6aac8e560804021851c4ac808cafb46e4a423725211e160f0b0a06050302012024a21620a206204ad7d9369c0e080704038201008a16d10740234bec1b0d8906c48302418100c080460b89819011a5f58a6622a0e06021854c81c40cc2fa9643d322819140a08050402011827a40a604697d4359c9309830181008816b11310310242be996d0c6838341c080440a1886883881215f44c06040302018100c08060402305fc40d408d2fa06a352e170a0502011026a22e20a204857cf34abaa231e1d15118f0e8e0a8a07870605038302820181009811d10710510320256be518ca4846c2c240c044094885981995f22d09c90684e483430241a1812100c080604024883480cc08daf884f4d160e0b0702011029e21620e204857c32fa826201413100a09880504028201009011310570234be019cec080420b389d881185ef4c47c70623e381c100e0804023047c81cc08d2f785a514b36322d1e1b19120f0a0906050302012440aa062046d7bb2e2c22a1181716108c0b8b0806058403020181009411710b10340246bdc11ce44c240c0430a3889901985edacc6654442a221c0e0c0604023084441c40c40912f6a524a2925080402011025224a604657b42f2b1795830181008812f12b10310242bd78e89874584c2c0804408e889885881215eb4ca78503c30281e1814100c0a080604024059441440cc091af5853490201082a6292204617ab2ca21108840201008815911130232bd21b990dcc8b06458502c281410080471059029011a5e88d8c0a890807e706c605448403836302a24201c1812100e0c080604027041cc0d808daf405d4e413e271f1e1a0f0d0a06050302012023e21a20a206204ad79d2799888481808614f11120330bcdda930e4d4984c3018100c0804609a889881901225e68c6847a422c2416120c060402304f442c80c40912f2e694b45231917150f070503011822e20e40a20689795aaa39108850281008814711110510242bc99a0e8d0807468403420100804608e886a811a5e40b486785a483c28241e1814120c0a080604024850c41480c8091af1c582c160b08040201103122166046578c31291895148a8703830181008c12920710310244bc5970b85c10080430c188b901195e28ce4e1a1206021859c43480cc2f134937210f0b0503011029221620a20685786ab231c1594118e0a07050403828201009012b10710530246bc219910eccc88443018100c0804609d888881901225e08bc805e402010080402244be0088af00613e1f0402010c2c223e4046577e2c968d87848281808815910530332bbbd6d51393508d0b0a89c84706858543834302c1c18100c0804c0868858838819012b5dd89e984c26100804022053c44cc08caee857453a2e1d171209060302011823a22e40620489773323028259e191814100f0c8c0a08078605040302820181009830510350236bb8174ac7c240c04309588f901985dbada6e2c16140a0402205b442c4144090aed66c514a3625241b120c0906040302011e24a8064046976a2a999788878281808812f11110510342bb45ace0704038201c10080450b5883a011a5da0c6421612060218c2c80c82ecb6a350201082e226a204617652924948201008614912920232bb11a57d6918fce4b4a8988c78544c483c3828241c18140c0804c0898838829018812b5d84b088805844402c222016100804023844442d808d2ec0685c41342e281a17140d0a08050402012022e21a20a6048975c311e988e07038201008913d20720232bad12b

private def g6Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g6Blob

private lemma g6_ok :
    (g6Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g7Blob : Nat :=
  0xeca476520c060402204ec4a440c4090b8b2755d4e3e3427241f1a120d0c0906040302012423e21a4064048dc5631251c18928e0704038201008c12520730234e2a1d190e8c87464502814100804608e9829011a7148e6d2b48c8a7e5c5a54463c2e2a241e1c14120e0c0a0604026045c41c41480c4095b89a6647443322110c06040302011828e22220640489c4a391c9309830181008817f11310310242e2397934bcb07058382c1c1008046097885883901227118d890866c483630241812100c080604024050cc0cc08db8885b3527150d0703011026a21a20e20685c42b8a01008040201008817170222e201a0d068342010080440c58869811970f0c69284422c2416120c0604023052442c80c4091387655322219110a0502011242240a20465c39382b2a1c1815950e0c0a880706040383020181009412b10710340246e1c1acb46c3c24140c0440b58829819970daaea6743a0c0604022054c47440c4090b86a5f4c282614130a08050402011842620a60469c342c291614900b0805840201008c12910b50234e181bd3929049c9478683c342818140c080480928868828818812a70bc8a72422e261606022045c44c42c40d0b8556746231c140e0a0705040201182ce20e20a40489c2a2ca89b0d8904830181008a15940310234e149a910d488444020100804509a888a011a70a0ba3e1e0a06021887c41440cc384f6e37160b0a0502011030621620a20485c253118950a8703830181008a40710310234e119e1918169412d2100f0c8c0b4a090807864605048403c302824201814100c08050102901b011c7080ec7a76080402184f44ec808cb83c7529271b0d0903011025221a60665c1bb6a116108b060583020181008c16d10b10320244e0d1a48c543c1c140c0440c4883882881a17062e87c743e3a20100804022847c475008cb830665e332f22121109060302011825e22240620489c172da78d07068381008814f10d10710242e0a9c9b15130fce4d8a89890706c544c483830241c18100c0804c089883981901237038c2944a08040218584494808cb8146357372d211d0f0b090503011823a21620a40689c09b42e27229a1817138d0c0b8806860403020181009411710d10340246e0414918c8a48c6438281c140804609488390288122701cca8e04021059451c408c38066b430201082d628620461c01289d8d8481808613b50320e005c100e080704038201c1008046083d81127000744c3a34261a04022047444c4344090b7f65d4d423e2a211f16150e0b07060302012023e21620e206204a9bf93795928481808612b12520330dfbda968d8d4b4786c483c282418140c0804809a882981881236fccc49262381c0e0804022452481c808cb7e46e64413734322c1a1916140d0b0a050402012421a21640a4048dbee2f2617930988040201008a12f11340232df41146c5c240c04310b981906f96eed2ccaaa88c88787066545046443c38302a28221e1c1814100e0c0a080604028044441c41440cc09637c8763b160b02010c27641620465be32b29958201008615312b20232df11d538f49c68483424180c0804609e886901881226f84e8aea474523a180c08060402304a447440c809137bc735c3e2e1f17140a050402011823e22e20a40489bda30988a8381808616120710330decdb18d61452108d8c0b090846c60584840302c242018100c0804c885a01a011b6f60e4be9672644c3c32261e140c0a0604024044cc1440c409137aa68341a0d080402011031221a60465bd42ca814100a080504028201008c15910550234de81c4fca8544838241c180c080460b8883901881226f3c92824e1e1a0a06022052443441440d0b79b5d331f1b110903011023e22260665bcab81c0e080704038201008a17f10740234de41693cf0b4907850483c3028241814100c080490a7882901901236f18ce8a5c2e0c0604022059c45c40c4090b7864c442c26221613110b0402011822622221640489bc231231d18918e8705038281008c11d20710510244de09bd812900c094806040302018100c08048092881b811a6f00d4866a0804021850c4d4808cb77c6447322819140a08050402011828e40a60469bbc2daa271a15138e0d0a8706860383020181009220d10710320246ddd14ce44c240c0430a9889901986ee2dcac846e56423c2c1e16140c0a060402404ac42c41440c4095376e66332211060302011031622220620485bb134a8a59f96918d8c8a8784838281808f10720540334dd7db50468342814080440b6886882881216eb4b8b09a705c58382e2c1c16100e0804024045c42c41cc091375861490201082c229220461ba93b281e1d98140f0c0a08078605040302820181009413b10510340246dd41d58c9c84342c240c044886905901996e9ae87a743a10080402204f4474c08cb7486c36241b120c0906040302011830660640469ba239a2948b878281808812911710510342dd05a11100d0888068444034201008047088886b011a6e80ca8c4638281c140e0a0804023059441c4148091373c725d4c3e39261f18130c0806040302012023e22620660489b9c35a116108b060583020181008c16b10b10320244dcb1c189815120fce0c4c0a890807060544840383024201c18100c0804d903901a811b6e40aaa64422140a04022054c4444144090b71e56522b29080402011025625260465b8c322f259e19178f0c8a0786050302820181009212f20510320246dc51a8d4984c381c0804409a889883881216e24aea2746c3a3624120c0604023047540c408d370e4d3d21150b0703011027a21620e20685b85b72c28201b9614100b0a08058504028201009210b10580236dc00e49c4c340c043109886881986dfeccb88a88665c48442e242218120c080604024845c44480c8091b6fc6946432a231e150f0e0a0706050302012028620e20a206204adb7b2ca781008415914f10230dbb97d31289894504c28141008046092889882901226dd8c68e84422c2416120c0604023051c42c80c409136ea763b22110e0702011027622220e20485b6d3ab6342d2724209e1b1a169413920f0d8d0c0a09078686050484030282018100a010d10530330248db61d0e8b074582c100804488e905901196da8e67a5c2e140a0402204f445c4144090b6ce554b37332119110f0b0503011822221640a20689b64b9291c9493098904830181008c12911320310244db19812500c0806040302018100c080470a4881b011a6d80c4b69a62342c1c1a160e04023043442c81c409136be713e1f0402010c2e223e40465b5e33a21108840201008816711130232dae15d14745c541c0c04408e88b883881a16d6ee0c8a08c70645046383228201c14100e0a0804025041cc15008db6b06a5842352c2118160c0b0806040302012026a2162066048db5437a51f9b15128d8a89070483830181009012510730310244da897130b898805c4c4020100804608b889a811a6d40cc6644220c0604022062444440c4090b6966e37160b0a050201102fe21620a20485b4930a418120c090806048403020181008f16120340236da41a57ce4c48c544c3c1c140c046089903882881a26d1ac65e423616120602204bc42cc0ccb6876d40201008040201102dae0445b402ead259f19168f8f0c8907850483028181009211f20520310246d9f9514ce0a87060543830201c18100c080480a9883881981236cf0aaa48852442822140a080402304a44444148091367465452e1706030201102ca22e20620485b3934219a0d0806840201008a14310d40232d9c1b15944d8ac906c48302418100c08047895a019011a6cd8ec76080402148ec80883664755b3f332715110d090703011822221a20e40689b31ba302ba81e1d1814100f0e8c0a08078605040302820181009811d10510350246d981891cc470381c10080448a3903901196cb8bc945e4a10080402204bc494c08cb6586b411a0d0a050201102d621a20a20485b2b39261e9c93098603020181008c13d11310320244d9519cb46c3c24140c0440b3882981996ca2b09e582c2016100804022853c42d008cb650643219140a050402011231640a40465b2638201f1c100f8e080704038201008e11f10760234d901a8d4080420c189a881186c7cb29c684e341a180c080604023056443440c8091363c6f4b25190f0503011024a60a20665b19b3221998110c0888060403020181008f21110340234d8c17d24984c2814080440a4889882881216c5c8a862e1206021850c45c80cc362d6e69635a544d46423f3c372d2c2a2423211e1c161514120f0e0c0b0a09070605040302014821620e20a406404b1b1229148d0681008612920d10230d88944e46c4c240c043889b01916c36ac5c562e1c0e0402204ac45c41c4090b6164741270f0d0503011028e21a20a20685b0aa512910b088581008812511110b10242d8395cd474240c04309a88e901986c12d0b69870684c3834261c1a100e0804024044c43441cc09136086c604840363024201b1812100c09080604030201286072044db00312f1897950a8703830181008c12f20710310244d7e9d538ec9c68483424180c0804609d886901881226bdce88874443a38221c0e0804023047444441c809135ec67430201082ce28620461af539b22e25a29e1917140f0c8c0b8a078605040302820181009811720510330246d7a124fc6c54241c0c0440a4883981996bcae484724c422c26160c0604023044c82c40c409135e2713d0201082e227a20461aed35209a9a0d0a0685028201008c13510d10520244d7514c08041929881106ba4e0a8a47060545238302a201c18100e0c08060402504a441c40d0091b5d061470201082c228e20461ae7332d2aa89b1996910f0d890887850483028181009411110540310246d729bd7528f8947c3018100c0804609288f881901226b88c642161206021862c42c80cc35c15650402b282014100a08050402011c25620ac0469ae034918a87838281808818310710510342d6ecb8685c340804310b886881196b74dc6e64322c16140a04022842d014408d35b6574f3a1d060302011029e23a20620485ad932a21108840201008816511130232d6a1b4fca8544838241c180c080460b6883901881226b4cd0c0b09c846860584e424034302c201a1816100c080604026043442c40d4091b5a04b3d2d190f090503011227a40a40665aceaf24978201008614912f20232d6718918e0c4a08c70503828201c1410080481838829811b6b304c26040210c4c408835966c36241b120c090604030201182fe60640469aca2ca68b07058381008815910b10710242d628f8887c6844340804408f888886881216b0cc8643228140a08040224624814808cb5846b40201008040201102d6e0445ac0299b9087858281808815310b10510342d5fd2894281408043112882881196af4eaa24e361a1206022083500c8b579743b3a1d080402011027623a60465abc392fad2826241e1c98169413120f0c0a09890807860504840302820181009e11310520340248d5c1a958d4ac180c0804409a895881881216ad4ba7e623e2a120e06022447c81c80ccb5676644433322110c06040302011828622220640489ab2381e9c100e080704038201008c13d10750234d5818d1508d8b8846c5c58482c24180c0804808b885981881226abcde524a120602184a449480cc3555695b4e4b4641322a27231e1a19150f0e0d0a0706050302013021a20e40a206204adaa9372c1f1b96140f8b0a058504028201009011f10b10530244d52194b46c3c24140c0440b2882981996a86c08e806040302018100c080604023851c40d808d35405e3a2f1d0a0502011025e23a20a20485a9f269d908a858381808813b10b10710342d4f5a0d068342010080440c1886981196a70c4621c0e04021862c81c408c35365933110903010c2b222240661a98ae2517128b88040201008a12511740232d4c14d48a410080430a9894901196a58d8a8a2907e706c54483836302a241c1812100e0c080604026041d40cc08db5286455504432282220191411100a08050402012422240aa046da9033a116108b060583020181008c16710b10320244d471593cac10080430a7895901196a28c28c4638281c140e0a0804023058441c4148091350c5d493e1f060302011029223e20620485a853a2ba71d1a13920e8d0906860483020181009211d10d20320246d411ccecb85c28140804409d88b882881216a04d4806a402010080402244d60088b500726639332a26221513110e07060302012022622220e206204a9a7f3190858481808618910b20330d3edc4f0a07860503c3028201814100c080480b88828819812369f0e0b09a7058382c201c16100e0804023c82c41d008d34f0693f2d2b23150f09070503011825620e20a40689a74b7a51e92830181008813d12510310242d399817920c0bc908060484030242018100c08049097901a811b69c0ca8604021059450c408c34de6e52423729211e160f0b0a06050302012025221620a206204ada6d2ca61309840201008815911330232d36189715114c4b8a8705c5438301c18100c0804908b9038819012369a8d0a08268503428201a14100a0804023c834415008d34d06d3e1f0402010c2da23e40465a662a9a9988878281808813511110510342d32d3ce44c240c0430a788990198698ad8c8b496786c645a483c363228241e1814120c0a0806040260c14c0c808db4bc5f4726130a0502011028e22620a20485a592eab8f8e878281808811f11d10510342d2b5acfca8544838241c180c080460b58839018812269549a6e624632160e0a022442c81c814cb4a35b4a34251c1a0e0d070402011824a21a20e40489a4e3331ac24222119961211108c0b09088605848403020181009811110b20330246d261a8d4080420bf89a88118692ce8743a2010080402208750088b4907345412d27170f0d090503011822e21a20a40689a479f0f870381008621f10710230d239c930ece4984c3018100c0804609d889881901226918a45210080402188a4c088b4885351361b120906030201142a680620469a432f178d0b068581008812f10d10b10242d209c1a58151411900f0e0c0a8a08c807870605450403c383028201c1814100c08050083882881b81246900b8925c2e100804022052445cc08cb4786f25210b03010c24a41620661a3baaa79108850281008814f11110510242d1d988c4381c080430c49038811868e4dc7a6e582c2816140a080402304f442c4148091346c473f1b15090703011028e20e60665a35b42b271a15938d0c06860403020181009012b10d10330246d1a1910cc8a0645028201410080460a19029811a68b0ae9a847454423a2c2a1c160e0c0604024047442c41c40c409534565f392f130f0503011025e22620a20685a29b62ea41f1b18120f8d8c090806048403020181009411f30340236d1419d0468342814080440b388688288121689cc28a5c2e0c0604022058445c40c4090b44a5b3127150d0703011021a60e20665a20ac26201613100b098805840201008e11310b60234d1018d44dcb4846c3c2c24140c046085882a819a686acc6644220c0604022060c44440c4090b4326a543f352a241c15120e0c090706040302012426a20e4064048da162ca5990f0c878503028181008c15920510310244d099791cbc10080430a3897901196848c06040302018100c080604023062c40d408d3420735c3a2e1d17140a050402011823a22e20a40489a0e39271c9b13930d8d09890684830181009011310d30310246d069a48c543c1c140c0440bf883882881a1682ee2760402105c44ec408c341665422c21160c0b0604030201182ca21620640489a0a2b1f158f850281008812b11f10510242d049c18910e0c48870444038201c1008047888903a011a6820deb49490785a504a483c3028241e181412100c0a080604026049441480cc091b408684034201a100d080402011621b40449a002b998e8d888481808811d11130332cffdb8dc582c2814080441858828811967fcc8be988c644c46383228261c140e0a0804024844c41c8148091b3f45d27211f0d0b03011023e21a216206859f9b69e81008416d13d10230cfc8b8885c440804308b9088811867dcb692341c1a0e04022052443441c4090b3e66c52513629241b120c0906040302011e252806404699f229a814100a080504028201008c15310550234cf812cecb4643c24140c04489d9029019967b6a89e705438302a1c18100e0c080604024053c41c40cc091b3d86b3e1f0402010c2d623e404659ea31a1a1108b090584830181008c14310b20310244cf499955391104f0d0cc9c88786850443c3430281814100c0804c0888868828819012b6798bc5e0c060402188bc40c408cb3c66a3532190a0502011026a60a204659e1302e2422a0181712100c0b890806048403020181009511720360236cf012b

private def g7Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g7Blob

private lemma g7_ok :
    (g7Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g8Blob : Nat :=
  0xce9a2c1c160e04022059c42c41c4090bdf67a413d341a140d0a050402011827a21a20a40489efa391c9309830181008818b11310310242f799640804192c881107bc4f0dcc6c0b4b0a09084786e605a58504842403c302c2824201e18161412100c0a080604029042c41480d40923de06b4a250402010c2d624a40465eee2daba71d15138e8d0a870683830181009011d10d10710310254f7697158b8ac5c4020100804509588ba01197ba0e28c4638281c140e0a080402305c441c41480913dcc76433b0402010c28627640465ee2332eaa9f19910f8f08878503028181009011f11110510310254f709a13100d09880684c4034201008047089886b011a7b80c89e6450322814100a0804023053c814c08d3db87551412d271b0f0d090503011821a20aa0669ed9b82f2a1c1817950e0c0a880706040383020181009412f10710340246f6c188c4b85c381c0804408b983881197b44e8887444403a22201008040230474445408d3da05f5326130a050201102a622620a20485ecd3624a41b120d8c0906048403020181009014930330236f661bd291c94180c080440a3892881881217b24ce66221206021859c44480cc3d8f654e34271a0d0c0604030201182ca21a20640489ec63eb4ad25a31f991695118f0c8a89078705048383028181009810730520310246f619f0f87c10080430bf88f901197b08f6c0a480605240302018100c08060402404a440dc08d3d806335211b0b0903011026a21660665ebebd2b1e95830181008813d12b10310242f5e9c9713114e4b898905c4c48302418100c0804908b889901901237ae8f2dc826e342c1a16140a04023043482c41440913d726b31150703010c2d640e20661eb8bc1e140f0c0a078605040302820181009018310510330246f5a1749c7c340c04308f906881987acac2a26c3624120c0604022858500c408d3d627766544d4442332c2a22211c1615110e0c0b0706040302013022221620e206404adeae36a418120c090806048403020181008f16d20340236f541d8ec984c381c0804409d889883881217a9cd4946a4a10080402204d4494c08cbd48533f1b1509070301102a620e60665ea39f170f8b8b0581008811f11710b10242f519c189411900e0c4a08c807050403828201c14100804a903882b011b7a80ea9c864e34241a120c0604023050c43480c40913d3e5f4b39372119130f0b0503011822621640a20689e9dacac160b0805840201008a15910b40234f4c1d1b1695cf0e8d8b49078746c50483c3028241814100c0804c08e882981901237a58ce984c26100804022059c44cc08cbd285b56342b1c1a0e0d070402011825621a20e40489e923797928481808612f12520330f48d8d3d088458482c24180c080460a7885901881227a34e6b8aa885c50442e282214100a0804024045c444414c0913d187c5d54483f3e382a241f1c1815120e0c09080706040302013023e20e4066048de8435a481008416b14910230f419b91cdcb058502c281410080460a3885882901227a08e4724c260c0604022062444c40c4090bd027a403d2010080402011227b00445e803c95908581808612b20b10330f3e598d8cc886c484424180c080461089818811a79ecbca65e0804021854c4bc808cbcf4786864504e4b413c34323028271e1a191814100f0d0c0a080605040302013c21a40a20680491e7838a2970b830181008817111710310242f3a9a988d4c4a854381c180c0804609a9038818812279bcbea498524c2826140a080402304a444c41480913cdc7658423b2c2118160c0b080604030201202762162066048de6c381c0e080704038201008a18b10740234f341d56cfce49c544c34241c0c046089886883901a27992aa7a66221e0a0602204f444441440d0bcc3654d160e0b070201102ca21620e20485e61363028a4201b1812100d8c090806048403020181009550360226f30170d0b8685c34100804488b906901197978e886743a100804022050c474c08cbcb86f69544a463c2a25231e1c15140f0e0c0a070605040302013024a20e20a206404ade5a39a5a2968d8c8b87848281808c11720530334f2958540a080504028201410080460b0882a811a7940dcbc846e5e423c2c1e16140c0a060402404bc42c41440c40953c9672664c443933302622181311100c080604030201282262222068048de483e321f190f8c8a05028201008c11f30520234f231ed48fcd8a8a46c544838241c180c08048094883981881237914f47a0402105fc4f4408c3c867958402c2016100b0804020118416e0449e402cab9d0e830181008815911d10310242f1f9893cc470381c10080448a79039011978f8f0b4ac90785a5650483c3028241e181412100c0a08060402604ac41480cc091bc786d470201082da28e20461e3b26a1908a858381808814310b10710342f1d5a924d410080430a489a9011978e8eeb6aa8c82464434221c1a140e0a04024044443441c41440953c6e4a262516130b02011024a22621620485e353b1d81008418313b10230f189c181715114e0c0b8a88070605c54403830201c18100c0804c08b883881a812378c0ca66221206021859444480cc3c5d674b321e190f0a0605030201182ce40a20620489e2d3ab631a7211b1a161392108d8d0b090686058483020181009810d10b30320246f151754cf87c180c080440a988f88188121789cd27e625a462a1e120e0a060230c1c41480cd3c4b744c3a261d1c130e070402011823a22620e40489e222f291794840201008812f12930232f0e1cd0cb85c2814080440a188b882881217864d69060483024201812100c080604023c5ac80d008dbc304f41270f0d0503011029e21a20a20685e16b7322c26a31c1b991614118e0c8b0a0705850403828201009810b10720530246f0a15cec74240c04309d88e90198784ed094684a4034201a1008040230494435408d3c20725f5a5139362d261e1b13120f0a0906050302012822620a8062048de0f3e1f0f88040201008821f40222f041ed2ca4643c140c04409498288199781ef4a87e7a5448382a241c18120e0c08060402484f441c80c8091bc0c6a3a351d0a0502011026a23a20a20485e0538a21108840201008817111130232f021e1814100f0c0a080786050403c3028201814100c0804b082881d011b7800ca984c26100804022059444cc08cbbf877332b15110703011025622220e20685dfbb1ae9b96908f8785848281808c11f10b10520344efc5c0e0704038201c10080450c4883a011a77e0ec82766834281a140a080402304ec43441480913bec6c484736241b18120c090806040302012028e6066046ddf42914910b088581008812911110b10242ef99a52518a88c78543c38281c18140c080480a48838828818812b77c4ea4e1a1206021860c43480cc3bdf614f0201082c229e20461def37a52297128b8904830181008c12511720310244ef58f8987c684c340804408f8898868812177a4e8b0ae84746058423a302c201816100c080604025047442c40d0091bbd0513f1b15090703011020ee0645de6acab158201008615912b20232ef31999169552d10f0ccc8b4908878645048443c3028241814100c0804d888902901901237788dc6e2c16140a04022062c42c4144090bbba68625b544e3834312a271c1a18150e0d0c080706040302013021a40e2066048dddc3926219c93098603020181008c14311310320244eeb1714cb85c2010080440a988b981197750d4c0906a6048403024201812100c08060402484d480d408dbba06d46231c140e0a0705040201182da20e20a40489dce38968d87848281808817110530332ee5ded7548f8a47c3018100c0804609488f881901227728f47a6432140a0402204f4c14408cbb9245332717110d03011022e22221a20685dc8bcb1a6a11f95108b0a8907058483830181009220b10720310246ee399d289410080430b3892901197718f078503c30281e1814100c0a08060402405fc41440cc091bb88777044403822201c11100e08070402012022220ee0469dc0362f289b17920d89060483020181008f12f40320234edf1a55d2c8c7464543c1c140c04608e883902881a276f2ecac76560c060402204ec4ac40c4090bb765939130903010c2b222640661db9baad272096938f0d090786850483028181009220d10520310246eda9917d4130c8a0988064504c402820141008049089902a811b76c0e8743a0804021860c474808cbb5c6b470201082d628e20461dad31231f18918f8705038281008c11f20710510244ed59a124d06840342010080450a4886a011976a0e6dcb88a84786e5c58423c2e2c281e1816140c0a080604026045c42c41440c8095bb4c524a29250a0502011025224a20a20485da13027a018100c08060403020181008e14f10360234ed01c8e4a898544c381c180c08046109883881881227674d46a342c1a160402204d443442c4090bb36654b321e190f0a0605030201182ca40a20620489d9731a899908d88858481808a11110b40332ecadc50c080420b88a188118764cce622a0e06021859c81c40cc3b25573a1d1209060302011243a40620465d912c2b1615900b0805840201008c12b10b50234ec8178bcb85c381c0804409788b88388121763cc29c684e341a180c080604023058443440c80913b1c595522110a050201102b222220a20485d8d3d1f1e8f840201008813d11f30232ec61e1c1b1a56951412118fcf0e0d8c0b4a8a0908c78706c60545048403c38302824201c1814100c08054083882981a01247620928a2e1206021852445c80cc3b075b531a0e0d070201102a621a20e20485d812f9c9a89878281808813511310510342ec05d900ec804020100804489dc01117600decc9488664a44302218100c080604024049444440cc0913af8752b271b0d0903011025621a60665d7ab12698960e0b0705838201008c10b30720234ebd17148b8a45c4020100804509488ba011975e0e8d0827468503a34281a14100a08040240474434414c0913ae84b432d190f090503011228640a40665d71b71b8b05850281008818910b10510242eb797544f8d87c6c4824180c0804608fa818811a75b4d48e6a0804021851c4d4808cbacc5646322b23190e0a070502011825620e40a20489d653931ac2624211c961312108c0b09890605848403020181009811310b20330246eb2154eccc443c140c04409d888882881a1758ada8a5c2e0c060402205b445c40c4090bac25e50402f282014100a08050402011c25e20ac0469d6033a481008416714910230eaf910d088684434100804490888690119756894744a3a1c0e04022049447441c4090baae695b4d4137272321150f0d0b070503012021a21620e20a206a9d53b61b120d89060483020181008c18b30320234ea917d3c984c2814080440a7889882881217544e086704038201c100e0804023050c41d408d3aa07a523d29060302011027a25220620485d4f3c9f160f8b058201008911f20b20232ea71e1912cf0c8a0786460503c3028201814100c0804a2028819811b7530eeccc47e666254442a24221c120e0c0604024844481c80c4091ba92763b0201082fe27620461d4537a896928d87848281808a12510540332ea25ad188c705038281c1410080460b5883882901227508ead0c09c908068604e4840343024201a1812100c080604026043480dc08dba805d451f17150703011023e22e20e20685d3eba2bab1d158e8603020181008c12b11d10320244e9d1b961554110dcb0a088585044402c282014100804a088885882a012374e0b2a8705438302a1c18100e0c080604024056441c40cc091ba687341322e1a19170d0a0502011822e21a40a20489d3332a5128201008616512520232e991a978d4bc180c0804409a8978818812174c4b4a6785a483c28241e1814120c0a080604024854c41480c8091ba5c614d160e0b070201102c221620e20485d2d391c9309830181008818311310310242e9593cfc6c54241c0c0440a78839819974a6b6a4685238341c1a0e080402304a443441c80913a4c71422c21160c0b0604030201182e221620640489d2234a3a315118f0a8787050383028181009014710710510310256e8f9b171452114d8b8906c605c4830242018100c0804a08ba019811b7470e0c49870624c3826201c100e0804023c44c81d008d3a306649443322110c06040302011829222220640489d163d1e8201008523d20220e891e4a4842c0c043094905881987446f0c0baa07c786050403e3c3028201e1814100c0a080604026047c41440d4091ba2057391d1b130903011023a22660665d0eb7a52192830181008814312510310242e869a160d0b06858342c2010080461068859811a7430eca87e765448382a241c18120e0c08060402484ec41c80c8091ba1475270d0903010c2fe21a40661d059713110b898881008811711311110242e829793cbc10080430a7897901197408dcc6b496846e6c645a423c36322c241e1614120c0a0604026042c814c0c4091ba0274403a201d10080402011423b20445d0032988a8381808616520710330e7fd84cc44240c0430b08889019873f2d48c706a504638281c14100e0a080402404d441c414c091b9f873452b170f0503011025622e20a20685cf9b3a418120c090806048403020181008f16720340236e7c1b51088442010080440b68889811973d0a27a36120602184f540c839e7725f4e4c413c393427261e1a14130f0d0c0a0605040302013022621a20a206404adcf22e170e0b87038201008921710720232e771a4fcbcb48c543c241c140c046097883882901a273aac8a09464504a32282014100a0804023c494815008d39d06c36241b120c0906040302011831260640469ce62b15840201008622b30222e721995d54e8cc887874443c2818140c0804808e8888828818812b738cba6a3e120602184d447c80cc39c3706058544d424038302c2a21201c181615100e0c0b080706040302013821620e206c048dce02ca981008415915310230e6d9a11cd06840342010080450a3886a01197360d68a5c2e0c060402205ac45c40c4090b9ae6f392515130703011024a22620e20685cd5bc9e8b0581008613d20b10232e6a9e1694920f0b4a4a090786050483c302824201814100c0804c094882901981237350ee887c443e38221c0e0804023047c44441c809139a4763b32190a0502011027660a20465ccf32a481008416514910230e6698530984c2010080440b0889981197330eab6a29c7e6c544e36342a241c1a120e0c0604025043441d00c4091b9966e43372c16140b0a050402011828621620a40489cca351a81008418b13510230e639d0e87410080430bf88e901197318e6b8a0805c50402e282014100a0804024045c415c08d39806d2d1b0f09050301102da20a60665cbdb92b1c9593098904830181008c12b11320310244e5c95c9c74340c04308e9068819872ded2c8c4a8968c78646254463c38322a281e1c18140e0c0a080604026c81c81440c8091b96c4745170903010c28e22e40661cb4aea79f0f830181008814f11f10310242e599c50468342814080440b88868828812172c4d8ccc090886c666048444036302422201812100c0806040260444c0d408db9605937210f0b050301102b221620a20685cae9d170e8b8b0581008811d11710b10242e549c0e0704038201c10080450c1883a011a72a0d0bc9c685e4e34301a18100c08060402404bc43440cc091b9486f634a422c25242116120c0b0906040302012424a2164064048dc9e3c281e9e18140f0c0a08078605040302820181009413d10510340246e4c1dccca454441c0c044094888883881a1725aec7c763e10080402204ec47cc08cb9286e5f4d4637262316130e0b0a070502012022621620e20a204a9c93352e229a970b8603020181008c13511710320244e4919d1c080420b38a3881187244ea96825a4e321e1a120a060230434c1480cd39215655442b2214110a050402011825622220a40489c8e3a2baa241f9d1c15120e8e0c0a89070604840383020181009811d10720330246e461614cb058402c2010080450a9885a01197220da860402105b450c408c390e6449322819140a08050402011829240a60469c842ca9148201008615912920232e411a48c543c1c140c0440c5883882881a17206e4c0988072604c4030262018100c080604024844c40e008db900664e42332722211a16110d0b060302012022221a216206204a9c7d362d289e1b16920f0d8a09078605048302820181009510560320236e3d178f8bc7c28140804409788f8828812171d4e0d0b6a08c827068504640383428201c1a14100e0a0804026043441c4154091b8e0634d3f31211b150b090703011821640e60669c6cb5a21108840201008816b11130232e361852cc878643c2818140c080460b09028818812271acca9060483024201812100c080604023c59480d008db8d05c4f2e17080402011029e22e60465c642faa9c9996898887848281808c11311110520344e31d58ac68340804309590688118718cd46a0402106244d4408c38ba786e58423c372c28211e1816140f0c0b0a080605040302013041620a2066048dc5c3b9e9108870381008813d11110710242e2d92b

private def g8Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g8Blob

private lemma g8_ok :
    (g8Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g9Blob : Nat :=
  0xdeba4a3e1e0a06022049447c41440d0c3355c442e2c221716110b0402011822e2222164048a19a3d2f1e97830181008813d12f103102430cc9915940c8aca06450402820141008047895902a011a8660eab67e624e362a1a120e06023043481cc0cd432f7947160b02010c28e4162046218f29a28b84818086153117203310c75c530984c2010080440b8889981198630d8d4a26c6a48362418120c080604023c4d500c808d4314655522110a050201102ca22220a204861893a251d128e88040201008a12511d402330c4209e1b9a161390904f0dcd0b0a09c8478686058503c34302c28201814100c080500868858828819812c86110272562a260e0602204ac44c41c40d0c305804340201008040201122870044618031231918918c8705038281008c307205102350bf9fcb46c3c24140c0440bf8829819985f2a4524c2c26160402204a444c42c4090c2f27e7770665448443f3833302a24221c18151211100e0c09080706040302013c22220e4068048e17835a814100a080504028201008c16b105502350b81f1757114f8b87c605c302018100c0804808f88b8819812385b0ec76743a140a0402204ec4744144090c2d65e5b342f1c1a0e0d070402011825e21a20e4048a16a39322fad26259e1c991693120f0c8a0989078605048302820181009b113205203202470b319d4c080420b38a9881188594de9a9484544a422c2a1c160e0c0604024049442c41c40c409542c6605940302018100c0806040302011c2b2206c046a1602aa199888782818088143111105103430af5d539249c68483424180c080460a4886901881228574f48c7a70504638281c14100e0a080402404f441c414c091c2b861582c16100b08040201142c221680466158351a970b8703810088135117107102430aa9b13d20d8906c604830242018100c080480a79819811b8550f25e42160602184bc82c40cc42a568523429201a100d080402011825221aa046a1503a312baa1d18950e8e0a87060383020181009211d207103202470a71b8f8dcc87c64582c28140804608f8859028812285348a724e2e261a06022045c44c43440d0c2937850473c30281e1814100f0c0a080605040302012828e20a2068048e14841208d06850281008818310d105102430a1a058d5908b0ac90845848302c2418100c0804909588590190123850900e09880704c403826201c100e0804024044c41dc08d4280735c4a2e2517140a050402011824a22e20a4048a13e2e9e8f8481808613d11f2033109edfd0c080420bf8a18811884f4fcd2b4a28c7e6c5a54463c362a241e1c14120e0c0a0604026041c41540c4091c2726d4e34271a0d0c0604030201182da21a2064048a1363eb22aa21914110c8a08850402820100901113053023509a19cdc843c2c140c0440b3885882881a184c6ecc090766048403024201812100c08060402484ec80d408dc2607c3e1f0402010c31223e4046612e3799928d888481808812511130333095ded4914b8a45c4824180c0804609488b90188122849ccaa8705438302a1c18100e0c080604024059441c40cc091c2487557412d271d0f0d090503011823a21a20a4068a122b528201a94100a080504028201008e135105602350901e8f4080420c589e88118847ce296643c321e140c0a060402305c481440c40914236796e4d46372c231c16140e0b0a07050402012441620e20a4048e1163a249d0e840201008814911d3023308a1994d10cc88443018100c080460a9888881901228448c6a272423626161206022844c42d00ccc2215c2e201710080402011242ea04461102eada71f15138f8d0a870683830181009011f10d107103102550879e1796920f0bcb4a090786050483c302824201814100c0804c097882901981238430beb24c26140a04022056444c4144090c20e6b4f0201082d629e2046210539b4a298918b8a87838281808c117207105103450826099104d0c868645034281410080471069029011a8408ee8e44221c0e04022051c44441c4090c2028060584240302c21201816100c0b080604030201282162072046e10033a914820100861671292023307f1f9510cfca8907054483830241c18100c080490a18839019012383e8c2ae743a0c0604022058447440c4090c1ee7d4b2d1b190f090503011480a606460f5bb1d8d0b068581008813b10d10b1024307a9c9bd3128e49894604c302018100c080480928898819812383d0f8887c44403e2220100804023047c445408d41e04d4921150b0703011029221620e206860efb12b1c18958e0704038201008c12b207302350761a8d4180c0804311a8818811983acead8d0a29c906c68604e4836343024201a1812100c080604026443500d008dc1d07a5c453d2e170c06040302011827a22e2064048a0e2373331ad2aa11b999691108f0b09088785850483028181009811110b1052031025706f964fc6c54241c0c0440ac88398199836ae8743a28140a08040224874414808cc1b45f3b39130f0503011027622620a206860d7a91485028100862291051023306a9e1c1a5918151412d18f0e0c8c0a8a08c80787064605450403c383028201c1814100c08052083902881a812483409888684c443426221a0804023044c4444348091419c73492e170a0502011029222e20a204860cb36a68b07058381008816d10b107102430649dcccbc54441c0c044097888883881a1831702ac9c82564e3c341e1a140c0a060402404ac43441440c4095c182804020100804020110306e04460c028a28d8b848180871176032305fd954c080420b28a98811882fcfe8458422c18160c08060402305fc42c40c8091417c3a221d1102010c23a422204620bd3f39311f9c9895130a898907048383018100921132072031024705d9d91cec10080430a389d9011982e8fa866432140a04022050cc14408cc16e6a4f350402010c29e26a404660b6342e2d9c1a170e0d0b870684038201009011710d1073024505a1f1b17568f8f0d8b4907c786c50483c3028241814100c0804c08f8829819012382c8bcb25e080402185644bc808cc15c756327210d0b0903011241a216406660adbdb329221994910c088604030201810090129111103302450561c5289410080430b88929011982a8dcbeb0a0986e58504c2c2826201614100a0804025044c42c4150091c1507a3d02010831227a204620a53a302ba4201d1812100e8c090806048403020181009511d203602370501e51508b8845c582c180c0804608b905881881228274d27e6a5a462a1e120e0a0602304d441c41480d141376b4e34271a0d0c0604030201182d621a2064048a09a33a89b0d8904830181008a1674031023504b98558ac10080430b0895901198258f078503c30281e1814100c0a080604024062c41440cc091c1286d33110903010c2da22240662092b29b9087858281808816510b105103430465dd89551910c48c8870504438281c141008049088903882901238228b67a4e2a1a0e0602204f443441c40d0c10d6f5a4b4a322d251e19120f0a0906050302012424a40a4062048e085291d148e870381008812911d107102430419c93124e4984c3018100c080460a488988190122820900d0a082806850403428201a14100a08040248434416008dc100765e3b2f060302011027625e2062048607f3f3631ac2a26a4211f9c1b161512108e0d8c0b0a890706058484038302018100a010b1073033024903e1f10cf87c2010080440a188f9811981d0ea9c8e4e34241a120c0604023051c43480c409140e67131150703010c2e240e2066207197130b89810086117213102310379ed44b4a46c3c24140c045094882a019981bac8a66450322814100a0804023054c814c08d40d87a443d221110080402011427a2228046a06834a7a315118f0a8787050383028181009014f107105103102570339d0e8d0b0746858342c100804608e886885901228198c272261206021858444c80cc40cb704a403825201c100e08070402011c24a20ec046a0602aa5a099938c8887868281808c11110d2051034502fdb530984c2010080440b6889981198170caa452080402185944a4808cc0b4625b311a0e0d0702011241a40e204660593c39ae2d2824229e18171694120f0c0b8a090807860504840302820181009e1171052034024902c17564f87c180c080440ac88f881881218154bcb05e58402c201610080402304bc42d408d40a06a684e3534271a180d0c0806040302012026a21a2066048e04c392fab9d1c930f0e89878503028181009011d113105103102570249b1994510d8cc90886c4844302418100c08049088a819011b8118ec8c7670504638281c14100e0a080402404ec41c414c091c08880605640302b2018100c08060403020120256206e046e0403fa08d06850281008817f10d1051024301f9f8fca8544838241c180c080460c18839018812280f4fadcc89684786e6458423c322c281e1816140c0a080604026042cc1440c8091c07471490201082e2292204620393a97938d868481808812f10d3033301c5f130f8987c704c381c100804608f8898839012280d8c2aa4422140a0402205844444144090c06a7b52432906030201102862522062048603133a814100a080504028201008c167105502350181ad3458382c1c080440b58858838812180bc7266262206021844c84440cc405974473a1d080402011028e23a6046602c3d2d1e9b168f0d8907850483028181009013d105303102470159c18950e0c4c0a8706054403830201c18100c0804a183881a011b80a0ba763e120602184ec47c80cc404d7958442c2216110b08040201182224166046a0242f231917918c8705038281008c12f1072051024501095d44fc746c54241c0c04508e883a01998076f078503c30281e1814100c0a080604024062441440cc091c0386353422116120b0906030201182a62164062048a01934279a0d0806840201008a14f10d4023300c1a8f8d47c28140804409a88f88288121805cde944a180c080604022489440c808d402c4b492d190f090503011229240a40666014bbb322999715110b8a8887038301810090117111107103102550099c9b1813120e4d8c09890806c604c484030242018100c0804c089981a811b8040ec7604021062c4ec408c40124d4721150b0703011028e21620e20686008b229281914940c8a080504028201008f12920540235004201008040201008044701098000fcead2b6b4a89c8c827e78685a544e48463c38342a28241e1c1a1814120e0c0a080604029043441c41480c80963ffc5c592e1708040201102b222e60465ffc3599888481808616b11120330ffcdf1756108f8c0b0847c605840302c2018100c0804a08f885881a01237fe0caa26c3624120c0604022859500c408d3fea7b392915130703011025222620e20685ff3ba2f2b9d178e8603020181008c12f11d10320244ff9128948868443408044092888886881217fc49e8a2e1206021853c45c80cc3fe1704938201c100e08070402011829220ea0469ff036a5990f0c878503028181008c16d20510310244ff79e90cf410080430a189e901197fb8beac98564c2826140a080402304ac44c41480913fd47963372d211b0f0b090503011841620a60669fe7b9a3970b850281008814711710510242ff29a934d4b07058382c1c100804609a885883901227f88f0ccc0aaa088807866605044403c302822201e1814100c0a080604027044441440d8091bfc06f3f312515090703011224a40e40665fdeb927211c9393108d0b098685830181009011310d10b10310254feb98550e0a87060543830201c18100c080480b0883881981237f50ecb88a765c2e180c08060402304ec45c40c80913f9c51431b0903010c286a0641fccb72c251b9614128b0a058504028201009012510b10530244fe61a5752c8c7c64543c1c140c04608f883902881a27f26ce9e04021059c53c408c3f92714830241812100c090806040302011e2e24068046dfc82b99908e888581808811d11110b10342fe35894cc470381c10080448a9903901197f18d6984c2610080402205ac44cc08cbf8875270d0903010c31621a40661fc3bfa01008040201008817f70222fe01f958fcd8aca86c544838241c180c08048095883981881237efcfa826434321a140a040228435014408d3f7a5f392d130f090503011242620a40665fbabe1f0f8201008618311f20232fdd1d1c14118e8e0a08c747050403828201c14100804a08e883882a01237ee0f6c6a484585248422c241816120c08060402484a442c80c8091bf6c7a3d26130e0702011027a22620e20485fb13430271a1813900d0c0806860403020181009220d10350236fd81a998d4cc88484424180c0804609a888901881227eb4e68a5e2e1e0a0602204bc45c41440d0bf577943160b02010c28641620461fab37a52492830181008814912510310242fd39e1b19169452d20f0d8c8b4a090786c646050483c302824201814100c0804f102a019811b7e90b6b2341c1a0e04022056443441c4090bf465c58402e2c201716100b080402011c22e216c0469fa03926239c93098603020181008c14711310320244fcf14d049c3c34140c0440a9886882881a17e72ee88704438221c100e0804023084441cc08d3f385d573e3a1f1d1209060302011823e23a40620489f9b3734b126a3211b989511908f0b0a878705850383028181009810b20710510310256fca97958bcac201008044097895981197e50ec760402106244ec408c3f266550282014100a0805040201182ca20aa0469f902faa9913110c8988850281008c11311120510244fc59d53914d8b89c6c685c483424180c0804808b886981881227e24da944a080402185b4494808cbf047e70605448403f38302a24201c181512100e0c09080706040302013620e4070046df803ea5958c878281808812b30510332fbf5d0e87410080430c588e901197df8f8d0827c68503e34281a14100a0804024047c434414c0913ef8664f443322110c06040302011829e22220640489f7a35261a930988040201008a13511340232fbc16cec9c54341c0c04409d886883881a17dd6f4b0847a5842302c1816100c08060402404f442c40cc091bee861530201082c22a620461f7339b22e231917118e0c8b8a070503828201009211710720520246fb91bd5c94743c140c04409288e882881a17dbeac56442c22160402204ac44442c4090bed27850433c30281e1814100f0c0a080605040302012828620a2068048df68392f1c9793098904830181008c12f11320310244fb298948e0c4a47038201c10080460949039811a7d90ce9c684e341a180c080604023059c43440c80913ec47769553f332d231b15110f09070503012022220e20a60689f60b7249b960b0a0585028201008c14910b10520244faf128f8947c381c0804409288f883881217d74d696643c321e140c0a060402305ac81440c40913eb276443b221110080402011427622280469f5838a381008417114710230fab98d4508d8846c58482c24180c08047085b018811a7d4cea4e1a1206021862443480cc3e9d6d31150703010c2da40e20661f4bad2c9e16920f0a09078605048302820181009215910520320246fa51c1a16d6134e0d0b07068584038342c201c100804a086885883a01237d20e8b8ae8a745c3a302e18100c080604024047445c40cc091be886137210f0b050301102c221620a20685f42bf1f950a89070483830181008c17f10720310244fa09f5914100c8a0806450402820141008048182b81127d00f8baac7c563e180c08060402304ac47c40c80913e7c7b524e4129271e1a0f0d0a06050302012025221a20a206204a9f3b37b625241b1812920d8c090806048403020181009412530340236f9c1e8f4080420c189e881187cdcbcaa885e442822140a080402304bc44441480913e6c4b472d190f090503011228e40a40665f33bca116108b060583020181008c30b10320234f991e1c9a57d513118f0e4e0a8a0988c78706054504c3c383028201c1814100c080500898838828819812c7cb0ca9e04021059453c408c3e566e3a37321d19160b0a0502011823a21640a20489f273ba19108870381008814311110710242f9298d3514fc845c542c241c0c04608b885883901a27c86c0a6806040302018100c080604023854c40d808d3e40765a3b362d1e1b120f0a0906050302012027620a6062048df1d2da098918c868382808910d20720532f8d55cf474240c04309e88e901987c62da920402105b4524408c3e2a7568664e484434332724221a1812110d0c090806040302013022221a4066048df142b251592850281008812b12510510242f8998548a410080430b0894901197c48e08e704038201c100e0804023051c41d408d3e205d391f1b130903011023e22660665f0fb532259e1a990f0c8a0786050302820181009213520510320246f871d0e87410080430c488e901197c28bc5e341a0402184bc834408c3e0e4c2c2616130b0402011242621640465f063f36312a289f9b1895120e0d8a890706048383020181009720740320236f811bc9c9484342c0c044092886885881a17c02f8807c403e20100804022847e40893e0073452e1e170f0a06050302011842e20a20620489eff3d95948481808612b12920330f7ed2b

private def g9Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g9Blob

private lemma g9_ok :
    (g9Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g10Blob : Nat :=
  0x108c6bc845e5848422c241816120c08060402484bc42c80c8091c8b47535271b0d0903011026a21a60666455c1a38100841831471023122a9f1e191752cf8f0c8a07c786460503c3028201814100c0804c08f902881981239150e0a6704038201c100e0804023054c41d408d48a0826e41371a160d0b0a0502011841a21620a2048a44f349f9d96918a8784838281808c13b1071052034522659570b85c2010080440b288b98119913102d8ac906c605648363024201812100c08060402504acc0d008dc89077665b544e4434332a27221c1a15110e0d0c0706040302013022221a20e206404ae442403a28201d14100e8a080504028201009011d105702352201a918d4c88c6438281c140804609a8839028812290ecf4987a4c262010080402284f444d008cc8707f490201082fe2922046243733ad1e16920f0a0907860504830282018100921671052032024721b0f8b87c685c340804408f88b8868812190d4e2a452080402185c44a4808cc86457471d0903010c28e23a40662431b6aa9108850281008816d1111051024321897d2d04e49c644c3c34140c046089886902881a290bafcc47e6c6254362a241c120e0c06040240c1cc0c408d485a79633321110b0903011222241640666428b42c9a0d0806840201008a15910d402332140e874582c0804310e88588118908cfac894644a3228140a08040230494c14808d4844884440222011100804020116422c044a42043968d8784828180881891053033320fe1971150cb85c3018100c080460a188b881901229078ac56140a0402188ac414408cc83a754f4e271a120d09060302011829e21a4062048a41b423c383734ac2a2826a3211e1c1b9816151411908f0e0c0b0a8a0807870605850403830282018100a810b1071051034025920c1c9b14530e4d898906c4c48302418100c08049089a819011b9049048e826834281a140a0804023051c4344148091481c7b5a524b322d291e19120f0a0906050302012425240a4062048e40940959390868581808812b10d10b10343203dd1a95ce8d4743018100c0804609a88e88190122901900c090806048403024201812100c080604024880ec089c800615f26130a050201102c222620a204863ff37a9a5128301810088153125103102431fe98978e0c4bc7038201c10080460979039811a8ff0b28a2e1206021856445c80cc47f7635d423e36211f1b16120b09060302012023e2166062048a3f71c998988818086213111103311fadd9a138ecd09c686034302018100c0804809d886881981238fd0d6ac56080402185ac4ac808cc7e473645c50322e2820191714100a08050402012422e40aa046e3f03f2a249f95120e0a8907060483830201810092149107203202471f71e56130b098584c2c2010080460899059811a8fb0cab6341c1a0e04022059443441c4090c7ce7d694b312319150f070503011840e60a2066a3e3b829201c14900e080704038201008e129107602351f021de1b19969552110f0d8ccb4a09088786c605048443c302824201814100c08050088882981981248f710c8604021062450c408c47b6857245392e2a261715130e07060302012022e22620e206204aa3d93e251f128f88040201008a12511f402331ec21108b08458302c18100c080460c5885881901228f59068c4638281c140e0a0804023060c41c414809147a467590201082ce2b2204623cf309f8d8a8483818088161107303331e7609793904bc9c78683c342818140c080480978868828818812a8f34e89e743a100804022053c474c08cc79877624d312216110e0b0702011822221640e2048a3cb40ab2395830181008814712b103102431e39bd8cdcb494843c2c24140c046092885882901a28f16daa8705438302a1c18100e0c08060402405b441c40cc091c7887151361b120906030201142e28062046a3c140342c201a16100d0b080685840201009010d10b702351e01e9912cf4f0c87864503c30281814100c0804909e902881901238ef8d67226120602185ac44c80cc47795b4327150d0703011028621a20e206863b9bb1f1d8f850281008813b11f105102431dc9fd20c09060484030242018100c080478bf901a011b8ee0e68a6a2e1e0a0602204d445c41440d0c76d4a26251a130d02011024a22621a204863b33f34ad2ba31f9d1695118f0e8a89078705048383028181009811d107105203102571d79b94cdcb058502c281410080460a9885882901228ea8ead89c6c684e483634241a18120c0806040248834c0c808dc74c7d4932190a0502011029260a204663a527a6908a858381808814f10b107103431d25e1c9817d413100f0e4c0a098807860504c403c3028201814100c0804e089882881b01238e80c2bc5e080402185844bc808cc73c6a56352b080402011026a2566046639c3e312eaa1f18950f8e0a87060383020181009211f207103202471cd21d452cb46c643c24140c045902b01918e630c8886442220100804022850c445008d473084635c584845422e2c2421181716120c0b090806040302013022e2164066048e3943b9f998a888483818089211107203331c7dedbd4928a4943018100c08046094892881901228e3904d0c8b68c827068645046383432281c1a14100e0a0804026043441c814c091c7186b5522110a050201102d622220a204863874097958481808612f12b203311c355ce484744c2c0c04408e889885881a18e0ecab4785a483c28241e1814120c0a080604024859441480c8091c7048047402010080402011228f004463803b269d960e0b0705838201008c13b10b107202451bf1cd3cb85c2814080440a788b882881218df4ccb288664422180c080604023056444440c809146ec796e4b423732211e19160f0b0a06050302012441640a2062048e3733f3836302a28a41f9c1b181512100e0d8c0a8908070604840383020181009e107403502371b81d57504b49c7c3c3424140c04608f886882901a28daec4948c624a461c140e0a04023049481c414409146d267582c16100b08040201142ce2168046636839351c9a93098904830181008c135113203102451b3948a48868443408044094888886881218d94c67a423616120602204f442cc0ccc6c5554733110f0503011028e22220a2068635cbe249f0f840201008814911f302331ae1d1a15d38e8d0c09c7468604034302018100c0804a08e886881a01238d60daa60402105b454c408c46ae865a43362d1e1b120f0a0906050302012028620a6062048e35542bba6221c13110e098887040382010090113111107302451aa21108b08458302c18100c080460c4885881901228d48f67e62522a120e0602244a481c80ccc6a17150282014100a0805040201182e220aa046a35041a2970b8301810088183117103102431a7a090468342814080440c5886882881218d2d02d2aca88c785654463c382a281e1c18140e0c0a08060402604ac41c41440c8095c68c7a4a3d25080402011027a24a604663443b331d9991090884830181008c13b111203102451a197cc898644c281408044909902881198d0500c0bc80605e40302018100c08060402404bc40dc08dc680615d3e1f06030201102c223e2062048633d372c291b9614940b0a058504028201009012910b1053024719e1fd1c080420bf8a3881188ce4e0c4b870625c382e201c100e0804023c45c81d008d46706a5544352214110a050402011826a22220a4048a3323f3ab1ada726a11f9513908d0b0a890706858483830181009810d10b107203102571989c93d30e4984c3018100c080460a7889881901228cb8ae8a3a362e1206022047445cc0ccc6597d78645a504b483c32302d28241e19181412100f0c0a09080605040302013c60a4068047232817110b88810086217111102311909b4dc843c2c140c0440b6885882881a18c82dea2946c4a3624120c0604023049540c408d463e7c743e3a1f1d140a050402011823e23a20a4048a31e32ac8100841651591023118e9ad50e0a87060543830201c18100c080480b5883881981238c70ac564c2c26160402204ac44c42c4090c6367b52492906030201102922522062048631343218201008524320221189215a57cfce4b48c6c544c3c241c140c048089883882981a28c4708ccc0b08884666058444240302c22201816100c080604026044442c40d4091c62082735c4e45413c342e271e1a17140f0d0c0a0605040302013022e21a20a206404ae30a3b261d930988040201008a13b113402331841e988f4c4a854381c180c0804609e903881881228c1cd8a6906c483630241812100c080604024054cc0cc08dc60867573a1d06030201102ce23a2062048630140382823201c1411900e0a08070504038282010094107105902371800f8887c440804308f908881198bfcd46a341a0402184d4834408c45fa794a2c25160b0402011224a416404662fa3aa899938d88868481808a11110d4033317b5f9511cfca8907054483830241c18100c080490a3883901901238bc8d0ac68564034201a10080402304ac435408d45e06d52290402010c2da252404662ea37a2928b8a8381808812511710710343173dd16134e8e0b0747058382c201c100804808e885883981228b90bebc985e4c2826140a080402304bc44c414809145c47c605d48403e3024201f1812100c090806040302012a23e406c046e2e038a781008417114f1023116f9dda599552d18ccc8a88c88786454443c38281c18140c0804c0888839028818812b8b74c2b85c2e100804022058445cc08cc5b8625b34311c1a0e0d070402011821a60e4046a2d63dab948e878281808812911d1051034316ae150c984c381c080440a1889883881218b3d08dcd8c6b4a284786e6c5a5848423c362c28241e181614120c0a080604027842c41500c8092459c834422110804020110306222604662cc3d249e8201008614913d202331652090468342814080440c4886882881218b24e0d4a8706a605438302a201c18100e0c08060402504d441c40d0091c5908156452e2b171209060302011825622e4062048a2c5322c99140c8a0504028201008c15920530235162148f8a47c381c0804409488f883881218b0500804020100804022062dc088c580794d3121150b0703011241640e206662bdbab9342726241c9a1393120d0c09890686048403020181009811310d2033024715e1fd188c705038281c1410080460bf883882901228ae8cab0582c2016100804022859442d008cc5704f4b2d190f090503011229e40a406662b7bf2f1f9b17950d8a89070483830181009012f107303102451599ad4c080420b58a9881188ac4f0dec0a0947860504a403c3028201e1814100c0a080604026049441440d4091c5607d4732190a0502011028e60a204662ab3a332ba21d1992110e8908860483020181009211d111203202471551a56d049c8c543c341c140c046106883882881a28aa2a292361206021852540c8454b7c3e342c1f1a160d0b0402011823e21a2164048a2a233ab158201008616712b2023314d1edb14920d8c0a4906c60484030242018100c0804a094981a011b8a60e6dc9a8c6e5c462e2c1c16140e0a04024045c42c41c4144095452e76644b3c3b321e19140f0c0a0605040302012427640a2064048e29238279c100e080704038201008c14f107502351481e8f4e87428140804409e88e882881218a3508b086845842302c1816100c080604024050c42c40cc091c518832d1b0f090503011030620a6066628ac1342aa822209a14110d0a0888068504028201009411110d10540247144178bc201008043117981118a10e4beba7c724c3e3c261e140c0a0604024047c44c41440c409545067949160b02010c2924162046228140302e22a01817100c0b8806040302018100921171038023714015c74541c0c04310e8838819889fadaa26c3624120c060402285b500c408d44fa6b37210f0b050301102d621620a2068627bb0ad8d07068381008816110d1071024313d9bcd494240c04309a8929019889e2fcf0d2c4b4a8908c7e7870625a545048463c38302a28241e1c181412100e0c0a080604029081c41480cc09244e8744c3a26201d1310080402011823a226a046a2702b291594850281008812b129105102431379c538d09c68343018100c080460b88868819012289b8fa965e321e0a0602204bcc1440ccc4d96359422116120b0906030201182b22164062048a26b339c8984818086167113203311335dd291094887044381c1008046092888883901228998f88e7c3e100804022051c47cc08cc4c86e6458504037322c2820191614100b0a08050402012a21640ac046e26035299a820100861531352023312f1cd5514ccb45c443c24140c04608b888882901a28976f6524e421a160602204a443442c40d0c4b55e2f2216110b02011025e222216204862552ea89f8f8d8a848381808a11f1074033312a5a0d06834201008044186981118950caae743a0c0604022059447440c4090c4a67a60483d3024201812100c090806040302012427a406a046e25042392a26a6211c961513108e0b0a898706058383020181009811310b1071032025712520d0c080420c18a188118892504eab49c96826c645a4e3c363432241e1a14120c0a06040260434814c0c4091c48e6b52290402010c2d62524046624640b32b221995910c08860403020181009012b111103302451221bd3d2894180c080440a7892881881218905008040201008040220625c088c4807f452e1706030201102fe22e2062048623b319d908d858481808813b10b3033311cde14124f0c0a0786050403c3028201814100c0804a0a4882881a012388e0fc7e542a241c120e0c0604023062c41c80c4091446a675522110a050201102ce22220a204862333eb22319118e0c8a070503828201008f107405202351171b14520d8906c604830242018100c080483819811388b0ee66622a220e060220444c1c40ccc4556e6a423735211e160f0b0a06050302012026a21620a206204ae2292ba18e8481808614311d20331113df17974f8bc7c3018100c0804609788f881901228898e6beb8985c504c2e282614100a0804024045c44c414c09144487068605b544e403834302a27201c1a1815100e0d0c080706040302013821a20e206c048e2203da9239483018100881471291031024310e9d928ec9420100804409d892981198870c2b4785a483c28241e1814120c0a080604024858441480c8091c434563a2b1d0e0702011025623a20e2048621922908b8581808621710b1033110c5e8f46858342c0804409e88688588121884cc4b262381c0e0804022456481c808cc424726639363326221b1312110906030201202262226062048a21136a814100a080504028201008c16d105502351081a54d18a88c78543c38281c18140c080480a98838828818812b882d08f2c6b0908460584842302c2420181612100c080604025c82c80d008dc410824341341a140d0a050402011828621a20a4048a20640a896958d87848281808a12b10540333101e01110088804440201008045888d01128800e29a2c1c160e0402205c442c41c4090c3fa787464574b3c3a32281e1d1918140f0c0a080605040302013023a40a2066048e1fc2e99908f888581808811f11110b103430fbd7928bc942814080440978928828812187dcfcd8b8a88a7e6c5c544838362e2a241c18120e0c080604026045c41cc0c8091c3ec5f3d39130f0503011027a22620a206861f4b5291a948402010088135129302330fa1b93cdcb058502c281410080460a78858829012287c8ee9244221c0e04022052444441c4090c3de65562b0402010c2ca256404661ee3e3828231f1c14118f8e0a0807050403828201009411f107105402470f4165049c3c34140c0440ac886882881a18796ecc47662542a1c0e0c060402304ec81c40c409143c27b2f290903010c25e252406621df9d170e8d0b8681008811d11710d102430ef9995510f0cc887850443c30281814100c08049108882881901238778d6a26c3624120c060402285ad00c408d43b6724c3930261813100c0806040302011e4262068046a1d834b1a6a59f9b9691908c8a878584838281809210b107205203470eb5e91cf410080430a389e901198758eade9c94684e4a4834241a18120c080604024849443480c8091c3a46754382a1c18150e0c08070604030201202ce20e2066048e1cc2e9f0f8904830181008921f203102330e497970bcb85c4020100804509788ba011a8721068458422c18160c080604023060c42c40c8091438c825f5b464126231a130e0d0a070502012022621a20e20a204aa1c538998884818086171111203310e2605590cac180c080440a189588188121870d00f0d8c0b4a09080786c605a5048403c36302824201e181412100c0a0806040280414c0dc08e43807f44221108040201102fe222604661bc329c8984818086165113203310ddd8564080420b08ac8811886e4d0a66834201a100804022854c435008cc3707e3f2a15120e0907060302011831220e4062048a1b728a38d84818086147503210d95f5cd2d14c8b878645c3c2818140c0804808b9828818812286c4e0c4b09a70625840382c201c16100e0804024842c81d408dc360664e3327221a110d060302011822241a2062048a1ab3e1f0f8201008618b11f202330d51d924ec10080430a489d901198698c6ae84746c423a362c2416120c0604024047442cc0c4091434a6d4f0201082da29e204621a33db4aa29231e1514918f0e0a8a078706050383028201810098129107105103202570d112b

private def g10Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g10Blob

private lemma g10_ok :
    (g10Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def g11Blob : Nat :=
  0x3eb2281914100c8a080504028201008f405502253881958d088458482c24180c080460b2885901881229c3d02ba563e1e0a0602204ac47c41440d0ce1b8877666254443833312a221c1815110e0c080706040302013022240e2066048e70c33b081008416716110231383a1dbdb16928f0d8b49490786c50483c3028241814100c0804c092882981901239c1900d0c09c8068604e403430201a18100c080604025043440e408dce007937210f0b0503011061620a206666febe2e1f170f8e0b87038201008c11f1171072024537f1d158e8ac744020100804509588ea01199be10ae4d2be968c7264544c463c322a261e1c140e0c0a0604026044c41c81440c4095cdee763b1a0d02010c27641a204626f322998b88818086117211103313795c164e080704038201c10080460ac883a811a9bc0b6924e2a1a0e06022052443441c40d0cdd96a5e352f080402011026a25e604666ec3da9289b148d8904830181008c129503102353759e14d40f0c0a0786050403c3028201814100c0804a0a9882881a01239ba106984c26100804022060c44cc08ccdc87e544f3f2a241c15120e0c090706040302012429e20e4064048e6e235ae9f0f830181008816b11f1031024336f98d0c846c2c240c0440a1885981999b76c474623a1c0e040220474c1c408ccdb68275665a554e41332d27221e1a12110f0d0a0906050302013022221a20a406204ae6d938ac160b0805840201008a17110b4023336c2311d18e0a08c70503828201c1410080480a3883882981239b50fa966a321e0a0602204d4c1440cccda38a6c605c484536302e24201b181712100c090806040302013022e606a046e6d040ab26a11595108b0a870583830181009012b10b10710310255366a2125108844402010080450a4888a011a9b210ed2a27e625a46362a1e120e0a06023c81c41500cd4d8579522c29160b04020112252416404666c2403e28201f14100f8a080504028201009011f105702353601b56c6838341c080440b6886883881219afce8e4ae9874724c483a262418120c080604024847444c80c8091cd7c864a4325080402011028624a604666bc3b382a1d9c18150e0c0a880706040383020181009413b1071034024735c1a8d48858442c0804409a888885881219adcfe9c684e341a180c08060402305fc43440c80914d645d471f0903010c28e23e406626b0bda2948b8a8381808812911710710343356e11e1b9918d69612d2108f0dcc8b4b0a090847864605850483c302c2824201814100c08052085902901981249ab0cac462381c0e0804022459481c808ccd546661443322110c0604030201182c22222064048a6a639ae2b17158b8a05028201008c12b117105202453510f8e87c74582c0804408f88e885881219a84cec0806040302018100c080604023859c40d808d4d4075270d0903010c61a4064269ebd36289e9b120d89060483020181008f13d4032023534d209a17d413104d0a09868504c4034282014100804a089886882a01239a60deb2944a0c0604022056449440c4090cd2e775322110e070201102a622220e204866953ea7990c850281008814f30510233349a31a5795118f0bca88c787054503c3830281c1814100c0804c0978838828819012b9a39168e04021062c51c408c4d1a81332b1b11090301102562226066668cc52722a11713908d0b8b0685830181009011710d10b10310255345a2520c09060484030242018100c080478c4901a011b9a2110e8aa887450443a282214100a08040240474444414c0914d087c6a5d3e351f0c06040302011826a23e2064048a68240382c26a01c16100e0b08070584038201009210b1078023734021d6924d8b4786c483c282418140c080480a48829818812399fd0cc48662542a1c0e0c0604023050c81c40c40914cf26541270f0d050301102ca21a20a20686677b5ae170b840201008816b1173023333a21531289894704c381c10080460928898839012299c8f6f0c0a4a078605250403c3028201e1814100c0a08060402604a441440d4091cce0735f45392d17130f090503011822e22620a4068a668b8ab9d0e830181008817111d103102433339f9d5b1a16d513920fce0d8d0a89c90706c6860544838343024201c18100c0805008688398198124999088442208040218c448088ccc4834b321e190f0a06050302011830640a2062048a661379d928481808613b1252033132fd78bc98584c2c0804409788988588121997cf47a5c2e1c0e0402204f445c41c4090ccba7769554d3733232115110f0b070503012022221620e20a206aa659b6ad1e16920f0a09078605048302820181009216d105203202473291a928d49428140804409a89288288121993502e4ac9872564c302618100c08060402404ac44c40cc0914c98743a341d1a0d0402011223a41a4046664a3cb1a8a11b108d8b090584830181008f20b40310235324a31c191894118e0c8c4a08c706450403828201c14100804b903902a011b992114b88e8a5c2e180c080604023051c45c40c80914c8c65610201082ca2c2204626453e279f0f840201008814f11f302333221d94cec10080430a989d9011999091100ccc09088806660484440302422201812100c080604026044480dc08dcc806e59372c16140b0a05040201182b221620a4048a63e43aba5968e8d8c87848281808c11d2053033531dd9d7c984c2814080440b38898828812198e50c92860804021852450c808ccc6c7f4d160e0b070201102fe21620e204866333d9a9484818086135129203313195a178d0bc80684034201008046097886a811a98c10a72622a260e06022044cc1c40cccc5f7355322e221917110a0502011822e22240a2048a62f4237ac2521181612908c0b0806058403020181009412510b103402473141f9a5756918fcf8b4a88c7c7854483c3828241c18140c0804c08f8838829018812b9894f4a0807a5040282014100a080402384f4415808d4c4077524429221c110e070402011825222220e4048a61e352e1a970b88040201008a1351174023330c209f591392d04f0d0c89c786864503c3430281814100c0804c086982881901239858e4726c4c362624120c0604023084cc0c408d4c2674706057543a38302a201d1c1815100e0c080706040302013023a20e206a048e61035ad8d07068381008816b10d107102433049d9b908ecdc8478583c2c2818140c0804809d8858828818812b981cce7e362a120e06022059c41cc0cccc0b8b46231c140e0a07050402011831620e20a4048a602452f2297970b8904830181008c12f11720310245300a01310098804c40201008045889d01129801128e04021062451c408c4bfe88685844342c221a16110d0b080402012022221a2166048a5fc43bc362d28a8241e1b181694120f0d8c0a090807860504840302820181009e105503402392fc174e4847c4c2c0c04408f889885881a197dae2ac56080402185c44ac808ccbec7b524f29060302011029e252206204865f53f99888481808617f111203312f9e190ce8742814080440a188e8828812197ccded2964a46322a1e0e0a06023049441c81440d14be175534e271a120d0906030201182a621a4062048a5ef42a493098703810088149113107102432f6a11f98d89513508fcc4b0a890847058544838302c241c18100c0804d885903901901239798dab20402105b4564408c4bca6461322819140a0805040201182c240a6046a5e43d351e9a830181008813d135103102432f19958100c0806040302018100c080470b2881b011a978106944a0804021860c494808ccbbc5b4727150d0703011028e21a20e206865dbb9332faaa6221e1c9993110f0a098887860503028201810098113111105103202572ed19d78bc10080430b3897901199748f2dcb0a06e5850402c28201614100a0804024882c415408dcba076523b290804020110276252604665cc40ad2b259916958f0c8907850483028181009212b205203102472e59f1a17538f8d0c09c7c68604034302018100c0804a08f886881a01239720e27226120602185c444c80cc4b7b8a7873695c5446453c382e2a28231e1c181715140f0e0c0a08070605040302014022e20e20a206604b25bc37aba51d128e8904830181008c12511d203102452dca211d108844402010080450a3888a011a96e10eeac6826e5a4e42361e1a16120a06024043442c414c0d14b697f4c261308040201102fe226604665b4433024219812100c0908060484030201810092143203502372d81a96cd4d0706838341c100804609a8868839012296b8fceecca27e6c665444362a24221c120e0c0604025044441d00c4091cb4e7a4f3d0402010c29e27a404665a6422c24a116108c0b06058403020181009014910b103302472d217948bca428140804409789488288121968ce49c724e4c34261a0c0604023044c83440c40914b42705640382b201c100e08070402011c25620ec046a5a035ad1e16920f0a09078605048302820181009216b105203202472cf20cc4541c0c0430c1903881989672e8a6743a100804022054c474c08ccb385d451f1b170903011023e22e60666599beb726a31b99118c8b070585038281009010b107305102452cca09a12904d0a0946850342820141008048092886882981229650f26a42160602184d482c40cc4b275c4c2e2c261716130b0402011822e2262164048a58e2b99938e888681808811d11110d103432c6db16520d8906c604830242018100c080480ac9819811b9630f87c3e28140a0804022487c414808ccb14693f3d2d23150f09070503011827a20e20a4068a587b8aa91088502810088171111105102432c2988e0c47038201c1008045203981129610c6c284422c2416120c0604023058442c80c40914b0680786460504b403c323028201e191814100f0c0a080605040302013640a2070046e58028a78d8481808614f503212bf5957c984c2814080440b28898828812195ecf6eaa49c68524e4834241a18120c08060402484a443480c8091caf46d582c16100b08040201142da216804665784522970b830181008818b117103102432bba25188c705038281c1410080460c48838829012295d910ccbc88665e44302218100c08060402404bc44440cc0914ae8534d21150b070301102a621620e20686572c3ad239b168f0d89078504830281810090147105303102472b892894381c080431128838811895bd0c86342c1a1604022050c43442c4090cada675d3e1f06030201102ce23e2062048656b42bf39382a26241f9c9c181513120e0c0a898908070604840383020181009e113107203402472b4211d1b95d08f0e8dcb084787458503c302c281814100c0804c08e8858828819012b9588d0b880685c40342e201a100804023845c435808d4ac083490201083062922046255b3eaaa599968c8887848281808c111305203352ad5e53c582c080430a790588118955cecd8a2766c48362418120c080604023c4ed00c808d4aac8269625b4e4641312a27231e1a150f0e0d0a0706050302013021a40e20a206204ae5533e2c269f1c160f8e0b070584038201009011f10b107302452a617d0ce44c3c140c0440a1889882881a1952f02deac94564a180c08060402304ac49440c80914a9473532e170a050201102a622e20a20486549329f8d8a8483818088165107303332a4578e8bc74381c0804409788e883881219514f0d4b490786a5a50483c3028241e181412100c0a08060402604d441480cc091ca88664233222116110b06030201184222162062048a5413dae948f878281808812911f1051034329e55d2474240c0430a488e9019894dafe96643c321e140c0a060402305fc81440c40914a6a6b590201082d62b220462533452e2297120b89060483020181008e21720320235299221ddc155411910e0a08c8880705044403828201c14100804c088883882a812394c10ea25e5a361e120a0602284bc41500ccca5b7a684e3d34271a180d0c0806040302012027a21a2066048e52c4323a182010086147143202332951d148e8a4744020100804509488ea011994a0c4c262381c0e0804022458481c808cca44846c63605848424036302c2421201b181612100c0b0908060403020138216606c046e5202b15910d088681008812b11110d1024328f9f5917d30c8a09864504c28201410080480899829811a9470ec765c2e1c0e0402204ec45c41c4090ca36655e2f0402010c2ca25e4046651638aa1c150e0c0a870604038302018100901711071033024728a1bce4946c4c240c04409288998199944b0492826834281a140a0804023052443441480914a24734b45372119170f0b0503011822e21640a2068a50fbe332ea21f1992110f8908860483020181009211f111203202472871b55ce874180c080440b688e88188121942d027e62562a120e0602244ac81c80ccca1378504f3c30281e1814100f0c0a080605040302012829e20a2068048e5083aa8a71b138d8d090684830181008e10d6031023528299d70b85c2010080440b388b9811994110094804a402010080402284964088ca007b524d422a292116150e0b07060302012025221620e206204aa4ff38342d9c1a0e0d08070684038201008f20d1074023527c1c94d30e4984c3018100c080460a98898819012293d8ee6a662a220e0602204d444441c40d0c9e96e5856372c2b2816140b0a08050402012025621620a6048e4f430a09387868281808816110d10510343278de8f8f47c28140804409e88f8828812193bd128a5c2e0c0604022062445c40c4090c9da884422110804020110316222604664ec43bf3634b22d2a25a31f9e1b19169512118f0e0d8c8a8a09078706050483830282018100a410720530320249275219790cbc180c080440a189788188121939d0a8e4c261c0e04022051c44c41c4090c9c67650403b282014100a08050402011c27620ac046a4e02eab8f8e8a8381808811f11d1071034326fe11e53908d0b09c84685834302c18100c08049086905881901239378deccaa94664a443c221e140c0a0604024049444441440c409549b66a59350402010c2b226a404664da41a418120c090806048403020181008f1832034023726c1cd7148b8a45c502814100804609488b882901229359048274643a34321a140a040230474434814409149a27c4c3e26201f1310080402011823e226a046a4d03aada29f938b8a86848381808c11710d107203452656055924ac180c080440a4895881881219324d6b0582c201610080402285ac42d008cc9907b33291b1109030110252222606664c1b081008326110221260a01c189815100e0c4c0a880706054403830201c18100c0804c103881b811b9300e4dcc6beb484726e5a4c423c2c26241e1614120c0a0604026044c42c41480c4095c97a774f22110e0702011029e22220e204864b9322f281917940c8a080504028201008f12f2054023525c1fd289410080430bf8929011992d8e8d8aea290746c483a3630241812100c080604025047500cc08dc9687a4d3d2c1c160e0b070402011827a21620e4048a4b232ae9f0f830181008816511f10310243258930d098684c3410080449098869011992a910ccb88a8866605c44302e222018100c080604025045c44440d0091c950872d1b0f090503011031620a606664a6bb351d9a830181008813b13510310243252a19190ce0a08c70503828201c1410080480a1883882981239290de4e4a1a06021849483440cc494771530201082e22a6204624a3429c978a898381808812f113107103432505f52cc878643c2818140c080462828818811a927cdaac56080402185b44ac808cc93c675b1a0e0d070201102ce21a20e2048649d422c23a116108c0b06058403020181009014710b1033024724e0e89888744c440804408e88988888121925c945c4a2e2c1604022049445c42c4090c92282787568605a504e48413c34302d282724201e1a181412100f0d0c0a09080605040302014821a20a406a049249031a8a69f908d8a85848381808c10b10750335245e055cac743c140c04409588e882881a19222dcc8aa886e645844322c282216140a0804024844442c8148091c90c7b72524c39292618130c080604030201202522262066048a4842ea18f8481808614311f203312415a56518a88c78543c38281c18140c080480ac8838828818812b9205009280402010080402245260088c900745c3a2e1d1c170e070402011823a22e20e4048a47a29a5968c8784828180891532052033323cdfcc4541c0c0430bf9038819891daf4cc7a66442422120c060402304f444480c409148ea563e2b1f0e0702011025623e20e20486473352c1a96100b0805840201008c13510b502352381f9bd512920fce0a8949070605448383024201c18100c0804c0928839019812391b0e26e421e160a0602205c442c41440d0c8d5764f3b0402010c29e2764046646a369c898481808616d11320331233de53458382c1c08044185883881199195108844221008040220624444c08cc8c887735a5145362e2d1e1b17120f0a0906050302012822e20a8062048e463432181008418b143102312309858100c0806040302018100c080470b0881b011a91810ac4be988c624c463828261c140e0a0804024844c81c4148091c8bc6b573a1d06030201102d623a2062048645d2aa4998887828180881491111051034322dd25

private def g11Data : List (Nat × Nat × List (Nat × Nat) × List Nat) :=
  unpackSmooth g11Blob

private lemma g11_ok :
    (g11Data.all (fun e => checkSmoothEntry primes141Mask e.1 e.2.1 e.2.2.1 e.2.2.2)) = true := by decide +kernel

private def smoothMask : Nat :=
  setBitsAux Prod.fst g11Data (setBitsAux Prod.fst g10Data (setBitsAux Prod.fst g9Data (setBitsAux Prod.fst g8Data (setBitsAux Prod.fst g7Data (setBitsAux Prod.fst g6Data (setBitsAux Prod.fst g5Data (setBitsAux Prod.fst g4Data (setBitsAux Prod.fst g3Data (setBitsAux Prod.fst g2Data (setBitsAux Prod.fst g1Data (setBitsAux Prod.fst g0Data 0)))))))))))

private lemma smoothMask_sound {n : Nat} (hbit : smoothMask.testBit n = true) :
    H n < ((n.divisors.card : Nat) : ℚ) := by
  unfold smoothMask at hbit
  rcases testBit_setBitsAux Prod.fst g11Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g11_ok e he)
  rcases testBit_setBitsAux Prod.fst g10Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g10_ok e he)
  rcases testBit_setBitsAux Prod.fst g9Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g9_ok e he)
  rcases testBit_setBitsAux Prod.fst g8Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g8_ok e he)
  rcases testBit_setBitsAux Prod.fst g7Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g7_ok e he)
  rcases testBit_setBitsAux Prod.fst g6Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g6_ok e he)
  rcases testBit_setBitsAux Prod.fst g5Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g5_ok e he)
  rcases testBit_setBitsAux Prod.fst g4Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g4_ok e he)
  rcases testBit_setBitsAux Prod.fst g3Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g3_ok e he)
  rcases testBit_setBitsAux Prod.fst g2Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g2_ok e he)
  rcases testBit_setBitsAux Prod.fst g1Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g1_ok e he)
  rcases testBit_setBitsAux Prod.fst g0Data _ n hbit with hbit | ⟨e, he, rfl⟩
  swap
  · exact checkSmoothEntry_sound (List.all_eq_true.mp g0_ok e he)
  simp at hbit

private def range14960Mask : Nat := (1 <<< 14960) - 1

private def coverCheck : Bool :=
  let cov := primeMask ||| pmMask ||| fastOddMask ||| fastC6Mask ||| smoothMask
  ((cov >>> 5041) &&& range14960Mask) == range14960Mask

private lemma coverCheck_ok : coverCheck = true := by decide +kernel

lemma cover_sound {n : Nat} (hn1 : 5040 < n) (hn2 : n ≤ 20000) :
    (primeMask ||| pmMask ||| fastOddMask ||| fastC6Mask ||| smoothMask).testBit n = true := by
  have hc := coverCheck_ok
  unfold coverCheck at hc
  dsimp only at hc
  rw [beq_iff_eq] at hc
  have hbit : (((primeMask ||| pmMask ||| fastOddMask ||| fastC6Mask ||| smoothMask) >>> 5041) &&& range14960Mask).testBit (n - 5041) = true := by
    rw [hc]
    unfold range14960Mask
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hbit
  have hadd : 5041 + (n - 5041) = n := by omega
  rw [hadd] at hbit
  exact hbit.1

end OMA

theorem OMA.solution : OMA.R_oeis_a330078_R1.H1 := by
  intro n hn1 hn2
  have hcov := OMA.cover_sound hn1 hn2
  simp only [Nat.testBit_or, Bool.or_eq_true] at hcov
  rcases hcov with (((h1 | h2) | h3) | h4) | h5
  · exact OMA.primeMask_sound hn1 hn2 h1
  · exact OMA.pmMask_sound hn1 hn2 h2
  · exact OMA.fastOddMask_sound h3
  · exact OMA.fastC6Mask_sound h4
  · exact OMA.smoothMask_sound h5
