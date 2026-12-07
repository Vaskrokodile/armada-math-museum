import OMAReductions.R_oeis_a237710_R1

namespace OMA.P_oeis_a237710_R1_H1

private def mask100 : Nat := (1 <<< 101) - 1

private def geomDoubleClip (p : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let x := geomDoubleClip p j
    (x ||| (x <<< (p <<< j))) &&& mask100

private lemma testBit_mask100 (n : Nat) (hn : n ≤ 100) : mask100.testBit n = true := by
  unfold mask100
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

private lemma testBit_geomDoubleClip {p j n : Nat} (hp : 0 < p) (hn : n ≤ 100) :
    (geomDoubleClip p j).testBit n = true ↔ p ∣ n ∧ n < p * 2 ^ j := by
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
    rw [Nat.testBit_and, Bool.and_eq_true, testBit_mask100 n hn, eq_self_iff_true, and_true]
    rw [Nat.testBit_or, Bool.or_eq_true, ih hn]
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    have hshift : p <<< j = p * 2 ^ j := by rw [Nat.shiftLeft_eq]
    rw [hshift]
    constructor
    · rintro (⟨hd, hlt⟩ | ⟨hle, hbit⟩)
      · exact ⟨hd, lt_of_lt_of_le hlt (Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))⟩
      · have hsub : n - p * 2 ^ j ≤ 100 := by omega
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

private def small10QJ : List (Nat × Nat) := [(2, 6), (3, 6), (5, 5), (7, 4)]

private def compMaskAux : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (q, j) :: xs, acc =>
    compMaskAux xs (acc ||| (((geomDoubleClip q j) <<< (2 * q)) &&& mask100))

private def compMask : Nat := compMaskAux small10QJ 0

private lemma testBit_compMaskAux (xs : List (Nat × Nat)) (acc n : Nat)
    (hpos : ∀ qj ∈ xs, 0 < qj.1) (hn : n ≤ 100) :
    (compMaskAux xs acc).testBit n = true ↔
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
      testBit_mask100 n hn, eq_self_iff_true, and_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((ha | ⟨hle, hb⟩) | ⟨p, hp, hres⟩)
      · exact Or.inl ha
      · right
        refine ⟨(q, j), List.mem_cons_self .., hle, ?_, ?_⟩
        · obtain ⟨hd, _⟩ := (testBit_geomDoubleClip hq (by omega : n - 2 * q ≤ 100)).mp hb
          have : n = (n - 2 * q) + 2 * q := by omega
          rw [this]
          exact dvd_add hd ⟨2, by ring⟩
        · obtain ⟨_, hlt⟩ := (testBit_geomDoubleClip hq (by omega : n - 2 * q ≤ 100)).mp hb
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

private lemma small10QJ_pos : ∀ qj ∈ small10QJ, 0 < qj.1 := by decide

private lemma small10_prime_mem : ∀ q ∈ small10QJ, q.1.Prime ∧ 100 < q.1 * 2 ^ q.2 := by
  intro q hq
  simp only [small10QJ, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private lemma small10_complete {q : Nat} (hq : q.Prime) (hle : q ≤ 10) :
    ∃ j, (q, j) ∈ small10QJ ∧ 100 < q * 2 ^ j := by
  interval_cases q
  all_goals first
    | exact False.elim (by revert hq; decide)
    | exact ⟨6, by decide, by decide⟩
    | exact ⟨5, by decide, by decide⟩
    | exact ⟨4, by decide, by decide⟩

private lemma compMask_iff_prime {p : Nat} (hp2 : 2 ≤ p) (hle : p ≤ 100) :
    compMask.testBit p = false ↔ p.Prime := by
  constructor
  · intro hmask
    by_contra hnp
    have hqp : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqdvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hqsq : p.minFac * p.minFac ≤ p := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hqle : p.minFac ≤ 10 := by nlinarith
    have h2q : 2 * p.minFac ≤ p := by
      have hp_gt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hqp))
      obtain ⟨c, hc⟩ := hqdvd
      have hc2 : 2 ≤ c := by
        rcases c with _ | _ | c
        · simp at hc; omega
        · simp at hc; omega
        · omega
      nlinarith
    obtain ⟨j, hmem, hbig⟩ := small10_complete hqp hqle
    have htrue : compMask.testBit p = true := by
      unfold compMask
      rw [testBit_compMaskAux small10QJ 0 p small10QJ_pos hle]
      right
      refine ⟨(p.minFac, j), hmem, h2q, hqdvd, ?_⟩
      dsimp only; omega
    rw [htrue] at hmask
    exact Bool.noConfusion hmask
  · intro hp
    by_contra hnb
    have htrue : compMask.testBit p = true := Bool.eq_true_of_not_eq_false hnb
    unfold compMask at htrue
    rw [testBit_compMaskAux small10QJ 0 p small10QJ_pos hle] at htrue
    rcases htrue with h0 | ⟨qj, hmem, h2q, hqdvd, _⟩
    · simp at h0
    · obtain ⟨hq_prime, _⟩ := small10_prime_mem qj hmem
      rcases hp.eq_one_or_self_of_dvd qj.1 hqdvd with h1 | heq
      · have := hq_prime.two_le; omega
      · omega

private def isPrimeBool (q : Nat) : Bool :=
  Nat.ble 2 q && !(compMask.testBit q)

private lemma isPrimeBool_eq_true {q : Nat} (hle : q ≤ 100) :
    isPrimeBool q = true ↔ q.Prime := by
  unfold isPrimeBool
  rw [Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true']
  constructor
  · rintro ⟨h2, hcm⟩
    exact (compMask_iff_prime h2 hle).mp hcm
  · intro hp
    exact ⟨hp.two_le, (compMask_iff_prime hp.two_le hle).mpr hp⟩

private def piAux : Nat → Nat
  | 0 => 0
  | k + 1 => piAux k + if isPrimeBool k then 1 else 0

private lemma primeCounting'_eq_piAux {k : Nat} (hk : k ≤ 101) :
    Nat.primeCounting' k = piAux k := by
  induction k with
  | zero => simp [Nat.primeCounting', piAux]
  | succ k ih =>
    rw [Nat.primeCounting', Nat.count_succ, ← Nat.primeCounting', ih (by omega), piAux]
    congr 1
    by_cases hp : k.Prime
    · have hb : isPrimeBool k = true := (isPrimeBool_eq_true (by omega)).mpr hp
      simp [hp, hb]
    · have hb : isPrimeBool k = false := Bool.eq_false_iff.mpr (mt (isPrimeBool_eq_true (by omega)).mp hp)
      simp [hp, hb]

private lemma primeCounting_eq_piAux {m : Nat} (hm : m ≤ 100) :
    Nat.primeCounting m = piAux (m + 1) := by
  rw [Nat.primeCounting, primeCounting'_eq_piAux (by omega)]

private def witBlob : Nat :=
  0x5020502042904290429042504250425042504250425041f041f041d041d041d041d041d041d0417041704170417041304130411041104110411040d040d040b040b040b040b04070407040504050403040204020402040204020402031d031d031d0317031703170317031303130311031103110311030d030d030b030b030b030b030703070305030503030302030203020302030203020211020d020d020b020b020b020b020702070205020502030202020202020202000701050005010301020002

private def getEntry (i : Nat) : Nat × Nat :=
  let v := witBlob >>> (16 * i)
  (v &&& 255, (v >>> 8) &&& 255)

private def checkEntry (i : Nat) : Bool :=
  let n := i + 3
  let (p, s) := getEntry i
  isPrimeBool p && Nat.blt p n && (piAux (n - p + 1) == s * s)

private lemma all_ok : (List.range 98).all checkEntry = true := by decide +kernel

end OMA.P_oeis_a237710_R1_H1

theorem OMA.solution : OMA.R_oeis_a237710_R1.H1 := by
  intro n hn2 hn100
  have hc := List.all_eq_true.mp OMA.P_oeis_a237710_R1_H1.all_ok (n - 3) (List.mem_range.mpr (by omega))
  unfold OMA.P_oeis_a237710_R1_H1.checkEntry at hc
  dsimp only at hc
  rcases h : OMA.P_oeis_a237710_R1_H1.getEntry (n - 3) with ⟨p, s⟩
  rw [h] at hc
  dsimp only at hc
  have hn_eq : n - 3 + 3 = n := by omega
  rw [hn_eq, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨hp_bool, hp_lt⟩, hpi⟩
  have hp : p.Prime := (OMA.P_oeis_a237710_R1_H1.isPrimeBool_eq_true (by omega)).mp hp_bool
  refine ⟨p, hp, hp_lt, ⟨s, ?_⟩⟩
  rw [OMA.P_oeis_a237710_R1_H1.primeCounting_eq_piAux (by omega)]
  exact hpi
