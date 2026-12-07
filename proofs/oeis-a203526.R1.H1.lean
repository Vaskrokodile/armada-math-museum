import OMAReductions.R_oeis_a203526_R1

private def fVal : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (n % (d + 2) != 0) && noDivBelow n (d + 1)

private def isPrimeFast (n : ℕ) : Bool :=
  2 ≤ n && noDivBelow n (min (n - 1) 15)

private lemma noDivBelow_iff (n m : ℕ) :
    noDivBelow n m = true ↔ ∀ d, 2 ≤ d → d ≤ m → ¬ d ∣ n := by
  induction m with
  | zero =>
    simp only [noDivBelow, true_iff]
    intro d hd1 hd2
    omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [noDivBelow, true_iff]
      intro d hd1 hd2
      omega
    | succ k =>
      simp only [noDivBelow, Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero, ih]
      constructor
      · intro ⟨h1, h2⟩ d hd1 hd2
        rcases eq_or_lt_of_le hd2 with rfl | hlt
        · exact h1
        · exact h2 d hd1 (Nat.lt_succ_iff.mp hlt)
      · intro h
        exact ⟨h (k + 2) (by omega) le_rfl, fun d hd1 hd2 => h d hd1 (Nat.le_succ_of_le hd2)⟩

private lemma isPrimeFast_iff (n : ℕ) (hn : n < 234) : isPrimeFast n = true ↔ Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, noDivBelow_iff]
  constructor
  · intro ⟨h2, hnd⟩
    by_contra hnp
    have hmin_prime : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
    have hmin_ge : 2 ≤ n.minFac := hmin_prime.two_le
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have h15 : n.minFac ≤ 15 := by nlinarith
    have hlt : n.minFac < n := by nlinarith
    exact hnd n.minFac hmin_ge (le_min (by omega) h15) (Nat.minFac_dvd n)
  · intro hp
    refine ⟨hp.two_le, fun d hd1 hdle hdvd => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
    · omega
    · have : d ≤ d - 1 := le_trans hdle (min_le_left _ _)
      omega

private def primesUpTo234 : List ℕ :=
  (List.range 234).filter isPrimeFast

private lemma primesUpTo234_eq : primesUpTo234 = fVal := by
  decide

private lemma fVal_len : fVal.length = 51 := by
  decide

private lemma fVal_nodup : fVal.Nodup := by
  rw [← primesUpTo234_eq]
  exact List.Nodup.filter _ List.nodup_range

private lemma fVal_counts_ok :
    (List.range 51).all (fun j => (fVal.filter (· < fVal.getD j 0)).length == j) = true := by
  decide

private lemma f_eq_getD (j : ℕ) (hj : j ≤ 50) :
    OMA.S_oeis_a203526.f j = fVal.getD j 0 := by
  have hj51 : j < 51 := by omega
  have hlen : j < fVal.length := by rw [fVal_len]; exact hj51
  set p := fVal.getD j 0
  have hp_mem : p ∈ fVal := by
    have hget : p = fVal[j] := by
      simp [p, List.getD_eq_getElem?_getD, hlen]
    rw [hget]
    exact List.getElem_mem hlen
  have hp_filt : p ∈ primesUpTo234 := by
    rwa [primesUpTo234_eq]
  simp only [primesUpTo234, List.mem_filter, List.mem_range] at hp_filt
  obtain ⟨hp_lt, hp_fast⟩ := hp_filt
  have hp_prime : Nat.Prime p := (isPrimeFast_iff p hp_lt).mp hp_fast
  have hcount_lt : (fVal.filter (· < p)).length = j := by
    have hall := List.all_eq_true.mp fVal_counts_ok j (List.mem_range.mpr hj51)
    simpa [p, List.getD_eq_getElem?_getD] using hall
  have hset_eq : (Finset.range p).filter Nat.Prime = fVal.toFinset.filter (· < p) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    constructor
    · intro ⟨hq_lt, hq_prime⟩
      refine ⟨?_, hq_lt⟩
      rw [← primesUpTo234_eq]
      simp only [primesUpTo234, List.mem_filter, List.mem_range]
      exact ⟨by omega, (isPrimeFast_iff q (by omega)).mpr hq_prime⟩
    · intro ⟨hq_mem, hq_lt⟩
      refine ⟨hq_lt, ?_⟩
      rw [← primesUpTo234_eq] at hq_mem
      simp only [primesUpTo234, List.mem_filter, List.mem_range] at hq_mem
      exact (isPrimeFast_iff q hq_mem.1).mp hq_mem.2
  have hcard : Nat.count Nat.Prime p = j := by
    rw [Nat.count_eq_card_filter_range, hset_eq]
    have hnodup_filt : (fVal.filter (· < p)).Nodup := fVal_nodup.filter _
    have htofin : fVal.toFinset.filter (· < p) = (fVal.filter (· < p)).toFinset := by
      ext q
      simp
    rw [htofin, List.toFinset_card_of_nodup hnodup_filt, hcount_lt]
  rw [← hcard]
  exact Nat.nth_count hp_prime

private def fComp (j : ℕ) : ℕ := fVal.getD j 0

private def rowAux (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | m + 2 => rowAux k (m + 1) * (fComp k + fComp (m + 1))

private lemma rowAux_eq_prod (k m : ℕ) :
    rowAux k m = ∏ j ∈ Finset.Ico 1 m, (fComp k + fComp j) := by
  induction m with
  | zero => simp [rowAux]
  | succ m ih =>
    cases m with
    | zero => simp [rowAux]
    | succ m' =>
      rw [rowAux, ih, Finset.prod_Ico_succ_top (by omega : 1 ≤ m' + 1)]

private def vComp : ℕ → ℕ
  | 0 => 1
  | n + 1 => vComp n * rowAux (n + 1) (n + 1)

private def dComp : ℕ → ℕ
  | 0 => 1
  | n + 1 => dComp n * Nat.factorial n

private lemma d_eq_dComp (n : ℕ) : OMA.S_oeis_a203526.d n = dComp n := by
  induction n with
  | zero => simp [OMA.S_oeis_a203526.d, dComp]
  | succ n ih =>
    dsimp [OMA.S_oeis_a203526.d, dComp]
    rw [Finset.prod_range_succ, ← ih]
    rfl

private lemma v_eq_vComp (n : ℕ) (hn : n ≤ 50) : OMA.S_oeis_a203526.v n = vComp n := by
  induction n with
  | zero =>
    simp [OMA.S_oeis_a203526.v, vComp]
  | succ n ih =>
    have hle : n ≤ 50 := by omega
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by
      simp only [Finset.mem_Icc]
      omega
    dsimp [OMA.S_oeis_a203526.v]
    rw [hIcc, Finset.prod_insert hnot, mul_comm]
    have hprev : ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k,
        (OMA.S_oeis_a203526.f k + OMA.S_oeis_a203526.f j) = vComp n := ih hle
    rw [hprev, vComp, rowAux_eq_prod]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [f_eq_getD (n + 1) hn, f_eq_getD j (by omega)]
    rfl

private lemma check_all_50 :
    (List.range 50).all (fun i => vComp (i + 1) % dComp (i + 1) == 0) = true := by
  decide

theorem OMA.solution : OMA.R_oeis_a203526_R1.H1 := by
  intro n hn1 hn50
  rw [d_eq_dComp, v_eq_vComp n hn50]
  have hi : n - 1 ∈ List.range 50 := List.mem_range.mpr (by omega)
  have hmod : vComp n % dComp n = 0 := by
    have h := List.all_eq_true.mp check_all_50 (n - 1) hi
    have h1 : n - 1 + 1 = n := by omega
    rw [h1] at h
    exact beq_iff_eq.mp h
  exact Nat.dvd_of_mod_eq_zero hmod
