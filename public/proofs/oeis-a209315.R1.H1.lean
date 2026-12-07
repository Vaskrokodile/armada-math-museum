import OMAReductions.R_oeis_a209315_R1

/-!
Proof of OMA.R_oeis_a209315_R1.H1: for all 8 < n <= 3000, 0 < a n.
Uses a small verified set of practical numbers q with 2*n - 1 - q and 2*q + 1 - 2*n prime.
-/

private def checkNoDivs (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else n % d != 0 && checkNoDivs n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  2 ≤ n && checkNoDivs n 2 n

private lemma checkNoDivs_sound {n d fuel : ℕ} (h : checkNoDivs n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    intro k hk1 hk2
    omega
  | succ fuel ih =>
    intro k hk1 hk2 hsq hdvd
    simp only [checkNoDivs] at h
    split_ifs at h with hlt
    · have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Nat.beq_eq_true_eq] at h
      rcases Nat.eq_or_lt_of_le hk1 with rfl | hlt2
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 k hlt2 (by omega) hsq hdvd

private lemma isPrimeFast_sound {n : ℕ} (h : isPrimeFast n = true) : n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hn, hchk⟩ := h
  by_contra hnp
  have hn1 : n ≠ 1 := by omega
  have hmf : n.minFac.Prime := Nat.minFac_prime hn1
  have h2le : 2 ≤ n.minFac := hmf.two_le
  have hle : n.minFac < 2 + n := by
    have := Nat.minFac_le (by omega : 0 < n)
    omega
  have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact checkNoDivs_sound hchk n.minFac h2le hle hsq (Nat.minFac_dvd n)

private def checkDivsAsc (m d acc : ℕ) : ℕ → Bool
  | 0 => m ≤ acc + 1
  | fuel + 1 =>
    if m % d == 0 then
      d ≤ acc + 1 && checkDivsAsc m (d + 1) (acc + d) fuel
    else
      checkDivsAsc m (d + 1) acc fuel

private def isPractical (m : ℕ) : Bool :=
  0 < m && checkDivsAsc m 1 0 (m / 2)

private lemma subset_sum_insert (s : Finset ℕ) (x : ℕ) (hx : x ∉ s)
    (hs : ∀ k ≤ ∑ d ∈ s, d, ∃ t ⊆ s, ∑ d ∈ t, d = k)
    (hle : x ≤ (∑ d ∈ s, d) + 1) :
    ∀ k ≤ ∑ d ∈ insert x s, d, ∃ t ⊆ insert x s, ∑ d ∈ t, d = k := by
  intro k hk
  rw [Finset.sum_insert hx] at hk
  by_cases h1 : k ≤ ∑ d ∈ s, d
  · obtain ⟨t, ht, hsum⟩ := hs k h1
    exact ⟨t, ht.trans (Finset.subset_insert x s), hsum⟩
  · have h2 : k - x ≤ ∑ d ∈ s, d := by omega
    obtain ⟨t, ht, hsum⟩ := hs (k - x) h2
    refine ⟨insert x t, Finset.insert_subset_insert x ht, ?_⟩
    rw [Finset.sum_insert (fun h => hx (ht h)), hsum]
    omega

private lemma checkDivsAsc_sound (m : ℕ) (hm : 0 < m) :
    ∀ (fuel d acc : ℕ), 1 ≤ d → d + fuel = m / 2 + 1 →
      acc = ∑ x ∈ (Finset.Ico 1 d).filter (· ∣ m), x →
      (∀ k ≤ acc, ∃ t ⊆ (Finset.Ico 1 d).filter (· ∣ m), ∑ x ∈ t, x = k) →
      checkDivsAsc m d acc fuel = true →
      ∀ k ≤ ∑ x ∈ insert m ((Finset.Ico 1 (m / 2 + 1)).filter (· ∣ m)), x,
        ∃ t ⊆ insert m ((Finset.Ico 1 (m / 2 + 1)).filter (· ∣ m)), ∑ x ∈ t, x = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro d acc hd hdf hacc hs hchk
    have hd_eq : d = m / 2 + 1 := by omega
    subst hd_eq
    simp only [checkDivsAsc, decide_eq_true_eq] at hchk
    have hm_not : m ∉ (Finset.Ico 1 (m / 2 + 1)).filter (· ∣ m) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    rw [hacc] at hchk
    exact subset_sum_insert _ m hm_not (by simpa [hacc] using hs) hchk
  | succ fuel ih =>
    intro d acc hd hdf hacc hs hchk
    simp only [checkDivsAsc] at hchk
    have hIco : Finset.Ico 1 (d + 1) = insert d (Finset.Ico 1 d) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hd_not : d ∉ (Finset.Ico 1 d).filter (· ∣ m) := by
      simp only [Finset.mem_filter, Finset.mem_Ico]
      omega
    split_ifs at hchk with hmod
    · have hdvd : d ∣ m := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      have hs' : (Finset.Ico 1 (d + 1)).filter (· ∣ m) = insert d ((Finset.Ico 1 d).filter (· ∣ m)) := by
        rw [hIco, Finset.filter_insert, if_pos hdvd]
      apply ih (d + 1) (acc + d) (by omega) (by omega)
      · rw [hs', Finset.sum_insert hd_not, hacc]
        omega
      · rw [hs']
        rw [hacc] at hchk
        have hs'' : ∀ k ≤ ∑ x ∈ (Finset.Ico 1 d).filter (· ∣ m), x,
            ∃ t ⊆ (Finset.Ico 1 d).filter (· ∣ m), ∑ x ∈ t, x = k := by
          simpa [hacc] using hs
        have hstep := subset_sum_insert _ d hd_not hs'' hchk.1
        rw [Finset.sum_insert hd_not, ← hacc] at hstep
        simpa [Nat.add_comm] using hstep
      · exact hchk.2
    · have hndvd : ¬ d ∣ m := by
        intro hdvd
        have : m % d = 0 := Nat.mod_eq_zero_of_dvd hdvd
        simp_all
      have hs' : (Finset.Ico 1 (d + 1)).filter (· ∣ m) = (Finset.Ico 1 d).filter (· ∣ m) := by
        rw [hIco, Finset.filter_insert, if_neg hndvd]
      apply ih (d + 1) acc (by omega) (by omega)
      · rw [hs', hacc]
      · rw [hs']; exact hs
      · exact hchk

private lemma divs_eq_insert (m : ℕ) (hm : 0 < m) :
    insert m ((Finset.Ico 1 (m / 2 + 1)).filter (· ∣ m)) = m.divisors := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors]
  constructor
  · rintro (rfl | ⟨⟨_, _⟩, hdvd⟩)
    · exact ⟨dvd_refl x, by omega⟩
    · exact ⟨hdvd, by omega⟩
  · rintro ⟨hdvd, _⟩
    by_cases hxm : x = m
    · exact Or.inl hxm
    · right
      have hxpos : 1 ≤ x := Nat.pos_of_dvd_of_pos hdvd hm
      have hxlt : x < m := lt_of_le_of_ne (Nat.le_of_dvd hm hdvd) hxm
      obtain ⟨k, hk⟩ := hdvd
      have hk2 : 2 ≤ k := by nlinarith
      have hxle : x ≤ m / 2 := by
        rw [hk]
        exact (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
      exact ⟨⟨hxpos, by omega⟩, ⟨k, hk⟩⟩

private lemma isPractical_sound {m : ℕ} (h : isPractical m = true) :
    OMA.S_oeis_a209315.Practical m := by
  simp only [isPractical, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have hbase : ∀ k ≤ 0, ∃ t ⊆ (Finset.Ico 1 1).filter (· ∣ m), ∑ x ∈ t, x = k := by
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  have hres := checkDivsAsc_sound m h.1 (m / 2) 1 0 le_rfl (by omega) rfl hbase h.2
  rw [divs_eq_insert m h.1] at hres
  exact hres

private def pracs0 : List ℕ := [2730, 2310, 2964, 1260, 2860, 2970, 1540, 2856, 2800, 630, 1386, 3000, 1836, 900, 3192, 2464, 3016, 700, 1360, 3080, 924, 1350, 390, 210, 2976, 1204, 2244, 2704, 1554, 462, 2754, 3100, 280, 532, 2880, 468, 918, 2728, 1456, 120, 832, 880, 3078, 1122, 234, 460, 1326, 2440, 2992, 696, 1280, 3024, 112, 1548, 60]
private def pracs1 : List ℕ := [208, 330, 1376, 198, 420, 1980, 3036, 96, 2968, 520, 2790, 36, 256, 704, 1480, 3276, 64, 2632, 100, 304, 432, 1120, 1320, 3400, 16, 28, 54, 204, 368, 1976, 3392, 3256, 18, 140, 456, 672, 1620, 3300, 24, 40, 56, 84, 580, 684, 2322, 3136, 12, 30, 132, 160, 176, 608, 980, 1288, 2844, 3066]
private def pracs : List ℕ := pracs0 ++ pracs1

private theorem pracs0_ok : pracs0.all isPractical = true := by
  set_option maxRecDepth 8192 in
  rfl

private theorem pracs1_ok : pracs1.all isPractical = true := by
  set_option maxRecDepth 8192 in
  rfl

private theorem pracs_ok : pracs.all isPractical = true := by
  simp only [pracs, List.all_append, pracs0_ok, pracs1_ok, Bool.and_self]

private def checkEntry (n q : ℕ) : Bool :=
  q + 1 < 2 * n && pracs.contains q &&
    isPrimeFast (2 * n - 1 - q) && isPrimeFast (q - (2 * n - 1 - q))

private lemma checkEntry_sound {n q : ℕ} (h : checkEntry n q = true) :
    OMA.S_oeis_a209315.P n (2 * n - 1 - q) q := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  obtain ⟨⟨⟨hlt, hqmem⟩, hp1⟩, hp2⟩ := h
  have hsum : (2 * n - 1 - q) + q + 1 = 2 * n := by omega
  have hprac : OMA.S_oeis_a209315.Practical q :=
    isPractical_sound (List.all_eq_true.mp pracs_ok q hqmem)
  exact ⟨hsum, hprac, isPrimeFast_sound hp1, isPrimeFast_sound hp2⟩

private def checkList (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => checkEntry n q && checkList (n + 1) qs

private lemma checkList_append (n : ℕ) (xs ys : List ℕ) :
    checkList n (xs ++ ys) = (checkList n xs && checkList (n + xs.length) ys) := by
  induction xs generalizing n with
  | nil => simp [checkList]
  | cons x xs ih =>
    simp only [List.cons_append, checkList, List.length_cons, ih, Bool.and_assoc]
    have hadd : n + 1 + xs.length = n + (xs.length + 1) := by omega
    rw [hadd]

private lemma checkList_get {n : ℕ} {xs : List ℕ} (h : checkList n xs = true) :
    ∀ i (hi : i < xs.length), checkEntry (n + i) xs[i] = true := by
  induction xs generalizing n with
  | nil => intro i hi; simp at hi
  | cons x xs ih =>
    intro i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih h.2 j (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

private def chunk0 : List ℕ := [12, 16, 16, 18, 18, 16, 16, 18, 28, 24, 24, 28, 36, 36, 28, 30, 36, 28, 36, 36, 40, 36, 54, 40, 36, 60, 64, 54, 60, 64, 60, 60, 64, 60, 54, 64, 60, 60, 56, 54, 60, 56, 60, 60, 64, 60, 96, 64, 60, 112, 112, 96, 84, 112, 96, 120, 100, 120, 120, 112, 120, 120, 112, 120, 84, 100, 96, 120, 112, 96, 120, 100, 120, 96, 112, 120, 96, 112, 120, 96, 140, 120, 120, 112, 96, 120, 100, 132, 120, 112, 100, 120, 112, 120, 198, 140, 120, 204, 112, 198]
private def chunk1 : List ℕ := [120, 112, 210, 210, 208, 210, 210, 160, 120, 204, 208, 210, 210, 140, 234, 210, 208, 204, 210, 176, 210, 198, 256, 210, 198, 208, 210, 210, 256, 234, 234, 208, 210, 210, 256, 234, 210, 280, 210, 234, 280, 198, 234, 280, 234, 210, 280, 210, 210, 208, 210, 210, 280, 210, 198, 280, 198, 234, 280, 198, 210, 256, 210, 330, 208, 210, 210, 304, 330, 198, 208, 210, 210, 280, 234, 210, 280, 234, 210, 208, 210, 198, 280, 210, 234, 280, 210, 210, 280, 204, 390, 208, 210, 210, 208, 210, 210, 280, 390, 234]
private def chunk2 : List ℕ := [304, 330, 390, 256, 234, 390, 280, 390, 390, 304, 330, 420, 304, 390, 234, 280, 390, 420, 280, 432, 234, 280, 234, 390, 368, 462, 390, 280, 390, 462, 280, 468, 462, 256, 462, 390, 460, 462, 462, 256, 390, 390, 460, 390, 462, 280, 330, 330, 280, 462, 390, 280, 330, 462, 368, 468, 390, 280, 420, 462, 280, 390, 390, 280, 462, 390, 280, 462, 390, 532, 390, 330, 532, 330, 462, 460, 390, 462, 532, 462, 468, 520, 390, 390, 532, 390, 390, 520, 462, 432, 304, 468, 390, 532, 468, 330, 460, 462, 390, 532]
private def chunk3 : List ℕ := [390, 468, 532, 390, 468, 460, 390, 390, 532, 456, 330, 460, 630, 630, 532, 630, 420, 460, 630, 462, 460, 630, 630, 532, 468, 630, 580, 390, 630, 368, 420, 468, 532, 630, 462, 460, 630, 630, 460, 462, 630, 368, 390, 630, 532, 390, 468, 532, 630, 696, 700, 630, 390, 700, 462, 390, 460, 462, 462, 704, 630, 630, 700, 390, 462, 700, 390, 420, 700, 684, 630, 700, 630, 390, 704, 420, 630, 532, 390, 462, 520, 468, 630, 700, 468, 420, 520, 432, 630, 532, 630, 468, 700, 630, 468, 700, 420, 630, 700, 462]
private def chunk4 : List ℕ := [420, 460, 630, 696, 532, 630, 630, 700, 432, 462, 700, 456, 630, 832, 462, 468, 460, 462, 432, 832, 468, 630, 460, 630, 468, 520, 468, 630, 520, 456, 468, 700, 630, 462, 532, 630, 468, 700, 630, 462, 700, 468, 630, 460, 462, 630, 460, 630, 630, 532, 900, 900, 832, 630, 468, 580, 924, 468, 700, 696, 900, 700, 900, 630, 832, 630, 918, 700, 696, 918, 700, 918, 900, 532, 924, 630, 700, 900, 900, 532, 630, 630, 700, 630, 924, 880, 630, 924, 532, 924, 630, 520, 684, 630, 832, 918, 630, 700, 900, 918]
private def chunk5 : List ℕ := [700, 630, 924, 532, 924, 630, 520, 630, 696, 532, 924, 900, 532, 696, 696, 700, 630, 924, 700, 696, 900, 880, 630, 630, 832, 900, 630, 832, 900, 924, 880, 630, 900, 700, 918, 630, 700, 900, 630, 832, 630, 900, 832, 672, 924, 880, 630, 672, 880, 924, 918, 700, 630, 900, 704, 900, 630, 700, 630, 696, 704, 900, 900, 700, 918, 924, 700, 630, 630, 608, 900, 918, 700, 696, 924, 700, 900, 630, 880, 924, 630, 1120, 900, 900, 832, 630, 918, 880, 630, 924, 880, 630, 630, 700, 924, 630, 700, 1122, 900, 1204]
private def chunk6 : List ℕ := [630, 696, 700, 630, 1122, 1204, 630, 630, 832, 924, 630, 880, 924, 630, 1204, 630, 630, 704, 900, 924, 1204, 900, 924, 700, 918, 918, 700, 1260, 1122, 832, 924, 900, 832, 1260, 672, 700, 1260, 1260, 700, 696, 1260, 700, 900, 1260, 1204, 1260, 900, 1204, 696, 918, 700, 1260, 900, 1280, 924, 1260, 880, 1326, 1260, 704, 918, 1260, 700, 900, 924, 700, 1260, 1320, 700, 696, 1260, 700, 900, 1122, 704, 1260, 1260, 880, 1350, 918, 700, 900, 924, 700, 924, 924, 1280, 1260, 1350, 1204, 1260, 900, 1360, 900, 1386, 1280, 1350, 1260, 1360, 924]
private def chunk7 : List ℕ := [1260, 1360, 900, 1260, 832, 1260, 1326, 1360, 1260, 1122, 1204, 918, 900, 1360, 1386, 900, 880, 1260, 1386, 1204, 1260, 1260, 1360, 900, 1386, 1204, 900, 1260, 832, 1386, 1350, 880, 924, 1386, 832, 1260, 1260, 1360, 900, 1386, 1360, 1260, 1260, 1456, 918, 900, 1280, 1260, 1386, 832, 900, 900, 1204, 1260, 918, 1360, 1260, 900, 1360, 1386, 1260, 1360, 924, 1260, 1456, 1350, 1386, 1204, 1260, 924, 1540, 900, 900, 880, 924, 1260, 1540, 924, 1260, 832, 900, 1386, 1540, 1350, 1386, 1540, 1326, 1260, 1540, 918, 924, 1540, 900, 1326, 832, 924, 1260, 1360, 1260, 924]
private def chunk8 : List ℕ := [1360, 900, 1554, 1360, 924, 900, 1540, 1350, 1260, 1204, 918, 1260, 1540, 1260, 918, 1540, 1386, 900, 1540, 1386, 1260, 832, 1260, 1386, 1204, 924, 900, 1540, 900, 924, 880, 1386, 1260, 1456, 924, 900, 880, 1260, 1260, 1456, 900, 1260, 880, 1386, 918, 1540, 1260, 900, 1540, 1326, 1350, 1540, 900, 1260, 1204, 900, 900, 1480, 1386, 924, 880, 900, 1122, 1360, 924, 1260, 1360, 1260, 900, 1376, 900, 1260, 1204, 1260, 1122, 1204, 1260, 1350, 1540, 1386, 900, 1540, 1260, 900, 1376, 900, 1350, 1540, 1350, 1386, 1540, 918, 1260, 1540, 1386, 924, 1360, 924, 1350, 1456]
private def chunk9 : List ℕ := [1350, 1386, 1540, 1122, 1386, 1280, 1260, 924, 1376, 1386, 1260, 1360, 1836, 1386, 1204, 1260, 1836, 1540, 1386, 1122, 1540, 1260, 1260, 1360, 1386, 1260, 1480, 1350, 1260, 1376, 1260, 1260, 1360, 1836, 1386, 1540, 1386, 1350, 1540, 1386, 1320, 1540, 1260, 1260, 1204, 1260, 1386, 1480, 1260, 1548, 980, 1260, 1260, 1360, 1836, 1350, 1540, 1122, 1260, 1456, 1554, 1836, 1280, 1260, 1548, 1360, 1386, 1260, 1280, 1554, 1350, 1360, 1122, 1386, 1204, 1350, 1326, 1540, 1836, 1836, 1360, 1260, 1350, 1540, 1386, 1548, 1540, 1350, 1320, 1376, 1320, 1260, 1360, 1386, 1122, 1120, 1836, 1260, 1280, 1836]
private def chunk10 : List ℕ := [1260, 1540, 1260, 1350, 1204, 1350, 1260, 1540, 1260, 1836, 1360, 1386, 1350, 1360, 1386, 1548, 1540, 1122, 1326, 1456, 1260, 1836, 1540, 1386, 1836, 1120, 1350, 1260, 1456, 1836, 1554, 1360, 1260, 1350, 1976, 1260, 1260, 1204, 1836, 1386, 1540, 1260, 1350, 1540, 1836, 1350, 1540, 1554, 1386, 1204, 1554, 1260, 1360, 1260, 1386, 1540, 1386, 1554, 1540, 1122, 1260, 1540, 1260, 1122, 1204, 1260, 1836, 1204, 1326, 1386, 1360, 1386, 1554, 1280, 1326, 1260, 1120, 1260, 1386, 1204, 1350, 1350, 1204, 1836, 1836, 1280, 1260, 1122, 1540, 1386, 1554, 1540, 1554, 1326, 1376, 1260, 1386, 1120, 1260, 1386]
private def chunk11 : List ℕ := [1540, 1836, 1620, 1540, 1386, 1260, 1456, 1554, 1836, 1204, 1260, 1122, 1540, 1260, 1836, 1280, 1386, 1260, 1456, 1554, 1260, 1540, 1350, 1386, 1456, 2244, 1260, 1360, 1386, 2244, 1280, 1260, 1260, 1540, 2244, 1554, 1360, 1260, 1260, 1204, 1554, 1836, 1360, 1350, 1386, 1204, 1260, 1554, 1456, 1386, 1350, 1456, 1260, 1260, 1976, 2310, 1260, 1360, 2310, 1326, 1540, 2310, 1350, 1456, 1836, 1260, 1280, 2310, 1260, 1204, 1260, 1326, 1540, 1260, 1554, 1204, 1260, 1320, 1360, 1554, 2310, 1540, 2310, 1260, 1204, 1548, 1260, 1204, 1836, 1326, 1540, 2310, 2244, 1540, 1386, 2310, 1360, 1260, 1260, 1376]
private def chunk12 : List ℕ := [2310, 1386, 1540, 1260, 1386, 1540, 1326, 1260, 1456, 1386, 1350, 1376, 1260, 1836, 1376, 1260, 1836, 1360, 1260, 1386, 1360, 2310, 1260, 1360, 1554, 2310, 1360, 2244, 1260, 1288, 1260, 1386, 1540, 1260, 2244, 1540, 1260, 1260, 1540, 1386, 1260, 2440, 1350, 1386, 2464, 2310, 1260, 1540, 1326, 1386, 1540, 1836, 2310, 1540, 1548, 1980, 1280, 1554, 2310, 2464, 2310, 2310, 1360, 1350, 1554, 1360, 1386, 2310, 1360, 1836, 2244, 1540, 2322, 1836, 1456, 2310, 1836, 1540, 1386, 1836, 2464, 1386, 2310, 1360, 1554, 1350, 1540, 2310, 2310, 2464, 1548, 1386, 1540, 2310, 1554, 2440, 1386, 2244, 1376, 1386]
private def chunk13 : List ℕ := [2310, 1360, 2310, 2310, 1376, 2310, 1350, 1540, 1836, 1386, 1540, 1350, 2310, 1456, 1386, 2310, 1540, 1554, 1350, 2464, 1350, 1836, 1360, 1386, 1386, 1360, 2310, 1350, 1456, 1386, 1350, 1360, 1980, 1386, 1456, 2244, 2310, 1540, 1386, 1836, 1480, 1548, 2244, 1480, 1386, 2310, 2704, 2244, 1386, 2464, 1620, 2310, 1540, 1980, 1554, 1540, 1548, 2310, 1540, 1554, 1980, 1456, 2730, 2310, 1456, 2730, 2730, 2704, 2730, 1554, 2728, 2310, 2730, 1540, 1836, 2730, 1540, 2730, 2730, 2464, 2730, 1548, 1480, 2730, 1548, 2704, 2730, 1554, 2440, 2754, 2730, 1540, 2730, 2730, 2632, 1980, 2310, 2800, 2730, 2754]
private def chunk14 : List ℕ := [1540, 2310, 2244, 1540, 2754, 2730, 1540, 2310, 2310, 2728, 1554, 2730, 1540, 2730, 1836, 1540, 1836, 1554, 1480, 1548, 1554, 2800, 2856, 2860, 2464, 2730, 2730, 2800, 2310, 1836, 2860, 2310, 2730, 2860, 1836, 2310, 2800, 2244, 2856, 1456, 2310, 1836, 1540, 2730, 2244, 1540, 2730, 2730, 1540, 2856, 2244, 2860, 2730, 2310, 2464, 2310, 2730, 2860, 1836, 2856, 2800, 1836, 2880, 2860, 1836, 1548, 1540, 2310, 2310, 2464, 2730, 2856, 2704, 2310, 2754, 1540, 2880, 2964, 1540, 2964, 2970, 1540, 1554, 2310, 2704, 2730, 1836, 1540, 2730, 2244, 2704, 1836, 2730, 2440, 2856, 1554, 2860, 2310, 2730, 2704]
private def chunk15 : List ℕ := [2244, 2310, 1540, 2730, 2964, 1540, 1836, 2964, 1540, 2856, 2730, 1540, 1554, 2730, 2728, 3000, 2310, 1540, 2310, 2856, 2860, 1836, 2730, 1540, 1836, 2730, 2800, 2310, 1836, 3016, 2730, 2730, 2464, 2730, 1836, 2860, 2730, 2964, 3080, 2964, 2310, 2860, 1620, 2730, 2464, 2970, 2730, 2860, 2730, 1836, 2464, 2730, 2310, 3016, 1836, 2730, 2860, 2310, 2310, 2704, 2310, 2310, 2860, 2970, 3078, 2728, 2730, 2730, 2800, 2976, 3000, 2800, 2964, 2730, 2704, 2310, 2310, 2860, 2730, 2964, 2860, 2730, 3000, 2800, 2244, 2730, 2800, 2730, 2730, 3016, 2310, 2970, 2800, 3192, 3024, 2464, 2730, 2970, 3016, 2964]
private def chunk16 : List ℕ := [2730, 2800, 2730, 3000, 2968, 2970, 2880, 3100, 2970, 2964, 3100, 2730, 2964, 2860, 2964, 2310, 2800, 2970, 2730, 3016, 2964, 2976, 2860, 2970, 2856, 2800, 3000, 2964, 3080, 1836, 2970, 2860, 2964, 2970, 2992, 1980, 1836, 2800, 2310, 2964, 2704, 2730, 2310, 2860, 3192, 2730, 2860, 2964, 2856, 2728, 2730, 2310, 2860, 2730, 1836, 2860, 2730, 2730, 3016, 1836, 2964, 2860, 2310, 2310, 2464, 2730, 2730, 2992, 3000, 2856, 2800, 1836, 2730, 2860, 2856, 3000, 2860, 2730, 2730, 2464, 2730, 1836, 2860, 3000, 2964, 2800, 2970, 2730, 2800, 1836, 2310, 3016, 2970, 2310, 2464, 2730, 2970, 3080, 1980, 1836]
private def chunk17 : List ℕ := [2464, 2310, 2730, 2860, 2964, 2310, 3080, 2730, 2310, 2464, 2970, 2310, 2464, 1836, 1836, 2860, 2730, 2964, 2860, 2964, 2730, 2800, 3000, 2730, 1976, 2244, 2856, 2440, 2730, 2856, 2860, 3000, 2730, 3016, 2976, 2730, 3080, 2310, 2970, 2464, 2310, 1836, 2800, 2310, 2964, 2860, 2856, 2310, 2860, 2754, 2970, 2800, 2244, 2310, 2728, 2730, 1980, 2704, 2310, 2964, 2968, 2880, 2970, 3080, 1836, 2970, 2728, 2964, 2730, 2464, 2964, 2730, 2800, 2970, 3192, 2464, 2310, 2964, 2800, 2856, 2964, 2860, 2964, 2730, 3016, 2730, 2730, 3100, 2730, 2964, 2800, 2310, 2310, 3080, 2244, 2310, 3016, 2310, 2730, 3016]
private def chunk18 : List ℕ := [2964, 1836, 2860, 2880, 1836, 2800, 2310, 2970, 2860, 3192, 2730, 1976, 2964, 2970, 2464, 2964, 2730, 2464, 2970, 2964, 2860, 2730, 3000, 2440, 3024, 1836, 3100, 2730, 2790, 3016, 2730, 3078, 2860, 2730, 2856, 2800, 2970, 2310, 3016, 2856, 2970, 3016, 2730, 2970, 3392, 2730, 2310, 2800, 2730, 2964, 2860, 2856, 2964, 2860, 2964, 2730, 2800, 2244, 2310, 3016, 2310, 2730, 2860, 2310, 2976, 2860, 2976, 2730, 2800, 2244, 2310, 3016, 2730, 2730, 2464, 2754, 1980, 2860, 2976, 2964, 2800, 2970, 2310, 3100, 2964, 2964, 2860, 2730, 2730, 2704, 2310, 2310, 2704, 1980, 3192, 2860, 2310, 2244, 2860, 2244]
private def chunk19 : List ℕ := [2964, 3080, 3000, 2730, 2464, 2970, 2970, 2860, 2730, 3192, 2464, 2730, 2964, 2860, 2964, 2730, 3080, 2970, 2730, 2704, 2970, 2730, 3100, 2310, 2856, 3080, 2310, 2244, 2860, 2964, 2310, 3016, 2730, 2976, 2704, 3000, 2856, 2800, 2730, 3276, 2464, 2880, 2730, 2800, 3078, 2754, 2860, 2730, 2976, 2464, 2730, 2310, 2704, 2970, 2856, 2704, 2310, 2964, 2440, 2964, 2310, 3080, 2964, 3192, 2464, 2310, 2880, 2464, 2970, 2964, 2464, 2856, 2730, 2800, 2856, 2730, 3016, 3000, 2310, 2464, 2310, 2730, 2800, 3000, 2244, 2800, 2730, 2970, 2800, 2964, 2964, 3080, 3192, 2310, 2728, 2730, 2730, 2860, 2730, 2964]
private def chunk20 : List ℕ := [2800, 2310, 2730, 2860, 3078, 2730, 2800, 2730, 2730, 3016, 2730, 2970, 2440, 2310, 3192, 2464, 2856, 2730, 2860, 2964, 2310, 2440, 2964, 2310, 2464, 2964, 3000, 2464, 2970, 3192, 2800, 2970, 2964, 2860, 2856, 3000, 2800, 2244, 2970, 2728, 2310, 2310, 2800, 3192, 2856, 2800, 2790, 2310, 3100, 2856, 2964, 2860, 2310, 3000, 3016, 2964, 3000, 2464, 2310, 2754, 2860, 2730, 2310, 3080, 2964, 3024, 2860, 2964, 2730, 2728, 2730, 2730, 2860, 2730, 3036, 2860, 2730, 2310, 2800, 2244, 2730, 2728, 2730, 2730, 2464, 2310, 2310, 2704, 2970, 2964, 3100, 2310, 2730, 3100, 3192, 2970, 3016, 2730, 3000, 2704]
private def chunk21 : List ℕ := [3000, 2970, 2860, 2730, 2754, 2860, 2730, 3192, 2860, 2322, 2244, 2800, 2310, 3192, 3016, 2970, 3078, 2464, 3192, 3192, 2704, 3000, 2310, 2440, 2964, 3300, 2860, 2964, 2730, 2464, 2970, 2730, 2800, 2310, 2856, 2860, 2730, 2964, 2860, 3192, 2730, 2800, 3000, 2310, 2704, 2310, 2730, 2860, 2310, 3192, 2704, 3036, 3192, 2800, 2244, 2310, 3080, 2730, 2880, 2464, 2730, 2310, 2464, 2730, 2964, 2860, 2310, 2730, 2860, 3192, 2730, 2860, 2880, 2310, 2464, 2730, 2970, 2800, 3000, 2244, 3080, 2310, 3000, 2800, 3192, 2244, 3100, 2310, 2310, 2728, 2730, 2730, 3080, 2976, 2856, 2800, 2310, 2754, 2860, 2856]
private def chunk22 : List ℕ := [2964, 2860, 2310, 2310, 3016, 2730, 2730, 2860, 3000, 2964, 2800, 2730, 2310, 2860, 2964, 2310, 3016, 2730, 2310, 2968, 2964, 2970, 2860, 2730, 2244, 2464, 2970, 2310, 2992, 2964, 2730, 2440, 2970, 2730, 2992, 2754, 2730, 2992, 2970, 2964, 2860, 2976, 2970, 3080, 3024, 2730, 2800, 3000, 2730, 2728, 2310, 2730, 2440, 2310, 2856, 2860, 2976, 2730, 3080, 3276, 2754, 3016, 2730, 2976, 2464, 2310, 2310, 3080, 2730, 2754, 2860, 3078, 2310, 3080, 3276, 2970, 2860, 3000, 3192, 2464, 2730, 2310, 2704, 2310, 2976, 2800, 2856, 2310, 3100, 3024, 2730, 3016, 2730, 2730, 2632, 2730, 2856, 3080, 2790, 2856]
private def chunk23 : List ℕ := [2464, 3000, 2964, 2800, 3192, 2964, 3080, 2730, 2970, 2704, 2730, 2970, 3392, 2856, 2976, 2800, 3036, 3192, 2440, 2754, 2880, 2728, 2790, 2730, 3256, 2880, 2976, 2860, 2976, 3192, 2464, 2856, 3024, 2440, 3192, 2754, 2800, 2970, 3000, 2632, 2964, 3000, 2464, 2730, 2964, 2860, 2730, 2964, 2800, 3192, 2730, 3100, 3000, 2970, 3016, 2730, 2856, 2464, 2730, 2856, 2860, 3300, 2730, 2632, 2856, 2964, 2860, 2754, 2970, 2728, 2754, 2730, 2464, 3192, 2964, 2860, 2730, 3192, 2860, 2964, 3000, 2800, 2754, 2730, 2632, 3000, 3036, 2860, 2880, 3036, 2464, 2730, 3192, 2800, 2856, 2754, 2860, 2964, 2730, 2464]
private def chunk24 : List ℕ := [2730, 2730, 2464, 2976, 2964, 2800, 2730, 2964, 2860, 2964, 2964, 2860, 2730, 2730, 2464, 2970, 2970, 2440, 2856, 2856, 2860, 2730, 2730, 2860, 2964, 2730, 3080, 2970, 2730, 2464, 2964, 2880, 2800, 2730, 2856, 2464, 2976, 2730, 2992, 2964, 2964, 2860, 2970, 2790, 2464, 3000, 3036, 2464, 3000, 2964, 2704, 2970, 2970, 2860, 2856, 2790, 3016, 3000, 3192, 2728, 2730, 2856, 2800, 2970, 3192, 2860, 2970, 2730, 2800, 2856, 2964, 2860, 2964, 2970, 2728, 2754, 2730, 3100, 2730, 2964, 2704, 3000, 2730, 2632, 2856, 2970, 3256, 2964, 2856, 2728, 2730, 2730, 2860, 2730, 2976, 2800, 2880, 2730, 2800, 2976]
private def chunk25 : List ℕ := [2730, 3016, 2754, 3192, 2728, 2730, 3000, 3080, 2970, 2856, 2800, 2730, 2730, 2800, 2964, 2964, 3100, 2964, 2970, 3016, 2970, 2970, 2704, 2730, 3192, 2860, 2856, 2730, 2860, 2964, 2730, 3016, 2730, 2970, 3016, 2730, 3000, 3080, 2856, 2856, 2800, 2856, 2730, 2860, 2964, 2730, 2800, 2730, 2730, 2704, 2964, 2880, 2992, 2730, 2856, 2860, 2730, 2970, 2860, 2754, 3000, 2800, 3000, 2856, 3016, 2730, 2856, 2800, 2730, 2976, 2860, 3078, 3000, 3080, 2856, 2730, 3016, 2964, 2880, 2728, 2730, 3000, 2800, 2970, 2964, 3100, 2730, 3192, 3080, 2754, 2730, 2860, 2964, 2730, 2728, 2970, 3078, 2860, 2970, 3078]
private def chunk26 : List ℕ := [2860, 2976, 2970, 3016, 3276, 2754, 3100, 3192, 2730, 2704, 2964, 2970, 2860, 3000, 2964, 2800, 2856, 2964, 2860, 2856, 2970, 2860, 2730, 2970, 2992, 2970, 2730, 2860, 2856, 2964, 2860, 2730, 2730, 3080, 2754, 2730, 3016, 3192, 2856, 2704, 2964, 3078, 2860, 2856, 3024, 2728, 2730, 2964, 3016, 2964, 2880, 2860, 2730, 2730, 2704, 2970, 2856, 2800, 2856, 2964, 2860, 3000, 2964, 2800, 3192, 2730, 2800, 2730, 2970, 3016, 2964, 2856, 2704, 2730, 2976, 2704, 2970, 3192, 3016, 2976, 2730, 2968, 2964, 3000, 2728, 2730, 2730, 3080, 2730, 2856, 2704, 2856, 2730, 2860, 2964, 2730, 2860, 2754, 2730, 3016]
private def chunk27 : List ℕ := [2730, 2730, 2800, 2730, 2754, 3080, 2730, 3192, 2800, 2856, 2730, 2860, 2730, 2730, 2968, 2754, 2730, 2860, 2976, 3078, 3100, 3000, 2754, 2800, 3192, 2964, 2860, 3024, 2970, 3016, 3000, 2790, 2860, 2790, 2964, 2800, 2856, 2970, 2860, 2964, 2880, 2800, 2970, 3192, 3392, 2964, 2970, 2800, 2856, 2856, 3080, 2970, 2970, 2860, 3192, 2880, 2800, 3192, 2856, 2992, 2880, 2856, 2800, 3000, 2856, 2860, 2856, 3000, 2860, 2964, 3000, 3100, 2970, 2856, 3016, 2880, 2976, 2860, 3192, 2856, 2800, 3000, 2964, 3080, 2856, 2970, 2860, 2970, 2976, 3136, 2964, 3078, 2992, 2970, 2856, 3400, 2856, 2964, 2860, 3192]
private def chunk28 : List ℕ := [3000, 3080, 2964, 2856, 2992, 2970, 2970, 3100, 2970, 2964, 2860, 2976, 2844, 3100, 2856, 2964, 2860, 2964, 2856, 2968, 2964, 2970, 2860, 2970, 3192, 2968, 2970, 2964, 3016, 2856, 2964, 2860, 2880, 2970, 3136, 3000, 2970, 3100, 2856, 2964, 2860, 2970, 2970, 2860, 2964, 2856, 3100, 2970, 2880, 3016, 2964, 3000, 3100, 3192, 2976, 3080, 3000, 2964, 3100, 3078, 2880, 3080, 3192, 3192, 2992, 2970, 3000, 3080, 2976, 2964, 3100, 2970, 2964, 3080, 2964, 2970, 3016, 3192, 2970, 3392, 3000, 2976, 3400, 3192, 3192, 3080, 2970, 3024, 3016, 2976, 2964, 3100, 2964, 2970, 3016, 3078, 3078, 3080, 2970, 2964]
private def chunk29 : List ℕ := [3400, 3000, 2964, 3400, 2964, 2970, 3080, 2970, 3000, 3016, 3000, 3036, 3100, 3000, 3078, 3080, 3300, 3000, 3016, 2976, 2970, 3016, 2964, 3192, 2968, 2964, 3276, 2992, 2970, 3192, 3080, 2970, 2964, 3080, 3192, 2970, 3100, 2964, 2976, 3016, 2970, 3066, 2992, 3000, 3192, 2968, 2970, 3024, 3256, 2976, 2964, 3016, 2964, 2970, 3016, 2970, 2976, 3080, 2970, 3276, 3080, 3000, 3192, 3016, 3192, 2976, 3256, 3024, 3000, 2992, 3000, 3276, 3100, 3000, 3078, 3080, 3000, 3000, 3016, 3078, 3024, 3016, 3024, 3192, 3016, 3024, 3036, 3400, 3036, 3192, 3080, 3036]

private theorem chk0 : checkList 9 chunk0 = true := by rfl
private theorem chk1 : checkList 109 chunk1 = true := by rfl
private theorem chk2 : checkList 209 chunk2 = true := by rfl
private theorem chk3 : checkList 309 chunk3 = true := by rfl
private theorem chk4 : checkList 409 chunk4 = true := by rfl
private theorem chk5 : checkList 509 chunk5 = true := by rfl
private theorem chk6 : checkList 609 chunk6 = true := by rfl
private theorem chk7 : checkList 709 chunk7 = true := by rfl
private theorem chk8 : checkList 809 chunk8 = true := by rfl
private theorem chk9 : checkList 909 chunk9 = true := by rfl
private theorem chk10 : checkList 1009 chunk10 = true := by rfl
private theorem chk11 : checkList 1109 chunk11 = true := by rfl
private theorem chk12 : checkList 1209 chunk12 = true := by rfl
private theorem chk13 : checkList 1309 chunk13 = true := by rfl
private theorem chk14 : checkList 1409 chunk14 = true := by rfl
private theorem chk15 : checkList 1509 chunk15 = true := by rfl
private theorem chk16 : checkList 1609 chunk16 = true := by rfl
private theorem chk17 : checkList 1709 chunk17 = true := by rfl
private theorem chk18 : checkList 1809 chunk18 = true := by rfl
private theorem chk19 : checkList 1909 chunk19 = true := by rfl
private theorem chk20 : checkList 2009 chunk20 = true := by rfl
private theorem chk21 : checkList 2109 chunk21 = true := by rfl
private theorem chk22 : checkList 2209 chunk22 = true := by rfl
private theorem chk23 : checkList 2309 chunk23 = true := by rfl
private theorem chk24 : checkList 2409 chunk24 = true := by rfl
private theorem chk25 : checkList 2509 chunk25 = true := by rfl
private theorem chk26 : checkList 2609 chunk26 = true := by rfl
private theorem chk27 : checkList 2709 chunk27 = true := by rfl
private theorem chk28 : checkList 2809 chunk28 = true := by rfl
private theorem chk29 : checkList 2909 chunk29 = true := by rfl

private def allWitnesses : List ℕ := chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7 ++ (chunk8 ++ (chunk9 ++ (chunk10 ++ (chunk11 ++ (chunk12 ++ (chunk13 ++ (chunk14 ++ (chunk15 ++ (chunk16 ++ (chunk17 ++ (chunk18 ++ (chunk19 ++ (chunk20 ++ (chunk21 ++ (chunk22 ++ (chunk23 ++ (chunk24 ++ (chunk25 ++ (chunk26 ++ (chunk27 ++ (chunk28 ++ chunk29))))))))))))))))))))))))))))

private theorem allWitnesses_len : allWitnesses.length = 2992 := by
  simp only [allWitnesses, List.length_append]
  rfl

private theorem allWitnesses_ok : checkList 9 allWitnesses = true := by
  dsimp only [allWitnesses]
  rw [checkList_append, chk0, Bool.true_and]
  have hlen0 : 9 + chunk0.length = 109 := rfl
  rw [hlen0]
  rw [checkList_append, chk1, Bool.true_and]
  have hlen1 : 109 + chunk1.length = 209 := rfl
  rw [hlen1]
  rw [checkList_append, chk2, Bool.true_and]
  have hlen2 : 209 + chunk2.length = 309 := rfl
  rw [hlen2]
  rw [checkList_append, chk3, Bool.true_and]
  have hlen3 : 309 + chunk3.length = 409 := rfl
  rw [hlen3]
  rw [checkList_append, chk4, Bool.true_and]
  have hlen4 : 409 + chunk4.length = 509 := rfl
  rw [hlen4]
  rw [checkList_append, chk5, Bool.true_and]
  have hlen5 : 509 + chunk5.length = 609 := rfl
  rw [hlen5]
  rw [checkList_append, chk6, Bool.true_and]
  have hlen6 : 609 + chunk6.length = 709 := rfl
  rw [hlen6]
  rw [checkList_append, chk7, Bool.true_and]
  have hlen7 : 709 + chunk7.length = 809 := rfl
  rw [hlen7]
  rw [checkList_append, chk8, Bool.true_and]
  have hlen8 : 809 + chunk8.length = 909 := rfl
  rw [hlen8]
  rw [checkList_append, chk9, Bool.true_and]
  have hlen9 : 909 + chunk9.length = 1009 := rfl
  rw [hlen9]
  rw [checkList_append, chk10, Bool.true_and]
  have hlen10 : 1009 + chunk10.length = 1109 := rfl
  rw [hlen10]
  rw [checkList_append, chk11, Bool.true_and]
  have hlen11 : 1109 + chunk11.length = 1209 := rfl
  rw [hlen11]
  rw [checkList_append, chk12, Bool.true_and]
  have hlen12 : 1209 + chunk12.length = 1309 := rfl
  rw [hlen12]
  rw [checkList_append, chk13, Bool.true_and]
  have hlen13 : 1309 + chunk13.length = 1409 := rfl
  rw [hlen13]
  rw [checkList_append, chk14, Bool.true_and]
  have hlen14 : 1409 + chunk14.length = 1509 := rfl
  rw [hlen14]
  rw [checkList_append, chk15, Bool.true_and]
  have hlen15 : 1509 + chunk15.length = 1609 := rfl
  rw [hlen15]
  rw [checkList_append, chk16, Bool.true_and]
  have hlen16 : 1609 + chunk16.length = 1709 := rfl
  rw [hlen16]
  rw [checkList_append, chk17, Bool.true_and]
  have hlen17 : 1709 + chunk17.length = 1809 := rfl
  rw [hlen17]
  rw [checkList_append, chk18, Bool.true_and]
  have hlen18 : 1809 + chunk18.length = 1909 := rfl
  rw [hlen18]
  rw [checkList_append, chk19, Bool.true_and]
  have hlen19 : 1909 + chunk19.length = 2009 := rfl
  rw [hlen19]
  rw [checkList_append, chk20, Bool.true_and]
  have hlen20 : 2009 + chunk20.length = 2109 := rfl
  rw [hlen20]
  rw [checkList_append, chk21, Bool.true_and]
  have hlen21 : 2109 + chunk21.length = 2209 := rfl
  rw [hlen21]
  rw [checkList_append, chk22, Bool.true_and]
  have hlen22 : 2209 + chunk22.length = 2309 := rfl
  rw [hlen22]
  rw [checkList_append, chk23, Bool.true_and]
  have hlen23 : 2309 + chunk23.length = 2409 := rfl
  rw [hlen23]
  rw [checkList_append, chk24, Bool.true_and]
  have hlen24 : 2409 + chunk24.length = 2509 := rfl
  rw [hlen24]
  rw [checkList_append, chk25, Bool.true_and]
  have hlen25 : 2509 + chunk25.length = 2609 := rfl
  rw [hlen25]
  rw [checkList_append, chk26, Bool.true_and]
  have hlen26 : 2609 + chunk26.length = 2709 := rfl
  rw [hlen26]
  rw [checkList_append, chk27, Bool.true_and]
  have hlen27 : 2709 + chunk27.length = 2809 := rfl
  rw [hlen27]
  rw [checkList_append, chk28, Bool.true_and]
  have hlen28 : 2809 + chunk28.length = 2909 := rfl
  rw [hlen28]
  exact chk29

theorem OMA.solution : OMA.R_oeis_a209315_R1.H1 := by
  intro n hn1 hn2
  have hi : n - 9 < allWitnesses.length := by rw [allWitnesses_len]; omega
  have hchk : checkEntry (9 + (n - 9)) allWitnesses[n - 9] = true :=
    checkList_get allWitnesses_ok (n - 9) hi
  have h9 : 9 + (n - 9) = n := by omega
  rw [h9] at hchk
  have hp : OMA.S_oeis_a209315.P n (2 * n - 1 - allWitnesses[n - 9]) allWitnesses[n - 9] :=
    checkEntry_sound hchk
  have hsub : {t : ℕ × ℕ | OMA.S_oeis_a209315.P n t.1 t.2} ⊆
      ((Finset.range (2 * n) ×ˢ Finset.range (2 * n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    have hsum := ht.1
    omega
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a209315.P n t.1 t.2}.Finite :=
    (Finset.finite_toSet _).subset hsub
  exact (Set.ncard_pos hfin).mpr ⟨(2 * n - 1 - allWitnesses[n - 9], allWitnesses[n - 9]), hp⟩
