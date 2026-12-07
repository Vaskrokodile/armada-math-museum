import OMAReductions.R_oeis_a210480_R1

/-!
Proof of OMA.R_oeis_a210480_R1.H1: for all 3 < n <= 3000, 0 < a n.
Uses a small verified set of practical twin-prime centers and practical remainders.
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
    OMA.S_oeis_a210480.Practical m := by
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

private def isGoodCenter (p : ℕ) : Bool :=
  isPrimeFast p && isPractical (p - 1) && isPractical (p + 1)

private lemma isGoodCenter_sound {p : ℕ} (h : isGoodCenter p = true) :
    p.Prime ∧ OMA.S_oeis_a210480.Practical (p - 1) ∧ OMA.S_oeis_a210480.Practical (p + 1) := by
  simp only [isGoodCenter, Bool.and_eq_true] at h
  exact ⟨isPrimeFast_sound h.1.1, isPractical_sound h.1.2, isPractical_sound h.2⟩

private def centers : List ℕ := [3, 5, 7, 17, 19, 29, 31, 41, 89, 1483, 449, 919, 929, 1567, 197, 127, 379, 461, 701, 1409, 1481, 1999, 991, 1217, 1231, 1301, 1951, 79, 271, 881, 463, 521, 811, 727, 859, 1721, 2551, 967, 307, 1471, 2129, 2393, 2441, 1889, 199, 1289, 2549, 2729, 2753, 2861, 2969]

private theorem centers_ok : centers.all isGoodCenter = true := by
  set_option maxRecDepth 8192 in
  rfl

private def pracs : List ℕ := [8, 48, 54, 100, 264, 104, 150, 168, 196, 380, 132, 496, 224, 384, 400, 20, 108, 4, 392, 1044, 220, 408, 1316, 256, 680, 744, 1000, 1148, 1260, 1458, 28, 1144, 1428, 320, 432, 832, 364, 512, 644, 1920, 36, 1376, 66, 792, 1408, 476, 1716, 522, 12, 252, 294, 760, 968, 2024, 1880, 2176, 156, 160, 120, 1352, 1512, 112, 660, 1036, 1496, 2432, 2496, 304, 810, 972, 1240, 56, 176, 2046, 1100, 162, 288, 24, 2080, 1204, 900, 1, 308, 96, 1024, 228, 64, 462, 532, 736, 1040, 16, 280, 812, 40, 2048, 1472]

private theorem pracs_ok : pracs.all isPractical = true := by
  set_option maxRecDepth 8192 in
  rfl

private def checkEntry (n p : ℕ) : Bool :=
  p < n && centers.contains p && (isPrimeFast (n - p) || pracs.contains (n - p))

private lemma checkEntry_sound {n p : ℕ} (h : checkEntry n p = true) :
    OMA.S_oeis_a210480.P n p := by
  simp only [checkEntry, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem] at h
  obtain ⟨⟨hlt, hpc⟩, hrem⟩ := h
  have hgc : isGoodCenter p = true := List.all_eq_true.mp centers_ok p hpc
  obtain ⟨hp, hp1, hp2⟩ := isGoodCenter_sound hgc
  refine ⟨hp, hlt, hp1, hp2, ?_⟩
  rcases hrem with hpr | hpa
  · exact Or.inl (isPrimeFast_sound hpr)
  · exact Or.inr (isPractical_sound (List.all_eq_true.mp pracs_ok (n - p) hpa))

private def checkList (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkEntry n p && checkList (n + 1) ps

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

private def chunk0 : List ℕ := [3, 3, 3, 5, 3, 7, 3, 3, 5, 5, 3, 7, 3, 5, 5, 17, 3, 19, 3, 3, 5, 17, 3, 19, 5, 17, 7, 29, 3, 31, 3, 31, 5, 29, 7, 31, 3, 5, 5, 41, 3, 41, 3, 19, 5, 41, 3, 3, 5, 5, 7, 7, 3, 3, 5, 5, 7, 7, 3, 7, 3, 17, 5, 19, 7, 41, 3, 17, 5, 19, 3, 19, 3, 29, 5, 31, 7, 79, 3, 29, 5, 31, 3, 79, 5, 41, 7, 89, 3, 89, 5, 41, 7, 89, 19, 79, 3, 89, 5, 3]
private def chunk1 : List ℕ := [3, 5, 3, 7, 5, 5, 3, 7, 3, 5, 5, 7, 3, 17, 5, 19, 7, 17, 19, 19, 17, 17, 17, 79, 19, 127, 3, 31, 5, 79, 3, 127, 5, 89, 7, 7, 3, 41, 3, 89, 5, 41, 7, 127, 17, 17, 19, 19, 3, 3, 3, 5, 5, 7, 7, 3, 3, 29, 5, 31, 7, 5, 3, 17, 5, 19, 3, 3, 5, 5, 7, 127, 3, 17, 5, 79, 7, 127, 3, 79, 3, 17, 5, 19, 7, 89, 17, 41, 19, 89, 3, 19, 3, 29, 5, 197, 3, 199, 3, 7]
private def chunk2 : List ℕ := [5, 197, 7, 199, 17, 41, 17, 79, 19, 17, 3, 19, 5, 197, 7, 199, 29, 89, 29, 3, 31, 29, 3, 127, 5, 79, 3, 127, 3, 197, 5, 127, 3, 41, 5, 89, 7, 17, 3, 19, 3, 197, 5, 199, 7, 29, 17, 197, 19, 199, 3, 31, 5, 89, 7, 127, 3, 41, 5, 7, 7, 41, 3, 3, 5, 5, 7, 7, 3, 271, 3, 79, 5, 127, 7, 271, 3, 17, 5, 19, 3, 89, 3, 31, 5, 127, 7, 271, 29, 29, 17, 31, 3, 197, 5, 199, 7, 197, 19, 199]
private def chunk3 : List ℕ := [41, 41, 29, 199, 31, 307, 3, 307, 5, 89, 3, 307, 3, 197, 5, 271, 3, 17, 5, 127, 7, 271, 19, 307, 17, 197, 17, 199, 19, 29, 3, 79, 5, 17, 7, 19, 3, 89, 5, 79, 7, 89, 29, 197, 17, 199, 3, 127, 3, 89, 5, 307, 3, 197, 5, 199, 7, 307, 3, 307, 5, 197, 7, 199, 19, 5, 3, 271, 5, 307, 7, 271, 3, 89, 5, 271, 7, 379, 3, 3, 5, 5, 3, 379, 5, 5, 7, 127, 3, 197, 5, 199, 7, 17, 19, 19, 3, 17, 5, 271]
private def chunk4 : List ℕ := [3, 5, 5, 307, 7, 29, 31, 307, 3, 29, 5, 31, 7, 17, 17, 19, 19, 271, 3, 199, 3, 41, 5, 379, 7, 29, 29, 31, 31, 379, 3, 3, 3, 29, 5, 271, 7, 41, 3, 79, 5, 379, 3, 127, 5, 41, 7, 449, 3, 449, 5, 199, 7, 449, 19, 79, 3, 197, 5, 461, 3, 463, 3, 271, 5, 461, 3, 463, 5, 89, 7, 307, 19, 449, 17, 379, 17, 461, 3, 379, 5, 449, 7, 379, 31, 89, 3, 271, 5, 17, 3, 271, 5, 449, 7, 3, 79, 5, 3, 449]
private def chunk5 : List ℕ := [5, 29, 3, 127, 5, 461, 7, 463, 3, 17, 5, 461, 7, 463, 19, 127, 17, 89, 19, 521, 3, 29, 3, 31, 5, 521, 7, 307, 29, 521, 31, 271, 79, 41, 17, 17, 17, 521, 19, 31, 3, 521, 5, 379, 7, 449, 3, 29, 5, 449, 7, 79, 89, 449, 17, 127, 3, 461, 5, 463, 7, 461, 3, 463, 5, 521, 7, 307, 3, 461, 3, 521, 5, 197, 7, 199, 3, 449, 5, 199, 7, 89, 17, 521, 17, 197, 3, 199, 5, 461, 7, 463, 3, 197, 5, 449, 7, 89, 3, 379]
private def chunk6 : List ℕ := [3, 197, 5, 199, 7, 449, 3, 461, 5, 463, 7, 307, 3, 449, 5, 463, 3, 521, 3, 127, 5, 521, 7, 307, 29, 461, 17, 463, 19, 521, 3, 379, 5, 461, 7, 127, 41, 521, 29, 379, 3, 449, 3, 3, 5, 5, 3, 271, 5, 521, 7, 271, 3, 461, 5, 463, 7, 17, 3, 271, 3, 5, 5, 7, 7, 449, 17, 521, 19, 449, 31, 31, 3, 521, 5, 271, 3, 461, 5, 463, 7, 461, 3, 307, 5, 521, 7, 307, 19, 197, 3, 199, 5, 17, 7, 307, 17, 449, 19, 701]
private def chunk7 : List ℕ := [3, 701, 5, 307, 7, 701, 19, 31, 3, 449, 5, 307, 7, 521, 17, 463, 19, 701, 3, 79, 5, 461, 7, 463, 19, 727, 3, 727, 5, 89, 7, 727, 3, 701, 5, 307, 7, 521, 3, 379, 5, 521, 3, 727, 5, 701, 7, 7, 19, 449, 3, 701, 5, 463, 7, 379, 3, 17, 5, 379, 3, 5, 5, 271, 7, 89, 19, 379, 3, 29, 5, 727, 3, 521, 5, 379, 7, 727, 31, 463, 41, 521, 17, 379, 19, 29, 3, 31, 5, 727, 7, 3, 197, 5, 29, 7, 3, 701, 5, 307]
private def chunk8 : List ℕ := [7, 701, 19, 127, 89, 701, 41, 379, 3, 811, 3, 811, 5, 7, 7, 811, 461, 29, 79, 79, 3, 461, 3, 727, 5, 449, 3, 727, 3, 701, 5, 727, 7, 5, 17, 811, 17, 461, 3, 463, 5, 461, 7, 463, 19, 449, 29, 701, 29, 461, 31, 463, 3, 449, 5, 811, 3, 859, 3, 463, 5, 811, 3, 859, 5, 701, 7, 463, 19, 41, 17, 379, 17, 727, 19, 859, 3, 449, 5, 881, 3, 881, 3, 859, 5, 881, 3, 379, 5, 461, 7, 727, 19, 701, 17, 89, 17, 521, 19, 727]
private def chunk9 : List ℕ := [17, 521, 19, 859, 31, 881, 3, 811, 5, 859, 3, 811, 5, 881, 7, 811, 307, 919, 3, 727, 5, 701, 7, 919, 17, 881, 19, 929, 3, 929, 5, 881, 7, 929, 19, 919, 3, 197, 5, 811, 3, 449, 5, 727, 7, 929, 3, 727, 5, 521, 7, 919, 3, 461, 5, 859, 7, 811, 79, 859, 17, 701, 19, 919, 31, 967, 3, 967, 5, 919, 3, 967, 5, 929, 7, 811, 3, 881, 5, 929, 7, 881, 3, 967, 5, 881, 7, 727, 379, 991, 3, 991, 5, 521, 7, 991, 3, 881, 5, 3]
private def chunk10 : List ℕ := [7, 5, 29, 811, 17, 859, 19, 991, 3, 881, 5, 967, 3, 521, 5, 919, 7, 967, 3, 919, 3, 929, 5, 859, 7, 929, 17, 881, 19, 929, 3, 811, 3, 929, 5, 991, 7, 41, 3, 521, 5, 991, 7, 3, 17, 881, 17, 919, 3, 17, 3, 859, 5, 991, 7, 379, 29, 929, 29, 19, 3, 701, 3, 967, 5, 919, 7, 967, 3, 29, 5, 811, 7, 881, 17, 929, 17, 701, 19, 859, 197, 701, 17, 919, 19, 89, 3, 991, 5, 701, 3, 991, 3, 929, 5, 967, 3, 701, 5, 271]
private def chunk11 : List ℕ := [7, 881, 3, 727, 5, 701, 7, 727, 3, 89, 5, 919, 7, 967, 31, 727, 3, 461, 5, 859, 7, 929, 3, 727, 5, 449, 7, 811, 3, 89, 5, 967, 7, 881, 29, 919, 17, 991, 19, 919, 41, 881, 17, 3, 19, 929, 41, 3, 29, 929, 3, 7, 3, 929, 5, 991, 7, 17, 461, 967, 41, 17, 3, 19, 5, 197, 7, 127, 19, 29, 3, 919, 5, 29, 7, 31, 17, 929, 19, 919, 3, 929, 5, 991, 7, 41, 3, 811, 5, 929, 7, 811, 3, 701, 5, 199, 7, 521, 31, 811]
private def chunk12 : List ℕ := [3, 461, 5, 463, 7, 449, 17, 811, 19, 701, 127, 991, 3, 929, 5, 1217, 3, 1217, 5, 727, 7, 1217, 3, 79, 5, 1217, 7, 967, 3, 1231, 3, 1231, 5, 1217, 7, 1231, 3, 197, 5, 859, 7, 1217, 17, 991, 17, 929, 19, 1231, 3, 1217, 5, 991, 7, 17, 29, 859, 29, 881, 3, 3, 5, 1217, 7, 859, 19, 29, 41, 1217, 41, 881, 307, 127, 17, 17, 19, 1231, 3, 881, 3, 919, 5, 1231, 3, 967, 5, 881, 7, 1289, 3, 1289, 3, 463, 5, 1289, 7, 919, 3, 41, 5, 1301]
private def chunk13 : List ℕ := [3, 1301, 3, 811, 5, 1301, 3, 919, 5, 929, 7, 271, 19, 1217, 17, 919, 17, 1217, 3, 7, 3, 1217, 5, 919, 7, 929, 3, 1231, 5, 17, 7, 1231, 17, 1289, 17, 1231, 19, 197, 41, 1289, 17, 29, 19, 967, 29, 1301, 29, 967, 31, 521, 701, 1301, 29, 41, 31, 967, 41, 929, 41, 1231, 3, 1301, 5, 1217, 7, 17, 3, 991, 5, 1217, 7, 991, 3, 881, 5, 379, 7, 1231, 79, 991, 3, 1217, 5, 127, 7, 1289, 17, 991, 19, 1289, 271, 79, 29, 1289, 17, 1231, 19, 1301, 3, 881]
private def chunk14 : List ℕ := [5, 1301, 7, 727, 41, 1301, 29, 1409, 3, 1217, 5, 919, 7, 1409, 19, 271, 197, 1289, 41, 379, 127, 929, 3, 1231, 5, 1409, 3, 3, 3, 1301, 5, 7, 3, 1217, 5, 1289, 7, 1217, 3, 127, 5, 701, 7, 19, 19, 449, 3, 1301, 5, 991, 3, 1231, 3, 1409, 5, 199, 7, 461, 3, 1409, 5, 7, 7, 991, 17, 1301, 17, 727, 19, 1471, 3, 1471, 5, 19, 7, 1471, 29, 1217, 29, 1481, 3, 1483, 3, 991, 5, 1481, 3, 1483, 3, 449, 5, 1231, 3, 1301, 5, 41, 7, 1481, 3, 1483]
private def chunk15 : List ℕ := [5, 461, 7, 463, 19, 1409, 17, 1483, 19, 1409, 3, 199, 5, 1409, 7, 1471, 31, 1301, 29, 379, 31, 1471, 3, 379, 5, 1481, 7, 1483, 79, 701, 3, 1481, 5, 1483, 7, 859, 17, 1409, 19, 31, 307, 1289, 3, 89, 5, 1483, 7, 1231, 3, 1289, 5, 811, 3, 1301, 5, 1409, 7, 881, 3, 919, 5, 1301, 7, 307, 19, 1567, 3, 1471, 5, 929, 3, 1567, 5, 1409, 7, 1471, 31, 1481, 3, 1483, 5, 1481, 3, 1483, 5, 1481, 7, 1483, 271, 449, 41, 1567, 17, 1217, 19, 919, 3, 1217, 5, 1471]
private def chunk16 : List ℕ := [3, 1409, 5, 463, 7, 1217, 3, 1231, 3, 1481, 5, 1567, 3, 1217, 5, 859, 7, 1567, 3, 1231, 3, 1217, 5, 199, 7, 1409, 3, 1481, 5, 1483, 7, 991, 17, 1481, 17, 1471, 3, 881, 5, 811, 7, 1483, 19, 967, 29, 1481, 29, 1483, 31, 1289, 17, 197, 19, 199, 31, 307, 3, 1409, 5, 919, 7, 1409, 3, 1567, 5, 1289, 3, 1567, 3, 1409, 5, 1567, 7, 1481, 41, 1483, 17, 1301, 19, 307, 17, 1301, 17, 1567, 19, 1289, 89, 1471, 29, 1301, 31, 1471, 3, 1289, 5, 1567, 3, 1301, 3, 1483]
private def chunk17 : List ℕ := [5, 1481, 7, 1483, 41, 1301, 17, 967, 3, 1217, 5, 307, 7, 1567, 19, 3, 197, 461, 29, 1721, 3, 1721, 3, 1231, 5, 1721, 7, 379, 449, 1301, 41, 1471, 3, 1481, 5, 1483, 7, 1721, 19, 1231, 3, 1481, 5, 1483, 7, 1721, 3, 919, 5, 1231, 7, 379, 3, 1721, 5, 967, 7, 929, 3, 1567, 5, 449, 7, 271, 197, 1721, 17, 727, 19, 1409, 41, 1721, 17, 461, 19, 463, 3, 521, 5, 991, 7, 1289, 3, 1567, 5, 1409, 3, 1567, 3, 1409, 5, 79, 7, 1301, 89, 967, 17, 1409, 19, 1483]
private def chunk18 : List ℕ := [3, 89, 5, 379, 7, 1409, 89, 811, 29, 1301, 3, 463, 5, 1409, 7, 1567, 19, 1721, 89, 1567, 41, 1721, 3, 859, 5, 1721, 7, 1567, 31, 1721, 3, 1471, 5, 521, 7, 463, 17, 1409, 19, 127, 463, 701, 1289, 1483, 17, 701, 3, 1471, 5, 1721, 7, 1471, 79, 449, 449, 859, 29, 1481, 31, 1483, 3, 1481, 5, 1483, 7, 461, 3, 1721, 5, 1481, 3, 1483, 3, 449, 5, 1471, 3, 1481, 3, 1483, 5, 1409, 7, 1567, 17, 1721, 17, 1889, 3, 1889, 5, 859, 7, 1889, 19, 19, 29, 1889, 29, 859]
private def chunk19 : List ℕ := [3, 1409, 5, 449, 7, 1889, 3, 1231, 5, 1481, 7, 1483, 3, 1721, 5, 919, 7, 463, 199, 3, 17, 881, 19, 7, 127, 929, 17, 1567, 19, 1289, 3, 967, 3, 1889, 5, 19, 7, 1721, 29, 1889, 31, 1721, 79, 1567, 17, 521, 17, 1567, 3, 1951, 3, 1951, 5, 1481, 7, 1951, 29, 1217, 29, 919, 31, 929, 17, 1471, 17, 1289, 19, 1951, 41, 929, 41, 1567, 3, 1481, 5, 1483, 7, 1301, 3, 1471, 5, 1721, 7, 727, 127, 1889, 3, 991, 5, 1889, 7, 1483, 3, 1889, 5, 1951, 3, 1999, 3, 1999]
private def chunk20 : List ℕ := [5, 1951, 3, 1999, 5, 89, 7, 967, 19, 1481, 3, 1721, 5, 701, 7, 1999, 3, 1889, 5, 1231, 7, 881, 29, 1999, 17, 881, 3, 7, 3, 1289, 5, 991, 7, 1301, 41, 1889, 29, 1721, 3, 727, 5, 1301, 7, 1999, 19, 1217, 449, 1951, 41, 1999, 271, 1951, 3, 1889, 5, 1951, 7, 1301, 89, 1567, 197, 1999, 3, 919, 5, 1409, 7, 811, 3, 929, 5, 29, 7, 929, 79, 1567, 17, 1289, 19, 1951, 3, 1889, 3, 41, 5, 1409, 3, 991, 3, 1301, 5, 379, 7, 17, 17, 1999, 17, 1951, 3, 1999]
private def chunk21 : List ℕ := [5, 1721, 7, 1999, 19, 1889, 29, 967, 29, 1889, 3, 967, 3, 197, 5, 1951, 7, 1721, 41, 919, 41, 1481, 127, 811, 17, 1721, 17, 2129, 3, 2129, 3, 991, 5, 2129, 7, 991, 3, 881, 5, 1483, 3, 1889, 3, 1951, 5, 1999, 7, 1471, 41, 1889, 17, 727, 3, 2129, 5, 701, 7, 1481, 19, 1483, 3, 2129, 5, 1999, 7, 1409, 17, 1951, 19, 127, 31, 1951, 89, 2129, 17, 919, 19, 5, 3, 2129, 5, 727, 7, 811, 89, 929, 29, 271, 31, 17, 41, 1999, 17, 881, 19, 1231, 89, 1409, 41, 1951]
private def chunk22 : List ℕ := [271, 29, 3, 1951, 5, 1889, 3, 1567, 5, 701, 7, 1951, 3, 1721, 5, 1999, 7, 197, 19, 1999, 3, 1481, 5, 1483, 7, 2129, 17, 1231, 19, 2129, 31, 919, 29, 2129, 17, 811, 3, 1409, 3, 1721, 5, 929, 3, 1567, 5, 2129, 7, 991, 31, 1889, 3, 1999, 5, 881, 7, 379, 17, 2129, 19, 1999, 127, 89, 29, 859, 17, 1889, 3, 1951, 3, 1889, 5, 1231, 3, 197, 5, 2129, 7, 1889, 31, 967, 3, 2129, 5, 859, 7, 1889, 3, 1481, 5, 1999, 7, 919, 3, 2129, 5, 379, 3, 1301, 5, 1471]
private def chunk23 : List ℕ := [7, 929, 19, 991, 41, 881, 17, 1567, 3, 1481, 3, 1483, 5, 859, 7, 1999, 449, 1889, 29, 811, 31, 2129, 17, 919, 17, 449, 19, 1951, 89, 1289, 41, 1951, 3, 929, 5, 881, 7, 461, 3, 1951, 3, 1301, 5, 919, 7, 2129, 3, 1951, 5, 2129, 3, 859, 5, 929, 7, 1951, 3, 1217, 5, 1999, 7, 1217, 19, 991, 17, 449, 19, 859, 31, 197, 3, 1231, 5, 919, 7, 1999, 3, 461, 5, 1999, 3, 1889, 3, 929, 5, 1289, 7, 1999, 3, 2129, 5, 2393, 3, 2393, 5, 1999, 7, 2393, 3, 379]
private def chunk24 : List ℕ := [5, 2393, 7, 1999, 19, 1409, 17, 1889, 19, 2393, 3, 919, 5, 701, 7, 991, 3, 2393, 5, 2129, 7, 967, 3, 1951, 5, 2393, 7, 1999, 271, 1289, 17, 3, 19, 1289, 127, 1471, 3, 2393, 5, 2441, 3, 2441, 5, 2393, 7, 2441, 3, 1483, 5, 1409, 7, 1483, 19, 1217, 17, 2393, 19, 2441, 3, 1951, 5, 1721, 7, 1567, 31, 2441, 3, 1471, 5, 1951, 7, 1999, 3, 1217, 5, 967, 3, 1481, 5, 1483, 7, 461, 19, 463, 29, 2441, 17, 1231, 19, 2393, 17, 2441, 19, 2393, 31, 3, 41, 2393, 29, 991]
private def chunk25 : List ℕ := [31, 2393, 3, 2441, 5, 2129, 7, 1999, 89, 2129, 41, 1471, 79, 1481, 41, 1483, 17, 2129, 19, 1483, 3, 2393, 5, 1483, 7, 2129, 89, 1721, 29, 1217, 3, 1567, 5, 2129, 7, 1567, 19, 2441, 3, 2393, 5, 2441, 3, 1231, 5, 2441, 7, 2549, 3, 2551, 3, 2551, 5, 2549, 7, 2551, 3, 2393, 5, 2551, 7, 2549, 17, 1567, 17, 2549, 19, 2551, 29, 2441, 17, 859, 19, 2549, 29, 2551, 29, 701, 3, 1231, 5, 2549, 7, 2551, 31, 2393, 41, 2441, 41, 1217, 3, 1951, 3, 2549, 5, 2551, 7, 2441, 449, 2549]
private def chunk26 : List ℕ := [127, 2551, 463, 1231, 17, 2441, 17, 1567, 3, 2393, 5, 1471, 7, 2393, 79, 1471, 3, 701, 5, 127, 3, 2129, 5, 1483, 7, 1481, 79, 1951, 41, 1889, 17, 919, 3, 2441, 5, 1231, 7, 2129, 271, 1999, 197, 1217, 29, 727, 31, 2549, 3, 2551, 5, 2549, 7, 2551, 197, 2393, 41, 2551, 3, 2441, 3, 2551, 5, 2441, 3, 1567, 5, 1409, 7, 2551, 79, 2393, 3, 1217, 5, 1301, 7, 1999, 3, 2549, 5, 2551, 7, 1481, 3, 2393, 5, 1231, 3, 811, 3, 2441, 5, 1951, 3, 2441, 5, 2549, 7, 2551, 3, 271]
private def chunk27 : List ℕ := [5, 2441, 7, 991, 19, 1301, 3, 1567, 5, 2393, 3, 1567, 3, 2549, 5, 2551, 7, 1721, 3, 1483, 5, 1409, 7, 1231, 17, 1301, 17, 2729, 3, 2729, 3, 2441, 5, 2729, 7, 859, 29, 1481, 29, 1999, 3, 2549, 5, 2551, 7, 2729, 19, 727, 3, 2729, 5, 2753, 3, 2753, 5, 1301, 7, 2753, 31, 1951, 521, 1721, 17, 271, 19, 2549, 3, 2551, 5, 2393, 7, 2551, 89, 2729, 29, 859, 3, 2753, 5, 2729, 7, 2393, 19, 1471, 89, 2753, 41, 1999, 3, 2393, 3, 2729, 5, 1481, 7, 1483, 3, 2753, 5, 2551]
private def chunk28 : List ℕ := [3, 2549, 3, 2753, 5, 2129, 7, 379, 461, 2549, 17, 2551, 19, 1409, 17, 2753, 17, 2441, 3, 1471, 5, 2441, 7, 1567, 31, 2729, 29, 1999, 29, 2729, 31, 811, 3, 2729, 5, 919, 3, 2441, 5, 2549, 7, 2551, 3, 1471, 5, 2441, 7, 1951, 19, 2753, 3, 2551, 5, 2753, 7, 1483, 3, 2729, 5, 2861, 3, 2861, 5, 1409, 7, 2861, 19, 2551, 29, 2129, 17, 379, 19, 701, 17, 2729, 19, 2861, 3, 1567, 5, 2753, 7, 967, 31, 2393, 3, 1483, 5, 461, 7, 463, 17, 2729, 19, 1471, 3, 2861, 5, 2753]
private def chunk29 : List ℕ := [7, 2393, 3, 859, 5, 2861, 7, 1483, 3, 2549, 5, 2861, 7, 2441, 31, 1951, 3, 2753, 5, 1951, 7, 2729, 17, 2861, 19, 2549, 3, 2551, 5, 2549, 7, 2551, 19, 2441, 29, 1481, 31, 2549, 3, 2551, 5, 449, 7, 1231, 31, 2753, 41, 2551, 199, 2729, 271, 1483, 3, 2549, 5, 2551, 3, 2861, 5, 2441, 7, 2861, 3, 1999, 5, 2861, 7, 2969, 3, 2969, 3, 1567, 5, 2969, 7, 1483, 17, 1721, 19, 2551, 31, 2729, 17, 811, 17, 2969, 19, 967, 29, 2729, 31, 1951, 79, 2969, 29, 1999, 29]

private theorem chk0 : checkList 4 chunk0 = true := by rfl
private theorem chk1 : checkList 104 chunk1 = true := by rfl
private theorem chk2 : checkList 204 chunk2 = true := by rfl
private theorem chk3 : checkList 304 chunk3 = true := by rfl
private theorem chk4 : checkList 404 chunk4 = true := by rfl
private theorem chk5 : checkList 504 chunk5 = true := by rfl
private theorem chk6 : checkList 604 chunk6 = true := by rfl
private theorem chk7 : checkList 704 chunk7 = true := by rfl
private theorem chk8 : checkList 804 chunk8 = true := by rfl
private theorem chk9 : checkList 904 chunk9 = true := by rfl
private theorem chk10 : checkList 1004 chunk10 = true := by rfl
private theorem chk11 : checkList 1104 chunk11 = true := by rfl
private theorem chk12 : checkList 1204 chunk12 = true := by rfl
private theorem chk13 : checkList 1304 chunk13 = true := by rfl
private theorem chk14 : checkList 1404 chunk14 = true := by rfl
private theorem chk15 : checkList 1504 chunk15 = true := by rfl
private theorem chk16 : checkList 1604 chunk16 = true := by rfl
private theorem chk17 : checkList 1704 chunk17 = true := by rfl
private theorem chk18 : checkList 1804 chunk18 = true := by rfl
private theorem chk19 : checkList 1904 chunk19 = true := by rfl
private theorem chk20 : checkList 2004 chunk20 = true := by rfl
private theorem chk21 : checkList 2104 chunk21 = true := by rfl
private theorem chk22 : checkList 2204 chunk22 = true := by rfl
private theorem chk23 : checkList 2304 chunk23 = true := by rfl
private theorem chk24 : checkList 2404 chunk24 = true := by rfl
private theorem chk25 : checkList 2504 chunk25 = true := by rfl
private theorem chk26 : checkList 2604 chunk26 = true := by rfl
private theorem chk27 : checkList 2704 chunk27 = true := by rfl
private theorem chk28 : checkList 2804 chunk28 = true := by rfl
private theorem chk29 : checkList 2904 chunk29 = true := by rfl

private def allWitnesses : List ℕ := chunk0 ++ (chunk1 ++ (chunk2 ++ (chunk3 ++ (chunk4 ++ (chunk5 ++ (chunk6 ++ (chunk7 ++ (chunk8 ++ (chunk9 ++ (chunk10 ++ (chunk11 ++ (chunk12 ++ (chunk13 ++ (chunk14 ++ (chunk15 ++ (chunk16 ++ (chunk17 ++ (chunk18 ++ (chunk19 ++ (chunk20 ++ (chunk21 ++ (chunk22 ++ (chunk23 ++ (chunk24 ++ (chunk25 ++ (chunk26 ++ (chunk27 ++ (chunk28 ++ (chunk29)))))))))))))))))))))))))))))

private theorem allWitnesses_len : allWitnesses.length = 2997 := by
  simp only [allWitnesses, List.length_append]
  rfl

private theorem allWitnesses_ok : checkList 4 allWitnesses = true := by
  dsimp only [allWitnesses]
  rw [checkList_append, chk0, Bool.true_and]
  have hlen0 : 4 + chunk0.length = 104 := rfl
  rw [hlen0]
  rw [checkList_append, chk1, Bool.true_and]
  have hlen1 : 104 + chunk1.length = 204 := rfl
  rw [hlen1]
  rw [checkList_append, chk2, Bool.true_and]
  have hlen2 : 204 + chunk2.length = 304 := rfl
  rw [hlen2]
  rw [checkList_append, chk3, Bool.true_and]
  have hlen3 : 304 + chunk3.length = 404 := rfl
  rw [hlen3]
  rw [checkList_append, chk4, Bool.true_and]
  have hlen4 : 404 + chunk4.length = 504 := rfl
  rw [hlen4]
  rw [checkList_append, chk5, Bool.true_and]
  have hlen5 : 504 + chunk5.length = 604 := rfl
  rw [hlen5]
  rw [checkList_append, chk6, Bool.true_and]
  have hlen6 : 604 + chunk6.length = 704 := rfl
  rw [hlen6]
  rw [checkList_append, chk7, Bool.true_and]
  have hlen7 : 704 + chunk7.length = 804 := rfl
  rw [hlen7]
  rw [checkList_append, chk8, Bool.true_and]
  have hlen8 : 804 + chunk8.length = 904 := rfl
  rw [hlen8]
  rw [checkList_append, chk9, Bool.true_and]
  have hlen9 : 904 + chunk9.length = 1004 := rfl
  rw [hlen9]
  rw [checkList_append, chk10, Bool.true_and]
  have hlen10 : 1004 + chunk10.length = 1104 := rfl
  rw [hlen10]
  rw [checkList_append, chk11, Bool.true_and]
  have hlen11 : 1104 + chunk11.length = 1204 := rfl
  rw [hlen11]
  rw [checkList_append, chk12, Bool.true_and]
  have hlen12 : 1204 + chunk12.length = 1304 := rfl
  rw [hlen12]
  rw [checkList_append, chk13, Bool.true_and]
  have hlen13 : 1304 + chunk13.length = 1404 := rfl
  rw [hlen13]
  rw [checkList_append, chk14, Bool.true_and]
  have hlen14 : 1404 + chunk14.length = 1504 := rfl
  rw [hlen14]
  rw [checkList_append, chk15, Bool.true_and]
  have hlen15 : 1504 + chunk15.length = 1604 := rfl
  rw [hlen15]
  rw [checkList_append, chk16, Bool.true_and]
  have hlen16 : 1604 + chunk16.length = 1704 := rfl
  rw [hlen16]
  rw [checkList_append, chk17, Bool.true_and]
  have hlen17 : 1704 + chunk17.length = 1804 := rfl
  rw [hlen17]
  rw [checkList_append, chk18, Bool.true_and]
  have hlen18 : 1804 + chunk18.length = 1904 := rfl
  rw [hlen18]
  rw [checkList_append, chk19, Bool.true_and]
  have hlen19 : 1904 + chunk19.length = 2004 := rfl
  rw [hlen19]
  rw [checkList_append, chk20, Bool.true_and]
  have hlen20 : 2004 + chunk20.length = 2104 := rfl
  rw [hlen20]
  rw [checkList_append, chk21, Bool.true_and]
  have hlen21 : 2104 + chunk21.length = 2204 := rfl
  rw [hlen21]
  rw [checkList_append, chk22, Bool.true_and]
  have hlen22 : 2204 + chunk22.length = 2304 := rfl
  rw [hlen22]
  rw [checkList_append, chk23, Bool.true_and]
  have hlen23 : 2304 + chunk23.length = 2404 := rfl
  rw [hlen23]
  rw [checkList_append, chk24, Bool.true_and]
  have hlen24 : 2404 + chunk24.length = 2504 := rfl
  rw [hlen24]
  rw [checkList_append, chk25, Bool.true_and]
  have hlen25 : 2504 + chunk25.length = 2604 := rfl
  rw [hlen25]
  rw [checkList_append, chk26, Bool.true_and]
  have hlen26 : 2604 + chunk26.length = 2704 := rfl
  rw [hlen26]
  rw [checkList_append, chk27, Bool.true_and]
  have hlen27 : 2704 + chunk27.length = 2804 := rfl
  rw [hlen27]
  rw [checkList_append, chk28, Bool.true_and]
  have hlen28 : 2804 + chunk28.length = 2904 := rfl
  rw [hlen28]
  exact chk29

theorem OMA.solution : OMA.R_oeis_a210480_R1.H1 := by
  intro n hn1 hn2
  have hi : n - 4 < allWitnesses.length := by rw [allWitnesses_len]; omega
  have hchk : checkEntry (4 + (n - 4)) allWitnesses[n - 4] = true :=
    checkList_get allWitnesses_ok (n - 4) hi
  have h4 : 4 + (n - 4) = n := by omega
  rw [h4] at hchk
  have hp : OMA.S_oeis_a210480.P n allWitnesses[n - 4] := checkEntry_sound hchk
  have hsub : {t : ℕ | OMA.S_oeis_a210480.P n t} ⊆ (Finset.range n : Set ℕ) := by
    intro t ht
    simp only [Finset.mem_coe, Finset.mem_range]
    exact ht.2.1
  have hfin : {t : ℕ | OMA.S_oeis_a210480.P n t}.Finite :=
    (Finset.finite_toSet (Finset.range n)).subset hsub
  exact (Set.ncard_pos hfin).mpr ⟨allWitnesses[n - 4], hp⟩
