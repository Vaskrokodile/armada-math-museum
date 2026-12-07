import OMAReductions.R_oeis_a236569_R1

private def hasDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivFrom n (d + 2) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else if n == 3 then true
  else if n % 3 == 0 then false
  else if n == 5 then true
  else if n % 5 == 0 then false
  else !(hasDivFrom n 7 63)

private theorem hasDivFrom_sound (n d fuel : ℕ) (hd : 1 < d)
    (h : hasDivFrom n d fuel = true) : ¬ Nat.Prime n := by
  induction fuel generalizing d with
  | zero => simp [hasDivFrom] at h
  | succ fuel ih =>
    simp only [hasDivFrom] at h
    split_ifs at h with h1 h2
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      intro hp
      rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl
      · omega
      · nlinarith
    · exact ih (d + 2) (by omega) h

private theorem hasDivFrom_complete (n d fuel : ℕ) (hd_odd : d % 2 = 1)
    (h : hasDivFrom n d fuel = false) :
    ∀ k, k % 2 = 1 → d ≤ k → k < d + 2 * fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k _ hdk hlt; omega
  | succ fuel ih =>
    intro k hk_odd hdk hlt hkk hdvd
    simp only [hasDivFrom] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hnd : ¬ (d ∣ n) := fun hdvd_d => by
        have hm : n % d = 0 := Nat.mod_eq_zero_of_dvd hdvd_d
        simp [hm] at h2
      have hkd : k ≠ d := by
        rintro rfl
        exact hnd hdvd
      exact ih (d + 2) (by omega) h k hk_odd (by omega) (by omega) hkk hdvd

private theorem isPrimeBool_sound (n : ℕ) (hn : n ≤ 13725) (h : isPrimeBool n = true) :
    Nat.Prime n := by
  by_contra hnp
  simp only [isPrimeBool] at h
  split_ifs at h with h2lt h2eq h2d h3eq h3d h5eq h5d
  · exact hnp (by rw [beq_iff_eq.mp h2eq]; exact Nat.prime_two)
  · exact hnp (by rw [beq_iff_eq.mp h3eq]; exact Nat.prime_three)
  · exact hnp (by rw [beq_iff_eq.mp h5eq]; norm_num)
  · have hfalse : hasDivFrom n 7 63 = false := by simpa using h
    set k := n.minFac
    have hk_prime : Nat.Prime k := Nat.minFac_prime (by omega)
    have hk_dvd : k ∣ n := Nat.minFac_dvd n
    have hk_sq : k * k ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
    have hk2 : k ≠ 2 := by
      rintro hk; rw [hk] at hk_dvd; exact h2d (by simp [Nat.mod_eq_zero_of_dvd hk_dvd])
    have hk3 : k ≠ 3 := by
      rintro hk; rw [hk] at hk_dvd; exact h3d (by simp [Nat.mod_eq_zero_of_dvd hk_dvd])
    have hk5 : k ≠ 5 := by
      rintro hk; rw [hk] at hk_dvd; exact h5d (by simp [Nat.mod_eq_zero_of_dvd hk_dvd])
    have hk_odd : k % 2 = 1 := by
      by_contra hmod
      have h2dvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hk_prime.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2
      · omega
      · exact hk2 h2.symm
    have hk_ge7 : 7 ≤ k := by have := hk_prime.two_le; omega
    have hk_lt : k < 7 + 2 * 63 := by nlinarith
    exact hasDivFrom_complete n 7 63 rfl hfalse k hk_odd hk_ge7 hk_lt hk_sq hk_dvd

private theorem isPrimeBool_complete (n : ℕ) (hp : Nat.Prime n) : isPrimeBool n = true := by
  simp only [isPrimeBool]
  split_ifs with h2lt h2eq h2d h3eq h3d h5eq h5d
  · have := hp.two_le; omega
  · rfl
  · exfalso; have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2d)
    have hne : n ≠ 2 := by simpa [beq_iff_eq] using h2eq
    rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | h2 <;> omega
  · rfl
  · exfalso; have h3dvd : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h3d)
    have hne : n ≠ 3 := by simpa [beq_iff_eq] using h3eq
    rcases hp.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3 <;> omega
  · rfl
  · exfalso; have h5dvd : 5 ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h5d)
    have hne : n ≠ 5 := by simpa [beq_iff_eq] using h5eq
    rcases hp.eq_one_or_self_of_dvd 5 h5dvd with h1 | h5 <;> omega
  · by_contra hf
    have ht : hasDivFrom n 7 63 = true := by simpa using hf
    exact hasDivFrom_sound n 7 63 (by omega) ht hp

private theorem isPrimeBool_iff (n : ℕ) (hn : n ≤ 13725) : isPrimeBool n = true ↔ Nat.Prime n :=
  ⟨isPrimeBool_sound n hn, isPrimeBool_complete n⟩

private def countPrimesPow2 (lo : ℕ) : ℕ → ℕ
  | 0 => if isPrimeBool lo then 1 else 0
  | k + 1 => countPrimesPow2 lo k + countPrimesPow2 (lo + 2 ^ k) k

private theorem count_pow2 (lo k : ℕ) (hbound : lo + 2 ^ k ≤ 13725) :
    Nat.count Nat.Prime (lo + 2 ^ k) = Nat.count Nat.Prime lo + countPrimesPow2 lo k := by
  induction k generalizing lo with
  | zero =>
    simp only [pow_zero, countPrimesPow2, Nat.count_succ]
    have hiff : isPrimeBool lo = true ↔ Nat.Prime lo := isPrimeBool_iff lo (by omega)
    by_cases hp : Nat.Prime lo
    · have hb : isPrimeBool lo = true := hiff.mpr hp
      simp [hp, hb]
    · have hb : isPrimeBool lo = false := Bool.eq_false_iff.mpr (mt hiff.mp hp)
      simp [hp, hb]
  | succ k ih =>
    have h1 : lo + 2 ^ k ≤ 13725 := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : (lo + 2 ^ k) + 2 ^ k ≤ 13725 := by
      have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
    have heq : lo + 2 ^ (k + 1) = (lo + 2 ^ k) + 2 ^ k := by ring
    rw [heq, ih (lo + 2 ^ k) h2, ih lo h1, countPrimesPow2, Nat.add_assoc]

private def advancePos (lo : ℕ) : List ℕ → ℕ
  | [] => lo
  | k :: ks => advancePos (lo + 2 ^ k) ks

private def countBlocks (lo : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => countPrimesPow2 lo k + countBlocks (lo + 2 ^ k) ks

private theorem le_advancePos (lo : ℕ) (ks : List ℕ) : lo ≤ advancePos lo ks := by
  induction ks generalizing lo with
  | nil => exact le_refl lo
  | cons k ks ih => exact le_trans (Nat.le_add_right lo (2 ^ k)) (ih (lo + 2 ^ k))

private theorem count_advance (lo : ℕ) (ks : List ℕ) (hbound : advancePos lo ks ≤ 13725) :
    Nat.count Nat.Prime (advancePos lo ks) = Nat.count Nat.Prime lo + countBlocks lo ks := by
  induction ks generalizing lo with
  | nil => simp [advancePos, countBlocks]
  | cons k ks ih =>
    simp only [advancePos, countBlocks]
    have h1 : lo + 2 ^ k ≤ advancePos (lo + 2 ^ k) ks := le_advancePos (lo + 2 ^ k) ks
    have h2 : lo + 2 ^ k ≤ 13725 := le_trans h1 hbound
    rw [ih (lo + 2 ^ k) hbound, count_pow2 lo k h2, Nat.add_assoc]

private def checkWitnessesTo (pos cnt endPos endCnt : ℕ) : List (List ℕ × ℕ × ℕ) → Bool
  | [] => (pos == endPos) && (cnt == endCnt)
  | (ks, q, p) :: rest =>
    (advancePos pos ks == q) &&
    (cnt + countBlocks pos ks == p + 1) &&
    isPrimeBool p &&
    isPrimeBool q &&
    isPrimeBool (q + 2) &&
    (p ≤ 13725) &&
    (q + 2 ≤ 13725) &&
    checkWitnessesTo q (p + 1) endPos endCnt rest

private theorem checkWitnessesTo_sound (pos cnt endPos endCnt : ℕ)
    (ws : List (List ℕ × ℕ × ℕ))
    (hcnt : Nat.count Nat.Prime pos = cnt)
    (hchk : checkWitnessesTo pos cnt endPos endCnt ws = true) :
    Nat.count Nat.Prime endPos = endCnt ∧
      (∀ ks q p, (ks, q, p) ∈ ws → OMA.S_oeis_a236569.InA236568 p) := by
  induction ws generalizing pos cnt with
  | nil =>
    simp only [checkWitnessesTo, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨hcnt, fun _ _ _ hmem => by cases hmem⟩
  | cons head rest ih =>
    rcases head with ⟨ks, q, p⟩
    simp only [checkWitnessesTo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hadv, hblk⟩, hp_b⟩, hq_b⟩, hq2_b⟩, hp_le⟩, hq_le⟩, hrest⟩
    have hq_bound : advancePos pos ks ≤ 13725 := by omega
    have hcnt_q : Nat.count Nat.Prime q = p + 1 := by
      rw [← hadv, count_advance pos ks hq_bound, hcnt, hblk]
    have hp_prime : Nat.Prime p := isPrimeBool_sound p hp_le hp_b
    have hq_prime : Nat.Prime q := isPrimeBool_sound q (by omega) hq_b
    have hq2_prime : Nat.Prime (q + 2) := isPrimeBool_sound (q + 2) hq_le hq2_b
    have hnth : Nat.nth Nat.Prime (p + 1) = q := by
      rw [← hcnt_q]
      exact Nat.nth_count hq_prime
    have hin : OMA.S_oeis_a236569.InA236568 p := ⟨hp_prime, by rw [hnth]; exact hq2_prime⟩
    rcases ih q (p + 1) hcnt_q hrest with ⟨hend, htail_in⟩
    refine ⟨hend, fun ks' q' p' hmem => ?_⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact hin
    · exact htail_in ks' q' p' htail

private def wGroup0 : List (List ℕ × ℕ × ℕ) := [
  ([0, 1, 3], 11, 3),
  ([1, 2], 17, 5),
  ([3, 4], 41, 11),
  ([5, 6], 137, 31),
  ([1, 2, 4, 5], 191, 41),
  ([1, 2], 197, 43),
  ([1, 2, 3, 4], 227, 47),
  ([3, 4, 5, 6], 347, 67),
  ([3, 6], 419, 79),
  ([2, 4, 5, 7], 599, 107),
  ([1, 2, 4, 5, 6, 9], 1229, 199),
  ([1, 2, 6, 7], 1427, 223),
  ([2, 4, 5, 7], 1607, 251),
  ([1, 3, 4, 6], 1697, 263),
  ([7, 8], 2081, 311),
  ([1, 2], 2087, 313)
]
private theorem wGroup0_ok : checkWitnessesTo 0 0 2087 314 wGroup0 = true := by rfl
private theorem wGroup0_res : Nat.count Nat.Prime 2087 = 314 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup0 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 0 0 2087 314 wGroup0 (Nat.count_zero Nat.Prime) wGroup0_ok

private def wGroup1 : List (List ℕ × ℕ × ℕ) := [
  ([2, 3, 4, 5, 7, 10], 3299, 461),
  ([1, 2, 3, 4], 3329, 467),
  ([2, 3, 4, 5, 6, 7], 3581, 499),
  ([3, 7, 9], 4229, 577),
  ([6, 7], 4421, 599)
]
private theorem wGroup1_ok : checkWitnessesTo 2087 314 4421 600 wGroup1 = true := by rfl
private theorem wGroup1_res : Nat.count Nat.Prime 4421 = 600 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup1 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 2087 314 4421 600 wGroup1 wGroup0_res.1 wGroup1_ok

private def wGroup2 : List (List ℕ × ℕ × ℕ) := [
  ([1, 3, 6, 10], 5519, 727),
  ([1, 3, 7], 5657, 743)
]
private theorem wGroup2_ok : checkWitnessesTo 4421 600 5657 744 wGroup2 = true := by rfl
private theorem wGroup2_res : Nat.count Nat.Prime 5657 = 744 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup2 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 4421 600 5657 744 wGroup2 wGroup1_res.1 wGroup2_ok

private def wGroup3 : List (List ℕ × ℕ × ℕ) := [
  ([1, 4, 9, 10], 7211, 919)
]
private theorem wGroup3_ok : checkWitnessesTo 5657 744 7211 920 wGroup3 = true := by rfl
private theorem wGroup3_res : Nat.count Nat.Prime 7211 = 920 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup3 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 5657 744 7211 920 wGroup3 wGroup2_res.1 wGroup3_ok

private def wGroup4 : List (List ℕ × ℕ × ℕ) := [
  ([3, 4, 5, 6, 9, 12], 11939, 1429)
]
private theorem wGroup4_ok : checkWitnessesTo 7211 920 11939 1430 wGroup4 = true := by rfl
private theorem wGroup4_res : Nat.count Nat.Prime 11939 = 1430 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup4 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 7211 920 11939 1430 wGroup4 wGroup3_res.1 wGroup4_ok

private def wGroup5 : List (List ℕ × ℕ × ℕ) := [
  ([3, 5, 7], 12107, 1447),
  ([1, 2, 3, 6, 9, 10], 13721, 1621)
]
private theorem wGroup5_ok : checkWitnessesTo 11939 1430 13721 1622 wGroup5 = true := by rfl
private theorem wGroup5_res : Nat.count Nat.Prime 13721 = 1622 ∧ (∀ ks q p, (ks, q, p) ∈ wGroup5 → OMA.S_oeis_a236569.InA236568 p) :=
  checkWitnessesTo_sound 11939 1430 13721 1622 wGroup5 wGroup4_res.1 wGroup5_ok

private def goodPs : List ℕ := (wGroup0 ++ wGroup1 ++ wGroup2 ++ wGroup3 ++ wGroup4 ++ wGroup5).map (fun x => x.2.2)

private theorem goodPs_sound : ∀ p ∈ goodPs, OMA.S_oeis_a236569.InA236568 p := by
  intro p hp
  simp only [goodPs, List.mem_map, List.mem_append] at hp
  rcases hp with ⟨⟨ks, q, p'⟩, hmem, rfl⟩
  rcases hmem with ((((h0 | h1) | h2) | h3) | h4) | h5
  · exact wGroup0_res.2 ks q p' h0
  · exact wGroup1_res.2 ks q p' h1
  · exact wGroup2_res.2 ks q p' h2
  · exact wGroup3_res.2 ks q p' h3
  · exact wGroup4_res.2 ks q p' h4
  · exact wGroup5_res.2 ks q p' h5

open Classical in
private theorem pos_of_witness (n p : ℕ) (hlt : p < 2 * n)
    (hin : OMA.S_oeis_a236569.InA236568 p) (hdif : Nat.Prime (2 * n - p)) :
    0 < OMA.S_oeis_a236569.a n := by
  unfold OMA.S_oeis_a236569.a
  have hmem : p ∈ (List.range (2 * n)).filter (fun q => decide (OMA.S_oeis_a236569.InA236568 q ∧ Nat.Prime (2 * n - q))) := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr hlt, decide_eq_true ⟨hin, hdif⟩⟩
  cases hL : (List.range (2 * n)).filter (fun q => decide (OMA.S_oeis_a236569.InA236568 q ∧ Nat.Prime (2 * n - q))) with
  | nil => rw [hL] at hmem; cases hmem
  | cons h t =>
    have hh : h ∈ (List.range (2 * n)).filter (fun q => decide (OMA.S_oeis_a236569.InA236568 q ∧ Nat.Prime (2 * n - q))) := by
      rw [hL]; exact List.mem_cons_self
    rw [List.mem_filter] at hh
    have hdec : OMA.S_oeis_a236569.InA236568 h ∧ Nat.Prime (2 * n - h) := by
      simpa using hh.2
    simp only [Option.getD_some, List.head?_cons]
    exact hdec.1.1.pos

private def checkRange (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    (p < 2 * n) &&
    goodPs.elem p &&
    isPrimeBool (2 * n - p) &&
    (2 * n - p ≤ 13725) &&
    checkRange (n + 1) rest

private theorem checkRange_sound (n : ℕ) (ps : List ℕ) (hchk : checkRange n ps = true) :
    ∀ k, n ≤ k → k < n + ps.length → 0 < OMA.S_oeis_a236569.a k := by
  induction ps generalizing n with
  | nil => intro k h1 h2; simp at h2; omega
  | cons p rest ih =>
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hlt, helem⟩, hpb⟩, hle⟩, hrest⟩
    have hpin : OMA.S_oeis_a236569.InA236568 p := goodPs_sound p (List.mem_of_elem_eq_true helem)
    have hdif : Nat.Prime (2 * n - p) := isPrimeBool_sound (2 * n - p) hle hpb
    intro k hnk hkn
    by_cases hkn_eq : k = n
    · subst k; exact pos_of_witness n p hlt hpin hdif
    · simp only [List.length_cons] at hkn
      exact ih (n + 1) hrest k (by omega) (by omega)

private def chunk0 : List ℕ := [3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 31, 3, 5, 3, 3, 5, 43, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 43, 31, 3, 5, 3, 5, 11, 3, 3, 5, 43, 11, 11, 3, 3, 5, 31, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 31, 11, 11, 3, 3, 5, 3, 3, 5]
private theorem chunk0_ok : checkRange 3 chunk0 = true := by rfl
private theorem chunk0_len : chunk0.length = 100 := by rfl
private def chunk1 : List ℕ := [43, 11, 11, 31, 3, 5, 67, 41, 11, 31, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 11, 11, 3, 5, 31, 3, 5, 31, 3, 5, 31, 3, 3, 5, 67, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 31, 31, 11, 43, 31, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 47, 223, 3, 5, 31, 3, 5, 31, 107, 11, 3, 3, 5, 3, 5, 11, 3, 5, 199, 31, 3, 5, 43, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3]
private theorem chunk1_ok : checkRange 103 chunk1 = true := by rfl
private theorem chunk1_len : chunk1.length = 100 := by rfl
private def chunk2 : List ℕ := [5, 11, 31, 3, 5, 43, 107, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 47, 79, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 31, 3, 5, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 3, 5, 11, 3, 5, 67, 31, 11, 31, 3, 3, 5, 31, 11, 11, 79, 47, 31, 43, 3, 5, 199, 3, 5, 31, 47, 11, 3, 5, 41, 3, 5, 47, 3, 3, 5, 31, 3, 5, 43, 107, 11, 3, 5, 31, 3, 5, 31, 3, 3]
private theorem chunk2_ok : checkRange 203 chunk2 = true := by rfl
private theorem chunk2_len : chunk2.length = 100 := by rfl
private def chunk3 : List ℕ := [5, 31, 3, 5, 43, 3, 5, 3, 3, 5, 79, 11, 11, 31, 3, 5, 31, 41, 11, 3, 3, 5, 3, 5, 11, 3, 5, 41, 3, 3, 5, 67, 11, 11, 31, 3, 5, 3, 5, 11, 3, 5, 31, 31, 3, 5, 67, 41, 11, 3, 5, 31, 67, 3, 5, 43, 41, 11, 3, 5, 43, 67, 3, 5, 43, 3, 5, 31, 3, 5, 3, 5, 11, 43, 3, 5, 31, 3, 5, 3, 5, 11, 31, 3, 5, 3, 5, 11, 31, 11, 43, 31, 3, 5, 43, 599, 11, 3, 5, 31]
private theorem chunk3_ok : checkRange 303 chunk3 = true := by rfl
private theorem chunk3_len : chunk3.length = 100 := by rfl
private def chunk4 : List ℕ := [67, 11, 41, 3, 3, 5, 31, 11, 11, 3, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 107, 79, 11, 31, 31, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 47, 67, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 41, 43, 41, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 43, 41, 11, 3, 5, 79, 31, 3, 5, 3, 5, 11, 3, 5, 43, 3, 5, 31, 43, 11, 47, 31, 3, 5, 3, 5, 11, 3, 5, 31, 3, 5, 43, 223, 3, 5, 31, 3, 5, 67]
private theorem chunk4_ok : checkRange 403 chunk4 = true := by rfl
private theorem chunk4_len : chunk4.length = 100 := by rfl
private def chunk5 : List ℕ := [263, 11, 43, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 3, 5, 79, 107, 11, 3, 3, 5, 67, 11, 11, 3, 3, 5, 31, 3, 5, 43, 47, 11, 31, 107, 47, 67, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 41, 3, 5, 47, 31, 3, 5, 31, 3, 5, 43, 3, 5, 43, 41, 11, 79, 41, 43, 31, 41, 43, 3, 3, 5, 31, 11, 11, 3, 5, 41, 43, 3, 5, 577, 251, 11, 3, 5, 79, 3, 5, 31, 3, 5, 47, 31, 3]
private theorem chunk5_ok : checkRange 503 chunk5 = true := by rfl
private theorem chunk5_len : chunk5.length = 100 := by rfl
private def chunk6 : List ℕ := [5, 79, 47, 11, 43, 3, 5, 3, 5, 11, 3, 5, 43, 3, 3, 5, 67, 3, 5, 31, 263, 11, 79, 3, 5, 43, 41, 11, 3, 5, 43, 31, 11, 41, 43, 47, 41, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 3, 5, 3, 3, 5, 3, 5, 11, 67, 11, 31, 3, 3, 5, 31, 3, 5, 31, 47, 11, 43, 41, 41, 43, 41, 31, 31, 47, 67, 31, 41, 41, 3, 5, 41, 3, 5, 47, 3, 5, 79, 79, 3, 5, 67, 107, 11, 67, 107, 31, 79, 3, 5]
private theorem chunk6_ok : checkRange 603 chunk6 = true := by rfl
private theorem chunk6_len : chunk6.length = 100 := by rfl
private def chunk7 : List ℕ := [79, 41, 11, 3, 5, 43, 499, 11, 41, 43, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 47, 67, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 43, 3, 5, 31, 41, 11, 3, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 47, 79, 11, 31, 3, 5, 31, 31, 11, 31, 3, 5, 31, 43, 3, 5, 67, 41, 11, 223, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 43, 79, 3, 5, 3, 5, 11, 31, 3, 5, 3, 5, 11, 43, 11, 43, 31, 3, 5, 3]
private theorem chunk7_ok : checkRange 703 chunk7 = true := by rfl
private theorem chunk7_len : chunk7.length = 100 := by rfl
private def chunk8 : List ℕ := [5, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 67, 263, 11, 3, 5, 31, 67, 11, 31, 31, 41, 43, 31, 3, 5, 43, 3, 5, 3, 3, 5, 67, 11, 11, 199, 47, 67, 31, 107, 79, 31, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 47, 727, 11, 199, 3, 3, 5, 31, 11, 11, 3, 5, 31, 43, 3, 5, 79, 3, 5, 31, 3, 5, 67, 3, 5, 43, 47, 11, 31, 41, 43, 31, 3, 5, 31, 3, 5, 3, 3, 5, 43, 11, 11, 43, 3]
private theorem chunk8_ok : checkRange 803 chunk8 = true := by rfl
private theorem chunk8_len : chunk8.length = 100 := by rfl
private def chunk9 : List ℕ := [5, 31, 251, 11, 3, 5, 31, 31, 11, 41, 3, 5, 41, 31, 3, 5, 79, 107, 11, 43, 263, 47, 3, 5, 31, 67, 11, 107, 31, 3, 5, 67, 3, 5, 3, 3, 5, 3, 3, 5, 223, 11, 11, 3, 5, 107, 31, 11, 31, 3, 5, 31, 3, 5, 41, 3, 5, 31, 43, 11, 47, 67, 41, 31, 3, 3, 5, 67, 11, 11, 67, 41, 43, 3, 3, 5, 79, 11, 11, 31, 467, 67, 223, 41, 41, 3, 5, 31, 3, 5, 79, 199, 3, 5, 43, 3, 5, 3, 3, 5]
private theorem chunk9_ok : checkRange 903 chunk9 = true := by rfl
private theorem chunk9_len : chunk9.length = 100 := by rfl
private def chunk10 : List ℕ := [3, 5, 11, 79, 3, 5, 31, 3, 5, 31, 47, 11, 3, 3, 5, 43, 11, 11, 3, 5, 43, 31, 11, 41, 43, 3, 5, 31, 251, 11, 3, 5, 31, 3, 5, 47, 67, 11, 43, 3, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 43, 79, 11, 31, 3, 3, 5, 31, 11, 11, 43, 41, 31, 3, 3, 5, 1429, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 31, 31, 3, 5, 31, 41, 11, 31, 47, 41, 43, 3, 5, 43, 47, 11, 31, 41, 43, 67, 47, 41, 43]
private theorem chunk10_ok : checkRange 1003 chunk10 = true := by rfl
private theorem chunk10_len : chunk10.length = 100 := by rfl
private def chunk11 : List ℕ := [3, 5, 3, 5, 11, 3, 5, 41, 43, 3, 5, 67, 251, 11, 31, 107, 31, 3, 3, 5, 3, 5, 11, 31, 3, 5, 79, 47, 11, 43, 263, 31, 3, 3, 5, 3, 5, 11, 31, 3, 5, 67, 3, 5, 43, 3, 5, 3, 5, 11, 67, 11, 41, 3, 3, 5, 31, 11, 11, 31, 263, 31, 43, 251, 41, 3, 5, 31, 3, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 31, 79, 11, 31, 31, 3, 5, 31, 3, 5, 3, 3, 5, 43, 3, 5, 3, 5, 11, 3, 5]
private theorem chunk11_ok : checkRange 1103 chunk11 = true := by rfl
private theorem chunk11_len : chunk11.length = 100 := by rfl
private def chunk12 : List ℕ := [67, 31, 11, 31, 3, 5, 41, 3, 5, 31, 3, 5, 31, 43, 11, 43, 67, 3, 5, 3, 5, 11, 3, 5, 31, 67, 11, 43, 3, 5, 43, 31, 3, 5, 223, 3, 5, 3, 5, 11, 199, 11, 31, 199, 47, 79, 31, 41, 43, 31, 3, 5, 43, 599, 11, 43, 41, 43, 1429, 3, 5, 499, 107, 11, 3, 5, 79, 67, 3, 5, 3, 5, 11, 3, 3, 5, 727, 3, 5, 43, 107, 11, 31, 41, 31, 199, 47, 31, 3, 5, 43, 31, 11, 41, 3, 3, 5, 43, 11, 11]
private theorem chunk12_ok : checkRange 1203 chunk12 = true := by rfl
private theorem chunk12_len : chunk12.length = 100 := by rfl
private def chunk13 : List ℕ := [67, 251, 31, 3, 5, 67, 67, 3, 5, 3, 5, 11, 79, 11, 41, 3, 5, 31, 499, 11, 67, 31, 3, 5, 313, 47, 11, 3, 3, 5, 3, 5, 11, 79, 3, 5, 31, 3, 5, 67, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 3, 3, 5, 31, 11, 11, 3, 5, 41, 31, 3, 5, 3, 5, 11, 31, 11, 47, 79, 3, 5, 43, 47, 11, 3, 5, 31, 67, 11, 41, 3, 3, 5, 31, 3, 5, 3]
private theorem chunk13_ok : checkRange 1303 chunk13 = true := by rfl
private theorem chunk13_len : chunk13.length = 100 := by rfl
private def chunk14 : List ℕ := [3, 5, 43, 11, 11, 67, 41, 31, 3, 5, 107, 31, 11, 31, 31, 3, 5, 3, 5, 11, 3, 5, 31, 313, 3, 5, 67, 3, 5, 3, 5, 11, 67, 11, 31, 43, 41, 43, 3, 5, 43, 31, 3, 5, 43, 107, 11, 3, 5, 43, 3, 5, 31, 3, 5, 79, 31, 3, 5, 67, 47, 11, 3, 5, 31, 79, 11, 31, 3, 5, 43, 31, 11, 43, 67, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 727, 11, 11, 31, 47, 31, 199, 251, 31, 43, 41, 31, 3, 3]
private theorem chunk14_ok : checkRange 1403 chunk14 = true := by rfl
private theorem chunk14_len : chunk14.length = 100 := by rfl
private def chunk15 : List ℕ := [5, 727, 11, 11, 3, 5, 47, 67, 3, 5, 3, 5, 11, 31, 11, 67, 67, 3, 5, 3, 5, 11, 31, 3, 5, 199, 47, 11, 43, 3, 5, 31, 3, 5, 223, 107, 11, 31, 3, 5, 3, 5, 11, 3, 5, 47, 31, 11, 41, 43, 107, 41, 31, 3, 5, 67, 107, 11, 3, 3, 5, 67, 11, 11, 67, 47, 199, 3, 5, 107, 67, 11, 31, 31, 251, 47, 79, 41, 41, 43, 3, 5, 3, 3, 5, 67, 11, 11, 499, 3, 5, 67, 3, 5, 3, 5, 11, 31, 11, 41]
private theorem chunk15_ok : checkRange 1503 chunk15 = true := by rfl
private theorem chunk15_len : chunk15.length = 100 := by rfl
private def chunk16 : List ℕ := [3, 5, 41, 3, 5, 47, 31, 3, 5, 3, 5, 11, 43, 3, 5, 67, 47, 11, 79, 41, 43, 31, 41, 31, 3, 3, 5, 3, 3, 5, 79, 11, 11, 43, 3, 5, 199, 311, 11, 31, 263, 31, 31, 41, 41, 43, 41, 41, 3, 3, 5, 79, 3, 5, 43, 3, 5, 67, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 31, 3, 5, 3, 5, 11, 43, 11, 31, 3, 3, 5, 67, 11, 11, 3, 3, 5, 67, 11, 11, 43, 41, 31, 3, 3, 5, 67, 11, 11, 31]
private theorem chunk16_ok : checkRange 1603 chunk16 = true := by rfl
private theorem chunk16_len : chunk16.length = 100 := by rfl
private def chunk17 : List ℕ := [47, 47, 3, 5, 41, 3, 5, 31, 31, 11, 67, 67, 41, 41, 43, 3, 5, 67, 251, 11, 727, 41, 43, 3, 5, 43, 67, 3, 5, 3, 3, 5, 3, 3, 5, 43, 11, 11, 223, 263, 79, 31, 41, 31, 3, 5, 31, 31, 3, 5, 43, 41, 11, 43, 3, 5, 199, 3, 5, 67, 599, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 43, 107, 11, 3, 3, 5, 67, 11, 11, 31, 3, 5, 31, 41, 11, 3, 3, 5, 31, 11, 11, 3, 5, 41, 31, 11]
private theorem chunk17_ok : checkRange 1703 chunk17 = true := by rfl
private theorem chunk17_len : chunk17.length = 100 := by rfl
private def chunk18 : List ℕ := [47, 67, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 47, 199, 3, 5, 31, 3, 5, 31, 3, 5, 43, 263, 11, 43, 41, 43, 3, 5, 43, 31, 11, 41, 3, 3, 5, 3, 5, 11, 43, 11, 31, 79, 3, 5, 67, 3, 5, 3, 5, 11, 67, 3, 5, 43, 41, 11, 3, 5, 67, 31, 3, 5, 43, 3, 5, 31, 3, 5, 199, 47, 11, 43, 263, 47, 31, 41, 43, 3, 5, 41, 3, 3, 5, 43, 11, 11, 3, 5, 47, 79, 11, 31, 67, 3, 5, 3, 5, 11]
private theorem chunk18_ok : checkRange 1803 chunk18 = true := by rfl
private theorem chunk18_len : chunk18.length = 100 := by rfl
private def chunk19 : List ℕ := [3, 5, 31, 43, 11, 47, 79, 41, 43, 3, 3, 5, 199, 11, 11, 3, 5, 43, 199, 11, 43, 79, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 47, 79, 11, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 43, 47, 11, 79, 41, 43, 31, 3, 5, 3, 5, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 67, 3, 5, 3, 5, 11, 67, 11, 31, 31, 41, 43, 79, 3, 5, 31, 47, 11, 727, 263, 41, 43, 41, 43, 3, 5, 67, 31, 11, 79, 3]
private theorem chunk19_ok : checkRange 1903 chunk19 = true := by rfl
private theorem chunk19_len : chunk19.length = 100 := by rfl
private def chunk20 : List ℕ := [3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 499, 3, 5, 31, 47, 11, 313, 41, 31, 43, 41, 31, 3, 3, 5, 31, 3, 5, 43, 47, 11, 43, 251, 47, 3, 5, 31, 3, 5, 67, 31, 11, 41, 3, 3, 5, 43, 3, 5, 79, 107, 11, 223, 3, 5, 67, 41, 11, 31, 47, 79, 3, 3, 5, 3, 5, 11, 3, 5, 47, 577, 11, 41, 43, 3, 5, 3, 3, 5, 67, 11, 11, 43, 41, 43, 67, 3, 5, 31, 47, 11, 31, 263, 41, 43, 41, 41, 43, 3]
private theorem chunk20_ok : checkRange 2003 chunk20 = true := by rfl
private theorem chunk20_len : chunk20.length = 100 := by rfl
private def chunk21 : List ℕ := [5, 31, 263, 11, 3, 5, 41, 3, 3, 5, 67, 11, 11, 3, 3, 5, 79, 11, 11, 3, 3, 5, 31, 11, 11, 3, 5, 31, 3, 3, 5, 67, 11, 11, 3, 3, 5, 79, 11, 11, 3, 5, 31, 3, 5, 43, 67, 3, 5, 31, 47, 11, 67, 41, 31, 43, 47, 31, 79, 41, 43, 31, 3, 5, 223, 47, 11, 3, 3, 5, 499, 11, 11, 3, 5, 67, 31, 3, 5, 67, 3, 5, 31, 461, 11, 3, 5, 31, 43, 11, 47, 31, 41, 43, 3, 5, 41, 3, 5, 31]
private theorem chunk21_ok : checkRange 2103 chunk21 = true := by rfl
private theorem chunk21_len : chunk21.length = 100 := by rfl
private def chunk22 : List ℕ := [43, 11, 47, 3, 5, 43, 79, 11, 31, 3, 3, 5, 67, 11, 11, 79, 41, 31, 79, 3, 5, 919, 3, 5, 3, 5, 11, 3, 5, 41, 3, 5, 47, 31, 11, 67, 31, 107, 31, 3, 3, 5, 43, 11, 11, 3, 5, 43, 79, 11, 43, 67, 3, 5, 31, 3, 5, 3, 3, 5, 3, 5, 11, 313, 11, 43, 31, 47, 79, 31, 263, 31, 3, 3, 5, 43, 11, 11, 43, 3, 5, 1447, 3, 5, 67, 743, 11, 31, 311, 67, 3, 5, 41, 31, 3, 5, 31, 3, 5, 43]
private theorem chunk22_ok : checkRange 2203 chunk22 = true := by rfl
private theorem chunk22_len : chunk22.length = 100 := by rfl
private def chunk23 : List ℕ := [3, 5, 43, 263, 11, 67, 461, 107, 31, 3, 5, 31, 47, 11, 31, 263, 41, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 3, 5, 43, 3, 5, 31, 251, 11, 3, 5, 31, 3, 5, 43, 31, 11, 41, 3, 5, 41, 43, 11, 31, 3, 5, 31, 199, 11, 43, 67, 41, 31, 3, 3, 5, 67, 3, 5, 3, 5, 11, 79, 11, 43, 199, 47, 31, 3, 5, 67, 31, 3, 5, 43, 47, 11, 43, 41, 43, 577, 47, 31, 223, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3]
private theorem chunk23_ok : checkRange 2303 chunk23 = true := by rfl
private theorem chunk23_len : chunk23.length = 100 := by rfl
private def chunk24 : List ℕ := [5, 79, 11, 11, 31, 3, 5, 3, 5, 11, 43, 11, 31, 31, 3, 5, 79, 41, 11, 31, 47, 31, 67, 461, 41, 43, 41, 43, 31, 3, 5, 67, 461, 11, 3, 5, 47, 3, 5, 67, 223, 11, 107, 3, 5, 79, 67, 11, 31, 43, 3, 5, 79, 3, 5, 313, 41, 11, 3, 5, 223, 67, 11, 43, 3, 3, 5, 3, 5, 11, 3, 5, 31, 43, 3, 5, 199, 3, 5, 31, 47, 11, 3, 3, 5, 3, 5, 11, 31, 11, 43, 31, 3, 5, 43, 3, 5, 31, 3, 5]
private theorem chunk24_ok : checkRange 2403 chunk24 = true := by rfl
private theorem chunk24_len : chunk24.length = 100 := by rfl
private def chunk25 : List ℕ := [3, 5, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 11, 11, 43, 107, 31, 3, 5, 43, 79, 11, 31, 3, 5, 47, 67, 3, 5, 43, 47, 11, 79, 107, 67, 67, 3, 5, 3, 5, 11, 3, 5, 43, 313, 11, 41, 3, 3, 5, 31, 3, 5, 313, 3, 5, 43, 3, 5, 67, 41, 11, 31, 47, 199, 31, 41, 41, 31, 47, 41, 3, 5, 41, 3, 5, 41, 43, 11, 47, 67, 3, 5, 3, 5, 11, 67, 3, 5, 67, 41, 11, 3, 5, 43, 31, 3, 5, 1621]
private theorem chunk25_ok : checkRange 2503 chunk25 = true := by rfl
private theorem chunk25_len : chunk25.length = 100 := by rfl
private def chunk26 : List ℕ := [107, 11, 31, 3, 5, 223, 47, 11, 43, 251, 47, 31, 3, 5, 3, 3, 5, 3, 5, 11, 67, 11, 41, 43, 107, 47, 31, 107, 31, 3, 5, 31, 43, 11, 41, 3, 5, 43, 3, 3, 5, 79, 11, 11, 67, 107, 67, 3, 5, 31, 3, 5, 31, 3, 5, 43, 199, 11, 41, 43, 3, 5, 223, 251, 11, 3, 5, 31, 223, 11, 43, 67, 3, 5, 3, 5, 11, 79, 11, 31, 43, 107, 47, 313, 41, 43, 31, 47, 31, 3, 5, 41, 3, 5, 43, 3, 5, 67, 3, 5]
private theorem chunk26_ok : checkRange 2603 chunk26 = true := by rfl
private theorem chunk26_len : chunk26.length = 100 := by rfl
private def chunk27 : List ℕ := [727, 199, 3, 5, 67, 3, 5, 3, 3, 5, 79, 11, 11, 199, 3, 5, 31, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 31, 47, 47, 31, 461, 31, 3, 5, 41, 3, 3, 5, 3, 5, 11, 43, 11, 47, 67, 107, 31, 3, 3, 5, 3, 5, 11, 67, 11, 41, 3, 3, 5, 79, 3, 5, 3, 5, 11, 313, 11, 41, 43, 41, 31, 31, 47, 79, 31, 3, 5, 43, 3, 5, 43, 3, 5, 3, 5, 11, 79, 3, 5, 31, 107, 11, 3, 5, 41, 31, 11, 31]
private theorem chunk27_ok : checkRange 2703 chunk27 = true := by rfl
private theorem chunk27_len : chunk27.length = 100 := by rfl
private def chunk28 : List ℕ := [43, 107, 41, 31, 41, 43, 199, 47, 31, 43, 3, 5, 67, 41, 11, 67, 47, 67, 3, 3, 5, 67, 3, 5, 3, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 107, 31, 11, 31, 31, 3, 5, 31, 3, 5, 3, 5, 11, 43, 3, 5, 67, 41, 11, 3, 5, 67, 3, 5, 31, 43, 11, 41, 31, 41, 43, 79, 3, 5, 3, 3, 5, 67, 3, 5, 67, 41, 11, 79, 47, 107, 31, 251, 31, 31, 107, 41, 31, 3, 5, 3, 5, 11, 43, 3, 5, 1621, 107, 11, 3]
private theorem chunk28_ok : checkRange 2803 chunk28 = true := by rfl
private theorem chunk28_len : chunk28.length = 100 := by rfl
private def chunk29 : List ℕ := [5, 67, 3, 5, 31, 3, 5, 41, 31, 3, 5, 79, 3, 5, 43, 263, 11, 199, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 3, 5, 11, 3, 3, 5, 223, 11, 11, 3, 3, 5, 31, 11, 11, 43, 47, 31, 3, 5, 43, 3, 5, 31, 31, 11, 47, 67, 41, 41, 43, 3, 5, 3, 5, 11, 67, 11, 43, 3, 5, 43, 67, 11, 251, 31, 3, 5, 79, 251, 11, 43, 41, 31, 223, 47, 79, 199, 41, 43, 3, 5, 107, 3, 5, 41, 43, 11, 47]
private theorem chunk29_ok : checkRange 2903 chunk29 = true := by rfl
private theorem chunk29_len : chunk29.length = 98 := by rfl

theorem OMA.solution : OMA.R_oeis_a236569_R1.H1 := by
  intro n hn1 hn2
  if h0 : n < 103 then
    exact checkRange_sound 3 chunk0 chunk0_ok n (by omega) (by rw [chunk0_len]; omega)
  else
  if h1 : n < 203 then
    exact checkRange_sound 103 chunk1 chunk1_ok n (by omega) (by rw [chunk1_len]; omega)
  else
  if h2 : n < 303 then
    exact checkRange_sound 203 chunk2 chunk2_ok n (by omega) (by rw [chunk2_len]; omega)
  else
  if h3 : n < 403 then
    exact checkRange_sound 303 chunk3 chunk3_ok n (by omega) (by rw [chunk3_len]; omega)
  else
  if h4 : n < 503 then
    exact checkRange_sound 403 chunk4 chunk4_ok n (by omega) (by rw [chunk4_len]; omega)
  else
  if h5 : n < 603 then
    exact checkRange_sound 503 chunk5 chunk5_ok n (by omega) (by rw [chunk5_len]; omega)
  else
  if h6 : n < 703 then
    exact checkRange_sound 603 chunk6 chunk6_ok n (by omega) (by rw [chunk6_len]; omega)
  else
  if h7 : n < 803 then
    exact checkRange_sound 703 chunk7 chunk7_ok n (by omega) (by rw [chunk7_len]; omega)
  else
  if h8 : n < 903 then
    exact checkRange_sound 803 chunk8 chunk8_ok n (by omega) (by rw [chunk8_len]; omega)
  else
  if h9 : n < 1003 then
    exact checkRange_sound 903 chunk9 chunk9_ok n (by omega) (by rw [chunk9_len]; omega)
  else
  if h10 : n < 1103 then
    exact checkRange_sound 1003 chunk10 chunk10_ok n (by omega) (by rw [chunk10_len]; omega)
  else
  if h11 : n < 1203 then
    exact checkRange_sound 1103 chunk11 chunk11_ok n (by omega) (by rw [chunk11_len]; omega)
  else
  if h12 : n < 1303 then
    exact checkRange_sound 1203 chunk12 chunk12_ok n (by omega) (by rw [chunk12_len]; omega)
  else
  if h13 : n < 1403 then
    exact checkRange_sound 1303 chunk13 chunk13_ok n (by omega) (by rw [chunk13_len]; omega)
  else
  if h14 : n < 1503 then
    exact checkRange_sound 1403 chunk14 chunk14_ok n (by omega) (by rw [chunk14_len]; omega)
  else
  if h15 : n < 1603 then
    exact checkRange_sound 1503 chunk15 chunk15_ok n (by omega) (by rw [chunk15_len]; omega)
  else
  if h16 : n < 1703 then
    exact checkRange_sound 1603 chunk16 chunk16_ok n (by omega) (by rw [chunk16_len]; omega)
  else
  if h17 : n < 1803 then
    exact checkRange_sound 1703 chunk17 chunk17_ok n (by omega) (by rw [chunk17_len]; omega)
  else
  if h18 : n < 1903 then
    exact checkRange_sound 1803 chunk18 chunk18_ok n (by omega) (by rw [chunk18_len]; omega)
  else
  if h19 : n < 2003 then
    exact checkRange_sound 1903 chunk19 chunk19_ok n (by omega) (by rw [chunk19_len]; omega)
  else
  if h20 : n < 2103 then
    exact checkRange_sound 2003 chunk20 chunk20_ok n (by omega) (by rw [chunk20_len]; omega)
  else
  if h21 : n < 2203 then
    exact checkRange_sound 2103 chunk21 chunk21_ok n (by omega) (by rw [chunk21_len]; omega)
  else
  if h22 : n < 2303 then
    exact checkRange_sound 2203 chunk22 chunk22_ok n (by omega) (by rw [chunk22_len]; omega)
  else
  if h23 : n < 2403 then
    exact checkRange_sound 2303 chunk23 chunk23_ok n (by omega) (by rw [chunk23_len]; omega)
  else
  if h24 : n < 2503 then
    exact checkRange_sound 2403 chunk24 chunk24_ok n (by omega) (by rw [chunk24_len]; omega)
  else
  if h25 : n < 2603 then
    exact checkRange_sound 2503 chunk25 chunk25_ok n (by omega) (by rw [chunk25_len]; omega)
  else
  if h26 : n < 2703 then
    exact checkRange_sound 2603 chunk26 chunk26_ok n (by omega) (by rw [chunk26_len]; omega)
  else
  if h27 : n < 2803 then
    exact checkRange_sound 2703 chunk27 chunk27_ok n (by omega) (by rw [chunk27_len]; omega)
  else
  if h28 : n < 2903 then
    exact checkRange_sound 2803 chunk28 chunk28_ok n (by omega) (by rw [chunk28_len]; omega)
  else
  exact checkRange_sound 2903 chunk29 chunk29_ok n (by omega) (by rw [chunk29_len]; omega)
