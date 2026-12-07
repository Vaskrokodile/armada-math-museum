import OMAReductions.R_oeis_a242879_R1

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
  else !(hasDivFrom n 7 66)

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

private theorem isPrimeBool_sound (n : ℕ) (hn : n ≤ 17500) (h : isPrimeBool n = true) :
    Nat.Prime n := by
  by_contra hnp
  simp only [isPrimeBool] at h
  split_ifs at h with h2lt h2eq h2d h3eq h3d h5eq h5d
  · exact hnp (by rw [beq_iff_eq.mp h2eq]; exact Nat.prime_two)
  · exact hnp (by rw [beq_iff_eq.mp h3eq]; exact Nat.prime_three)
  · exact hnp (by rw [beq_iff_eq.mp h5eq]; norm_num)
  · have hfalse : hasDivFrom n 7 66 = false := by simpa using h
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
    have hk_lt : k < 7 + 2 * 66 := by nlinarith
    exact hasDivFrom_complete n 7 66 rfl hfalse k hk_odd hk_ge7 hk_lt hk_sq hk_dvd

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
    have ht : hasDivFrom n 7 66 = true := by simpa using hf
    exact hasDivFrom_sound n 7 66 (by omega) ht hp

private theorem isPrimeBool_iff (n : ℕ) (hn : n ≤ 17500) : isPrimeBool n = true ↔ Nat.Prime n :=
  ⟨isPrimeBool_sound n hn, isPrimeBool_complete n⟩

private def countPrimesPow2 (lo : ℕ) : ℕ → ℕ
  | 0 => if isPrimeBool lo then 1 else 0
  | k + 1 => countPrimesPow2 lo k + countPrimesPow2 (lo + 2 ^ k) k

private theorem count_pow2 (lo k : ℕ) (hbound : lo + 2 ^ k ≤ 17500) :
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
    have h1 : lo + 2 ^ k ≤ 17500 := by
      have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have h2 : (lo + 2 ^ k) + 2 ^ k ≤ 17500 := by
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

private theorem count_advance (lo : ℕ) (ks : List ℕ) (hbound : advancePos lo ks ≤ 17500) :
    Nat.count Nat.Prime (advancePos lo ks) = Nat.count Nat.Prime lo + countBlocks lo ks := by
  induction ks generalizing lo with
  | nil => simp [advancePos, countBlocks]
  | cons k ks ih =>
    simp only [advancePos, countBlocks]
    have h1 : lo + 2 ^ k ≤ advancePos (lo + 2 ^ k) ks := le_advancePos (lo + 2 ^ k) ks
    have h2 : lo + 2 ^ k ≤ 17500 := le_trans h1 hbound
    rw [ih (lo + 2 ^ k) hbound, count_pow2 lo k h2, Nat.add_assoc]

private def checkWitnessesTo (pos cnt endPos endCnt : ℕ) : List (List ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => (pos == endPos) && (cnt == endCnt)
  | (ks, k, q, p) :: rest =>
    (advancePos pos ks == q) &&
    (cnt + countBlocks pos ks == k - 1) &&
    (0 < k) &&
    isPrimeBool q &&
    isPrimeBool p &&
    (p < q) &&
    ((k * p) % q == 1) &&
    (q ≤ 17500) &&
    checkWitnessesTo q (k - 1) endPos endCnt rest

private theorem checkWitnessesTo_sound (pos cnt endPos endCnt : ℕ)
    (ws : List (List ℕ × ℕ × ℕ × ℕ))
    (hcnt : Nat.count Nat.Prime pos = cnt)
    (hchk : checkWitnessesTo pos cnt endPos endCnt ws = true) :
    Nat.count Nat.Prime endPos = endCnt ∧
      (∀ ks k q p, (ks, k, q, p) ∈ ws → OMA.S_oeis_a242879.G k) := by
  induction ws generalizing pos cnt with
  | nil =>
    simp only [checkWitnessesTo, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨rfl, rfl⟩
    exact ⟨hcnt, fun _ _ _ _ hmem => by cases hmem⟩
  | cons head rest ih =>
    rcases head with ⟨ks, k, q, p⟩
    simp only [checkWitnessesTo, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hadv, hblk⟩, hk_pos⟩, hq_b⟩, hp_b⟩, hp_lt_q⟩, hmod⟩, hq_le⟩, hrest⟩
    have hq_bound : advancePos pos ks ≤ 17500 := by omega
    have hcnt_q : Nat.count Nat.Prime q = k - 1 := by
      rw [← hadv, count_advance pos ks hq_bound, hcnt, hblk]
    have hq_prime : Nat.Prime q := isPrimeBool_sound q hq_le hq_b
    have hp_prime : Nat.Prime p := isPrimeBool_sound p (by omega) hp_b
    have hpr : OMA.S_oeis_a242879.pr k = q := by
      unfold OMA.S_oeis_a242879.pr
      rw [← hcnt_q]
      exact Nat.nth_count hq_prime
    have hmodeq : k * p ≡ 1 [MOD q] := by
      show k * p % q = 1 % q
      rw [Nat.mod_eq_of_lt hq_prime.one_lt, hmod]
    have hg : OMA.S_oeis_a242879.G k := ⟨p, hp_prime, by rw [hpr]; exact hp_lt_q, by rw [hpr]; exact hmodeq⟩
    rcases ih q (k - 1) hcnt_q hrest with ⟨hend, htail_in⟩
    refine ⟨hend, fun ks' k' q' p' hmem => ?_⟩
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead; exact hg
    · exact htail_in ks' k' q' p' htail

private def wGroup0 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([0, 1], 2, 3, 2),
  ([1], 3, 5, 2),
  ([1], 4, 7, 2),
  ([1, 2], 6, 13, 11),
  ([2], 7, 17, 5),
  ([2, 3], 10, 29, 3),
  ([1], 11, 31, 17),
  ([1, 3], 13, 41, 19),
  ([1, 4], 17, 59, 7),
  ([1], 18, 61, 17),
  ([2, 3], 21, 73, 7),
  ([1, 2, 4, 5], 31, 127, 41),
  ([1, 2, 3, 4], 37, 157, 17),
  ([4], 40, 173, 13),
  ([1, 2], 41, 179, 131),
  ([2, 3, 4, 5], 52, 239, 23),
  ([1], 53, 241, 191),
  ([3, 5], 60, 281, 89),
  ([1, 2, 3, 4], 64, 311, 277),
  ([1, 2, 5], 70, 349, 5),
  ([1, 3], 72, 359, 5),
  ([2, 4], 75, 379, 283),
  ([3, 5], 81, 419, 269),
  ([2, 4, 6], 96, 503, 131),
  ([1, 2, 4, 5], 102, 557, 71),
  ([1, 3, 5], 109, 599, 11),
  ([2, 3, 5], 117, 643, 11),
  ([1, 3], 119, 653, 439),
  ([3, 4, 5], 127, 709, 67),
  ([2, 3, 4, 5], 136, 769, 311),
  ([2], 137, 773, 79),
  ([2, 5], 140, 809, 757),
  ([2, 4], 145, 829, 263),
  ([1, 3], 146, 839, 431),
  ([1, 2, 5, 6], 160, 941, 347),
  ([2, 3], 162, 953, 853),
  ([1, 2, 3, 5, 6], 179, 1063, 677),
  ([1, 6], 189, 1129, 227),
  ([2, 4, 5], 194, 1181, 347),
  ([1, 3, 5], 200, 1223, 691),
  ([6, 8], 243, 1543, 127),
  ([3, 4], 247, 1567, 977),
  ([4], 250, 1583, 19),
  ([1, 4], 252, 1601, 1493),
  ([1, 2, 5, 6, 7], 282, 1831, 461),
  ([4], 283, 1847, 1723),
  ([3, 5, 8], 324, 2143, 1303)
]
private theorem wGroup0_ok : checkWitnessesTo 0 0 2143 323 wGroup0 = true := by rfl
private theorem wGroup0_res : Nat.count Nat.Prime 2143 = 323 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup0 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 0 0 2143 323 wGroup0 (Nat.count_zero Nat.Prime) wGroup0_ok

private def wGroup1 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([2, 5], 327, 2179, 733),
  ([3, 4], 328, 2203, 1753),
  ([1, 3], 330, 2213, 2099),
  ([1, 3, 6], 340, 2287, 787),
  ([3, 4, 6, 7], 368, 2503, 823),
  ([1, 2, 3, 5, 7], 388, 2677, 1373),
  ([1, 4, 5, 6], 406, 2791, 1423),
  ([2, 4, 7], 424, 2939, 811),
  ([7], 439, 3067, 2557),
  ([1, 2, 4], 442, 3089, 1237),
  ([1, 4, 5, 6], 453, 3203, 1301),
  ([1, 4], 456, 3221, 1999),
  ([1, 2, 5], 461, 3259, 509),
  ([2, 4, 7], 479, 3407, 1451),
  ([1, 5, 6, 7, 8], 539, 3889, 3319),
  ([2, 3, 4], 542, 3917, 1019),
  ([1, 2, 3, 5, 6, 8], 588, 4283, 1231)
]
private theorem wGroup1_ok : checkWitnessesTo 2143 323 4283 587 wGroup1 = true := by rfl
private theorem wGroup1_res : Nat.count Nat.Prime 4283 = 587 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup1 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 2143 323 4283 587 wGroup1 wGroup0_res.1 wGroup1_ok

private def wGroup2 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([1, 2, 3], 590, 4297, 3911),
  ([1, 3, 4, 7], 605, 4451, 103),
  ([1, 6], 613, 4517, 1459),
  ([1, 2, 3, 4, 5, 6], 627, 4643, 2029),
  ([1, 4, 7], 644, 4789, 409),
  ([3, 6], 651, 4861, 1583),
  ([4], 653, 4877, 3331),
  ([3, 6, 7, 8], 706, 5333, 491),
  ([4, 6], 714, 5413, 3313),
  ([2, 3, 4], 719, 5441, 1907),
  ([1, 3, 4, 5, 6], 734, 5563, 5419),
  ([1, 4, 5, 7], 755, 5741, 4973),
  ([5, 8], 786, 6029, 2677),
  ([1, 2, 7], 803, 6163, 307),
  ([1, 6], 811, 6229, 2381),
  ([1, 2, 3, 4, 6], 823, 6323, 3319)
]
private theorem wGroup2_ok : checkWitnessesTo 4283 587 6323 822 wGroup2 = true := by rfl
private theorem wGroup2_res : Nat.count Nat.Prime 6323 = 822 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup2 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 4283 587 6323 822 wGroup2 wGroup1_res.1 wGroup2_ok

private def wGroup3 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([4, 5, 6, 7], 848, 6563, 1277),
  ([3], 850, 6571, 1693),
  ([1, 2], 851, 6577, 541),
  ([1, 2, 5, 6], 861, 6679, 3739),
  ([1, 4, 6], 870, 6761, 4111),
  ([3, 6], 880, 6833, 6701),
  ([1, 6], 887, 6899, 6829),
  ([2, 3, 4, 6], 899, 6991, 1913),
  ([1, 2, 3, 5, 9], 958, 7549, 197),
  ([1, 5], 963, 7583, 6079),
  ([1, 6], 971, 7649, 1607),
  ([1, 2, 3, 6], 981, 7727, 5939),
  ([1, 2, 3, 4, 5, 6], 992, 7853, 1987),
  ([1, 2, 3], 993, 7867, 2963),
  ([1, 4, 6], 1004, 7949, 2969),
  ([2, 3, 5], 1007, 7993, 127),
  ([3, 5, 6, 9], 1072, 8609, 8087)
]
private theorem wGroup3_ok : checkWitnessesTo 6323 822 8609 1071 wGroup3 = true := by rfl
private theorem wGroup3_res : Nat.count Nat.Prime 8609 = 1071 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup3 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 6323 822 8609 1071 wGroup3 wGroup2_res.1 wGroup3_ok

private def wGroup4 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([2, 4], 1075, 8629, 4463),
  ([2, 7], 1093, 8761, 3607),
  ([2, 3, 4, 5, 6, 7], 1121, 9013, 2203),
  ([2, 4, 5, 6, 7], 1147, 9257, 2857),
  ([1, 6], 1154, 9323, 7069),
  ([1, 2, 3], 1155, 9337, 4139),
  ([3, 7], 1174, 9473, 9239),
  ([1, 3, 6, 8], 1209, 9803, 6211),
  ([1, 2, 3, 4], 1213, 9833, 5107),
  ([1, 2, 5], 1218, 9871, 8161),
  ([5, 6], 1228, 9967, 4391),
  ([3, 4, 5, 7], 1246, 10151, 6379),
  ([1, 3, 4], 1250, 10177, 9257),
  ([4], 1252, 10193, 6277),
  ([1, 2, 4, 7], 1270, 10343, 7517),
  ([1, 3, 4], 1272, 10369, 9187),
  ([2, 3, 4, 6, 7], 1291, 10589, 8317),
  ([2, 3], 1293, 10601, 9281),
  ([1, 3, 4, 5, 6], 1307, 10723, 5743)
]
private theorem wGroup4_ok : checkWitnessesTo 8609 1071 10723 1306 wGroup4 = true := by rfl
private theorem wGroup4_res : Nat.count Nat.Prime 10723 = 1306 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup4 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 8609 1071 10723 1306 wGroup4 wGroup3_res.1 wGroup4_ok

private def wGroup5 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([1, 7], 1319, 10853, 3209),
  ([1, 2], 1320, 10859, 1489),
  ([3], 1322, 10867, 1307),
  ([3, 4], 1325, 10891, 1759),
  ([5, 6], 1334, 10987, 5197),
  ([3, 5], 1337, 11027, 1699),
  ([1, 6], 1345, 11093, 6829),
  ([2, 4], 1346, 11113, 2287),
  ([2, 4, 6], 1356, 11197, 8117),
  ([1, 3, 4, 6], 1365, 11287, 1753),
  ([1, 3, 5], 1370, 11329, 8443),
  ([1, 2, 6], 1376, 11399, 9883),
  ([3, 4], 1378, 11423, 2777),
  ([1, 6], 1385, 11489, 10253),
  ([3], 1387, 11497, 2437),
  ([2, 4, 5], 1391, 11549, 7489),
  ([1, 3, 5, 6, 7], 1412, 11783, 3847),
  ([3, 4, 5, 6], 1426, 11903, 3631),
  ([2, 5], 1431, 11939, 8243),
  ([1], 1432, 11941, 6229),
  ([2, 5, 6], 1442, 12041, 1979),
  ([1, 2, 6, 7], 1462, 12239, 293),
  ([1, 5, 7], 1480, 12401, 9041),
  ([1, 2, 3, 6], 1489, 12479, 2531),
  ([3, 5, 7], 1511, 12647, 3733),
  ([2, 3], 1513, 12659, 3581),
  ([1, 2, 5, 8], 1542, 12953, 12911)
]
private theorem wGroup5_ok : checkWitnessesTo 10723 1306 12953 1541 wGroup5 = true := by rfl
private theorem wGroup5_res : Nat.count Nat.Prime 12953 = 1541 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup5 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 10723 1306 12953 1541 wGroup5 wGroup4_res.1 wGroup5_ok

private def wGroup6 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([1, 2, 4, 5], 1550, 13007, 11807),
  ([3, 4, 7], 1565, 13159, 10729),
  ([1, 4], 1568, 13177, 7723),
  ([1, 2], 1569, 13183, 773),
  ([1, 2, 6, 7], 1587, 13381, 8263),
  ([1, 3, 5, 8], 1615, 13679, 5641),
  ([3, 6], 1626, 13751, 1277),
  ([1, 8], 1653, 14009, 4051),
  ([3, 5, 9], 1707, 14561, 1979),
  ([1], 1708, 14563, 14401),
  ([2, 4, 6, 7, 8], 1757, 15031, 4517)
]
private theorem wGroup6_ok : checkWitnessesTo 12953 1541 15031 1756 wGroup6 = true := by rfl
private theorem wGroup6_res : Nat.count Nat.Prime 15031 = 1756 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup6 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 12953 1541 15031 1756 wGroup6 wGroup5_res.1 wGroup6_ok

private def wGroup7 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([2, 3, 6], 1765, 15107, 1301),
  ([3, 4, 5, 6, 9], 1836, 15739, 13313),
  ([1, 3, 6, 8], 1870, 16069, 11867),
  ([1, 3, 4, 5, 6, 7], 1893, 16319, 16069),
  ([2, 4, 8, 9], 1972, 17107, 12917)
]
private theorem wGroup7_ok : checkWitnessesTo 15031 1756 17107 1971 wGroup7 = true := by rfl
private theorem wGroup7_res : Nat.count Nat.Prime 17107 = 1971 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup7 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 15031 1756 17107 1971 wGroup7 wGroup6_res.1 wGroup7_ok

private def wGroup8 : List (List ℕ × ℕ × ℕ × ℕ) := [
  ([2, 3, 4, 5, 6, 7], 1996, 17359, 7001)
]
private theorem wGroup8_ok : checkWitnessesTo 17107 1971 17359 1995 wGroup8 = true := by rfl
private theorem wGroup8_res : Nat.count Nat.Prime 17359 = 1995 ∧ (∀ ks k q p, (ks, k, q, p) ∈ wGroup8 → OMA.S_oeis_a242879.G k) :=
  checkWitnessesTo_sound 17107 1971 17359 1995 wGroup8 wGroup7_res.1 wGroup8_ok

private def goodKs : List ℕ := (wGroup0 ++ wGroup1 ++ wGroup2 ++ wGroup3 ++ wGroup4 ++ wGroup5 ++ wGroup6 ++ wGroup7 ++ wGroup8).map (fun x => x.2.1)

private theorem goodKs_sound : ∀ k ∈ goodKs, OMA.S_oeis_a242879.G k := by
  intro k hk
  simp only [goodKs, List.mem_map, List.mem_append] at hk
  rcases hk with ⟨⟨ks, k', q, p⟩, hmem, rfl⟩
  rcases hmem with ((((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7) | h8)
  · exact wGroup0_res.2 ks k' q p h0
  · exact wGroup1_res.2 ks k' q p h1
  · exact wGroup2_res.2 ks k' q p h2
  · exact wGroup3_res.2 ks k' q p h3
  · exact wGroup4_res.2 ks k' q p h4
  · exact wGroup5_res.2 ks k' q p h5
  · exact wGroup6_res.2 ks k' q p h6
  · exact wGroup7_res.2 ks k' q p h7
  · exact wGroup8_res.2 ks k' q p h8

private def checkRange (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: rest =>
    (0 < k) &&
    (k < n) &&
    goodKs.elem k &&
    goodKs.elem (n - k) &&
    checkRange (n + 1) rest

private theorem checkRange_sound (n : ℕ) (ks : List ℕ) (hchk : checkRange n ks = true) :
    ∀ m, n ≤ m → m < n + ks.length →
      ∃ k : ℕ, 0 < k ∧ k < m ∧ OMA.S_oeis_a242879.G k ∧ OMA.S_oeis_a242879.G (m - k) := by
  induction ks generalizing n with
  | nil => intro m h1 h2; simp at h2; omega
  | cons k rest ih =>
    simp only [checkRange, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hkpos, hklt⟩, hmem1⟩, hmem2⟩, hrest⟩
    have hg1 : OMA.S_oeis_a242879.G k := goodKs_sound k (List.mem_of_elem_eq_true hmem1)
    have hg2 : OMA.S_oeis_a242879.G (n - k) := goodKs_sound (n - k) (List.mem_of_elem_eq_true hmem2)
    intro m hnm hmn
    by_cases hmn_eq : m = n
    · subst m; exact ⟨k, hkpos, hklt, hg1, hg2⟩
    · simp only [List.length_cons] at hmn
      exact ih (n + 1) hrest m (by omega) (by omega)

private def chunk0 : List ℕ := [2, 2, 2, 3, 2, 2, 3, 4, 2, 2, 3, 2, 3, 4, 7, 2, 2, 3, 4, 2, 3, 4, 13, 6, 7, 11, 13, 10, 11, 2, 3, 4, 18, 6, 7, 2, 3, 4, 2, 2, 3, 4, 6, 6, 7, 18, 10, 10, 11, 13, 2, 2, 3, 4, 6, 6, 7, 21, 2, 3, 4, 13, 2, 3, 4, 17, 6, 7, 2, 3, 2, 3, 4, 2, 3, 4, 10, 6, 7, 2, 3, 4, 11, 6, 7, 17, 18, 10, 11, 18, 13, 31, 21, 37, 2, 3, 4, 31, 6, 7]
private theorem chunk0_ok : checkRange 4 chunk0 = true := by rfl
private theorem chunk0_len : chunk0.length = 100 := by rfl
private def chunk1 : List ℕ := [2, 3, 4, 11, 6, 7, 40, 2, 3, 4, 18, 6, 7, 21, 37, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 2, 3, 4, 13, 6, 7, 18, 17, 10, 2, 2, 3, 4, 2, 3, 4, 18, 6, 2, 2, 3, 4, 6, 6, 7, 17, 10, 10, 11, 13, 13, 41, 21, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 37, 13, 31, 17, 18, 17, 18, 2, 3, 4, 75, 6, 7, 41, 52, 10, 11, 2, 3, 4, 75, 6, 2, 3, 4, 10, 6, 7, 2, 3]
private theorem chunk1_ok : checkRange 104 chunk1 = true := by rfl
private theorem chunk1_len : chunk1.length = 100 := by rfl
private def chunk2 : List ℕ := [4, 11, 6, 7, 72, 64, 10, 11, 18, 13, 52, 21, 37, 17, 18, 40, 31, 21, 60, 96, 64, 31, 37, 81, 109, 40, 41, 31, 53, 96, 40, 41, 96, 37, 102, 60, 40, 41, 53, 64, 117, 2, 3, 4, 102, 2, 3, 4, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 17, 13, 72, 17, 18, 17, 18, 21, 72, 21, 31, 75, 136, 117, 31, 117, 37, 31, 136, 31, 2, 2, 3, 4, 6, 6, 7, 41, 10, 10, 11, 13, 13, 137, 109, 17, 17, 18, 52, 21]
private theorem chunk2_ok : checkRange 204 chunk2 = true := by rfl
private theorem chunk2_len : chunk2.length = 100 := by rfl
private def chunk3 : List ℕ := [21, 53, 117, 60, 119, 109, 60, 64, 60, 31, 31, 72, 64, 70, 75, 37, 37, 127, 40, 40, 41, 75, 2, 3, 4, 2, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 2, 3, 4, 17, 6, 7, 18, 21, 10, 11, 70, 13, 72, 31, 109, 17, 18, 31, 117, 21, 119, 81, 37, 37, 119, 37, 40, 41, 2, 3, 4, 179, 6, 7, 52, 37, 10, 11, 40, 13, 52, 53, 60, 17, 18, 60, 60, 21, 2, 3, 4, 53, 6, 7, 72, 70, 10, 11, 60, 13, 72, 75]
private theorem chunk3_ok : checkRange 304 chunk3 = true := by rfl
private theorem chunk3_len : chunk3.length = 100 := by rfl
private def chunk4 : List ℕ := [64, 17, 18, 160, 2, 3, 4, 81, 6, 7, 162, 75, 10, 11, 136, 13, 52, 53, 140, 17, 18, 37, 2, 3, 4, 41, 6, 7, 64, 109, 10, 11, 96, 13, 70, 109, 52, 2, 3, 4, 2, 3, 4, 41, 6, 7, 11, 127, 10, 11, 127, 2, 3, 4, 2, 3, 4, 37, 6, 2, 3, 4, 10, 6, 7, 13, 17, 10, 11, 17, 13, 145, 37, 21, 17, 18, 41, 2, 3, 4, 31, 6, 7, 31, 64, 10, 11, 52, 13, 37, 41, 53, 17, 18, 37, 60, 21, 40, 41, 64]
private theorem chunk4_ok : checkRange 404 chunk4 = true := by rfl
private theorem chunk4_len : chunk4.length = 100 := by rfl
private def chunk5 : List ℕ := [136, 52, 53, 119, 52, 53, 31, 72, 70, 52, 53, 109, 37, 64, 194, 40, 41, 60, 194, 70, 136, 64, 70, 200, 72, 189, 162, 52, 53, 72, 81, 96, 75, 81, 96, 60, 200, 2, 3, 4, 2, 3, 4, 179, 6, 7, 11, 72, 10, 11, 75, 13, 17, 18, 102, 17, 18, 119, 109, 21, 140, 109, 127, 179, 162, 127, 31, 243, 119, 31, 247, 96, 37, 189, 117, 37, 41, 102, 40, 41, 145, 146, 162, 145, 109, 136, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 60, 13]
private theorem chunk5_ok : checkRange 504 chunk5 = true := by rfl
private theorem chunk5_len : chunk5.length = 100 := by rfl
private def chunk6 : List ℕ := [162, 17, 18, 2, 3, 4, 282, 6, 7, 160, 72, 2, 3, 4, 13, 6, 7, 31, 17, 10, 11, 37, 13, 37, 40, 2, 3, 4, 179, 6, 7, 96, 31, 10, 11, 160, 13, 53, 37, 53, 17, 18, 2, 3, 4, 243, 6, 7, 64, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 21, 13, 40, 17, 18, 17, 18, 21, 60, 21, 31, 137, 64, 136, 52, 53, 37, 31, 70, 31, 41, 81, 60, 37, 247, 37, 40, 41, 40, 41, 327, 52, 53, 330, 72, 247, 96, 75, 52]
private theorem chunk6_ok : checkRange 604 chunk6 = true := by rfl
private theorem chunk6_len : chunk6.length = 100 := by rfl
private def chunk7 : List ℕ := [53, 52, 53, 102, 2, 3, 4, 60, 6, 7, 70, 64, 2, 3, 4, 13, 6, 2, 3, 4, 10, 6, 7, 13, 75, 10, 11, 17, 13, 145, 81, 21, 2, 3, 4, 200, 6, 7, 137, 37, 10, 11, 40, 13, 160, 96, 31, 17, 18, 102, 40, 21, 37, 2, 3, 4, 41, 6, 7, 119, 137, 10, 11, 53, 13, 179, 64, 37, 17, 18, 40, 41, 21, 189, 64, 60, 127, 75, 194, 64, 70, 243, 31, 53, 2, 3, 4, 72, 6, 7, 60, 40, 10, 11, 64, 13, 81, 340, 96, 17]
private theorem chunk7_ok : checkRange 704 chunk7 = true := by rfl
private theorem chunk7_len : chunk7.length = 100 := by rfl
private def chunk8 : List ℕ := [18, 2, 3, 4, 53, 6, 7, 160, 388, 2, 3, 4, 13, 6, 7, 64, 17, 10, 11, 37, 13, 2, 3, 4, 17, 6, 7, 117, 21, 10, 11, 247, 13, 247, 52, 53, 17, 18, 31, 40, 21, 194, 60, 194, 37, 388, 2, 3, 2, 2, 3, 4, 6, 6, 7, 11, 10, 10, 11, 2, 3, 4, 18, 6, 7, 18, 136, 10, 2, 3, 4, 52, 6, 7, 17, 18, 10, 11, 2, 3, 4, 37, 6, 7, 18, 2, 3, 4, 31, 6, 7, 72, 162, 10, 11, 96, 13, 2, 3, 4]
private theorem chunk8_ok : checkRange 804 chunk8 = true := by rfl
private theorem chunk8_len : chunk8.length = 100 := by rfl
private def chunk9 : List ℕ := [17, 6, 7, 37, 21, 10, 11, 31, 13, 52, 53, 64, 17, 18, 31, 96, 21, 41, 52, 53, 37, 64, 75, 40, 41, 81, 31, 70, 52, 53, 64, 282, 37, 324, 127, 40, 41, 328, 72, 140, 64, 75, 96, 60, 137, 146, 70, 52, 53, 102, 327, 75, 145, 70, 252, 60, 2, 3, 4, 64, 6, 2, 3, 4, 10, 6, 7, 13, 102, 2, 3, 4, 13, 6, 7, 21, 17, 10, 11, 2, 3, 4, 136, 6, 7, 18, 140, 10, 11, 145, 2, 2, 3, 4, 6, 6, 7, 102, 10, 10]
private theorem chunk9_ok : checkRange 904 chunk9 = true := by rfl
private theorem chunk9_len : chunk9.length = 100 := by rfl
private def chunk10 : List ℕ := [11, 13, 2, 3, 4, 2, 3, 4, 31, 6, 7, 11, 53, 10, 11, 368, 13, 17, 18, 31, 17, 18, 127, 64, 21, 37, 37, 60, 40, 40, 41, 31, 137, 189, 31, 81, 160, 37, 162, 72, 37, 41, 53, 40, 41, 162, 189, 70, 60, 60, 96, 194, 52, 53, 247, 52, 53, 162, 70, 70, 60, 72, 179, 60, 64, 189, 200, 64, 109, 81, 2, 3, 4, 2, 3, 4, 109, 6, 7, 11, 479, 10, 11, 200, 13, 17, 18, 243, 17, 18, 102, 2, 3, 4, 117, 6, 7, 109, 109, 10]
private theorem chunk10_ok : checkRange 1004 chunk10 = true := by rfl
private theorem chunk10_len : chunk10.length = 100 := by rfl
private def chunk11 : List ℕ := [11, 282, 13, 136, 127, 37, 17, 18, 37, 41, 21, 40, 41, 136, 137, 127, 127, 117, 252, 2, 3, 4, 119, 6, 7, 136, 37, 10, 11, 40, 13, 60, 64, 145, 17, 18, 136, 137, 21, 136, 72, 52, 53, 72, 442, 2, 3, 4, 31, 6, 7, 162, 2, 2, 3, 4, 6, 6, 7, 70, 10, 10, 11, 13, 13, 162, 189, 17, 17, 18, 53, 21, 2, 3, 4, 328, 6, 7, 189, 179, 10, 11, 31, 13, 41, 96, 340, 17, 18, 72, 40, 21, 41, 327, 194, 52, 53, 194, 81, 590]
private theorem chunk11_ok : checkRange 1104 chunk11 = true := by rfl
private theorem chunk11_len : chunk11.length = 100 := by rfl
private def chunk12 : List ℕ := [200, 31, 52, 52, 53, 137, 117, 2, 3, 4, 40, 2, 3, 4, 64, 6, 2, 3, 4, 10, 6, 7, 13, 18, 10, 11, 2, 3, 4, 140, 6, 7, 18, 162, 10, 11, 31, 13, 250, 96, 31, 17, 18, 243, 2, 3, 4, 96, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 18, 13, 53, 17, 18, 17, 18, 21, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 75, 13, 40, 17, 18, 17, 18, 21, 40, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10]
private theorem chunk12_ok : checkRange 1204 chunk12 = true := by rfl
private theorem chunk12_len : chunk12.length = 100 := by rfl
private def chunk13 : List ℕ := [11, 53, 13, 37, 17, 2, 3, 4, 21, 6, 7, 102, 64, 10, 11, 145, 13, 2, 2, 3, 2, 3, 4, 2, 3, 4, 10, 6, 7, 11, 41, 10, 2, 3, 4, 2, 3, 4, 17, 6, 7, 11, 21, 2, 2, 3, 4, 6, 6, 7, 17, 10, 10, 11, 2, 3, 4, 41, 6, 7, 18, 31, 10, 2, 3, 4, 651, 6, 2, 3, 4, 10, 6, 7, 2, 3, 2, 3, 4, 7, 6, 7, 10, 2, 3, 2, 3, 4, 7, 2, 3, 4, 11, 6, 7, 21, 13, 10, 11, 18]
private theorem chunk13_ok : checkRange 1304 chunk13 = true := by rfl
private theorem chunk13_len : chunk13.length = 100 := by rfl
private def chunk14 : List ℕ := [13, 18, 21, 31, 17, 18, 40, 41, 21, 37, 2, 3, 4, 41, 6, 7, 64, 75, 10, 11, 37, 13, 41, 40, 2, 3, 4, 40, 6, 2, 2, 3, 4, 6, 6, 7, 53, 10, 10, 11, 2, 3, 4, 21, 6, 7, 18, 60, 10, 11, 109, 13, 119, 31, 102, 17, 18, 70, 31, 21, 2, 3, 4, 41, 6, 7, 136, 40, 10, 11, 96, 13, 64, 140, 52, 17, 18, 96, 2, 3, 4, 53, 6, 7, 627, 102, 10, 2, 3, 4, 52, 6, 7, 17, 18, 10, 11, 21, 13, 41]
private theorem chunk14_ok : checkRange 1404 chunk14 = true := by rfl
private theorem chunk14_len : chunk14.length = 100 := by rfl
private def chunk15 : List ℕ := [72, 127, 17, 18, 96, 189, 21, 31, 70, 2, 3, 2, 3, 4, 7, 6, 7, 10, 11, 10, 11, 140, 13, 96, 17, 18, 17, 18, 21, 53, 21, 109, 145, 75, 96, 127, 60, 52, 31, 81, 2, 3, 4, 160, 6, 7, 37, 40, 2, 3, 4, 13, 6, 7, 96, 17, 10, 11, 136, 13, 53, 52, 53, 2, 3, 4, 2, 2, 3, 4, 6, 6, 7, 64, 10, 10, 11, 13, 13, 18, 247, 17, 17, 18, 75, 2, 3, 4, 81, 6, 7, 53, 31, 10, 11, 31, 13, 189, 37, 53]
private theorem chunk15_ok : checkRange 1504 chunk15 = true := by rfl
private theorem chunk15_len : chunk15.length = 100 := by rfl
private def chunk16 : List ℕ := [17, 18, 37, 96, 21, 40, 41, 179, 70, 102, 64, 102, 127, 2, 3, 4, 52, 6, 7, 81, 37, 10, 11, 40, 2, 3, 4, 81, 6, 7, 145, 70, 10, 11, 70, 13, 53, 72, 162, 17, 18, 653, 31, 21, 137, 81, 81, 64, 37, 140, 755, 2, 3, 4, 145, 6, 7, 96, 75, 10, 11, 96, 13, 41, 53, 119, 17, 18, 327, 160, 21, 60, 250, 109, 52, 53, 200, 250, 117, 96, 31, 70, 60, 72, 119, 102, 37, 439, 127, 40, 41, 127, 70, 327, 72, 406, 189, 75, 137, 327]
private theorem chunk16_ok : checkRange 1604 chunk16 = true := by rfl
private theorem chunk16_len : chunk16.length = 100 := by rfl
private def chunk17 : List ℕ := [117, 52, 53, 81, 140, 2, 2, 3, 4, 6, 6, 7, 340, 10, 10, 11, 13, 13, 96, 70, 17, 17, 18, 140, 21, 21, 162, 162, 117, 146, 81, 109, 194, 590, 31, 31, 328, 252, 127, 117, 37, 37, 368, 40, 40, 41, 200, 136, 137, 127, 189, 102, 243, 189, 189, 2, 3, 4, 109, 6, 7, 200, 140, 2, 3, 4, 13, 6, 7, 388, 17, 10, 11, 70, 13, 72, 72, 194, 17, 18, 406, 243, 21, 200, 31, 81, 137, 406, 250, 140, 37, 282, 31, 40, 41, 146, 250, 456, 37, 96]
private theorem chunk17_ok : checkRange 1704 chunk17 = true := by rfl
private theorem chunk17_len : chunk17.length = 100 := by rfl
private def chunk18 : List ℕ := [96, 40, 41, 327, 243, 52, 53, 243, 243, 160, 388, 162, 109, 52, 53, 250, 194, 64, 613, 453, 117, 60, 119, 70, 870, 64, 243, 453, 75, 283, 127, 70, 424, 72, 2, 3, 4, 328, 6, 7, 136, 137, 10, 11, 140, 13, 282, 282, 145, 17, 18, 424, 424, 21, 243, 102, 588, 96, 247, 613, 479, 250, 109, 31, 160, 162, 162, 439, 2, 3, 4, 605, 6, 7, 252, 368, 10, 11, 117, 13, 119, 453, 179, 17, 18, 53, 340, 21, 127, 136, 137, 2, 3, 4, 283, 6, 7, 31, 137, 10]
private theorem chunk18_ok : checkRange 1804 chunk18 = true := by rfl
private theorem chunk18_len : chunk18.length = 100 := by rfl
private def chunk19 : List ℕ := [11, 140, 13, 37, 72, 283, 17, 18, 542, 424, 21, 328, 644, 81, 368, 162, 542, 479, 52, 53, 31, 160, 539, 162, 439, 542, 37, 442, 96, 40, 41, 282, 179, 368, 102, 324, 70, 461, 72, 328, 179, 52, 53, 613, 406, 627, 243, 81, 439, 60, 189, 119, 330, 64, 250, 194, 252, 605, 734, 70, 453, 72, 96, 456, 75, 456, 539, 406, 102, 137, 2, 3, 4, 324, 6, 7, 327, 145, 10, 11, 442, 13, 714, 117, 651, 17, 18, 283, 424, 21, 368, 102, 160, 127, 2, 3, 4, 539, 6, 7]
private theorem chunk19_ok : checkRange 1904 chunk19 = true := by rfl
private theorem chunk19_len : chunk19.length = 100 := by rfl
private def chunk20 : List ℕ := [247, 627, 10, 11, 243, 13, 117, 424, 40, 17, 18, 145, 146, 21, 453, 539, 127, 368, 453, 653, 52, 53, 439, 31, 539, 136, 137, 324, 60, 37, 327, 327, 40, 41, 145, 146, 283, 388, 70, 456, 72, 613, 755, 75, 52, 53, 424, 706, 539, 81, 439, 162, 60, 442, 627, 189, 64, 811, 706, 651, 194, 439, 70, 605, 72, 627, 200, 75, 179, 803, 102, 368, 368, 81, 850, 243, 734, 109, 189, 247, 327, 328, 250, 194, 252, 117, 714, 119, 96, 200, 479, 330, 388, 340, 102, 127, 755, 588, 613, 590]
private theorem chunk20_ok : checkRange 2004 chunk20 = true := by rfl
private theorem chunk20_len : chunk20.length = 100 := by rfl
private def chunk21 : List ℕ := [539, 109, 453, 539, 136, 137, 542, 542, 140, 117, 406, 119, 605, 145, 146, 283, 250, 734, 252, 127, 613, 368, 539, 899, 803, 542, 588, 424, 136, 137, 162, 981, 140, 706, 588, 848, 247, 145, 146, 250, 851, 252, 439, 439, 706, 442, 442, 179, 282, 283, 539, 590, 160, 542, 162, 590, 324, 189, 651, 327, 328, 539, 194, 755, 461, 461, 605, 406, 200, 605, 605, 179, 283, 590, 613, 803, 861, 424, 613, 861, 850, 189, 479, 479, 803, 424, 194, 963, 539, 651, 324, 542, 200, 327, 328, 442, 330, 651, 811, 588]
private theorem chunk21_ok : checkRange 2104 chunk21 = true := by rfl
private theorem chunk21_len : chunk21.length = 100 := by rfl
private def chunk22 : List ℕ := [368, 590, 850, 442, 719, 644, 340, 993, 644, 456, 588, 243, 590, 324, 453, 247, 327, 328, 250, 330, 252, 714, 461, 714, 613, 803, 719, 605, 719, 340, 803, 755, 479, 811, 368, 243, 653, 588, 406, 247, 479, 734, 250, 539, 252, 542, 542, 958, 861, 627, 282, 283, 706, 870, 388, 644, 424, 368, 850, 851, 714, 803, 613, 880, 653, 719, 644, 706, 887, 811, 706, 439, 406, 651, 282, 283, 627, 388, 714, 714, 719, 823, 899, 719, 719, 453, 848, 811, 456, 706, 424, 588, 324, 461, 590, 327, 328, 714, 330, 734]
private theorem chunk22_ok : checkRange 2204 chunk22 = true := by rfl
private theorem chunk22_len : chunk22.length = 100 := by rfl
private def chunk23 : List ℕ := [539, 755, 653, 542, 963, 439, 848, 880, 340, 605, 803, 479, 803, 424, 887, 887, 324, 613, 811, 327, 328, 899, 330, 971, 786, 714, 850, 461, 439, 963, 627, 442, 340, 848, 992, 850, 368, 861, 755, 958, 1007, 588, 453, 590, 963, 456, 861, 644, 644, 588, 461, 590, 971, 981, 651, 651, 388, 653, 605, 850, 368, 823, 981, 714, 803, 880, 605, 803, 479, 786, 861, 539, 811, 992, 406, 811, 811, 755, 1004, 870, 388, 1007, 1093, 734, 823, 958, 803, 823, 627, 851, 963, 963, 424, 971, 811, 1147, 850, 644, 406, 861]
private theorem chunk23_ok : checkRange 2304 chunk23 = true := by rfl
private theorem chunk23_len : chunk23.length = 100 := by rfl
private def chunk24 : List ℕ := [992, 963, 1072, 981, 651, 539, 653, 439, 542, 706, 442, 850, 651, 848, 653, 850, 424, 714, 714, 981, 588, 453, 590, 719, 456, 803, 861, 1075, 539, 461, 992, 439, 1004, 811, 442, 786, 1075, 605, 734, 963, 1174, 880, 1004, 958, 861, 453, 1072, 479, 456, 1075, 992, 887, 803, 461, 588, 1072, 590, 981, 755, 627, 811, 850, 851, 880, 899, 958, 981, 706, 992, 993, 848, 479, 719, 851, 1093, 714, 644, 588, 971, 590, 719, 870, 899, 651, 1154, 653, 1218, 734, 981, 786, 786, 880, 870, 627, 605, 734, 958, 848, 887, 850]
private theorem chunk24_ok : checkRange 2404 chunk24 = true := by rfl
private theorem chunk24_len : chunk24.length = 100 := by rfl
private def chunk25 : List ℕ := [851, 963, 613, 1075, 958, 1218, 803, 539, 755, 887, 542, 1004, 1209, 1004, 811, 811, 627, 651, 1250, 653, 1093, 899, 958, 958, 963, 1209, 823, 823, 963, 880, 992, 539, 971, 644, 542, 971, 887, 1154, 706, 786, 651, 958, 653, 1121, 1228, 981, 714, 786, 899, 1121, 1004, 719, 848, 850, 850, 851, 588, 992, 590, 1121, 1075, 1174, 1154, 1155, 803, 861, 734, 1246, 1004, 958, 1209, 1007, 706, 605, 870, 992, 823, 1155, 1093, 1072, 588, 613, 590, 880, 823, 719, 1270, 755, 1246, 1228, 887, 887, 981, 971, 1213, 627, 1174, 605, 1246, 1218]
private theorem chunk25_ok : checkRange 2504 chunk25 = true := by rfl
private theorem chunk25_len : chunk25.length = 100 := by rfl
private def chunk26 : List ℕ := [734, 848, 899, 714, 851, 613, 1121, 958, 719, 848, 1072, 850, 644, 1075, 861, 993, 1250, 1209, 786, 627, 971, 653, 861, 734, 1250, 1307, 1004, 1246, 1121, 1007, 981, 870, 1147, 880, 1293, 803, 644, 1072, 1272, 1075, 887, 880, 993, 651, 755, 653, 1218, 1209, 887, 1307, 1174, 1213, 786, 1004, 1093, 823, 1007, 1093, 1075, 1121, 899, 958, 958, 1154, 1155, 1291, 963, 963, 1246, 803, 1337, 1213, 1250, 1246, 706, 786, 1093, 811, 1250, 1252, 848, 1174, 714, 851, 981, 981, 1075, 719, 1250, 823, 1252, 1319, 803, 861, 1072, 992, 992, 993, 706, 1272]
private theorem chunk26_ok : checkRange 2604 chunk26 = true := by rfl
private theorem chunk26_len : chunk26.length = 100 := by rfl
private def chunk27 : List ℕ := [811, 1155, 734, 1218, 1093, 1322, 714, 1004, 1004, 1322, 1007, 719, 823, 1228, 848, 1093, 850, 851, 1154, 887, 1155, 1072, 1213, 755, 963, 1218, 734, 861, 1252, 1291, 1147, 899, 971, 1325, 981, 1174, 870, 848, 1155, 850, 851, 1319, 981, 1121, 1322, 992, 880, 755, 1272, 1291, 861, 1213, 1325, 887, 786, 1209, 1218, 1004, 1147, 870, 1007, 1252, 1334, 1325, 1218, 899, 1155, 1291, 1007, 880, 1121, 803, 1334, 1209, 1209, 1072, 887, 1155, 786, 811, 1322, 1272, 1218, 1218, 1246, 1174, 1378, 1365, 899, 1228, 958, 823, 1209, 1228, 1356, 803, 1093, 1093, 1252, 1391]
private theorem chunk27_ok : checkRange 2704 chunk27 = true := by rfl
private theorem chunk27_len : chunk27.length = 100 := by rfl
private def chunk28 : List ℕ := [1291, 1218, 1293, 811, 1155, 1320, 1378, 1246, 1270, 1387, 1246, 1228, 1385, 981, 1250, 823, 848, 1252, 850, 851, 1209, 1345, 1337, 1174, 958, 993, 1319, 1320, 1075, 861, 1345, 1209, 1325, 1072, 1270, 1213, 1004, 971, 870, 1007, 848, 1334, 850, 851, 1337, 1307, 1093, 958, 880, 1391, 1147, 1147, 963, 861, 1093, 887, 1291, 1154, 992, 993, 971, 1250, 870, 1252, 1426, 1319, 1320, 899, 1246, 1431, 981, 1307, 880, 1007, 1121, 1337, 1293, 1174, 1174, 887, 1319, 992, 993, 1272, 1319, 1320, 1322, 1322, 1412, 1325, 1307, 899, 1270, 1004, 1272, 1246, 1007, 1412, 1334, 1250]
private theorem chunk28_ok : checkRange 2804 chunk28 = true := by rfl
private theorem chunk28_len : chunk28.length = 100 := by rfl
private def chunk29 : List ℕ := [1147, 1252, 1291, 1320, 1072, 1322, 1345, 1075, 1147, 1345, 1345, 1346, 1209, 1209, 1376, 1154, 1155, 1213, 1307, 1270, 1337, 1218, 1218, 1385, 1378, 1093, 958, 1174, 1345, 1307, 1319, 963, 1228, 1322, 1370, 1174, 1325, 1376, 1072, 971, 1291, 1075, 1293, 1378, 1322, 1334, 1385, 1325, 1337, 981, 958, 1387, 1387, 1121, 1250, 963, 1252, 1346, 1412, 1093, 992, 993, 1209, 971, 1075, 1480, 1213, 1345, 1319, 1320, 1209, 1218, 1004, 981, 1213, 1007, 1272, 1412, 1356, 1147, 1442, 1228, 1093, 1334, 992, 993, 1154, 1121, 1442, 1228, 1426, 1426, 1370, 1432, 1291, 1291, 1004]
private theorem chunk29_ok : checkRange 2904 chunk29 = true := by rfl
private theorem chunk29_len : chunk29.length = 97 := by rfl

theorem OMA.solution : OMA.R_oeis_a242879_R1.H1 := by
  intro n hn1 hn2
  if h0 : n < 104 then
    exact checkRange_sound 4 chunk0 chunk0_ok n (by omega) (by rw [chunk0_len]; omega)
  else
  if h1 : n < 204 then
    exact checkRange_sound 104 chunk1 chunk1_ok n (by omega) (by rw [chunk1_len]; omega)
  else
  if h2 : n < 304 then
    exact checkRange_sound 204 chunk2 chunk2_ok n (by omega) (by rw [chunk2_len]; omega)
  else
  if h3 : n < 404 then
    exact checkRange_sound 304 chunk3 chunk3_ok n (by omega) (by rw [chunk3_len]; omega)
  else
  if h4 : n < 504 then
    exact checkRange_sound 404 chunk4 chunk4_ok n (by omega) (by rw [chunk4_len]; omega)
  else
  if h5 : n < 604 then
    exact checkRange_sound 504 chunk5 chunk5_ok n (by omega) (by rw [chunk5_len]; omega)
  else
  if h6 : n < 704 then
    exact checkRange_sound 604 chunk6 chunk6_ok n (by omega) (by rw [chunk6_len]; omega)
  else
  if h7 : n < 804 then
    exact checkRange_sound 704 chunk7 chunk7_ok n (by omega) (by rw [chunk7_len]; omega)
  else
  if h8 : n < 904 then
    exact checkRange_sound 804 chunk8 chunk8_ok n (by omega) (by rw [chunk8_len]; omega)
  else
  if h9 : n < 1004 then
    exact checkRange_sound 904 chunk9 chunk9_ok n (by omega) (by rw [chunk9_len]; omega)
  else
  if h10 : n < 1104 then
    exact checkRange_sound 1004 chunk10 chunk10_ok n (by omega) (by rw [chunk10_len]; omega)
  else
  if h11 : n < 1204 then
    exact checkRange_sound 1104 chunk11 chunk11_ok n (by omega) (by rw [chunk11_len]; omega)
  else
  if h12 : n < 1304 then
    exact checkRange_sound 1204 chunk12 chunk12_ok n (by omega) (by rw [chunk12_len]; omega)
  else
  if h13 : n < 1404 then
    exact checkRange_sound 1304 chunk13 chunk13_ok n (by omega) (by rw [chunk13_len]; omega)
  else
  if h14 : n < 1504 then
    exact checkRange_sound 1404 chunk14 chunk14_ok n (by omega) (by rw [chunk14_len]; omega)
  else
  if h15 : n < 1604 then
    exact checkRange_sound 1504 chunk15 chunk15_ok n (by omega) (by rw [chunk15_len]; omega)
  else
  if h16 : n < 1704 then
    exact checkRange_sound 1604 chunk16 chunk16_ok n (by omega) (by rw [chunk16_len]; omega)
  else
  if h17 : n < 1804 then
    exact checkRange_sound 1704 chunk17 chunk17_ok n (by omega) (by rw [chunk17_len]; omega)
  else
  if h18 : n < 1904 then
    exact checkRange_sound 1804 chunk18 chunk18_ok n (by omega) (by rw [chunk18_len]; omega)
  else
  if h19 : n < 2004 then
    exact checkRange_sound 1904 chunk19 chunk19_ok n (by omega) (by rw [chunk19_len]; omega)
  else
  if h20 : n < 2104 then
    exact checkRange_sound 2004 chunk20 chunk20_ok n (by omega) (by rw [chunk20_len]; omega)
  else
  if h21 : n < 2204 then
    exact checkRange_sound 2104 chunk21 chunk21_ok n (by omega) (by rw [chunk21_len]; omega)
  else
  if h22 : n < 2304 then
    exact checkRange_sound 2204 chunk22 chunk22_ok n (by omega) (by rw [chunk22_len]; omega)
  else
  if h23 : n < 2404 then
    exact checkRange_sound 2304 chunk23 chunk23_ok n (by omega) (by rw [chunk23_len]; omega)
  else
  if h24 : n < 2504 then
    exact checkRange_sound 2404 chunk24 chunk24_ok n (by omega) (by rw [chunk24_len]; omega)
  else
  if h25 : n < 2604 then
    exact checkRange_sound 2504 chunk25 chunk25_ok n (by omega) (by rw [chunk25_len]; omega)
  else
  if h26 : n < 2704 then
    exact checkRange_sound 2604 chunk26 chunk26_ok n (by omega) (by rw [chunk26_len]; omega)
  else
  if h27 : n < 2804 then
    exact checkRange_sound 2704 chunk27 chunk27_ok n (by omega) (by rw [chunk27_len]; omega)
  else
  if h28 : n < 2904 then
    exact checkRange_sound 2804 chunk28 chunk28_ok n (by omega) (by rw [chunk28_len]; omega)
  else
  exact checkRange_sound 2904 chunk29 chunk29_ok n (by omega) (by rw [chunk29_len]; omega)
