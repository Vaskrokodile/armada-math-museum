import OMAReductions.R_oeis_a401805_R1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def smallPrimesNo23 : List ℕ :=
  [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211]

private def excList : List ℕ :=
  [739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807]

private def hasSmallDiv13 (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13].any (fun d => decide (d < q) && decide (q % d = 0))

private lemma not_prime_of_hasSmallDiv13 {q : ℕ} (hq : q.Prime) (h : hasSmallDiv13 q = true) : False := by
  simp only [hasSmallDiv13, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨d, hdmem, hdlt, hdmod⟩
  have hdvd : d ∣ q := Nat.dvd_of_mod_eq_zero hdmod
  have hd2 : 2 ≤ d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hdmem
    rcases hdmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

private def checkSmallPrimesRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let q := lo + n
    (decide (q < 2) || hasSmallDiv13 q || smallPrimes.contains q) && checkSmallPrimesRange lo n

private lemma checkSmallPrimesRange_sound (lo : ℕ) : ∀ (n q : ℕ),
    checkSmallPrimesRange lo n = true → lo ≤ q → q < lo + n → q.Prime → q ∈ smallPrimes
  | 0, _, _, h1, h2, _ => by omega
  | n + 1, q, h, h1, h2, hq => by
    simp only [checkSmallPrimesRange, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, List.contains_eq_mem] at h
    rcases Nat.lt_or_eq_of_le (by omega : q ≤ lo + n) with hlt | rfl
    · exact checkSmallPrimesRange_sound lo n q h.2 h1 hlt hq
    · rcases h.1 with (hsmall | hdiv) | hmem
      · have := hq.two_le; omega
      · exact absurd (not_prime_of_hasSmallDiv13 hq hdiv) id
      · exact hmem

private lemma sp_range0 : checkSmallPrimesRange 0 55 = true := by decide
private lemma sp_range1 : checkSmallPrimesRange 55 55 = true := by decide
private lemma sp_range2 : checkSmallPrimesRange 110 55 = true := by decide
private lemma sp_range3 : checkSmallPrimesRange 165 55 = true := by decide

private lemma prime_le_216_mem {q : ℕ} (hqle : q ≤ 216) (hq : q.Prime) : q ∈ smallPrimes := by
  by_cases hs_110 : q < 110
  · by_cases hs_55 : q < 55
    · exact checkSmallPrimesRange_sound 0 55 q sp_range0 (by omega) (by omega) hq
    · exact checkSmallPrimesRange_sound 55 55 q sp_range1 (by omega) (by omega) hq
  · by_cases hs_165 : q < 165
    · exact checkSmallPrimesRange_sound 110 55 q sp_range2 (by omega) (by omega) hq
    · exact checkSmallPrimesRange_sound 165 55 q sp_range3 (by omega) (by omega) hq

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSorted (b :: t)

private lemma smallPrimesNo23_sorted : isSorted smallPrimesNo23 = true := by decide

private lemma mem_le_of_sorted : ∀ (ds : List ℕ) (a x : ℕ),
    isSorted (a :: ds) = true → x ∈ a :: ds → a ≤ x
  | [], _, _, _, hmem => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  | b :: t, a, x, hs, hmem => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at hs
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · exact le_rfl
    · have hbx := mem_le_of_sorted t b x hs.2 hmem'
      omega

private def isPrimeFastAux (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => if n < d * d then true else decide (n % d ≠ 0) && isPrimeFastAux n ds

private lemma isPrimeFastAux_sound (n : ℕ) : ∀ (ds : List ℕ),
    isSorted ds = true → isPrimeFastAux n ds = true →
    ∀ d ∈ ds, n < d * d ∨ n % d ≠ 0
  | [], _, _, d, hd => by simp at hd
  | d0 :: ds, hs, haux, d, hd => by
    unfold isPrimeFastAux at haux
    split_ifs at haux with hlt
    · left
      have hd0 : d0 ≤ d := mem_le_of_sorted ds d0 d hs hd
      nlinarith
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at haux
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact Or.inr haux.1
      · have hs' : isSorted ds = true := by
          cases ds with
          | nil => rfl
          | cons b t => simp only [isSorted, Bool.and_eq_true] at hs; exact hs.2
        exact isPrimeFastAux_sound n ds hs' haux.2 d hd'

private def isPrimeFastNo23 (n : ℕ) : Bool :=
  isPrimeFastAux n smallPrimesNo23

private lemma prime_of_smallPrimesNo23 {n : ℕ} (hn2 : 2 ≤ n) (hn46807 : n ≤ 46807)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0)
    (hall : isPrimeFastNo23 n = true) :
    n.Prime := by
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmin_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmin_le216 : n.minFac ≤ 216 := by nlinarith
  have hmem : n.minFac ∈ smallPrimes := prime_le_216_mem hmin_le216 hmin_prime
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hmin_dvd
  have hmem_no23 : n.minFac ∈ smallPrimesNo23 := by
    rcases List.mem_cons.mp hmem with h_eq2 | hmem'
    · rw [h_eq2] at hmod; exact absurd hmod h2
    · rcases List.mem_cons.mp hmem' with h_eq3 | hmem''
      · rw [h_eq3] at hmod; exact absurd hmod h3
      · exact hmem''
  have hcheck := isPrimeFastAux_sound n smallPrimesNo23 smallPrimesNo23_sorted hall n.minFac hmem_no23
  rcases hcheck with hlt | hne
  · nlinarith
  · exact hne hmod

private def checkOne (p w : ℕ) : Bool :=
  if w == 0 then
    decide (p = 1) || excList.contains p
  else if w % 2 == 1 then
    let d := w / 2
    decide (1 < d) && decide (d < p) && decide (p % d = 0)
  else
    let m := w / 2 - 1
    let t := (3 * m + 1) * (3 * m + 2)
    let q := p - t
    decide (t + 5 ≤ p) && isPrimeFastNo23 q && isPrimeFastNo23 (q + 2)

private def checkList (k : ℕ) : List ℕ → Bool
  | [] => true
  | w :: ws => checkOne (6 * k + 1) w && checkList (k + 1) ws

private lemma checkList_sound : ∀ (ws : List ℕ) (k0 k : ℕ),
    checkList k0 ws = true → k0 ≤ k → k < k0 + ws.length →
    ∃ w, checkOne (6 * k + 1) w = true
  | [], _, _, _, _, h2 => by simp at h2; omega
  | w :: ws, k0, k, h, h1, h2 => by
    simp only [checkList, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨w, h.1⟩
    · exact checkList_sound ws (k0 + 1) k h.2 hlt (by simp at h2; omega)

private lemma mod_six_mul_three_add (m : ℕ) : (3 * m + 1) * (3 * m + 2) % 6 = 2 := by
  rw [Nat.mul_mod]
  have h : m % 2 = 0 ∨ m % 2 = 1 := by omega
  rcases h with h | h
  · have h1 : (3 * m + 1) % 6 = 1 := by omega
    have h2 : (3 * m + 2) % 6 = 2 := by omega
    rw [h1, h2]
  · have h1 : (3 * m + 1) % 6 = 4 := by omega
    have h2 : (3 * m + 2) % 6 = 5 := by omega
    rw [h1, h2]

private lemma checkOne_sound {p w : ℕ} (hp : p.Prime) (hp6 : p % 6 = 1) (hp46807 : p ≤ 46807)
    (hnotmem : p ∉ ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} : Set ℕ))
    (hchk : checkOne p w = true) :
    ∃ m : ℕ, (3 * m + 1) * (3 * m + 2) + 5 ≤ p ∧
      (p - (3 * m + 1) * (3 * m + 2)).Prime ∧
      (p - (3 * m + 1) * (3 * m + 2) + 2).Prime := by
  unfold checkOne at hchk
  split_ifs at hchk with hw0 hw1
  · simp only [Bool.or_eq_true, decide_eq_true_eq, List.contains_eq_mem, decide_eq_true_iff] at hchk
    rcases hchk with rfl | hmem
    · exact absurd hp (by decide)
    · exfalso; apply hnotmem
      simpa [excList] using hmem
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hd1, hdp⟩, hdvd⟩
    rcases hp.eq_one_or_self_of_dvd (w / 2) (Nat.dvd_of_mod_eq_zero hdvd) with h1 | hself <;> omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hle, hq⟩, hq2⟩
    refine ⟨w / 2 - 1, hle, ?_, ?_⟩
    · have hm6 := mod_six_mul_three_add (w / 2 - 1)
      have hq_mod6 : (p - (3 * (w / 2 - 1) + 1) * (3 * (w / 2 - 1) + 2)) % 6 = 5 := by omega
      exact prime_of_smallPrimesNo23 (by omega) (by omega) (by omega) (by omega) hq
    · have hm6 := mod_six_mul_three_add (w / 2 - 1)
      have hq2_mod6 : (p - (3 * (w / 2 - 1) + 1) * (3 * (w / 2 - 1) + 2) + 2) % 6 = 1 := by omega
      exact prime_of_smallPrimesNo23 (by omega) (by omega) (by omega) (by omega) hq2

private def chunk0 : List ℕ :=
[
  0, 2, 2, 2, 11, 2, 4, 2, 15, 11, 2, 6, 2, 4, 11, 15, 6, 2, 2, 11, 23, 4, 15, 2, 11,
  2, 4, 6, 27, 11, 2, 23, 2, 2, 11, 4, 15, 10, 2, 11, 2, 27, 23, 15, 11, 2, 12, 2, 35, 11,
  15, 8, 2, 23, 11, 4, 6, 15, 2, 11, 39, 4, 10, 8, 11, 35, 14, 27, 10, 11, 2, 15, 2, 4, 11,
  23, 8, 2, 15, 11, 27, 6, 35, 12, 11, 15, 23, 2, 47, 11, 4, 16, 15, 27, 11, 2, 6, 23, 39, 11
]

private lemma chunk0_len : chunk0.length = 100 := by decide

private lemma chunk0_ok : checkList 0 chunk0 = true := by decide

private def chunk1 : List ℕ :=
[
  2, 14, 10, 2, 11, 8, 15, 2, 23, 11, 2, 47, 6, 15, 11, 12, 35, 39, 8, 11, 15, 8, 12, 0, 11,
  8, 18, 15, 8, 11, 23, 16, 27, 35, 11, 2, 39, 2, 2, 11, 59, 15, 16, 2, 11, 27, 4, 2, 15, 11,
  35, 0, 23, 8, 11, 15, 6, 47, 27, 11, 63, 8, 15, 23, 11, 8, 14, 35, 10, 11, 2, 27, 2, 4, 11,
  2, 15, 2, 4, 11, 47, 6, 2, 15, 11, 23, 6, 16, 8, 11, 15, 63, 2, 39, 11, 4, 23, 15, 59, 11
]

private lemma chunk1_len : chunk1.length = 100 := by decide

private lemma chunk1_ok : checkList 100 chunk1 = true := by decide

private def chunk2 : List ℕ :=
[
  8, 35, 10, 47, 11, 2, 14, 23, 4, 11, 27, 15, 39, 2, 11, 2, 4, 2, 15, 11, 2, 16, 63, 27, 11,
  15, 47, 59, 75, 11, 20, 39, 15, 8, 11, 35, 27, 12, 2, 11, 23, 4, 2, 10, 11, 4, 15, 2, 2, 11,
  39, 23, 35, 15, 11, 14, 59, 6, 12, 11, 15, 16, 23, 0, 11, 75, 8, 15, 2, 11, 2, 4, 47, 23, 11,
  27, 14, 6, 2, 11, 83, 15, 20, 2, 11, 59, 35, 2, 15, 11, 4, 28, 6, 12, 11, 15, 6, 16, 2, 11
]

private lemma chunk2_len : chunk2.length = 100 := by decide

private lemma chunk2_ok : checkList 200 chunk2 = true := by decide

private def chunk3 : List ℕ :=
[
  10, 27, 15, 35, 11, 8, 23, 39, 87, 11, 14, 14, 2, 2, 11, 63, 15, 23, 47, 11, 35, 83, 2, 15, 11,
  2, 39, 27, 23, 11, 15, 6, 12, 2, 11, 22, 4, 15, 2, 11, 27, 47, 6, 59, 11, 39, 63, 2, 2, 11,
  23, 15, 2, 27, 11, 2, 6, 2, 15, 11, 4, 23, 83, 10, 11, 15, 27, 12, 95, 11, 8, 35, 15, 2, 11,
  8, 75, 63, 2, 11, 22, 4, 6, 23, 11, 2, 15, 47, 35, 11, 2, 8, 27, 15, 11, 18, 8, 2, 32, 11
]

private lemma chunk3_len : chunk3.length = 100 := by decide

private lemma chunk3_ok : checkList 300 chunk3 = true := by decide

private def chunk4 : List ℕ :=
[
  15, 59, 39, 83, 11, 23, 6, 15, 63, 11, 47, 14, 22, 75, 11, 95, 23, 16, 27, 11, 10, 15, 35, 12, 11,
  2, 26, 23, 15, 11, 59, 27, 2, 47, 11, 15, 14, 87, 23, 11, 39, 6, 15, 2, 11, 24, 4, 20, 2, 11,
  75, 4, 2, 14, 11, 2, 15, 27, 4, 11, 23, 6, 95, 15, 11, 2, 8, 2, 107, 11, 15, 23, 26, 35, 11,
  0, 6, 15, 39, 11, 87, 16, 23, 27, 11, 83, 18, 75, 59, 11, 35, 15, 20, 23, 11, 2, 27, 39, 15, 11
]

private lemma chunk4_len : chunk4.length = 100 := by decide

private lemma chunk4_ok : checkList 400 chunk4 = true := by decide

private def chunk5 : List ℕ :=
[
  2, 63, 47, 4, 11, 15, 14, 35, 20, 11, 12, 14, 15, 8, 11, 23, 39, 59, 8, 11, 2, 107, 27, 87, 11,
  47, 15, 16, 2, 11, 10, 4, 63, 15, 11, 27, 16, 23, 8, 11, 15, 35, 2, 2, 11, 4, 59, 15, 23, 11,
  2, 6, 6, 4, 11, 2, 95, 30, 35, 11, 2, 15, 2, 63, 11, 2, 87, 83, 15, 11, 23, 47, 10, 39, 11,
  15, 24, 2, 2, 11, 119, 23, 15, 8, 11, 10, 6, 27, 2, 11, 2, 4, 23, 2, 11, 8, 15, 2, 75, 11
]

private lemma chunk5_len : chunk5.length = 100 := by decide

private lemma chunk5_ok : checkList 500 chunk5 = true := by decide

private def chunk6 : List ℕ :=
[
  27, 0, 6, 15, 11, 12, 6, 10, 83, 11, 15, 39, 2, 27, 11, 4, 38, 15, 10, 11, 123, 6, 12, 10, 11,
  23, 27, 107, 2, 11, 39, 15, 22, 59, 11, 75, 23, 2, 15, 11, 47, 14, 2, 35, 11, 15, 6, 23, 30, 11,
  95, 6, 15, 2, 11, 2, 63, 12, 23, 11, 35, 16, 59, 47, 11, 27, 15, 2, 39, 11, 2, 8, 75, 15, 11,
  2, 6, 35, 27, 11, 15, 123, 2, 10, 11, 4, 47, 15, 2, 11, 83, 23, 0, 2, 11, 87, 4, 95, 119, 11
]

private lemma chunk6_len : chunk6.length = 100 := by decide

private lemma chunk6_ok : checkList 600 chunk6 = true := by decide

private def chunk7 : List ℕ :=
[
  8, 15, 23, 2, 11, 2, 39, 2, 15, 11, 2, 35, 2, 23, 11, 15, 6, 27, 63, 11, 59, 6, 15, 2, 11,
  39, 4, 12, 35, 11, 27, 83, 47, 107, 11, 23, 15, 2, 87, 11, 4, 8, 123, 15, 11, 35, 23, 2, 135, 11,
  15, 14, 12, 2, 11, 47, 27, 15, 2, 11, 24, 4, 35, 39, 11, 8, 14, 6, 23, 11, 14, 15, 83, 2, 11,
  2, 4, 10, 15, 11, 63, 87, 27, 75, 11, 15, 107, 2, 10, 11, 23, 95, 15, 8, 11, 27, 35, 36, 2, 11
]

private lemma chunk7_len : chunk7.length = 100 := by decide

private lemma chunk7_ok : checkList 700 chunk7 = true := by decide

private def chunk8 : List ℕ :=
[
  2, 23, 20, 123, 11, 8, 15, 59, 27, 11, 14, 63, 23, 15, 11, 135, 119, 10, 8, 11, 15, 27, 2, 23, 11,
  4, 24, 15, 2, 11, 35, 4, 12, 28, 11, 2, 59, 2, 95, 11, 143, 15, 63, 12, 11, 23, 6, 27, 15, 11,
  2, 24, 10, 4, 11, 15, 23, 75, 39, 11, 27, 14, 15, 14, 11, 59, 18, 23, 8, 11, 47, 16, 2, 27, 11,
  119, 15, 39, 23, 11, 2, 35, 135, 15, 11, 95, 27, 26, 147, 11, 15, 14, 107, 47, 11, 83, 39, 15, 35, 11
]

private lemma chunk8_len : chunk8.length = 100 := by decide

private lemma chunk8_ok : checkList 800 chunk8 = true := by decide

private def chunk9 : List ℕ :=
[
  23, 24, 10, 2, 11, 24, 4, 2, 18, 11, 87, 15, 27, 2, 11, 35, 47, 2, 15, 11, 2, 8, 23, 59, 11,
  15, 6, 26, 28, 11, 18, 75, 15, 23, 11, 63, 83, 10, 27, 11, 2, 26, 2, 2, 11, 107, 15, 10, 12, 11,
  10, 27, 59, 15, 11, 23, 16, 2, 8, 11, 15, 147, 47, 20, 11, 12, 23, 15, 75, 11, 10, 24, 39, 10, 11,
  2, 14, 23, 2, 11, 2, 15, 143, 35, 11, 47, 123, 6, 15, 11, 27, 39, 26, 119, 11, 15, 87, 63, 107, 11
]

private lemma chunk9_len : chunk9.length = 100 := by decide

private lemma chunk9_ok : checkList 900 chunk9 = true := by decide

private def chunk10 : List ℕ :=
[
  35, 16, 15, 27, 11, 75, 14, 20, 47, 11, 23, 18, 0, 32, 11, 2, 15, 35, 83, 11, 12, 23, 2, 15, 11,
  4, 95, 16, 63, 11, 15, 47, 23, 2, 11, 24, 4, 15, 14, 11, 159, 14, 27, 23, 11, 2, 28, 123, 39, 11,
  2, 15, 119, 143, 11, 27, 26, 46, 15, 11, 2, 34, 16, 4, 11, 15, 44, 39, 27, 11, 24, 26, 15, 95, 11,
  2, 23, 47, 4, 11, 10, 27, 87, 135, 11, 35, 15, 23, 18, 11, 63, 38, 2, 15, 11, 2, 14, 59, 23, 11
]

private lemma chunk10_len : chunk10.length = 100 := by decide

private lemma chunk10_ok : checkList 1000 chunk10 = true := by decide

private def chunk11 : List ℕ :=
[
  15, 6, 35, 38, 11, 39, 16, 15, 123, 11, 2, 119, 36, 4, 11, 2, 75, 2, 4, 11, 23, 15, 10, 47, 11,
  87, 59, 2, 15, 11, 2, 23, 2, 27, 11, 15, 35, 12, 2, 11, 10, 83, 15, 39, 11, 2, 27, 6, 167, 11,
  135, 26, 63, 23, 11, 59, 15, 107, 2, 11, 2, 4, 39, 15, 11, 30, 34, 95, 87, 11, 15, 36, 27, 14, 11,
  23, 8, 15, 8, 11, 147, 39, 83, 63, 11, 27, 23, 35, 2, 11, 75, 15, 47, 14, 11, 143, 36, 23, 15, 11
]

private lemma chunk11_len : chunk11.length = 100 := by decide

private lemma chunk11_ok : checkList 1100 chunk11 = true := by decide

private def chunk12 : List ℕ :=
[
  39, 14, 2, 12, 11, 15, 8, 40, 23, 11, 107, 27, 15, 59, 11, 47, 16, 135, 2, 11, 8, 35, 2, 83, 11,
  2, 15, 75, 4, 11, 23, 167, 10, 15, 11, 18, 8, 27, 35, 11, 15, 23, 59, 2, 11, 63, 4, 15, 2, 11,
  27, 4, 23, 147, 11, 35, 26, 39, 2, 11, 2, 15, 20, 23, 11, 2, 143, 6, 15, 11, 12, 59, 35, 10, 11,
  15, 27, 159, 8, 11, 20, 14, 15, 8, 11, 23, 16, 36, 119, 11, 10, 123, 22, 2, 11, 39, 15, 87, 0, 11
]

private lemma chunk12_len : chunk12.length = 100 := by decide

private lemma chunk12_ok : checkList 1200 chunk12 = true := by decide

private def chunk13 : List ℕ :=
[
  59, 75, 27, 15, 11, 83, 35, 23, 95, 11, 15, 8, 42, 2, 11, 27, 107, 15, 23, 11, 179, 14, 6, 35, 11,
  2, 147, 16, 27, 11, 47, 15, 16, 39, 11, 2, 24, 143, 15, 11, 23, 27, 16, 8, 11, 15, 83, 119, 2, 11,
  34, 23, 15, 47, 11, 95, 159, 35, 59, 11, 20, 26, 23, 38, 11, 10, 15, 27, 18, 11, 2, 39, 2, 15, 11,
  75, 47, 16, 10, 11, 15, 6, 2, 87, 11, 4, 24, 15, 8, 11, 39, 35, 26, 27, 11, 23, 44, 167, 2, 11
]

private lemma chunk13_len : chunk13.length = 100 := by decide

private lemma chunk13_ok : checkList 1300 chunk13 = true := by decide

private def chunk14 : List ℕ :=
[
  63, 15, 95, 28, 11, 2, 23, 6, 15, 11, 30, 14, 75, 123, 11, 15, 59, 23, 135, 11, 24, 18, 15, 2, 11,
  35, 87, 12, 23, 11, 22, 63, 27, 2, 11, 159, 15, 36, 2, 11, 44, 4, 35, 15, 11, 27, 24, 39, 20, 11,
  15, 8, 26, 10, 11, 32, 8, 15, 27, 11, 20, 23, 63, 10, 11, 119, 39, 42, 47, 11, 2, 15, 23, 2, 11,
  107, 35, 2, 15, 11, 167, 36, 6, 23, 11, 15, 75, 32, 8, 11, 18, 47, 15, 35, 11, 2, 95, 27, 179, 11
]

private lemma chunk14_len : chunk14.length = 100 := by decide

private lemma chunk14_ok : checkList 1400 chunk14 = true := by decide

private def chunk15 : List ℕ :=
[
  2, 14, 2, 59, 11, 23, 15, 2, 54, 11, 27, 6, 87, 15, 11, 12, 23, 16, 8, 11, 15, 28, 12, 27, 11,
  8, 64, 15, 107, 11, 10, 18, 59, 14, 11, 123, 27, 47, 23, 11, 2, 15, 39, 95, 11, 147, 18, 2, 15, 11,
  143, 83, 135, 34, 11, 15, 6, 2, 8, 11, 23, 35, 15, 167, 11, 8, 6, 50, 195, 11, 2, 23, 2, 2, 11,
  27, 15, 2, 35, 11, 39, 107, 23, 15, 11, 12, 63, 179, 27, 11, 15, 8, 83, 23, 11, 35, 123, 15, 87, 11
]

private lemma chunk15_len : chunk15.length = 100 := by decide

private lemma chunk15_ok : checkList 1500 chunk15 = true := by decide

private def chunk16 : List ℕ :=
[
  10, 27, 10, 10, 11, 2, 47, 10, 4, 11, 14, 15, 35, 2, 11, 23, 4, 63, 15, 11, 2, 143, 6, 4, 11,
  15, 23, 27, 2, 11, 20, 4, 15, 83, 11, 10, 14, 23, 8, 11, 27, 87, 119, 2, 11, 28, 15, 36, 23, 11,
  10, 34, 47, 15, 11, 2, 39, 123, 4, 11, 15, 8, 40, 35, 11, 195, 27, 15, 2, 11, 23, 75, 159, 2, 11,
  39, 179, 59, 2, 11, 35, 15, 2, 14, 11, 4, 135, 107, 15, 11, 2, 147, 23, 4, 11, 15, 8, 35, 47, 11
]

private lemma chunk16_len : chunk16.length = 100 := by decide

private lemma chunk16_ok : checkList 1600 chunk16 = true := by decide

private def chunk17 : List ℕ :=
[
  203, 119, 15, 23, 11, 27, 59, 20, 75, 11, 63, 26, 2, 39, 11, 83, 15, 2, 27, 11, 4, 47, 2, 15, 11,
  23, 6, 87, 18, 11, 15, 27, 39, 34, 11, 59, 23, 15, 2, 11, 107, 63, 10, 2, 11, 75, 4, 23, 35, 11,
  2, 15, 6, 135, 11, 2, 83, 27, 15, 11, 119, 8, 195, 143, 11, 15, 16, 47, 207, 11, 27, 24, 15, 8, 11,
  14, 18, 0, 95, 11, 23, 18, 35, 27, 11, 2, 15, 56, 4, 11, 47, 23, 30, 15, 11, 12, 27, 83, 18, 11
]

private lemma chunk17_len : chunk17.length = 100 := by decide

private lemma chunk17_ok : checkList 1700 chunk17 = true := by decide

private def chunk18 : List ℕ :=
[
  15, 203, 23, 63, 11, 60, 14, 15, 39, 11, 2, 24, 167, 23, 11, 2, 35, 20, 4, 11, 135, 15, 27, 2, 11,
  95, 4, 39, 15, 11, 159, 34, 6, 35, 11, 15, 47, 147, 83, 11, 123, 8, 15, 2, 11, 2, 23, 20, 27, 11,
  35, 59, 6, 2, 11, 12, 15, 23, 18, 11, 2, 27, 2, 15, 11, 39, 24, 35, 23, 11, 15, 207, 95, 10, 11,
  10, 24, 15, 119, 11, 59, 34, 47, 10, 11, 20, 14, 27, 12, 11, 23, 15, 2, 75, 11, 167, 63, 36, 15, 11
]

private lemma chunk18_len : chunk18.length = 100 := by decide

private lemma chunk18_ok : checkList 1800 chunk18 = true := by decide

private def chunk19 : List ℕ :=
[
  27, 23, 203, 39, 11, 15, 14, 12, 215, 11, 147, 38, 15, 27, 11, 2, 14, 32, 35, 11, 83, 56, 39, 23, 11,
  2, 15, 63, 47, 11, 75, 18, 32, 15, 11, 35, 24, 119, 59, 11, 15, 39, 87, 179, 11, 23, 16, 15, 24, 11,
  2, 47, 27, 2, 11, 10, 23, 62, 63, 11, 39, 15, 123, 2, 11, 27, 95, 23, 15, 11, 12, 8, 2, 32, 11,
  15, 143, 26, 23, 11, 219, 6, 15, 147, 11, 87, 35, 60, 159, 11, 2, 27, 50, 4, 11, 2, 15, 47, 39, 11
]

private lemma chunk19_len : chunk19.length = 100 := by decide

private lemma chunk19_ok : checkList 1900 chunk19 = true := by decide

private def chunk20 : List ℕ :=
[
  23, 74, 83, 15, 11, 107, 36, 2, 8, 11, 15, 23, 2, 95, 11, 215, 6, 15, 2, 11, 35, 135, 23, 123, 11,
  59, 14, 2, 87, 11, 27, 15, 179, 23, 11, 12, 39, 35, 15, 11, 2, 75, 2, 27, 11, 15, 48, 143, 10, 11,
  20, 63, 15, 195, 11, 23, 27, 10, 107, 11, 95, 167, 62, 2, 11, 30, 15, 159, 42, 11, 10, 35, 6, 15, 11,
  14, 34, 23, 75, 11, 15, 8, 27, 59, 11, 12, 34, 15, 23, 11, 2, 16, 52, 39, 11, 27, 16, 70, 18, 11
]

private lemma chunk20_len : chunk20.length = 100 := by decide

private lemma chunk20_ok : checkList 2000 chunk20 = true := by decide

private def chunk21 : List ℕ :=
[
  30, 15, 2, 14, 11, 35, 0, 95, 15, 11, 23, 107, 39, 63, 11, 15, 28, 40, 143, 11, 8, 23, 15, 24, 11,
  83, 14, 36, 227, 11, 20, 39, 23, 28, 11, 47, 15, 2, 30, 11, 4, 59, 20, 15, 11, 123, 159, 27, 18, 11,
  15, 24, 75, 2, 11, 135, 35, 15, 47, 11, 27, 24, 6, 34, 11, 23, 83, 2, 2, 11, 59, 15, 22, 27, 11,
  63, 23, 6, 15, 11, 207, 47, 12, 10, 11, 15, 27, 23, 39, 11, 35, 38, 15, 24, 11, 38, 58, 10, 23, 11
]

private lemma chunk21_len : chunk21.length = 100 := by decide

private lemma chunk21_ok : checkList 2100 chunk21 = true := by decide

private def chunk22 : List ℕ :=
[
  87, 95, 147, 2, 11, 203, 15, 35, 60, 11, 179, 54, 27, 15, 11, 72, 14, 107, 34, 11, 15, 8, 135, 2, 11,
  27, 39, 15, 59, 11, 14, 23, 119, 2, 11, 38, 4, 63, 27, 11, 24, 15, 23, 87, 11, 39, 26, 195, 15, 11,
  47, 27, 16, 23, 11, 15, 38, 59, 35, 11, 143, 18, 15, 75, 11, 30, 14, 123, 63, 11, 107, 54, 20, 47, 11,
  23, 15, 27, 12, 11, 2, 74, 2, 15, 11, 2, 23, 2, 4, 11, 15, 119, 35, 2, 11, 95, 47, 15, 8, 11
]

private lemma chunk22_len : chunk22.length = 100 := by decide

private lemma chunk22_ok : checkList 2200 chunk22 = true := by decide

private def chunk23 : List ℕ :=
[
  75, 48, 39, 27, 11, 2, 203, 219, 23, 11, 167, 15, 10, 2, 11, 59, 27, 2, 15, 11, 4, 39, 2, 107, 11,
  15, 35, 12, 123, 11, 23, 143, 15, 2, 11, 2, 215, 75, 4, 11, 39, 23, 27, 35, 11, 14, 15, 2, 147, 11,
  119, 8, 23, 15, 11, 27, 135, 30, 12, 11, 15, 63, 12, 23, 11, 47, 16, 15, 27, 11, 50, 83, 87, 59, 11,
  2, 107, 35, 39, 11, 12, 15, 56, 159, 11, 23, 207, 2, 15, 11, 4, 64, 63, 167, 11, 15, 23, 39, 2, 11
]

private lemma chunk23_len : chunk23.length = 100 := by decide

private lemma chunk23_ok : checkList 2300 chunk23 = true := by decide

private def chunk24 : List ℕ :=
[
  32, 4, 15, 34, 11, 8, 16, 23, 2, 11, 14, 35, 83, 18, 11, 87, 15, 6, 23, 11, 27, 147, 20, 15, 11,
  2, 8, 2, 35, 11, 15, 59, 2, 27, 11, 39, 95, 15, 2, 11, 23, 195, 76, 215, 11, 35, 27, 6, 75, 11,
  123, 15, 20, 83, 11, 10, 8, 47, 15, 11, 59, 14, 23, 38, 11, 15, 36, 227, 119, 11, 12, 14, 15, 23, 11,
  42, 167, 179, 2, 11, 47, 4, 107, 95, 11, 27, 15, 6, 14, 11, 135, 24, 39, 15, 11, 23, 35, 32, 27, 11
]

private lemma chunk24_len : chunk24.length = 100 := by decide

private lemma chunk24_ok : checkList 2400 chunk24 = true := by decide

private def chunk25 : List ℕ :=
[
  15, 87, 46, 47, 11, 50, 23, 15, 203, 11, 20, 27, 22, 35, 11, 24, 63, 23, 59, 11, 24, 15, 75, 2, 11,
  219, 47, 119, 15, 11, 35, 24, 6, 18, 11, 15, 44, 27, 195, 11, 18, 159, 15, 20, 11, 2, 18, 35, 2, 11,
  23, 4, 22, 10, 11, 2, 15, 135, 4, 11, 2, 23, 16, 15, 11, 40, 179, 147, 39, 11, 15, 48, 23, 8, 11,
  10, 27, 15, 63, 11, 227, 35, 40, 23, 11, 10, 119, 39, 107, 11, 10, 15, 207, 12, 11, 47, 75, 2, 15, 11
]

private lemma chunk25_len : chunk25.length = 100 := by decide

private lemma chunk25_ok : checkList 2500 chunk25 = true := by decide

private def chunk26 : List ℕ :=
[
  4, 78, 27, 22, 11, 15, 39, 2, 2, 11, 4, 4, 15, 20, 11, 27, 23, 83, 47, 11, 159, 26, 2, 2, 11,
  39, 15, 23, 27, 11, 87, 6, 35, 15, 11, 195, 24, 10, 23, 11, 15, 27, 167, 22, 11, 119, 44, 15, 2, 11,
  30, 4, 10, 10, 11, 179, 18, 215, 83, 11, 23, 15, 2, 39, 11, 4, 35, 27, 15, 11, 75, 23, 26, 87, 11,
  15, 24, 2, 2, 11, 27, 4, 15, 35, 11, 14, 143, 47, 255, 11, 2, 135, 59, 23, 11, 207, 15, 52, 2, 11
]

private lemma chunk26_len : chunk26.length = 100 := by decide

private lemma chunk26_ok : checkList 2600 chunk26 = true := by decide

private def chunk27 : List ℕ :=
[
  35, 39, 63, 15, 11, 2, 27, 75, 4, 11, 15, 14, 26, 147, 11, 23, 87, 15, 95, 11, 39, 59, 12, 8, 11,
  167, 23, 2, 10, 11, 4, 15, 27, 47, 11, 10, 6, 23, 15, 11, 83, 14, 2, 219, 11, 15, 16, 107, 23, 11,
  59, 35, 15, 14, 11, 123, 47, 143, 27, 11, 8, 14, 16, 119, 11, 95, 15, 42, 35, 11, 23, 27, 2, 15, 11,
  2, 36, 39, 159, 11, 15, 23, 2, 20, 11, 35, 147, 15, 22, 11, 8, 6, 23, 8, 11, 63, 39, 27, 207, 11
]

private lemma chunk27_len : chunk27.length = 100 := by decide

private lemma chunk27_ok : checkList 2700 chunk27 = true := by decide

private def chunk28 : List ℕ :=
[
  107, 15, 35, 23, 11, 2, 227, 56, 15, 11, 27, 203, 95, 18, 11, 15, 123, 2, 75, 11, 4, 24, 15, 27, 11,
  23, 63, 12, 143, 11, 2, 26, 66, 179, 11, 8, 15, 59, 2, 11, 20, 4, 22, 15, 11, 87, 24, 23, 47, 11,
  15, 56, 219, 35, 11, 75, 8, 15, 23, 11, 263, 44, 27, 83, 11, 2, 59, 36, 2, 11, 35, 15, 39, 58, 11,
  27, 24, 123, 15, 11, 23, 119, 2, 8, 11, 15, 8, 35, 27, 11, 18, 23, 15, 14, 11, 59, 24, 36, 2, 11
]

private lemma chunk28_len : chunk28.length = 100 := by decide

private lemma chunk28_ok : checkList 2800 chunk28 = true := by decide

private def chunk29 : List ℕ :=
[
  8, 27, 23, 2, 11, 32, 15, 6, 32, 11, 39, 26, 203, 15, 11, 2, 8, 47, 4, 11, 15, 35, 179, 30, 11,
  18, 195, 15, 10, 11, 2, 87, 147, 2, 11, 23, 159, 22, 35, 11, 27, 15, 255, 2, 11, 83, 23, 2, 15, 11,
  63, 8, 6, 27, 11, 15, 6, 23, 2, 11, 10, 219, 15, 47, 11, 2, 27, 39, 23, 11, 143, 28, 35, 2, 11,
  12, 15, 10, 215, 11, 24, 63, 59, 15, 11, 2, 39, 2, 4, 11, 15, 263, 27, 2, 11, 10, 4, 15, 2, 11
]

private lemma chunk29_len : chunk29.length = 100 := by decide

private lemma chunk29_ok : checkList 2900 chunk29 = true := by decide

private def chunk30 : List ℕ :=
[
  95, 23, 6, 75, 11, 27, 35, 2, 2, 11, 2, 15, 23, 203, 11, 159, 6, 87, 15, 11, 2, 14, 2, 23, 11,
  15, 135, 83, 8, 11, 12, 27, 15, 20, 11, 64, 14, 10, 8, 11, 35, 143, 2, 39, 11, 23, 15, 95, 2, 11,
  10, 4, 2, 15, 11, 47, 23, 27, 119, 11, 15, 6, 39, 22, 11, 107, 8, 15, 83, 11, 27, 14, 10, 14, 11,
  0, 46, 75, 23, 11, 22, 15, 10, 27, 11, 215, 34, 2, 15, 11, 2, 35, 16, 135, 11, 15, 27, 12, 59, 11
]

private lemma chunk30_len : chunk30.length = 100 := by decide

private lemma chunk30_ok : checkList 3000 chunk30 = true := by decide

private def chunk31 : List ℕ :=
[
  23, 47, 15, 87, 11, 63, 16, 207, 35, 11, 38, 23, 143, 24, 11, 14, 15, 119, 107, 11, 195, 123, 23, 15, 11,
  35, 16, 59, 275, 11, 15, 24, 12, 23, 11, 27, 63, 15, 39, 11, 167, 95, 35, 20, 11, 227, 87, 47, 27, 11,
  83, 15, 2, 2, 11, 23, 59, 39, 15, 11, 135, 27, 6, 22, 11, 15, 23, 63, 58, 11, 47, 107, 15, 159, 11,
  22, 35, 23, 40, 11, 2, 26, 123, 143, 11, 59, 15, 27, 23, 11, 2, 83, 215, 15, 11, 39, 255, 2, 63, 11
]

private lemma chunk31_len : chunk31.length = 100 := by decide

private lemma chunk31_ok : checkList 3100 chunk31 = true := by decide

private def chunk32 : List ℕ :=
[
  15, 36, 2, 28, 11, 4, 6, 15, 8, 11, 23, 6, 66, 27, 11, 203, 47, 195, 24, 11, 279, 15, 20, 167, 11,
  75, 27, 35, 15, 11, 2, 28, 23, 39, 11, 15, 16, 2, 2, 11, 4, 4, 15, 23, 11, 2, 6, 6, 4, 11,
  24, 86, 27, 263, 11, 8, 15, 2, 227, 11, 63, 35, 47, 15, 11, 23, 6, 10, 10, 11, 15, 39, 59, 83, 11,
  87, 23, 15, 27, 11, 28, 16, 95, 2, 11, 47, 4, 23, 219, 11, 39, 15, 2, 14, 11, 35, 66, 147, 15, 11
]

private lemma chunk32_len : chunk32.length = 100 := by decide

private lemma chunk32_ok : checkList 3200 chunk32 = true := by decide

private def chunk33 : List ℕ :=
[
  14, 59, 12, 32, 11, 15, 167, 2, 47, 11, 4, 34, 15, 207, 11, 2, 203, 27, 87, 11, 23, 16, 63, 255, 11,
  143, 15, 2, 39, 11, 27, 23, 2, 15, 11, 4, 75, 2, 18, 11, 15, 6, 23, 27, 11, 8, 35, 15, 62, 11,
  8, 24, 12, 23, 11, 83, 27, 10, 2, 11, 12, 15, 10, 35, 11, 123, 39, 179, 15, 11, 147, 227, 2, 75, 11,
  15, 95, 47, 14, 11, 35, 6, 15, 107, 11, 39, 23, 26, 59, 11, 8, 16, 20, 2, 11, 27, 15, 23, 44, 11
]

private lemma chunk33_len : chunk33.length = 100 := by decide

private lemma chunk33_ok : checkList 3300 chunk33 = true := by decide

private def chunk34 : List ℕ :=
[
  47, 34, 275, 15, 11, 30, 215, 2, 23, 11, 15, 195, 119, 2, 11, 63, 207, 15, 2, 11, 44, 27, 6, 39, 11,
  2, 123, 6, 135, 11, 23, 15, 36, 68, 11, 14, 107, 83, 15, 11, 2, 23, 39, 147, 11, 15, 47, 27, 35, 11,
  255, 48, 15, 2, 11, 10, 179, 22, 2, 11, 27, 39, 2, 23, 11, 35, 15, 143, 2, 11, 95, 119, 167, 15, 11,
  59, 8, 63, 83, 11, 15, 14, 35, 2, 11, 23, 27, 15, 10, 11, 87, 16, 47, 20, 11, 135, 23, 2, 279, 11
]

private lemma chunk34_len : chunk34.length = 100 := by decide

private lemma chunk34_ok : checkList 3400 chunk34 = true := by decide

private def chunk35 : List ℕ :=
[
  4, 15, 2, 2, 11, 4, 219, 23, 15, 11, 2, 6, 27, 215, 11, 15, 35, 95, 23, 11, 8, 75, 15, 22, 11,
  27, 18, 10, 8, 11, 119, 14, 2, 35, 11, 4, 15, 39, 27, 11, 23, 6, 107, 15, 11, 179, 14, 12, 123, 11,
  15, 23, 16, 2, 11, 167, 39, 15, 75, 11, 83, 47, 23, 2, 11, 14, 4, 35, 159, 11, 63, 15, 6, 23, 11,
  39, 87, 27, 15, 11, 28, 8, 2, 10, 11, 15, 16, 2, 20, 11, 27, 59, 15, 2, 11, 23, 4, 227, 2, 11
]

private lemma chunk35_len : chunk35.length = 100 := by decide

private lemma chunk35_ok : checkList 3500 chunk35 = true := by decide

private def chunk36 : List ℕ :=
[
  2, 35, 2, 27, 11, 195, 15, 47, 2, 11, 18, 95, 10, 15, 11, 219, 27, 23, 35, 11, 15, 78, 207, 2, 11,
  64, 4, 15, 23, 11, 47, 28, 39, 22, 11, 35, 44, 279, 167, 11, 2, 15, 27, 4, 11, 12, 263, 159, 15, 11,
  23, 39, 35, 47, 11, 15, 14, 40, 95, 11, 24, 23, 15, 63, 11, 14, 16, 20, 27, 11, 39, 14, 23, 2, 11,
  22, 15, 16, 59, 11, 143, 27, 2, 15, 11, 2, 35, 26, 4, 11, 15, 6, 16, 2, 11, 18, 135, 15, 20, 11
]

private lemma chunk36_len : chunk36.length = 100 := by decide

private lemma chunk36_ok : checkList 3600 chunk36 = true := by decide

private def chunk37 : List ℕ :=
[
  299, 107, 195, 35, 11, 23, 75, 27, 39, 11, 227, 15, 2, 2, 11, 4, 23, 20, 15, 11, 27, 167, 47, 179, 11,
  15, 159, 23, 2, 11, 8, 123, 15, 27, 11, 147, 59, 35, 23, 11, 30, 28, 10, 75, 11, 47, 15, 2, 87, 11,
  4, 143, 95, 15, 11, 30, 63, 2, 10, 11, 15, 24, 2, 135, 11, 39, 119, 15, 47, 11, 2, 23, 27, 2, 11,
  8, 279, 263, 32, 11, 75, 15, 23, 2, 11, 27, 4, 63, 15, 11, 2, 47, 123, 23, 11, 15, 16, 16, 27, 11
]

private lemma chunk37_len : chunk37.length = 100 := by decide

private lemma chunk37_ok : checkList 3700 chunk37 = true := by decide

private def chunk38 : List ℕ :=
[
  303, 8, 15, 39, 11, 35, 83, 107, 147, 11, 2, 27, 179, 275, 11, 23, 15, 75, 63, 11, 10, 203, 35, 15, 11,
  119, 23, 2, 207, 11, 15, 255, 26, 219, 11, 12, 6, 15, 2, 11, 2, 39, 26, 2, 11, 8, 95, 83, 23, 11,
  27, 15, 59, 123, 11, 12, 35, 10, 15, 11, 39, 8, 32, 27, 11, 15, 28, 2, 10, 11, 23, 24, 15, 35, 11,
  28, 27, 87, 18, 11, 63, 23, 2, 47, 11, 4, 15, 167, 83, 11, 35, 75, 23, 15, 11, 2, 195, 135, 39, 11
]

private lemma chunk38_len : chunk38.length = 100 := by decide

private lemma chunk38_ok : checkList 3800 chunk38 = true := by decide

private def chunk39 : List ℕ :=
[
  15, 179, 27, 23, 11, 20, 47, 15, 263, 11, 59, 63, 10, 107, 11, 27, 26, 39, 18, 11, 87, 15, 203, 2, 11,
  23, 4, 2, 15, 11, 4, 207, 6, 52, 11, 15, 23, 42, 2, 11, 95, 27, 15, 119, 11, 2, 18, 23, 2, 11,
  275, 303, 47, 10, 11, 39, 15, 2, 23, 11, 4, 34, 20, 15, 11, 75, 107, 27, 59, 11, 15, 24, 2, 63, 11,
  35, 44, 15, 10, 11, 23, 6, 52, 12, 11, 2, 14, 95, 4, 11, 179, 15, 35, 27, 11, 34, 26, 59, 15, 11
]

private lemma chunk39_len : chunk39.length = 100 := by decide

private lemma chunk39_ok : checkList 3900 chunk39 = true := by decide

private def chunk40 : List ℕ :=
[
  30, 14, 23, 8, 11, 15, 27, 16, 14, 11, 34, 83, 15, 23, 11, 10, 34, 12, 2, 11, 14, 47, 16, 203, 11,
  24, 15, 147, 30, 11, 2, 39, 27, 15, 11, 23, 123, 42, 24, 11, 15, 16, 159, 35, 11, 27, 23, 15, 215, 11,
  39, 219, 83, 167, 11, 59, 16, 23, 27, 11, 35, 15, 2, 12, 11, 4, 63, 47, 15, 11, 2, 27, 107, 4, 11,
  15, 75, 35, 70, 11, 8, 95, 15, 20, 11, 255, 44, 275, 39, 11, 23, 46, 87, 83, 11, 38, 15, 27, 135, 11
]

private lemma chunk40_len : chunk40.length = 100 := by decide

private lemma chunk40_ok : checkList 4000 chunk40 = true := by decide

private def chunk41 : List ℕ :=
[
  147, 23, 303, 15, 11, 30, 143, 39, 315, 11, 15, 35, 23, 47, 11, 12, 26, 15, 44, 11, 119, 159, 22, 23, 11,
  107, 39, 42, 35, 11, 32, 15, 36, 14, 11, 87, 27, 207, 15, 11, 28, 36, 59, 24, 11, 15, 16, 299, 58, 11,
  75, 44, 15, 2, 11, 215, 23, 26, 123, 11, 219, 26, 27, 2, 11, 135, 15, 23, 179, 11, 263, 59, 2, 15, 11,
  27, 44, 143, 23, 11, 15, 6, 47, 39, 11, 80, 38, 15, 27, 11, 63, 26, 50, 279, 11, 2, 35, 20, 4, 11
]

private lemma chunk41_len : chunk41.length = 100 := by decide

private lemma chunk41_ok : checkList 4100 chunk41 = true := by decide

private def chunk42 : List ℕ :=
[
  23, 15, 39, 32, 11, 47, 26, 50, 15, 11, 30, 23, 255, 35, 11, 15, 83, 2, 2, 11, 4, 39, 15, 42, 11,
  203, 6, 27, 47, 11, 35, 107, 135, 23, 11, 2, 15, 16, 119, 11, 27, 38, 30, 15, 11, 2, 147, 35, 143, 11,
  15, 47, 63, 27, 11, 23, 16, 15, 59, 11, 24, 75, 215, 2, 11, 315, 23, 2, 24, 11, 4, 15, 6, 84, 11,
  227, 6, 23, 15, 11, 123, 35, 40, 63, 11, 15, 36, 59, 23, 11, 12, 28, 15, 10, 11, 44, 299, 39, 35, 11
]

private lemma chunk42_len : chunk42.length = 100 := by decide

private lemma chunk42_ok : checkList 4200 chunk42 = true := by decide

private def chunk43 : List ℕ :=
[
  2, 263, 167, 4, 11, 27, 15, 87, 2, 11, 23, 4, 12, 15, 11, 35, 39, 6, 27, 11, 15, 23, 2, 38, 11,
  4, 203, 15, 22, 11, 10, 27, 23, 2, 11, 39, 4, 107, 10, 11, 8, 15, 6, 23, 11, 59, 179, 16, 15, 11,
  87, 8, 2, 12, 11, 15, 119, 27, 159, 11, 22, 275, 15, 95, 11, 23, 35, 12, 50, 11, 27, 14, 75, 39, 11,
  2, 15, 2, 219, 11, 83, 195, 10, 15, 11, 167, 6, 23, 227, 11, 15, 48, 39, 87, 11, 8, 27, 15, 23, 11
]

private lemma chunk43_len : chunk43.length = 100 := by decide

private lemma chunk43_ok : checkList 4300 chunk43 = true := by decide

private def chunk44 : List ℕ :=
[
  35, 66, 123, 59, 11, 10, 16, 63, 18, 11, 95, 15, 47, 40, 11, 119, 18, 35, 15, 11, 23, 83, 27, 74, 11,
  15, 28, 203, 327, 11, 39, 23, 15, 135, 11, 27, 87, 159, 63, 11, 14, 18, 23, 107, 11, 299, 15, 2, 27, 11,
  2, 35, 2, 15, 11, 2, 6, 95, 47, 11, 15, 27, 83, 123, 11, 147, 255, 15, 35, 11, 8, 279, 46, 8, 11,
  23, 215, 2, 195, 11, 2, 15, 2, 75, 11, 35, 23, 27, 15, 11, 59, 6, 2, 40, 11, 15, 107, 23, 275, 11
]

private lemma chunk44_len : chunk44.length = 100 := by decide

private lemma chunk44_ok : checkList 4400 chunk44 = true := by decide

private def chunk45 : List ℕ :=
[
  27, 227, 15, 83, 11, 78, 39, 10, 23, 11, 2, 54, 10, 27, 11, 14, 15, 22, 2, 11, 75, 4, 87, 15, 11,
  39, 27, 47, 203, 11, 15, 63, 143, 119, 11, 60, 35, 15, 147, 11, 2, 23, 22, 4, 11, 14, 74, 2, 59, 11,
  47, 15, 23, 35, 11, 303, 6, 75, 15, 11, 18, 16, 63, 23, 11, 15, 16, 135, 2, 11, 35, 4, 15, 47, 11,
  195, 16, 59, 27, 11, 2, 14, 39, 215, 11, 23, 15, 35, 2, 11, 2, 27, 119, 15, 11, 159, 23, 2, 95, 11
]

private lemma chunk45_len : chunk45.length = 100 := by decide

private lemma chunk45_ok : checkList 4500 chunk45 = true := by decide

private def chunk46 : List ℕ :=
[
  15, 39, 107, 143, 11, 32, 59, 15, 87, 11, 279, 147, 20, 179, 11, 2, 44, 27, 23, 11, 39, 15, 36, 2, 11,
  2, 83, 10, 15, 11, 27, 75, 2, 8, 11, 15, 56, 30, 35, 11, 23, 6, 15, 27, 11, 95, 123, 22, 335, 11,
  8, 23, 207, 2, 11, 35, 15, 2, 39, 11, 4, 54, 23, 15, 11, 47, 6, 83, 75, 11, 15, 8, 35, 23, 11,
  8, 18, 15, 14, 11, 24, 16, 27, 2, 11, 2, 63, 10, 47, 11, 215, 15, 95, 59, 11, 23, 39, 2, 15, 11
]

private lemma chunk46_len : chunk46.length = 100 := by decide

private lemma chunk46_ok : checkList 4600 chunk46 = true := by decide

private def chunk47 : List ℕ :=
[
  4, 135, 179, 8, 11, 15, 23, 123, 27, 11, 119, 47, 15, 2, 11, 39, 4, 23, 2, 11, 255, 27, 59, 35, 11,
  2, 15, 227, 23, 11, 203, 8, 20, 15, 11, 2, 315, 87, 4, 11, 15, 16, 75, 299, 11, 143, 14, 15, 63, 11,
  23, 59, 26, 39, 11, 207, 96, 35, 2, 11, 27, 15, 2, 12, 11, 4, 24, 6, 15, 11, 2, 6, 23, 27, 11,
  15, 8, 2, 24, 11, 47, 14, 15, 23, 11, 34, 27, 40, 8, 11, 83, 35, 2, 18, 11, 4, 15, 215, 14, 11
]

private lemma chunk47_len : chunk47.length = 100 := by decide

private lemma chunk47_ok : checkList 4700 chunk47 = true := by decide

private def chunk48 : List ℕ :=
[
  167, 6, 16, 15, 11, 23, 84, 10, 35, 11, 15, 36, 27, 24, 11, 335, 23, 15, 20, 11, 20, 14, 10, 87, 11,
  27, 47, 23, 119, 11, 147, 15, 159, 95, 11, 135, 36, 2, 15, 11, 227, 63, 35, 18, 11, 15, 6, 255, 39, 11,
  22, 27, 15, 75, 11, 2, 44, 303, 207, 11, 23, 16, 22, 28, 11, 38, 15, 39, 2, 11, 18, 23, 47, 15, 11,
  42, 35, 27, 18, 11, 15, 24, 23, 167, 11, 10, 39, 15, 279, 11, 27, 26, 299, 23, 11, 47, 59, 20, 2, 11
]

private lemma chunk48_len : chunk48.length = 100 := by decide

private lemma chunk48_ok : checkList 4800 chunk48 = true := by decide

private def chunk49 : List ℕ :=
[
  2, 15, 135, 27, 11, 39, 36, 6, 15, 11, 35, 159, 20, 83, 11, 15, 27, 327, 47, 11, 107, 16, 15, 219, 11,
  59, 23, 35, 2, 11, 10, 4, 203, 24, 11, 22, 15, 23, 30, 11, 30, 47, 27, 15, 11, 2, 119, 26, 23, 11,
  15, 123, 87, 227, 11, 27, 263, 15, 143, 11, 2, 35, 39, 195, 11, 63, 167, 92, 27, 11, 23, 15, 20, 107, 11,
  10, 147, 36, 15, 11, 2, 23, 335, 59, 11, 15, 28, 47, 347, 11, 159, 14, 15, 38, 11, 35, 63, 62, 8, 11
]

private lemma chunk49_len : chunk49.length = 100 := by decide

private lemma chunk49_ok : checkList 4900 chunk49 = true := by decide

private def chunk50 : List ℕ :=
[
  39, 75, 2, 23, 11, 119, 15, 27, 303, 11, 47, 215, 35, 15, 11, 2, 56, 32, 4, 11, 15, 95, 40, 2, 11,
  23, 107, 15, 30, 11, 70, 28, 219, 27, 11, 20, 23, 52, 39, 11, 30, 15, 66, 14, 11, 2, 27, 23, 15, 11,
  315, 64, 40, 10, 11, 15, 47, 39, 23, 11, 195, 34, 15, 35, 11, 2, 227, 46, 95, 11, 59, 26, 27, 123, 11,
  75, 15, 83, 2, 11, 23, 87, 2, 15, 11, 27, 14, 263, 18, 11, 15, 23, 30, 2, 11, 39, 4, 15, 27, 11
]

private lemma chunk50_len : chunk50.length = 100 := by decide

private lemma chunk50_ok : checkList 5000 chunk50 = true := by decide

private def chunk51 : List ℕ :=
[
  143, 255, 23, 135, 11, 34, 56, 16, 10, 11, 12, 15, 75, 23, 11, 95, 36, 40, 15, 11, 63, 34, 147, 119, 11,
  15, 24, 12, 59, 11, 32, 35, 15, 39, 11, 23, 38, 27, 12, 11, 2, 219, 2, 4, 11, 2, 15, 179, 35, 11,
  27, 63, 39, 15, 11, 88, 14, 23, 8, 11, 15, 347, 95, 27, 11, 35, 279, 15, 23, 11, 135, 39, 10, 18, 11,
  10, 27, 16, 24, 11, 2, 15, 35, 275, 11, 107, 59, 2, 15, 11, 23, 84, 2, 40, 11, 15, 6, 2, 8, 11
]

private lemma chunk51_len : chunk51.length = 100 := by decide

private lemma chunk51_ok : checkList 5100 chunk51 = true := by decide

private def chunk52 : List ℕ :=
[
  83, 23, 15, 14, 11, 8, 6, 315, 2, 11, 87, 4, 23, 63, 11, 27, 15, 47, 263, 11, 2, 24, 10, 15, 11,
  215, 8, 159, 27, 11, 15, 38, 2, 35, 11, 203, 179, 15, 107, 11, 47, 27, 143, 327, 11, 23, 68, 39, 18, 11,
  35, 15, 2, 87, 11, 4, 23, 2, 15, 11, 75, 6, 10, 47, 11, 15, 39, 23, 147, 11, 207, 14, 15, 59, 11,
  63, 16, 12, 23, 11, 27, 16, 83, 14, 11, 39, 15, 2, 2, 11, 4, 107, 227, 15, 11, 2, 87, 75, 167, 11
]

private lemma chunk52_len : chunk52.length = 100 := by decide

private lemma chunk52_ok : checkList 5200 chunk52 = true := by decide

private def chunk53 : List ℕ :=
[
  15, 35, 59, 95, 11, 279, 27, 15, 2, 11, 303, 23, 26, 143, 11, 14, 335, 123, 35, 11, 275, 15, 23, 39, 11,
  179, 8, 20, 15, 11, 30, 59, 27, 23, 11, 15, 203, 63, 2, 11, 359, 147, 15, 2, 11, 27, 4, 6, 42, 11,
  95, 195, 35, 2, 11, 23, 15, 2, 27, 11, 59, 39, 6, 15, 11, 2, 23, 20, 63, 11, 15, 27, 16, 207, 11,
  8, 26, 15, 47, 11, 39, 167, 87, 2, 11, 159, 35, 2, 23, 11, 4, 15, 6, 30, 11, 2, 6, 27, 15, 11
]

private lemma chunk53_len : chunk53.length = 100 := by decide

private lemma chunk53_ok : checkList 5300 chunk53 = true := by decide

private def chunk54 : List ℕ :=
[
  42, 47, 2, 35, 11, 15, 327, 2, 75, 11, 23, 6, 15, 8, 11, 28, 6, 10, 39, 11, 35, 23, 2, 27, 11,
  87, 15, 2, 12, 11, 63, 6, 23, 15, 11, 2, 27, 35, 135, 11, 15, 16, 26, 23, 11, 75, 83, 15, 195, 11,
  107, 18, 10, 2, 11, 143, 39, 275, 14, 11, 363, 15, 27, 44, 11, 23, 26, 2, 15, 11, 47, 35, 2, 18, 11,
  15, 23, 119, 20, 11, 263, 6, 15, 335, 11, 2, 16, 23, 27, 11, 2, 95, 63, 47, 11, 2, 15, 10, 23, 11
]

private lemma chunk54_len : chunk54.length = 100 := by decide

private lemma chunk54_ok : checkList 5400 chunk54 = true := by decide

private def chunk55 : List ℕ :=
[
  123, 27, 10, 15, 11, 35, 16, 347, 8, 11, 15, 87, 2, 39, 11, 4, 47, 15, 227, 11, 23, 315, 35, 63, 11,
  2, 143, 27, 83, 11, 2, 15, 39, 4, 11, 12, 119, 16, 15, 11, 27, 24, 23, 159, 11, 15, 215, 167, 2, 11,
  34, 39, 15, 23, 11, 2, 35, 6, 2, 11, 147, 123, 47, 59, 11, 52, 15, 6, 28, 11, 39, 54, 135, 15, 11,
  23, 8, 219, 10, 11, 15, 24, 110, 279, 11, 47, 23, 15, 10, 11, 35, 26, 27, 75, 11, 119, 16, 23, 2, 11
]

private lemma chunk55_len : chunk55.length = 100 := by decide

private lemma chunk55_ok : checkList 5500 chunk55 = true := by decide

private def chunk56 : List ℕ :=
[
  2, 15, 20, 2, 11, 27, 4, 35, 15, 11, 83, 263, 303, 50, 11, 15, 63, 26, 27, 11, 18, 59, 15, 30, 11,
  2, 28, 39, 2, 11, 23, 27, 95, 147, 11, 2, 15, 299, 2, 11, 87, 23, 195, 15, 11, 12, 39, 63, 12, 11,
  15, 83, 23, 215, 11, 10, 8, 15, 35, 11, 20, 14, 107, 23, 11, 39, 14, 75, 143, 11, 27, 15, 2, 12, 11,
  35, 54, 47, 15, 11, 347, 179, 207, 27, 11, 15, 219, 16, 2, 11, 8, 4, 15, 2, 11, 22, 23, 6, 359, 11
]

private lemma chunk56_len : chunk56.length = 100 := by decide

private lemma chunk56_ok : checkList 5600 chunk56 = true := by decide

private def chunk57 : List ℕ :=
[
  47, 159, 2, 39, 11, 4, 15, 23, 59, 11, 2, 6, 16, 15, 11, 107, 34, 2, 23, 11, 15, 38, 27, 47, 11,
  32, 35, 15, 2, 11, 70, 275, 327, 83, 11, 27, 255, 59, 12, 11, 23, 15, 263, 35, 11, 2, 47, 10, 15, 11,
  2, 23, 2, 4, 11, 15, 14, 40, 10, 11, 35, 27, 15, 303, 11, 2, 59, 32, 107, 11, 179, 63, 119, 23, 11,
  2, 15, 35, 75, 11, 159, 74, 10, 15, 11, 207, 299, 27, 48, 11, 15, 14, 47, 2, 11, 23, 167, 15, 39, 11
]

private lemma chunk57_len : chunk57.length = 100 := by decide

private lemma chunk57_ok : checkList 5700 chunk57 = true := by decide

private def chunk58 : List ℕ :=
[
  27, 16, 63, 22, 11, 123, 23, 2, 2, 11, 143, 15, 87, 27, 11, 47, 6, 23, 15, 11, 95, 107, 363, 10, 11,
  15, 27, 2, 23, 11, 4, 119, 15, 63, 11, 315, 39, 10, 47, 11, 135, 203, 2, 34, 11, 35, 15, 2, 88, 11,
  23, 6, 27, 15, 11, 39, 83, 227, 18, 11, 15, 23, 35, 255, 11, 27, 123, 15, 275, 11, 14, 14, 23, 263, 11,
  22, 28, 359, 27, 11, 2, 15, 59, 23, 11, 20, 24, 12, 15, 11, 119, 27, 12, 39, 11, 15, 35, 83, 87, 11
]

private lemma chunk58_len : chunk58.length = 100 := by decide

private lemma chunk58_ok : checkList 5800 chunk58 = true := by decide

private def chunk59 : List ℕ :=
[
  20, 18, 15, 34, 11, 23, 26, 47, 2, 11, 10, 59, 39, 35, 11, 18, 15, 27, 2, 11, 34, 4, 2, 15, 11,
  147, 63, 23, 20, 11, 15, 39, 2, 195, 11, 299, 8, 15, 23, 11, 59, 87, 203, 27, 11, 28, 46, 35, 179, 11,
  39, 15, 143, 47, 11, 2, 27, 63, 15, 11, 23, 95, 167, 75, 11, 15, 28, 2, 42, 11, 227, 23, 15, 2, 11,
  28, 47, 12, 50, 11, 107, 35, 23, 2, 11, 8, 15, 30, 39, 11, 255, 207, 315, 15, 11, 27, 78, 10, 35, 11
]

private lemma chunk59_len : chunk59.length = 100 := by decide

private lemma chunk59_ok : checkList 5900 chunk59 = true := by decide

private def chunk60 : List ℕ :=
[
  15, 8, 2, 363, 11, 275, 16, 15, 27, 11, 58, 6, 12, 219, 11, 23, 16, 159, 2, 11, 83, 15, 47, 143, 11,
  24, 23, 59, 15, 11, 195, 44, 35, 107, 11, 15, 8, 23, 28, 11, 18, 135, 15, 203, 11, 39, 14, 27, 23, 11,
  63, 16, 42, 20, 11, 95, 15, 2, 327, 11, 27, 83, 32, 15, 11, 303, 35, 119, 47, 11, 15, 147, 126, 27, 11,
  8, 26, 15, 2, 11, 383, 23, 40, 35, 11, 59, 27, 6, 2, 11, 20, 15, 23, 70, 11, 40, 159, 6, 15, 11
]

private lemma chunk60_len : chunk60.length = 100 := by decide

private lemma chunk60_ok : checkList 6000 chunk60 = true := by decide

private def chunk61 : List ℕ :=
[
  35, 34, 39, 23, 11, 15, 8, 70, 135, 11, 123, 75, 15, 87, 11, 28, 24, 35, 10, 11, 14, 39, 219, 12, 11,
  23, 15, 195, 167, 11, 2, 36, 2, 15, 11, 263, 23, 47, 27, 11, 15, 6, 275, 59, 11, 64, 44, 15, 75, 11,
  2, 27, 26, 4, 11, 2, 87, 30, 23, 11, 47, 15, 10, 58, 11, 143, 26, 22, 15, 11, 2, 123, 59, 4, 11,
  15, 36, 27, 39, 11, 23, 24, 15, 47, 11, 35, 18, 32, 215, 11, 27, 23, 107, 14, 11, 12, 15, 39, 40, 11
]

private lemma chunk61_len : chunk61.length = 100 := by decide

private lemma chunk61_ok : checkList 6100 chunk61 = true := by decide

private def chunk62 : List ℕ :=
[
  2, 59, 23, 15, 11, 63, 47, 26, 387, 11, 15, 167, 46, 23, 11, 179, 27, 15, 2, 11, 58, 327, 75, 2, 11,
  83, 4, 2, 28, 11, 59, 15, 123, 299, 11, 23, 35, 30, 15, 11, 18, 8, 27, 95, 11, 15, 23, 30, 10, 11,
  34, 44, 15, 35, 11, 27, 28, 23, 2, 11, 104, 4, 2, 12, 11, 2, 15, 63, 23, 11, 35, 383, 12, 15, 11,
  47, 8, 70, 279, 11, 15, 27, 2, 8, 11, 87, 14, 15, 59, 11, 23, 6, 39, 123, 11, 215, 75, 2, 47, 11
]

private lemma chunk62_len : chunk62.length = 100 := by decide

private lemma chunk62_ok : checkList 6200 chunk62 = true := by decide

private def chunk63 : List ℕ :=
[
  207, 15, 2, 119, 11, 4, 315, 27, 15, 11, 12, 39, 23, 48, 11, 15, 34, 59, 335, 11, 27, 35, 15, 23, 11,
  14, 18, 10, 87, 11, 39, 18, 2, 27, 11, 4, 15, 95, 35, 11, 219, 6, 12, 15, 11, 23, 27, 12, 83, 11,
  15, 107, 100, 20, 11, 35, 23, 15, 20, 11, 63, 28, 119, 147, 11, 363, 16, 23, 39, 11, 75, 15, 27, 2, 11,
  59, 135, 167, 15, 11, 42, 16, 299, 22, 11, 15, 16, 39, 2, 11, 47, 63, 15, 179, 11, 14, 54, 263, 27, 11
]

private lemma chunk63_len : chunk63.length = 100 := by decide

private lemma chunk63_ok : checkList 6300 chunk63 = true := by decide

private def chunk64 : List ℕ :=
[
  23, 387, 215, 207, 11, 18, 15, 75, 2, 11, 2, 23, 159, 15, 11, 123, 275, 279, 195, 11, 15, 119, 23, 35, 11,
  39, 8, 15, 2, 11, 83, 95, 20, 23, 11, 2, 47, 27, 4, 11, 35, 15, 2, 135, 11, 2, 8, 203, 15, 11,
  27, 6, 2, 63, 11, 15, 24, 35, 2, 11, 167, 4, 15, 27, 11, 10, 23, 6, 395, 11, 8, 83, 10, 12, 11,
  10, 15, 23, 95, 11, 119, 75, 39, 15, 11, 335, 34, 2, 23, 11, 15, 35, 16, 80, 11, 24, 6, 15, 255, 11
]

private lemma chunk64_len : chunk64.length = 100 := by decide

private lemma chunk64_ok : checkList 6400 chunk64 = true := by decide

private def chunk65 : List ℕ :=
[
  87, 39, 27, 12, 11, 47, 207, 2, 35, 11, 23, 15, 83, 58, 11, 27, 6, 10, 15, 11, 39, 23, 72, 20, 11,
  15, 16, 2, 27, 11, 4, 299, 15, 30, 11, 227, 6, 123, 2, 11, 2, 27, 35, 23, 11, 347, 15, 327, 203, 11,
  14, 47, 12, 15, 11, 75, 279, 2, 39, 11, 15, 56, 2, 107, 11, 23, 6, 15, 10, 11, 159, 179, 95, 22, 11,
  8, 23, 39, 59, 11, 27, 15, 147, 12, 11, 2, 87, 23, 15, 11, 14, 143, 75, 27, 11, 15, 39, 47, 23, 11
]

private lemma chunk65_len : chunk65.length = 100 := by decide

private lemma chunk65_ok : checkList 6500 chunk65 = true := by decide

private def chunk66 : List ℕ :=
[
  399, 14, 15, 8, 11, 28, 27, 59, 63, 11, 35, 16, 195, 42, 11, 39, 15, 22, 32, 11, 23, 48, 16, 15, 11,
  255, 167, 35, 50, 11, 15, 23, 27, 24, 11, 83, 59, 15, 2, 11, 2, 4, 23, 47, 11, 27, 16, 6, 227, 11,
  24, 15, 335, 23, 11, 147, 8, 119, 15, 11, 179, 35, 143, 38, 11, 15, 47, 219, 10, 11, 63, 27, 15, 2, 11,
  23, 83, 36, 35, 11, 299, 28, 6, 12, 11, 12, 15, 42, 2, 11, 275, 39, 2, 15, 11, 35, 64, 23, 68, 11
]

private lemma chunk66_len : chunk66.length = 100 := by decide

private lemma chunk66_ok : checkList 6600 chunk66 = true := by decide

private def chunk67 : List ℕ :=
[
  15, 63, 40, 75, 11, 22, 8, 15, 23, 11, 27, 135, 35, 95, 11, 87, 119, 83, 347, 11, 123, 15, 107, 27, 11,
  24, 46, 363, 15, 11, 23, 28, 63, 143, 11, 15, 27, 12, 2, 11, 75, 23, 15, 30, 11, 64, 35, 6, 39, 11,
  203, 14, 23, 90, 11, 2, 15, 16, 47, 11, 95, 227, 27, 15, 11, 68, 58, 39, 10, 11, 15, 38, 359, 2, 11,
  27, 219, 15, 135, 11, 35, 47, 6, 2, 11, 23, 39, 387, 27, 11, 263, 15, 167, 40, 11, 32, 23, 35, 15, 11
]

private lemma chunk67_len : chunk67.length = 100 := by decide

private lemma chunk67_ok : checkList 6700 chunk67 = true := by decide

private def chunk68 : List ℕ :=
[
  12, 27, 30, 10, 11, 15, 195, 23, 2, 11, 59, 4, 15, 10, 11, 207, 34, 6, 23, 11, 303, 58, 16, 20, 11,
  63, 15, 27, 107, 11, 215, 35, 36, 15, 11, 28, 14, 46, 179, 11, 15, 64, 123, 39, 11, 135, 14, 15, 35, 11,
  47, 23, 40, 27, 11, 30, 63, 2, 28, 11, 4, 15, 23, 2, 11, 35, 27, 2, 15, 11, 4, 14, 2, 23, 11,
  15, 6, 30, 70, 11, 54, 39, 15, 50, 11, 219, 159, 63, 75, 11, 8, 347, 27, 119, 11, 23, 15, 59, 2, 11
]

private lemma chunk68_len : chunk68.length = 100 := by decide

private lemma chunk68_ok : checkList 6800 chunk68 = true := by decide

private def chunk69 : List ℕ :=
[
  39, 95, 2, 15, 11, 27, 23, 6, 363, 11, 15, 6, 135, 28, 11, 34, 35, 15, 27, 11, 2, 263, 83, 4, 11,
  75, 59, 179, 23, 11, 87, 15, 10, 35, 11, 2, 24, 215, 15, 11, 60, 16, 47, 12, 11, 15, 143, 147, 95, 11,
  23, 359, 15, 8, 11, 59, 16, 27, 167, 11, 2, 23, 75, 83, 11, 47, 15, 35, 58, 11, 27, 303, 23, 15, 11,
  2, 39, 46, 299, 11, 15, 24, 16, 23, 11, 54, 335, 15, 47, 11, 10, 66, 20, 2, 11, 39, 27, 2, 399, 11
]

private lemma chunk69_len : chunk69.length = 100 := by decide

private lemma chunk69_ok : checkList 6900 chunk69 = true := by decide

private def chunk70 : List ℕ :=
[
  195, 15, 6, 2, 11, 23, 255, 20, 15, 11, 18, 47, 2, 59, 11, 15, 23, 143, 35, 11, 147, 207, 15, 10, 11,
  123, 54, 23, 18, 11, 2, 86, 22, 39, 11, 27, 15, 2, 23, 11, 107, 167, 59, 15, 11, 83, 135, 2, 27, 11,
  15, 38, 35, 203, 11, 8, 6, 15, 42, 11, 23, 27, 92, 22, 11, 8, 14, 10, 2, 11, 119, 15, 42, 63, 11,
  12, 74, 2, 15, 11, 47, 16, 23, 18, 11, 15, 35, 27, 143, 11, 39, 315, 15, 23, 11, 2, 16, 195, 4, 11
]

private lemma chunk70_len : chunk70.length = 100 := by decide

private lemma chunk70_ok : checkList 7000 chunk70 = true := by decide

private def chunk71 : List ℕ :=
[
  27, 275, 87, 35, 11, 179, 15, 2, 40, 11, 75, 18, 279, 15, 11, 23, 6, 2, 24, 11, 15, 16, 303, 159, 11,
  8, 23, 15, 39, 11, 359, 14, 20, 255, 11, 63, 95, 23, 18, 11, 2, 15, 66, 4, 11, 87, 107, 39, 15, 11,
  2, 215, 27, 335, 11, 15, 86, 42, 59, 11, 48, 16, 15, 34, 11, 27, 39, 46, 83, 11, 23, 35, 47, 387, 11,
  2, 15, 22, 27, 11, 135, 23, 20, 15, 11, 39, 38, 59, 35, 11, 15, 27, 23, 8, 11, 47, 108, 15, 52, 11
]

private lemma chunk71_len : chunk71.length = 100 := by decide

private lemma chunk71_ok : checkList 7100 chunk71 = true := by decide

private def chunk72 : List ℕ :=
[
  44, 16, 159, 23, 11, 35, 74, 167, 123, 11, 24, 15, 219, 227, 11, 18, 59, 27, 15, 11, 2, 75, 35, 39, 11,
  15, 383, 207, 63, 11, 27, 87, 15, 2, 11, 24, 23, 347, 275, 11, 52, 47, 39, 27, 11, 59, 15, 23, 315, 11,
  83, 279, 107, 15, 11, 203, 27, 2, 23, 11, 15, 39, 32, 2, 11, 12, 4, 15, 2, 11, 363, 4, 6, 35, 11,
  2, 299, 95, 4, 11, 23, 15, 27, 179, 11, 20, 8, 47, 15, 11, 35, 23, 72, 8, 11, 15, 14, 2, 2, 11
]

private lemma chunk72_len : chunk72.length = 100 := by decide

private lemma chunk72_ok : checkList 7200 chunk72 = true := by decide

private def chunk73 : List ℕ :=
[
  4, 143, 15, 59, 11, 107, 119, 35, 27, 11, 47, 26, 147, 23, 11, 2, 15, 87, 39, 11, 335, 27, 36, 15, 11,
  40, 227, 2, 10, 11, 15, 14, 59, 47, 11, 23, 6, 15, 2, 11, 22, 35, 12, 12, 11, 8, 23, 27, 2, 11,
  28, 15, 63, 32, 11, 2, 39, 23, 15, 11, 27, 59, 327, 32, 11, 15, 387, 2, 23, 11, 4, 95, 15, 27, 11,
  35, 6, 66, 2, 11, 2, 135, 16, 63, 11, 147, 15, 255, 195, 11, 23, 123, 35, 15, 11, 98, 399, 2, 8, 11
]

private lemma chunk73_len : chunk73.length = 100 := by decide

private lemma chunk73_ok : checkList 7300 chunk73 = true := by decide

private def chunk74 : List ℕ :=
[
  15, 23, 47, 87, 11, 315, 75, 15, 10, 11, 347, 107, 23, 39, 11, 8, 56, 383, 95, 11, 423, 15, 2, 23, 11,
  27, 35, 10, 15, 11, 219, 6, 39, 207, 11, 15, 56, 2, 27, 11, 4, 14, 15, 35, 11, 23, 87, 46, 47, 11,
  2, 27, 123, 395, 11, 83, 15, 203, 147, 11, 35, 179, 2, 15, 11, 95, 24, 23, 8, 11, 15, 47, 215, 20, 11,
  18, 63, 15, 23, 11, 75, 16, 12, 119, 11, 195, 18, 335, 359, 11, 27, 15, 10, 28, 11, 12, 83, 26, 15, 11
]

private lemma chunk74_len : chunk74.length = 100 := by decide

private lemma chunk74_ok : checkList 7400 chunk74 = true := by decide

private def chunk75 : List ℕ :=
[
  23, 44, 20, 27, 11, 15, 59, 63, 39, 11, 32, 23, 15, 123, 11, 135, 27, 47, 159, 11, 2, 16, 23, 2, 11,
  327, 15, 39, 35, 11, 2, 147, 87, 15, 11, 59, 207, 83, 63, 11, 15, 8, 27, 22, 11, 35, 39, 15, 8, 11,
  179, 66, 227, 2, 11, 23, 4, 2, 203, 11, 4, 15, 35, 47, 11, 39, 23, 40, 15, 11, 107, 8, 20, 40, 11,
  15, 263, 23, 83, 11, 32, 27, 15, 347, 11, 143, 47, 10, 23, 11, 30, 75, 50, 59, 11, 399, 15, 159, 2, 11
]

private lemma chunk75_len : chunk75.length = 100 := by decide

private lemma chunk75_ok : checkList 7500 chunk75 = true := by decide

private def chunk76 : List ℕ :=
[
  63, 119, 12, 15, 11, 42, 95, 27, 383, 11, 15, 28, 26, 35, 11, 22, 8, 15, 87, 11, 27, 23, 39, 107, 11,
  78, 46, 22, 75, 11, 35, 15, 23, 27, 11, 123, 48, 2, 15, 11, 4, 39, 30, 23, 11, 15, 27, 35, 219, 11,
  395, 59, 15, 95, 11, 47, 143, 32, 20, 11, 39, 87, 63, 30, 11, 23, 15, 359, 279, 11, 28, 26, 27, 15, 11,
  2, 23, 147, 47, 11, 15, 35, 2, 34, 11, 27, 215, 15, 327, 11, 44, 6, 20, 63, 11, 22, 123, 2, 23, 11
]

private lemma chunk76_len : chunk76.length = 100 := by decide

private lemma chunk76_ok : checkList 7600 chunk76 = true := by decide

private def chunk77 : List ℕ :=
[
  95, 15, 75, 70, 11, 167, 6, 263, 15, 11, 28, 27, 2, 52, 11, 15, 135, 39, 2, 11, 23, 4, 15, 299, 11,
  2, 303, 143, 179, 11, 8, 23, 35, 20, 11, 28, 15, 27, 59, 11, 2, 54, 23, 15, 11, 14, 34, 47, 10, 11,
  15, 24, 387, 23, 11, 39, 347, 15, 8, 11, 203, 44, 46, 27, 11, 2, 35, 59, 255, 11, 47, 15, 20, 74, 11,
  23, 27, 30, 15, 11, 2, 14, 107, 35, 11, 15, 23, 26, 167, 11, 87, 26, 15, 39, 11, 2, 59, 23, 143, 11
]

private lemma chunk77_len : chunk77.length = 100 := by decide

private lemma chunk77_ok : checkList 7700 chunk77 = true := by decide

private def chunk78 : List ℕ :=
[
  35, 0
]

private lemma chunk78_len : chunk78.length = 2 := by decide

private lemma chunk78_ok : checkList 7800 chunk78 = true := by decide

theorem OMA.solution : OMA.R_oeis_a401805_R1.H1 := by
  intro p hp hp6 hp_le hnotmem
  have hp_eq : p = 6 * (p / 6) + 1 := by omega
  have hk_le : p / 6 ≤ 7801 := by omega
  have hw : ∃ w, checkOne (6 * (p / 6) + 1) w = true := by
    by_cases h_3900 : (p / 6) < 3900
    · by_cases h_1900 : (p / 6) < 1900
      · by_cases h_900 : (p / 6) < 900
        · by_cases h_400 : (p / 6) < 400
          · by_cases h_200 : (p / 6) < 200
            · by_cases h_100 : (p / 6) < 100
              · exact checkList_sound chunk0 0 (p / 6) chunk0_ok (by omega) (by rw [chunk0_len]; omega)
              · exact checkList_sound chunk1 100 (p / 6) chunk1_ok (by omega) (by rw [chunk1_len]; omega)
            · by_cases h_300 : (p / 6) < 300
              · exact checkList_sound chunk2 200 (p / 6) chunk2_ok (by omega) (by rw [chunk2_len]; omega)
              · exact checkList_sound chunk3 300 (p / 6) chunk3_ok (by omega) (by rw [chunk3_len]; omega)
          · by_cases h_600 : (p / 6) < 600
            · by_cases h_500 : (p / 6) < 500
              · exact checkList_sound chunk4 400 (p / 6) chunk4_ok (by omega) (by rw [chunk4_len]; omega)
              · exact checkList_sound chunk5 500 (p / 6) chunk5_ok (by omega) (by rw [chunk5_len]; omega)
            · by_cases h_700 : (p / 6) < 700
              · exact checkList_sound chunk6 600 (p / 6) chunk6_ok (by omega) (by rw [chunk6_len]; omega)
              · by_cases h_800 : (p / 6) < 800
                · exact checkList_sound chunk7 700 (p / 6) chunk7_ok (by omega) (by rw [chunk7_len]; omega)
                · exact checkList_sound chunk8 800 (p / 6) chunk8_ok (by omega) (by rw [chunk8_len]; omega)
        · by_cases h_1400 : (p / 6) < 1400
          · by_cases h_1100 : (p / 6) < 1100
            · by_cases h_1000 : (p / 6) < 1000
              · exact checkList_sound chunk9 900 (p / 6) chunk9_ok (by omega) (by rw [chunk9_len]; omega)
              · exact checkList_sound chunk10 1000 (p / 6) chunk10_ok (by omega) (by rw [chunk10_len]; omega)
            · by_cases h_1200 : (p / 6) < 1200
              · exact checkList_sound chunk11 1100 (p / 6) chunk11_ok (by omega) (by rw [chunk11_len]; omega)
              · by_cases h_1300 : (p / 6) < 1300
                · exact checkList_sound chunk12 1200 (p / 6) chunk12_ok (by omega) (by rw [chunk12_len]; omega)
                · exact checkList_sound chunk13 1300 (p / 6) chunk13_ok (by omega) (by rw [chunk13_len]; omega)
          · by_cases h_1600 : (p / 6) < 1600
            · by_cases h_1500 : (p / 6) < 1500
              · exact checkList_sound chunk14 1400 (p / 6) chunk14_ok (by omega) (by rw [chunk14_len]; omega)
              · exact checkList_sound chunk15 1500 (p / 6) chunk15_ok (by omega) (by rw [chunk15_len]; omega)
            · by_cases h_1700 : (p / 6) < 1700
              · exact checkList_sound chunk16 1600 (p / 6) chunk16_ok (by omega) (by rw [chunk16_len]; omega)
              · by_cases h_1800 : (p / 6) < 1800
                · exact checkList_sound chunk17 1700 (p / 6) chunk17_ok (by omega) (by rw [chunk17_len]; omega)
                · exact checkList_sound chunk18 1800 (p / 6) chunk18_ok (by omega) (by rw [chunk18_len]; omega)
      · by_cases h_2900 : (p / 6) < 2900
        · by_cases h_2400 : (p / 6) < 2400
          · by_cases h_2100 : (p / 6) < 2100
            · by_cases h_2000 : (p / 6) < 2000
              · exact checkList_sound chunk19 1900 (p / 6) chunk19_ok (by omega) (by rw [chunk19_len]; omega)
              · exact checkList_sound chunk20 2000 (p / 6) chunk20_ok (by omega) (by rw [chunk20_len]; omega)
            · by_cases h_2200 : (p / 6) < 2200
              · exact checkList_sound chunk21 2100 (p / 6) chunk21_ok (by omega) (by rw [chunk21_len]; omega)
              · by_cases h_2300 : (p / 6) < 2300
                · exact checkList_sound chunk22 2200 (p / 6) chunk22_ok (by omega) (by rw [chunk22_len]; omega)
                · exact checkList_sound chunk23 2300 (p / 6) chunk23_ok (by omega) (by rw [chunk23_len]; omega)
          · by_cases h_2600 : (p / 6) < 2600
            · by_cases h_2500 : (p / 6) < 2500
              · exact checkList_sound chunk24 2400 (p / 6) chunk24_ok (by omega) (by rw [chunk24_len]; omega)
              · exact checkList_sound chunk25 2500 (p / 6) chunk25_ok (by omega) (by rw [chunk25_len]; omega)
            · by_cases h_2700 : (p / 6) < 2700
              · exact checkList_sound chunk26 2600 (p / 6) chunk26_ok (by omega) (by rw [chunk26_len]; omega)
              · by_cases h_2800 : (p / 6) < 2800
                · exact checkList_sound chunk27 2700 (p / 6) chunk27_ok (by omega) (by rw [chunk27_len]; omega)
                · exact checkList_sound chunk28 2800 (p / 6) chunk28_ok (by omega) (by rw [chunk28_len]; omega)
        · by_cases h_3400 : (p / 6) < 3400
          · by_cases h_3100 : (p / 6) < 3100
            · by_cases h_3000 : (p / 6) < 3000
              · exact checkList_sound chunk29 2900 (p / 6) chunk29_ok (by omega) (by rw [chunk29_len]; omega)
              · exact checkList_sound chunk30 3000 (p / 6) chunk30_ok (by omega) (by rw [chunk30_len]; omega)
            · by_cases h_3200 : (p / 6) < 3200
              · exact checkList_sound chunk31 3100 (p / 6) chunk31_ok (by omega) (by rw [chunk31_len]; omega)
              · by_cases h_3300 : (p / 6) < 3300
                · exact checkList_sound chunk32 3200 (p / 6) chunk32_ok (by omega) (by rw [chunk32_len]; omega)
                · exact checkList_sound chunk33 3300 (p / 6) chunk33_ok (by omega) (by rw [chunk33_len]; omega)
          · by_cases h_3600 : (p / 6) < 3600
            · by_cases h_3500 : (p / 6) < 3500
              · exact checkList_sound chunk34 3400 (p / 6) chunk34_ok (by omega) (by rw [chunk34_len]; omega)
              · exact checkList_sound chunk35 3500 (p / 6) chunk35_ok (by omega) (by rw [chunk35_len]; omega)
            · by_cases h_3700 : (p / 6) < 3700
              · exact checkList_sound chunk36 3600 (p / 6) chunk36_ok (by omega) (by rw [chunk36_len]; omega)
              · by_cases h_3800 : (p / 6) < 3800
                · exact checkList_sound chunk37 3700 (p / 6) chunk37_ok (by omega) (by rw [chunk37_len]; omega)
                · exact checkList_sound chunk38 3800 (p / 6) chunk38_ok (by omega) (by rw [chunk38_len]; omega)
    · by_cases h_5900 : (p / 6) < 5900
      · by_cases h_4900 : (p / 6) < 4900
        · by_cases h_4400 : (p / 6) < 4400
          · by_cases h_4100 : (p / 6) < 4100
            · by_cases h_4000 : (p / 6) < 4000
              · exact checkList_sound chunk39 3900 (p / 6) chunk39_ok (by omega) (by rw [chunk39_len]; omega)
              · exact checkList_sound chunk40 4000 (p / 6) chunk40_ok (by omega) (by rw [chunk40_len]; omega)
            · by_cases h_4200 : (p / 6) < 4200
              · exact checkList_sound chunk41 4100 (p / 6) chunk41_ok (by omega) (by rw [chunk41_len]; omega)
              · by_cases h_4300 : (p / 6) < 4300
                · exact checkList_sound chunk42 4200 (p / 6) chunk42_ok (by omega) (by rw [chunk42_len]; omega)
                · exact checkList_sound chunk43 4300 (p / 6) chunk43_ok (by omega) (by rw [chunk43_len]; omega)
          · by_cases h_4600 : (p / 6) < 4600
            · by_cases h_4500 : (p / 6) < 4500
              · exact checkList_sound chunk44 4400 (p / 6) chunk44_ok (by omega) (by rw [chunk44_len]; omega)
              · exact checkList_sound chunk45 4500 (p / 6) chunk45_ok (by omega) (by rw [chunk45_len]; omega)
            · by_cases h_4700 : (p / 6) < 4700
              · exact checkList_sound chunk46 4600 (p / 6) chunk46_ok (by omega) (by rw [chunk46_len]; omega)
              · by_cases h_4800 : (p / 6) < 4800
                · exact checkList_sound chunk47 4700 (p / 6) chunk47_ok (by omega) (by rw [chunk47_len]; omega)
                · exact checkList_sound chunk48 4800 (p / 6) chunk48_ok (by omega) (by rw [chunk48_len]; omega)
        · by_cases h_5400 : (p / 6) < 5400
          · by_cases h_5100 : (p / 6) < 5100
            · by_cases h_5000 : (p / 6) < 5000
              · exact checkList_sound chunk49 4900 (p / 6) chunk49_ok (by omega) (by rw [chunk49_len]; omega)
              · exact checkList_sound chunk50 5000 (p / 6) chunk50_ok (by omega) (by rw [chunk50_len]; omega)
            · by_cases h_5200 : (p / 6) < 5200
              · exact checkList_sound chunk51 5100 (p / 6) chunk51_ok (by omega) (by rw [chunk51_len]; omega)
              · by_cases h_5300 : (p / 6) < 5300
                · exact checkList_sound chunk52 5200 (p / 6) chunk52_ok (by omega) (by rw [chunk52_len]; omega)
                · exact checkList_sound chunk53 5300 (p / 6) chunk53_ok (by omega) (by rw [chunk53_len]; omega)
          · by_cases h_5600 : (p / 6) < 5600
            · by_cases h_5500 : (p / 6) < 5500
              · exact checkList_sound chunk54 5400 (p / 6) chunk54_ok (by omega) (by rw [chunk54_len]; omega)
              · exact checkList_sound chunk55 5500 (p / 6) chunk55_ok (by omega) (by rw [chunk55_len]; omega)
            · by_cases h_5700 : (p / 6) < 5700
              · exact checkList_sound chunk56 5600 (p / 6) chunk56_ok (by omega) (by rw [chunk56_len]; omega)
              · by_cases h_5800 : (p / 6) < 5800
                · exact checkList_sound chunk57 5700 (p / 6) chunk57_ok (by omega) (by rw [chunk57_len]; omega)
                · exact checkList_sound chunk58 5800 (p / 6) chunk58_ok (by omega) (by rw [chunk58_len]; omega)
      · by_cases h_6900 : (p / 6) < 6900
        · by_cases h_6400 : (p / 6) < 6400
          · by_cases h_6100 : (p / 6) < 6100
            · by_cases h_6000 : (p / 6) < 6000
              · exact checkList_sound chunk59 5900 (p / 6) chunk59_ok (by omega) (by rw [chunk59_len]; omega)
              · exact checkList_sound chunk60 6000 (p / 6) chunk60_ok (by omega) (by rw [chunk60_len]; omega)
            · by_cases h_6200 : (p / 6) < 6200
              · exact checkList_sound chunk61 6100 (p / 6) chunk61_ok (by omega) (by rw [chunk61_len]; omega)
              · by_cases h_6300 : (p / 6) < 6300
                · exact checkList_sound chunk62 6200 (p / 6) chunk62_ok (by omega) (by rw [chunk62_len]; omega)
                · exact checkList_sound chunk63 6300 (p / 6) chunk63_ok (by omega) (by rw [chunk63_len]; omega)
          · by_cases h_6600 : (p / 6) < 6600
            · by_cases h_6500 : (p / 6) < 6500
              · exact checkList_sound chunk64 6400 (p / 6) chunk64_ok (by omega) (by rw [chunk64_len]; omega)
              · exact checkList_sound chunk65 6500 (p / 6) chunk65_ok (by omega) (by rw [chunk65_len]; omega)
            · by_cases h_6700 : (p / 6) < 6700
              · exact checkList_sound chunk66 6600 (p / 6) chunk66_ok (by omega) (by rw [chunk66_len]; omega)
              · by_cases h_6800 : (p / 6) < 6800
                · exact checkList_sound chunk67 6700 (p / 6) chunk67_ok (by omega) (by rw [chunk67_len]; omega)
                · exact checkList_sound chunk68 6800 (p / 6) chunk68_ok (by omega) (by rw [chunk68_len]; omega)
        · by_cases h_7400 : (p / 6) < 7400
          · by_cases h_7100 : (p / 6) < 7100
            · by_cases h_7000 : (p / 6) < 7000
              · exact checkList_sound chunk69 6900 (p / 6) chunk69_ok (by omega) (by rw [chunk69_len]; omega)
              · exact checkList_sound chunk70 7000 (p / 6) chunk70_ok (by omega) (by rw [chunk70_len]; omega)
            · by_cases h_7200 : (p / 6) < 7200
              · exact checkList_sound chunk71 7100 (p / 6) chunk71_ok (by omega) (by rw [chunk71_len]; omega)
              · by_cases h_7300 : (p / 6) < 7300
                · exact checkList_sound chunk72 7200 (p / 6) chunk72_ok (by omega) (by rw [chunk72_len]; omega)
                · exact checkList_sound chunk73 7300 (p / 6) chunk73_ok (by omega) (by rw [chunk73_len]; omega)
          · by_cases h_7600 : (p / 6) < 7600
            · by_cases h_7500 : (p / 6) < 7500
              · exact checkList_sound chunk74 7400 (p / 6) chunk74_ok (by omega) (by rw [chunk74_len]; omega)
              · exact checkList_sound chunk75 7500 (p / 6) chunk75_ok (by omega) (by rw [chunk75_len]; omega)
            · by_cases h_7700 : (p / 6) < 7700
              · exact checkList_sound chunk76 7600 (p / 6) chunk76_ok (by omega) (by rw [chunk76_len]; omega)
              · by_cases h_7800 : (p / 6) < 7800
                · exact checkList_sound chunk77 7700 (p / 6) chunk77_ok (by omega) (by rw [chunk77_len]; omega)
                · exact checkList_sound chunk78 7800 (p / 6) chunk78_ok (by omega) (by rw [chunk78_len]; omega)
  rcases hw with ⟨w, hw⟩
  rw [← hp_eq] at hw
  exact checkOne_sound hp hp6 hp_le hnotmem hw
