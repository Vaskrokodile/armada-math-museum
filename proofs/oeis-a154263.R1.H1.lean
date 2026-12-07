import OMAReductions.R_oeis_a154263_R1

private lemma le_fib_add_one : ∀ k : ℕ, k ≤ Nat.fib k + 1
  | 0 => by simp
  | 1 => by simp
  | 2 => by decide
  | k + 3 => by
    have h1 : 1 ≤ Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    have ih := le_fib_add_one (k + 2)
    have h2 : k + 1 + 1 = k + 2 := by omega
    rw [Nat.fib_add_two, h2]
    omega

private lemma a_pos_of_witness {n p s t : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hs : 1 < s) (ht : 1 < t)
    (hsum : p + Nat.fib s + (Nat.fib t) ^ 3 = n)
    (hodd : Odd (Nat.fib s) ∨ Odd (Nat.fib t)) :
    0 < OMA.S_oeis_a154263.a n := by
  unfold OMA.S_oeis_a154263.a
  have hfin : ({x : ℕ × ℕ × ℕ | x.1.Prime ∧ Odd x.1 ∧ 1 < x.2.1 ∧ 1 < x.2.2 ∧
      x.1 + Nat.fib x.2.1 + (Nat.fib x.2.2) ^ 3 = n ∧
      (Odd (Nat.fib x.2.1) ∨ Odd (Nat.fib x.2.2))}).Finite := by
    refine (Finset.range (n + 2) ×ˢ Finset.range (n + 2) ×ˢ Finset.range (n + 2)).finite_toSet.subset ?_
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    rcases hx with ⟨_, _, _, _, hxeq, _⟩
    have hs_le : x.2.1 ≤ Nat.fib x.2.1 + 1 := le_fib_add_one x.2.1
    have ht_le : x.2.2 ≤ Nat.fib x.2.2 + 1 := le_fib_add_one x.2.2
    have ht_pow : Nat.fib x.2.2 ≤ (Nat.fib x.2.2) ^ 3 := Nat.le_self_pow (by omega) _
    exact ⟨by omega, by omega, by omega⟩
  exact (Set.ncard_pos hfin).mpr ⟨(p, s, t), hp, hp_odd, hs, ht, hsum, hodd⟩

private def fibSmall : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5
  | 6 => 8 | 7 => 13 | 8 => 21 | 9 => 34 | 10 => 55 | 11 => 89
  | 12 => 144 | 13 => 233 | 14 => 377 | 15 => 610 | 16 => 987
  | 17 => 1597 | 18 => 2584 | _ => 0

private lemma fibSmall_eq {k : ℕ} (hk : k ≤ 18) : fibSmall k = Nat.fib k := by
  have h : ∀ i : Fin 19, fibSmall i.1 = Nat.fib i.1 := by decide
  exact h ⟨k, by omega⟩

private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private lemma prime_lt_55_mem {q : ℕ} (hq55 : q < 55) (hq : q.Prime) : q ∈ smallPrimes := by
  have h : ∀ i : Fin 55, i.1.Prime → i.1 ∈ smallPrimes := by decide
  exact h ⟨q, hq55⟩ hq

private def noDivSmall (p : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (d * d > p || p % d != 0) && noDivSmall p ds

private lemma noDivSmall_sound {p : ℕ} {ds : List ℕ} (h : noDivSmall p ds = true) :
    ∀ d ∈ ds, d * d ≤ p → p % d ≠ 0 := by
  induction ds with
  | nil => intro d hd; simp at hd
  | cons d ds ih =>
    simp only [noDivSmall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    intro x hx hsq
    rcases List.mem_cons.mp hx with rfl | hxs
    · rcases h.1 with hgt | hne
      · omega
      · exact hne
    · exact ih h.2 x hxs hsq

private def isOddPrime3000 (p : ℕ) : Bool :=
  3 ≤ p && p ≤ 3000 && p % 2 != 0 && noDivSmall p smallPrimes

private lemma isOddPrime3000_sound {p : ℕ} (h : isOddPrime3000 p = true) : p.Prime ∧ Odd p := by
  simp only [isOddPrime3000, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hp3, hp3000⟩, hp2⟩, hdiv⟩
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  refine ⟨?_, hodd⟩
  by_contra hnp
  have hmf_sq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : p.minFac < 55 := by nlinarith
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_mem : p.minFac ∈ smallPrimes := prime_lt_55_mem hmf_lt hmf_prime
  have hne : p % p.minFac ≠ 0 := noDivSmall_sound hdiv p.minFac hmf_mem (by simpa [sq] using hmf_sq)
  exact hne (Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd p))

private def checkChunk : ℕ → List ℕ → Bool
  | _, [] => true
  | n, c :: cs =>
    let s := c / 8
    let t := c % 8
    let fs := fibSmall s
    let ft := fibSmall t
    let ft3 := ft * ft * ft
    1 < s && s ≤ 18 && 1 < t && t ≤ 18 &&
    fs + ft3 < n &&
    (fs % 2 == 1 || ft % 2 == 1) &&
    isOddPrime3000 (n - fs - ft3) &&
    checkChunk (n + 1) cs

private lemma checkChunk_sound : ∀ (start : ℕ) (cs : List ℕ),
    checkChunk start cs = true →
    ∀ n : ℕ, start ≤ n → n < start + cs.length → 0 < OMA.S_oeis_a154263.a n
  | start, [], _, n, hn1, hn2 => by simp at hn2; omega
  | start, c :: cs, hchk, n, hn1, hn2 => by
    simp only [checkChunk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hs1, hs18⟩, ht1⟩, ht18⟩, hlt⟩, hodd_b⟩, hp_b⟩, hrest⟩
    by_cases heq : n = start
    · subst heq
      have hs_eq : fibSmall (c / 8) = Nat.fib (c / 8) := fibSmall_eq hs18
      have ht_eq : fibSmall (c % 8) = Nat.fib (c % 8) := fibSmall_eq ht18
      obtain ⟨hp_prime, hp_odd⟩ := isOddPrime3000_sound hp_b
      have hsum : (n - fibSmall (c / 8) - fibSmall (c % 8) * fibSmall (c % 8) * fibSmall (c % 8)) +
          Nat.fib (c / 8) + (Nat.fib (c % 8)) ^ 3 = n := by
        rw [← hs_eq, ← ht_eq]
        have hpow : fibSmall (c % 8) ^ 3 = fibSmall (c % 8) * fibSmall (c % 8) * fibSmall (c % 8) := by ring
        omega
      have hodd : Odd (Nat.fib (c / 8)) ∨ Odd (Nat.fib (c % 8)) := by
        rcases hodd_b with hfs | hft
        · left; rw [← hs_eq]; exact Nat.odd_iff.mpr hfs
        · right; rw [← ht_eq]; exact Nat.odd_iff.mpr hft
      exact a_pos_of_witness hp_prime hp_odd hs1 ht1 hsum hodd
    · have hn1' : start + 1 ≤ n := by omega
      have hn2' : n < (start + 1) + cs.length := by simp only [List.length_cons] at hn2; omega
      exact checkChunk_sound (start + 1) cs hrest n hn1' hn2'

private def chunk0 : List ℕ := [
  18, 26, 18, 26, 18, 26, 34, 50, 18, 26, 18, 26, 34, 35, 18, 26, 18, 26, 34, 35, 18, 26, 34, 50, 42,
  35, 18, 26, 18, 26, 34, 43, 42, 50, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74
]

private lemma chunk0_ok : checkChunk 5 chunk0 = true := rfl

private lemma chunk0_len : chunk0.length = 50 := rfl

private def chunk1 : List ℕ := [
  18, 26, 34, 74, 42, 43, 18, 26, 18, 26, 34, 74, 42, 50, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 42,
  50, 18, 26, 34, 35, 18, 26, 34, 50, 42, 35, 18, 26, 34, 74, 42, 74, 58, 50, 18, 26, 34, 74, 18, 26
]

private lemma chunk1_ok : checkChunk 55 chunk1 = true := rfl

private lemma chunk1_len : chunk1.length = 50 := rfl

private def chunk2 : List ℕ := [
  18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 58, 50, 58, 74, 66, 43, 58, 59, 18,
  26, 34, 74, 18, 26, 34, 50, 42, 74, 18, 26, 18, 26, 34, 74, 42, 50, 60, 50, 66, 98, 18, 26, 18, 26
]

private lemma chunk2_ok : checkChunk 105 chunk2 = true := rfl

private lemma chunk2_len : chunk2.length = 50 := rfl

private def chunk3 : List ℕ := [
  34, 98, 42, 50, 18, 26, 34, 74, 42, 98, 18, 26, 34, 98, 18, 26, 34, 50, 42, 74, 18, 26, 34, 35, 42,
  43, 18, 26, 18, 26, 34, 74, 42, 50, 66, 50, 90, 74, 18, 26, 18, 26, 34, 74, 18, 26, 18, 26, 34, 98
]

private lemma chunk3_ok : checkChunk 155 chunk3 = true := rfl

private lemma chunk3_len : chunk3.length = 50 := rfl

private def chunk4 : List ℕ := [
  42, 50, 58, 50, 20, 35, 58, 98, 18, 26, 34, 74, 42, 98, 66, 50, 66, 35, 82, 98, 18, 26, 34, 74, 18,
  26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 18, 26, 18, 26, 34, 74, 42, 50, 66, 50, 66, 98, 18, 26
]

private lemma chunk4_ok : checkChunk 205 chunk4 = true := rfl

private lemma chunk4_len : chunk4.length = 50 := rfl

private def chunk5 : List ℕ := [
  34, 67, 42, 74, 18, 26, 34, 74, 42, 74, 18, 26, 34, 74, 42, 43, 18, 26, 18, 26, 34, 74, 42, 50, 18,
  26, 34, 98, 18, 26, 18, 26, 34, 35, 42, 50, 58, 50, 66, 98, 18, 26, 34, 74, 42, 67, 90, 50, 66, 74
]

private lemma chunk5_ok : checkChunk 255 chunk5 = true := rfl

private lemma chunk5_len : chunk5.length = 50 := rfl

private def chunk6 : List ℕ := [
  66, 74, 58, 98, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 98, 58, 50, 58, 74, 66,
  43, 58, 59, 18, 26, 34, 98, 42, 98, 18, 26, 34, 74, 42, 98, 58, 50, 90, 74, 18, 26, 18, 26, 34, 91
]

private lemma chunk6_ok : checkChunk 305 chunk6 = true := rfl

private lemma chunk6_len : chunk6.length = 50 := rfl

private def chunk7 : List ℕ := [
  18, 26, 34, 50, 42, 35, 18, 26, 34, 35, 42, 74, 58, 50, 18, 26, 34, 74, 42, 98, 18, 26, 34, 98, 42,
  43, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 18, 26, 34, 74, 42, 98, 58, 50, 18, 26, 34, 74, 18, 26
]

private lemma chunk7_ok : checkChunk 355 chunk7 = true := rfl

private lemma chunk7_len : chunk7.length = 50 := rfl

private def chunk8 : List ℕ := [
  34, 50, 42, 74, 82, 50, 18, 26, 34, 74, 42, 98, 20, 50, 66, 35, 18, 26, 18, 26, 34, 98, 42, 50, 82,
  50, 66, 74, 18, 26, 18, 26, 34, 98, 42, 50, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 18, 26, 34, 74
]

private lemma chunk8_ok : checkChunk 405 chunk8 = true := rfl

private lemma chunk8_len : chunk8.length = 50 := rfl

private def chunk9 : List ℕ := [
  42, 74, 58, 50, 18, 26, 34, 98, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74, 58, 50, 58, 74, 66,
  43, 18, 26, 34, 74, 42, 67, 82, 50, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74, 82, 50, 18, 26, 34, 98
]

private lemma chunk9_ok : checkChunk 455 chunk9 = true := rfl

private lemma chunk9_len : chunk9.length = 50 := rfl

private def chunk10 : List ℕ := [
  18, 26, 34, 50, 42, 35, 18, 26, 34, 74, 42, 43, 58, 50, 82, 35, 66, 74, 18, 26, 18, 26, 34, 98, 42,
  50, 66, 50, 90, 74, 58, 43, 58, 74, 90, 91, 106, 98, 18, 26, 34, 98, 42, 107, 18, 26, 34, 35, 42, 98
]

private lemma chunk10_ok : checkChunk 505 chunk10 = true := rfl

private lemma chunk10_len : chunk10.length = 50 := rfl

private def chunk11 : List ℕ := [
  58, 50, 90, 74, 18, 26, 34, 59, 42, 98, 18, 26, 34, 35, 42, 43, 18, 26, 18, 26, 34, 74, 42, 50, 18,
  26, 34, 74, 42, 98, 58, 50, 106, 98, 18, 26, 34, 74, 42, 98, 18, 26, 34, 74, 42, 43, 18, 26, 18, 26
]

private lemma chunk11_ok : checkChunk 555 chunk11 = true := rfl

private lemma chunk11_len : chunk11.length = 50 := rfl

private def chunk12 : List ℕ := [
  34, 74, 42, 50, 18, 26, 34, 74, 42, 122, 18, 26, 34, 122, 18, 26, 18, 26, 34, 98, 42, 50, 58, 50, 66,
  122, 58, 98, 18, 26, 34, 74, 42, 59, 66, 50, 66, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74
]

private lemma chunk12_ok : checkChunk 605 chunk12 = true := rfl

private lemma chunk12_len : chunk12.length = 50 := rfl

private def chunk13 : List ℕ := [
  18, 26, 34, 122, 42, 43, 18, 26, 18, 26, 34, 74, 42, 50, 66, 50, 114, 122, 58, 43, 18, 26, 34, 74, 18,
  26, 34, 50, 42, 122, 18, 26, 34, 74, 42, 122, 58, 50, 18, 26, 34, 74, 42, 59, 66, 50, 106, 98, 18, 26
]

private lemma chunk13_ok : checkChunk 655 chunk13 = true := rfl

private lemma chunk13_len : chunk13.length = 50 := rfl

private def chunk14 : List ℕ := [
  34, 67, 42, 74, 82, 50, 18, 26, 34, 98, 42, 98, 82, 50, 20, 122, 18, 26, 34, 122, 42, 74, 114, 50, 18,
  26, 34, 98, 42, 115, 18, 26, 34, 98, 42, 43, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 90, 50, 18, 26
]

private lemma chunk14_ok : checkChunk 705 chunk14 = true := rfl

private lemma chunk14_len : chunk14.length = 50 := rfl

private def chunk15 : List ℕ := [
  34, 43, 42, 98, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74, 36, 50, 18, 26, 34, 74, 18, 26, 34, 50, 42,
  35, 90, 50, 58, 122, 20, 74, 58, 98, 18, 26, 34, 74, 42, 59, 66, 50, 106, 98, 18, 26, 34, 122, 42, 74
]

private lemma chunk15_ok : checkChunk 755 chunk15 = true := rfl

private lemma chunk15_len : chunk15.length = 50 := rfl

private def chunk16 : List ℕ := [
  106, 50, 82, 74, 66, 122, 18, 26, 18, 26, 34, 67, 42, 50, 66, 50, 106, 74, 18, 26, 18, 26, 34, 98, 18,
  26, 18, 26, 34, 122, 42, 50, 58, 50, 114, 122, 18, 26, 34, 74, 42, 74, 90, 50, 66, 122, 66, 122, 58, 98
]

private lemma chunk16_ok : checkChunk 805 chunk16 = true := rfl

private lemma chunk16_len : chunk16.length = 50 := rfl

private def chunk17 : List ℕ := [
  18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 58, 50, 58, 74, 66, 43, 58, 98, 18,
  26, 34, 122, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74, 58, 50, 58, 74, 66, 43, 58, 98, 66, 122
]

private lemma chunk17_ok : checkChunk 855 chunk17 = true := rfl

private lemma chunk17_len : chunk17.length = 50 := rfl

private def chunk18 : List ℕ := [
  66, 98, 106, 59, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74, 82, 50, 18, 26, 34, 122, 42, 83, 60, 50, 66,
  35, 18, 26, 34, 125, 42, 67, 82, 50, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 18, 26, 34, 35, 42, 74
]

private lemma chunk18_ok : checkChunk 905 chunk18 = true := rfl

private lemma chunk18_len : chunk18.length = 50 := rfl

private def chunk19 : List ℕ := [
  18, 26, 34, 122, 42, 122, 58, 50, 66, 74, 114, 98, 58, 98, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 18,
  26, 34, 74, 42, 98, 18, 26, 34, 74, 42, 122, 58, 50, 18, 26, 34, 43, 42, 98, 18, 26, 34, 74, 42, 98
]

private lemma chunk19_ok : checkChunk 955 chunk19 = true := rfl

private lemma chunk19_len : chunk19.length = 50 := rfl

private def chunk20 : List ℕ := [
  58, 50, 106, 98, 82, 43, 18, 26, 34, 107, 18, 26, 34, 50, 42, 122, 18, 26, 18, 26, 34, 74, 42, 50, 130,
  50, 66, 74, 18, 26, 18, 26, 34, 67, 42, 50, 18, 26, 34, 74, 42, 43, 58, 50, 130, 122, 18, 26, 18, 26
]

private lemma chunk20_ok : checkChunk 1005 chunk20 = true := rfl

private lemma chunk20_len : chunk20.length = 50 := rfl

private def chunk21 : List ℕ := [
  34, 74, 42, 50, 130, 50, 66, 35, 18, 26, 18, 26, 34, 74, 42, 50, 18, 26, 34, 74, 42, 43, 58, 50, 114,
  35, 90, 98, 58, 74, 66, 74, 82, 91, 18, 26, 34, 98, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 74
]

private lemma chunk21_ok : checkChunk 1055 chunk21 = true := rfl

private lemma chunk21_len : chunk21.length = 50 := rfl

private def chunk22 : List ℕ := [
  18, 26, 34, 35, 42, 122, 18, 26, 34, 122, 42, 98, 58, 50, 18, 26, 34, 74, 42, 59, 18, 26, 34, 74, 42,
  43, 18, 26, 34, 122, 42, 98, 58, 50, 66, 35, 90, 98, 58, 74, 66, 67, 82, 91, 82, 59, 66, 74, 18, 26
]

private lemma chunk22_ok : checkChunk 1105 chunk22 = true := rfl

private lemma chunk22_len : chunk22.length = 50 := rfl

private def chunk23 : List ℕ := [
  18, 26, 34, 74, 42, 50, 130, 50, 106, 74, 18, 26, 34, 122, 42, 107, 106, 50, 18, 26, 34, 98, 42, 98, 82,
  50, 90, 122, 18, 26, 34, 74, 42, 74, 18, 26, 34, 35, 42, 98, 18, 26, 34, 74, 42, 43, 58, 50, 18, 26
]

private lemma chunk23_ok : checkChunk 1155 chunk23 = true := rfl

private lemma chunk23_len : chunk23.length = 50 := rfl

private def chunk24 : List ℕ := [
  34, 74, 42, 98, 66, 50, 106, 122, 90, 98, 18, 26, 34, 122, 18, 26, 34, 50, 42, 122, 18, 26, 34, 74, 42,
  122, 18, 26, 18, 26, 34, 74, 42, 50, 18, 26, 34, 98, 42, 43, 58, 50, 106, 74, 82, 43, 18, 26, 34, 98
]

private lemma chunk24_ok : checkChunk 1205 chunk24 = true := rfl

private lemma chunk24_len : chunk24.length = 50 := rfl

private def chunk25 : List ℕ := [
  42, 83, 82, 50, 66, 35, 18, 26, 34, 74, 42, 74, 106, 50, 82, 122, 66, 74, 58, 98, 84, 83, 90, 67, 18,
  26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 18, 26, 18, 26, 34, 98, 42, 50, 18, 26, 34, 122, 18, 26
]

private lemma chunk25_ok : checkChunk 1255 chunk25 = true := rfl

private lemma chunk25_len : chunk25.length = 50 := rfl

private def chunk26 : List ℕ := [
  18, 26, 34, 98, 18, 26, 34, 50, 42, 74, 58, 50, 58, 74, 66, 122, 18, 26, 18, 26, 34, 74, 42, 50, 18,
  26, 34, 74, 42, 43, 58, 50, 106, 74, 82, 43, 58, 74, 66, 122, 82, 98, 82, 59, 66, 122, 106, 83, 82, 74
]

private lemma chunk26_ok : checkChunk 1305 chunk26 = true := rfl

private lemma chunk26_len : chunk26.length = 50 := rfl

private def chunk27 : List ℕ := [
  114, 74, 82, 98, 82, 83, 114, 74, 18, 26, 34, 83, 42, 98, 18, 26, 34, 122, 42, 98, 18, 26, 34, 35, 42,
  122, 58, 50, 18, 26, 34, 43, 42, 59, 66, 50, 90, 35, 90, 98, 58, 74, 90, 122, 114, 91, 18, 26, 34, 98
]

private lemma chunk27_ok : checkChunk 1355 chunk27 = true := rfl

private lemma chunk27_len : chunk27.length = 50 := rfl

private def chunk28 : List ℕ := [
  42, 115, 130, 50, 90, 35, 18, 26, 34, 131, 42, 74, 82, 50, 130, 122, 66, 98, 58, 98, 18, 26, 34, 98, 18,
  26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 18, 26, 34, 74, 42, 98, 58, 50, 18, 26, 34, 98, 18, 26
]

private lemma chunk28_ok : checkChunk 1405 chunk28 = true := rfl

private lemma chunk28_len : chunk28.length = 50 := rfl

private def chunk29 : List ℕ := [
  18, 26, 34, 74, 42, 50, 18, 26, 34, 74, 42, 98, 58, 50, 66, 122, 90, 98, 18, 26, 34, 67, 42, 91, 82,
  50, 66, 74, 18, 26, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 18, 26, 34, 35
]

private lemma chunk29_ok : checkChunk 1455 chunk29 = true := rfl

private lemma chunk29_len : chunk29.length = 50 := rfl

private def chunk30 : List ℕ := [
  42, 74, 58, 50, 66, 35, 66, 98, 18, 26, 34, 74, 42, 74, 90, 50, 66, 74, 90, 74, 18, 26, 34, 74, 42,
  122, 106, 50, 18, 26, 34, 43, 42, 107, 82, 50, 90, 35, 82, 98, 18, 26, 34, 122, 42, 83, 18, 26, 34, 98
]

private lemma chunk30_ok : checkChunk 1505 chunk30 = true := rfl

private lemma chunk30_len : chunk30.length = 50 := rfl

private def chunk31 : List ℕ := [
  18, 26, 34, 50, 42, 35, 18, 26, 34, 122, 42, 74, 58, 50, 18, 26, 34, 98, 18, 26, 34, 50, 42, 74, 82,
  50, 18, 26, 34, 74, 18, 26, 34, 50, 42, 35, 114, 50, 58, 74, 106, 98, 58, 98, 18, 26, 34, 74, 18, 26
]

private lemma chunk31_ok : checkChunk 1555 chunk31 = true := rfl

private lemma chunk31_len : chunk31.length = 50 := rfl

private def chunk32 : List ℕ := [
  34, 50, 42, 122, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 18, 26, 18, 26, 34, 98, 42, 50, 18,
  26, 34, 74, 42, 98, 58, 50, 114, 98, 18, 26, 34, 74, 42, 74, 138, 50, 130, 74, 66, 122, 58, 139, 82, 74
]

private lemma chunk32_ok : checkChunk 1605 chunk32 = true := rfl

private lemma chunk32_len : chunk32.length = 50 := rfl

private def chunk33 : List ℕ := [
  114, 74, 82, 59, 18, 26, 34, 74, 42, 83, 18, 26, 34, 98, 18, 26, 18, 26, 34, 122, 42, 50, 58, 50, 66,
  122, 58, 43, 58, 59, 66, 67, 90, 98, 66, 59, 66, 74, 82, 98, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74
]

private lemma chunk33_ok : checkChunk 1655 chunk33 = true := rfl

private lemma chunk33_len : chunk33.length = 50 := rfl

private def chunk34 : List ℕ := [
  42, 50, 58, 50, 90, 35, 18, 26, 34, 122, 42, 98, 90, 50, 66, 122, 66, 43, 18, 26, 18, 26, 34, 74, 42,
  50, 66, 50, 106, 74, 18, 26, 34, 67, 42, 122, 44, 50, 18, 26, 34, 98, 42, 29, 18, 26, 34, 98, 42, 98
]

private lemma chunk34_ok : checkChunk 1705 chunk34 = true := rfl

private lemma chunk34_len : chunk34.length = 50 := rfl

private def chunk35 : List ℕ := [
  18, 26, 34, 74, 42, 43, 18, 26, 34, 98, 42, 98, 58, 50, 66, 35, 138, 98, 58, 122, 66, 74, 82, 139, 18,
  26, 34, 74, 42, 83, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 42, 50, 58, 50, 66, 35, 58, 98, 18, 26
]

private lemma chunk35_ok : checkChunk 1755 chunk35 = true := rfl

private lemma chunk35_len : chunk35.length = 50 := rfl

private def chunk36 : List ℕ := [
  34, 67, 42, 98, 66, 50, 66, 74, 18, 26, 34, 67, 42, 74, 36, 50, 138, 74, 66, 74, 18, 26, 34, 122, 42,
  67, 90, 50, 18, 26, 34, 74, 42, 98, 82, 50, 106, 98, 82, 98, 58, 74, 106, 122, 18, 26, 34, 59, 42, 98
]

private lemma chunk36_ok : checkChunk 1805 chunk36 = true := rfl

private lemma chunk36_len : chunk36.length = 50 := rfl

private def chunk37 : List ℕ := [
  106, 50, 82, 74, 114, 122, 58, 107, 18, 26, 34, 74, 42, 98, 18, 26, 34, 35, 18, 26, 18, 26, 34, 98, 18,
  26, 18, 26, 34, 35, 42, 50, 58, 50, 66, 122, 18, 26, 34, 122, 42, 74, 106, 50, 66, 122, 66, 74, 18, 26
]

private lemma chunk37_ok : checkChunk 1855 chunk37 = true := rfl

private lemma chunk37_len : chunk37.length = 50 := rfl

private def chunk38 : List ℕ := [
  34, 74, 42, 74, 18, 26, 34, 74, 42, 74, 18, 26, 34, 122, 42, 43, 58, 50, 66, 74, 130, 43, 58, 98, 66,
  122, 106, 98, 18, 26, 18, 26, 34, 122, 42, 50, 130, 50, 106, 35, 58, 98, 58, 74, 114, 107, 18, 26, 18, 26
]

private lemma chunk38_ok : checkChunk 1905 chunk38 = true := rfl

private lemma chunk38_len : chunk38.length = 50 := rfl

private def chunk39 : List ℕ := [
  34, 98, 42, 50, 130, 50, 90, 35, 58, 43, 58, 74, 90, 74, 82, 59, 66, 122, 66, 91, 18, 26, 34, 122, 42,
  67, 18, 26, 34, 74, 42, 74, 58, 50, 18, 26, 34, 98, 42, 59, 18, 26, 34, 35, 18, 26, 18, 26, 34, 35
]

private lemma chunk39_ok : checkChunk 1955 chunk39 = true := rfl

private lemma chunk39_len : chunk39.length = 50 := rfl

private def chunk40 : List ℕ := [
  18, 26, 34, 50, 42, 122, 58, 50, 18, 26, 34, 98, 42, 98, 18, 26, 34, 74, 42, 98, 58, 50, 130, 74, 18,
  26, 18, 26, 34, 74, 42, 50, 130, 50, 66, 122, 18, 26, 34, 122, 42, 74, 114, 50, 66, 122, 66, 74, 58, 115
]

private lemma chunk40_ok : checkChunk 2005 chunk40 = true := rfl

private lemma chunk40_len : chunk40.length = 50 := rfl

private def chunk41 : List ℕ := [
  18, 26, 34, 98, 42, 59, 66, 50, 90, 74, 18, 26, 34, 67, 42, 122, 18, 26, 34, 74, 42, 98, 58, 50, 130,
  35, 106, 122, 18, 26, 18, 26, 34, 74, 18, 26, 18, 26, 34, 98, 42, 50, 58, 50, 114, 122, 18, 26, 34, 74
]

private lemma chunk41_ok : checkChunk 2055 chunk41 = true := rfl

private lemma chunk41_len : chunk41.length = 50 := rfl

private def chunk42 : List ℕ := [
  42, 115, 90, 50, 66, 122, 66, 43, 18, 26, 18, 26, 34, 74, 42, 50, 66, 50, 106, 74, 58, 43, 58, 67, 90,
  107, 18, 26, 18, 26, 34, 91, 42, 50, 18, 26, 34, 98, 18, 26, 18, 26, 34, 74, 42, 50, 58, 50, 66, 122
]

private lemma chunk42_ok : checkChunk 2105 chunk42 = true := rfl

private lemma chunk42_len : chunk42.length = 50 := rfl

private def chunk43 : List ℕ := [
  18, 26, 34, 59, 42, 122, 114, 50, 18, 26, 34, 74, 42, 115, 82, 50, 90, 74, 90, 98, 58, 74, 90, 74, 90,
  91, 18, 26, 34, 98, 42, 91, 82, 50, 90, 122, 138, 43, 58, 122, 84, 74, 82, 98, 82, 59, 66, 76, 90, 83
]

private lemma chunk43_ok : checkChunk 2155 chunk43 = true := rfl

private lemma chunk43_len : chunk43.length = 50 := rfl

private def chunk44 : List ℕ := [
  18, 26, 34, 98, 18, 26, 34, 50, 42, 74, 18, 26, 34, 122, 42, 122, 58, 50, 18, 26, 34, 98, 42, 98, 66,
  50, 90, 98, 90, 98, 58, 67, 106, 74, 18, 26, 18, 26, 34, 98, 18, 26, 34, 50, 42, 35, 58, 50, 18, 26
]

private lemma chunk44_ok : checkChunk 2205 chunk44 = true := rfl

private lemma chunk44_len : chunk44.length = 50 := rfl

private def chunk45 : List ℕ := [
  34, 74, 42, 98, 66, 50, 66, 35, 82, 43, 58, 67, 114, 122, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42,
  122, 58, 50, 18, 26, 34, 74, 42, 98, 18, 26, 34, 35, 42, 43, 18, 26, 34, 98, 18, 26, 34, 50, 42, 74
]

private lemma chunk45_ok : checkChunk 2255 chunk45 = true := rfl

private lemma chunk45_len : chunk45.length = 50 := rfl

private def chunk46 : List ℕ := [
  44, 50, 58, 74, 66, 122, 18, 26, 18, 26, 34, 74, 42, 50, 66, 50, 106, 74, 58, 98, 58, 67, 90, 74, 82,
  59, 66, 74, 66, 122, 18, 26, 34, 67, 42, 67, 18, 26, 18, 26, 34, 74, 42, 50, 18, 26, 34, 98, 18, 26
]

private lemma chunk46_ok : checkChunk 2305 chunk46 = true := rfl

private lemma chunk46_len : chunk46.length = 50 := rfl

private def chunk47 : List ℕ := [
  34, 50, 42, 98, 18, 26, 34, 35, 42, 122, 58, 50, 82, 74, 66, 122, 58, 59, 18, 26, 34, 74, 42, 59, 18,
  26, 34, 74, 18, 26, 18, 26, 34, 98, 42, 50, 18, 26, 34, 122, 18, 26, 34, 50, 42, 122, 18, 26, 34, 35
]

private lemma chunk47_ok : checkChunk 2355 chunk47 = true := rfl

private lemma chunk47_len : chunk47.length = 50 := rfl

private def chunk48 : List ℕ := [
  42, 74, 58, 50, 138, 35, 66, 74, 18, 26, 34, 74, 42, 74, 18, 26, 34, 122, 42, 74, 18, 26, 34, 74, 42,
  43, 58, 50, 66, 74, 130, 43, 58, 98, 18, 26, 34, 98, 18, 26, 34, 50, 42, 35, 18, 26, 34, 74, 42, 98
]

private lemma chunk48_ok : checkChunk 2405 chunk48 = true := rfl

private lemma chunk48_len : chunk48.length = 50 := rfl

private def chunk49 : List ℕ := [
  58, 50, 138, 74, 66, 43, 18, 26, 34, 139, 42, 67, 82, 50, 18, 26, 34, 74, 42, 83, 18, 26, 34, 98, 18,
  26, 34, 50, 42, 98, 106, 50, 58, 122, 66, 122, 58, 98, 82, 74, 66, 98, 82, 59, 66, 122, 90, 74, 82, 83
]

private lemma chunk49_ok : checkChunk 2455 chunk49 = true := rfl

private lemma chunk49_len : chunk49.length = 50 := rfl

private def chunk50 : List ℕ := [
  18, 26, 34, 74, 42, 83, 130, 50, 90, 35, 82, 98, 58, 122, 114, 91, 106, 98, 18, 26, 34, 98, 42, 98, 82,
  50, 90, 35, 18, 26, 34, 83, 42, 74, 114, 50, 18, 26, 34, 98, 18, 26, 34, 50, 42, 35, 18, 26, 18, 26
]

private lemma chunk50_ok : checkChunk 2505 chunk50 = true := rfl

private lemma chunk50_len : chunk50.length = 50 := rfl

private def chunk51 : List ℕ := [
  34, 74, 42, 50, 18, 26, 34, 98, 42, 43, 58, 50, 90, 98, 138, 43, 58, 59, 66, 74, 106, 139, 82, 74, 66,
  67, 18, 26, 34, 74, 42, 74, 82, 50, 130, 122, 106, 74, 18, 26, 18, 26, 34, 122, 42, 50, 66, 50, 84, 98
]

private lemma chunk51_ok : checkChunk 2555 chunk51 = true := rfl

private lemma chunk51_len : chunk51.length = 50 := rfl

private def chunk52 : List ℕ := [
  58, 43, 58, 122, 130, 122, 18, 26, 34, 74, 42, 146, 106, 50, 18, 26, 34, 98, 18, 26, 34, 50, 42, 74, 90,
  50, 58, 146, 90, 43, 18, 26, 34, 122, 42, 122, 90, 50, 66, 74, 106, 146, 58, 98, 18, 26, 34, 74, 42, 59
]

private lemma chunk52_ok : checkChunk 2605 chunk52 = true := rfl

private lemma chunk52_len : chunk52.length = 50 := rfl

private def chunk53 : List ℕ := [
  66, 50, 106, 146, 18, 26, 18, 26, 34, 122, 18, 26, 34, 50, 42, 35, 58, 50, 18, 26, 34, 98, 42, 59, 18,
  26, 34, 74, 42, 98, 18, 26, 34, 98, 18, 26, 18, 26, 34, 74, 18, 26, 34, 50, 42, 122, 18, 26, 34, 35
]

private lemma chunk53_ok : checkChunk 2655 chunk53 = true := rfl

private lemma chunk53_len : chunk53.length = 50 := rfl

private def chunk54 : List ℕ := [
  42, 74, 58, 50, 18, 26, 34, 74, 18, 26, 18, 26, 34, 74, 42, 50, 18, 26, 34, 74, 42, 43, 58, 50, 66,
  35, 18, 26, 18, 26, 34, 98, 42, 50, 82, 50, 66, 74, 18, 26, 34, 74, 42, 74, 82, 50, 18, 26, 34, 74
]

private lemma chunk54_ok : checkChunk 2705 chunk54 = true := rfl

private lemma chunk54_len : chunk54.length = 50 := rfl

private def chunk55 : List ℕ := [
  18, 26, 34, 50, 42, 35, 90, 50, 58, 74, 106, 74, 58, 91, 18, 26, 34, 122, 42, 59, 66, 50, 90, 98, 18,
  26, 34, 146, 42, 74, 82, 50, 82, 74, 66, 122, 18, 26, 18, 26, 34, 146, 42, 50, 18, 26, 34, 74, 18, 26
]

private lemma chunk55_ok : checkChunk 2755 chunk55 = true := rfl

private lemma chunk55_len : chunk55.length = 50 := rfl

private def chunk56 : List ℕ := [
  18, 26, 34, 98, 42, 50, 58, 50, 66, 122, 58, 98, 58, 122, 66, 67, 18, 26, 34, 74, 42, 74, 106, 50, 138,
  35, 90, 74, 58, 98, 18, 26, 34, 74, 18, 26, 34, 50, 42, 98, 18, 26, 34, 122, 42, 122, 58, 50, 18, 26
]

private lemma chunk56_ok : checkChunk 2805 chunk56 = true := rfl

private lemma chunk56_len : chunk56.length = 50 := rfl

private def chunk57 : List ℕ := [
  34, 98, 42, 98, 18, 26, 34, 122, 18, 26, 34, 50, 42, 74, 44, 50, 58, 74, 66, 98, 58, 98, 130, 74, 66,
  122, 18, 26, 34, 122, 42, 74, 90, 50, 18, 26, 34, 74, 42, 98, 130, 50, 106, 98, 18, 26, 34, 146, 42, 122
]

private lemma chunk57_ok : checkChunk 2855 chunk57 = true := rfl

private lemma chunk57_len : chunk57.length = 50 := rfl

private def chunk58 : List ℕ := [
  18, 26, 34, 122, 42, 43, 18, 26, 34, 74, 42, 146, 58, 50, 18, 26, 34, 74, 42, 59, 66, 50, 90, 35, 18,
  26, 34, 74, 42, 98, 82, 50, 130, 74, 66, 43, 18, 26, 34, 74, 42, 98, 90, 50, 66, 122, 90, 74, 58, 91
]

private lemma chunk58_ok : checkChunk 2905 chunk58 = true := rfl

private lemma chunk58_len : chunk58.length = 50 := rfl

private def chunk59 : List ℕ := [
  18, 26, 34, 122, 18, 26, 34, 50, 42, 98, 18, 26, 34, 122, 42, 43, 18, 26, 18, 26, 34, 43, 42, 50, 66,
  50, 130, 98, 58, 43, 58, 146, 90, 74, 44, 59, 66, 74, 66, 122, 82, 98, 138, 74, 90, 122
]

private lemma chunk59_ok : checkChunk 2955 chunk59 = true := rfl

private lemma chunk59_len : chunk59.length = 46 := rfl

private lemma group0_ok (n : ℕ) (hn1 : 5 ≤ n) (hn2 : n < 505) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h0 : n < 55
  · exact checkChunk_sound 5 chunk0 chunk0_ok n (by omega) (by rw [chunk0_len]; omega)
  by_cases h1 : n < 105
  · exact checkChunk_sound 55 chunk1 chunk1_ok n (by omega) (by rw [chunk1_len]; omega)
  by_cases h2 : n < 155
  · exact checkChunk_sound 105 chunk2 chunk2_ok n (by omega) (by rw [chunk2_len]; omega)
  by_cases h3 : n < 205
  · exact checkChunk_sound 155 chunk3 chunk3_ok n (by omega) (by rw [chunk3_len]; omega)
  by_cases h4 : n < 255
  · exact checkChunk_sound 205 chunk4 chunk4_ok n (by omega) (by rw [chunk4_len]; omega)
  by_cases h5 : n < 305
  · exact checkChunk_sound 255 chunk5 chunk5_ok n (by omega) (by rw [chunk5_len]; omega)
  by_cases h6 : n < 355
  · exact checkChunk_sound 305 chunk6 chunk6_ok n (by omega) (by rw [chunk6_len]; omega)
  by_cases h7 : n < 405
  · exact checkChunk_sound 355 chunk7 chunk7_ok n (by omega) (by rw [chunk7_len]; omega)
  by_cases h8 : n < 455
  · exact checkChunk_sound 405 chunk8 chunk8_ok n (by omega) (by rw [chunk8_len]; omega)
  exact checkChunk_sound 455 chunk9 chunk9_ok n (by omega) (by rw [chunk9_len]; omega)

private lemma group1_ok (n : ℕ) (hn1 : 505 ≤ n) (hn2 : n < 1005) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h10 : n < 555
  · exact checkChunk_sound 505 chunk10 chunk10_ok n (by omega) (by rw [chunk10_len]; omega)
  by_cases h11 : n < 605
  · exact checkChunk_sound 555 chunk11 chunk11_ok n (by omega) (by rw [chunk11_len]; omega)
  by_cases h12 : n < 655
  · exact checkChunk_sound 605 chunk12 chunk12_ok n (by omega) (by rw [chunk12_len]; omega)
  by_cases h13 : n < 705
  · exact checkChunk_sound 655 chunk13 chunk13_ok n (by omega) (by rw [chunk13_len]; omega)
  by_cases h14 : n < 755
  · exact checkChunk_sound 705 chunk14 chunk14_ok n (by omega) (by rw [chunk14_len]; omega)
  by_cases h15 : n < 805
  · exact checkChunk_sound 755 chunk15 chunk15_ok n (by omega) (by rw [chunk15_len]; omega)
  by_cases h16 : n < 855
  · exact checkChunk_sound 805 chunk16 chunk16_ok n (by omega) (by rw [chunk16_len]; omega)
  by_cases h17 : n < 905
  · exact checkChunk_sound 855 chunk17 chunk17_ok n (by omega) (by rw [chunk17_len]; omega)
  by_cases h18 : n < 955
  · exact checkChunk_sound 905 chunk18 chunk18_ok n (by omega) (by rw [chunk18_len]; omega)
  exact checkChunk_sound 955 chunk19 chunk19_ok n (by omega) (by rw [chunk19_len]; omega)

private lemma group2_ok (n : ℕ) (hn1 : 1005 ≤ n) (hn2 : n < 1505) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h20 : n < 1055
  · exact checkChunk_sound 1005 chunk20 chunk20_ok n (by omega) (by rw [chunk20_len]; omega)
  by_cases h21 : n < 1105
  · exact checkChunk_sound 1055 chunk21 chunk21_ok n (by omega) (by rw [chunk21_len]; omega)
  by_cases h22 : n < 1155
  · exact checkChunk_sound 1105 chunk22 chunk22_ok n (by omega) (by rw [chunk22_len]; omega)
  by_cases h23 : n < 1205
  · exact checkChunk_sound 1155 chunk23 chunk23_ok n (by omega) (by rw [chunk23_len]; omega)
  by_cases h24 : n < 1255
  · exact checkChunk_sound 1205 chunk24 chunk24_ok n (by omega) (by rw [chunk24_len]; omega)
  by_cases h25 : n < 1305
  · exact checkChunk_sound 1255 chunk25 chunk25_ok n (by omega) (by rw [chunk25_len]; omega)
  by_cases h26 : n < 1355
  · exact checkChunk_sound 1305 chunk26 chunk26_ok n (by omega) (by rw [chunk26_len]; omega)
  by_cases h27 : n < 1405
  · exact checkChunk_sound 1355 chunk27 chunk27_ok n (by omega) (by rw [chunk27_len]; omega)
  by_cases h28 : n < 1455
  · exact checkChunk_sound 1405 chunk28 chunk28_ok n (by omega) (by rw [chunk28_len]; omega)
  exact checkChunk_sound 1455 chunk29 chunk29_ok n (by omega) (by rw [chunk29_len]; omega)

private lemma group3_ok (n : ℕ) (hn1 : 1505 ≤ n) (hn2 : n < 2005) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h30 : n < 1555
  · exact checkChunk_sound 1505 chunk30 chunk30_ok n (by omega) (by rw [chunk30_len]; omega)
  by_cases h31 : n < 1605
  · exact checkChunk_sound 1555 chunk31 chunk31_ok n (by omega) (by rw [chunk31_len]; omega)
  by_cases h32 : n < 1655
  · exact checkChunk_sound 1605 chunk32 chunk32_ok n (by omega) (by rw [chunk32_len]; omega)
  by_cases h33 : n < 1705
  · exact checkChunk_sound 1655 chunk33 chunk33_ok n (by omega) (by rw [chunk33_len]; omega)
  by_cases h34 : n < 1755
  · exact checkChunk_sound 1705 chunk34 chunk34_ok n (by omega) (by rw [chunk34_len]; omega)
  by_cases h35 : n < 1805
  · exact checkChunk_sound 1755 chunk35 chunk35_ok n (by omega) (by rw [chunk35_len]; omega)
  by_cases h36 : n < 1855
  · exact checkChunk_sound 1805 chunk36 chunk36_ok n (by omega) (by rw [chunk36_len]; omega)
  by_cases h37 : n < 1905
  · exact checkChunk_sound 1855 chunk37 chunk37_ok n (by omega) (by rw [chunk37_len]; omega)
  by_cases h38 : n < 1955
  · exact checkChunk_sound 1905 chunk38 chunk38_ok n (by omega) (by rw [chunk38_len]; omega)
  exact checkChunk_sound 1955 chunk39 chunk39_ok n (by omega) (by rw [chunk39_len]; omega)

private lemma group4_ok (n : ℕ) (hn1 : 2005 ≤ n) (hn2 : n < 2505) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h40 : n < 2055
  · exact checkChunk_sound 2005 chunk40 chunk40_ok n (by omega) (by rw [chunk40_len]; omega)
  by_cases h41 : n < 2105
  · exact checkChunk_sound 2055 chunk41 chunk41_ok n (by omega) (by rw [chunk41_len]; omega)
  by_cases h42 : n < 2155
  · exact checkChunk_sound 2105 chunk42 chunk42_ok n (by omega) (by rw [chunk42_len]; omega)
  by_cases h43 : n < 2205
  · exact checkChunk_sound 2155 chunk43 chunk43_ok n (by omega) (by rw [chunk43_len]; omega)
  by_cases h44 : n < 2255
  · exact checkChunk_sound 2205 chunk44 chunk44_ok n (by omega) (by rw [chunk44_len]; omega)
  by_cases h45 : n < 2305
  · exact checkChunk_sound 2255 chunk45 chunk45_ok n (by omega) (by rw [chunk45_len]; omega)
  by_cases h46 : n < 2355
  · exact checkChunk_sound 2305 chunk46 chunk46_ok n (by omega) (by rw [chunk46_len]; omega)
  by_cases h47 : n < 2405
  · exact checkChunk_sound 2355 chunk47 chunk47_ok n (by omega) (by rw [chunk47_len]; omega)
  by_cases h48 : n < 2455
  · exact checkChunk_sound 2405 chunk48 chunk48_ok n (by omega) (by rw [chunk48_len]; omega)
  exact checkChunk_sound 2455 chunk49 chunk49_ok n (by omega) (by rw [chunk49_len]; omega)

private lemma group5_ok (n : ℕ) (hn1 : 2505 ≤ n) (hn2 : n < 3001) : 0 < OMA.S_oeis_a154263.a n := by
  by_cases h50 : n < 2555
  · exact checkChunk_sound 2505 chunk50 chunk50_ok n (by omega) (by rw [chunk50_len]; omega)
  by_cases h51 : n < 2605
  · exact checkChunk_sound 2555 chunk51 chunk51_ok n (by omega) (by rw [chunk51_len]; omega)
  by_cases h52 : n < 2655
  · exact checkChunk_sound 2605 chunk52 chunk52_ok n (by omega) (by rw [chunk52_len]; omega)
  by_cases h53 : n < 2705
  · exact checkChunk_sound 2655 chunk53 chunk53_ok n (by omega) (by rw [chunk53_len]; omega)
  by_cases h54 : n < 2755
  · exact checkChunk_sound 2705 chunk54 chunk54_ok n (by omega) (by rw [chunk54_len]; omega)
  by_cases h55 : n < 2805
  · exact checkChunk_sound 2755 chunk55 chunk55_ok n (by omega) (by rw [chunk55_len]; omega)
  by_cases h56 : n < 2855
  · exact checkChunk_sound 2805 chunk56 chunk56_ok n (by omega) (by rw [chunk56_len]; omega)
  by_cases h57 : n < 2905
  · exact checkChunk_sound 2855 chunk57 chunk57_ok n (by omega) (by rw [chunk57_len]; omega)
  by_cases h58 : n < 2955
  · exact checkChunk_sound 2905 chunk58 chunk58_ok n (by omega) (by rw [chunk58_len]; omega)
  exact checkChunk_sound 2955 chunk59 chunk59_ok n (by omega) (by rw [chunk59_len]; omega)

theorem OMA.solution : OMA.R_oeis_a154263_R1.H1 := by
  intro n hn5 hn3000
  by_cases hg0 : n < 505
  · exact group0_ok n (by omega) hg0
  by_cases hg1 : n < 1005
  · exact group1_ok n (by omega) hg1
  by_cases hg2 : n < 1505
  · exact group2_ok n (by omega) hg2
  by_cases hg3 : n < 2005
  · exact group3_ok n (by omega) hg3
  by_cases hg4 : n < 2505
  · exact group4_ok n (by omega) hg4
  exact group5_ok n (by omega) (by omega)
