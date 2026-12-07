import OMAReductions.R_oeis_a230443_R1

private def isPrimeAux (m d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > m then true
    else if m % d == 0 then false
    else isPrimeAux m (d + 2) fuel

private def isPrimeFast (m : ℕ) : Bool :=
  if m < 2 then false
  else if m == 2 then true
  else if m % 2 == 0 then false
  else isPrimeAux m 3 45

private lemma isPrimeAux_sound (m d fuel : ℕ)
    (hm : 2 ≤ m) (hm2 : m % 2 ≠ 0) (hd_odd : d % 2 = 1) (hd3 : 3 ≤ d)
    (hinv : ∀ k, 2 ≤ k → k < d → ¬ k ∣ m)
    (h : isPrimeAux m d fuel = true) :
    Nat.Prime m := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ fuel ih =>
    unfold isPrimeAux at h
    split_ifs at h with hsq hdiv
    · by_contra hnp
      have hm_pos : 0 < m := by omega
      have hsq_le : Nat.minFac m * Nat.minFac m ≤ m := by
        simpa [sq] using Nat.minFac_sq_le_self hm_pos hnp
      have hq_prime : Nat.Prime (Nat.minFac m) := Nat.minFac_prime (by omega)
      have hq_ge2 : 2 ≤ Nat.minFac m := hq_prime.two_le
      have hq_lt : Nat.minFac m < d := by nlinarith
      exact hinv (Nat.minFac m) hq_ge2 hq_lt (Nat.minFac_dvd m)
    · apply ih (d + 2) (by omega) (by omega)
      intro k hk2 hkd hk_dvd
      have hndvd_d : ¬ d ∣ m := by
        rw [Nat.dvd_iff_mod_eq_zero]
        simpa using hdiv
      have hndvd_d1 : ¬ (d + 1) ∣ m := by
        intro hd1
        have h2d1 : 2 ∣ d + 1 := ⟨(d + 1) / 2, by omega⟩
        have h2m : 2 ∣ m := Nat.dvd_trans h2d1 hd1
        rw [Nat.dvd_iff_mod_eq_zero] at h2m
        exact hm2 h2m
      have hk_cases : k < d ∨ k = d ∨ k = d + 1 := by omega
      rcases hk_cases with hlt | rfl | rfl
      · exact hinv k hk2 hlt hk_dvd
      · exact hndvd_d hk_dvd
      · exact hndvd_d1 hk_dvd
      exact h

private lemma isPrimeFast_sound (m : ℕ) (h : isPrimeFast m = true) : Nat.Prime m := by
  unfold isPrimeFast at h
  split_ifs at h with hm2 hmeq2 hm_even
  · have : m = 2 := by simpa using hmeq2
    subst this
    decide
  · have hm_ge2 : 2 ≤ m := by omega
    have hm_odd : m % 2 ≠ 0 := by simpa using hm_even
    apply isPrimeAux_sound m 3 45 hm_ge2 hm_odd (by decide) (by decide) _ h
    intro k hk2 hk3 hk_dvd
    have : k = 2 := by omega
    subst this
    rw [Nat.dvd_iff_mod_eq_zero] at hk_dvd
    exact hm_odd hk_dvd

private def dig2Aux (fuel k : ℕ) : List ℕ :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    if k == 0 then []
    else (k % 2) :: dig2Aux fuel (k / 2)

private lemma dig2Aux_eq (fuel k : ℕ) (hk : k < 2 ^ fuel) :
    dig2Aux fuel k = Nat.digits 2 k := by
  induction fuel generalizing k with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this
    rfl
  | succ fuel ih =>
    unfold dig2Aux
    by_cases hk0 : k = 0
    · subst hk0; simp [Nat.digits_zero]
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hbeq : (k == 0) = false := beq_false_of_ne hk0
      rw [hbeq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Nat.digits_def' (by omega) hkpos]
      congr 1
      apply ih
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
      omega

private def bitRunsFast (k : ℕ) : ℕ :=
  let ds := dig2Aux 14 k
  1 + (((ds.zip ds.tail).map (fun p => decide (p.1 ≠ p.2))).count true)

private lemma bitRunsFast_eq (k : ℕ) (hk : k < 16384) :
    bitRunsFast k = OMA.S_oeis_a230443.bitRuns k := by
  unfold bitRunsFast OMA.S_oeis_a230443.bitRuns
  rw [dig2Aux_eq 14 k (by omega)]

private def checkWit (n p : ℕ) : Bool :=
  decide (1 ≤ p) && decide (p ≤ n) &&
  isPrimeFast p && isPrimeFast (2 * n - p) &&
  decide (bitRunsFast (2 * n - 2 * p) ≤ 4)

private lemma checkWit_sound (n p : ℕ) (hn : n ≤ 3000) (h : checkWit n p = true) :
    0 < OMA.S_oeis_a230443.goldbachRunsCount n := by
  simp only [checkWit, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hp1, hpn⟩, hpp⟩, hpq⟩, hbr⟩
  have hprime_p : Nat.Prime p := isPrimeFast_sound p hpp
  have hprime_q : Nat.Prime (2 * n - p) := isPrimeFast_sound (2 * n - p) hpq
  have hbr' : OMA.S_oeis_a230443.bitRuns (2 * n - 2 * p) ≤ 4 := by
    rw [← bitRunsFast_eq (2 * n - 2 * p) (by omega)]
    exact hbr
  unfold OMA.S_oeis_a230443.goldbachRunsCount
  rw [Finset.card_pos]
  refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpn⟩, ?_⟩⟩
  exact ⟨hprime_p, hprime_q, by omega, hbr'⟩

private def checkBatch (base count : ℕ) (ps : List ℕ) : Bool :=
  match count, ps with
  | 0, [] => true
  | c + 1, p :: ps => (decide (base = 1402) || checkWit base p) && checkBatch (base + 1) c ps
  | _, _ => false

private lemma checkBatch_sound (base count : ℕ) (ps : List ℕ)
    (h : checkBatch base count ps = true) :
    ∀ n, base ≤ n → n < base + count → n ≠ 1402 → ∃ p, checkWit n p = true := by
  induction count generalizing base ps with
  | zero =>
    intro n hn1 hn2 _
    omega
  | succ c ih =>
    cases ps with
    | nil => simp [checkBatch] at h
    | cons p rest =>
      simp only [checkBatch, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨hhead, htail⟩
      intro n hn1 hn2 hn1402
      by_cases hbase : n = base
      · subst hbase
        rcases hhead with rfl | hcw
        · exact absurd rfl hn1402
        · exact ⟨p, hcw⟩
      · exact ih (base + 1) rest htail n (by omega) (by omega) hn1402

private def wits0 : List ℕ := [2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 11, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 11, 3, 5, 7, 13, 11, 13, 19, 3, 5, 3, 3, 5, 3, 5, 5, 3, 5, 11, 13, 11, 13, 31, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 5, 7, 7, 23, 5, 67, 3, 5, 7, 23, 7, 37, 11, 23, 3, 53, 5, 31, 17, 29, 3, 3, 5, 3, 3]
private lemma chunk0 : checkBatch 2 100 wits0 = true := by rfl

private def wits1 : List ℕ := [5, 7, 41, 11, 73, 3, 5, 7, 47, 11, 13, 3, 17, 3, 3, 5, 3, 5, 7, 3, 3, 5, 67, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 73, 3, 7, 7, 11, 5, 7, 3, 17, 13, 11, 11, 13, 5, 7, 19, 23, 13, 31, 3, 29, 31, 23, 7, 37, 5, 31, 19, 101, 13, 103, 23, 43, 61, 47, 11, 13, 29, 31, 19, 41, 17, 19, 47, 53, 79, 47, 7, 61, 53, 59, 43, 29, 5, 31, 3, 67, 3, 71, 7, 3, 5, 7, 67, 41, 5]
private lemma chunk1 : checkBatch 102 100 wits1 = true := by rfl

private def wits2 : List ℕ := [3, 5, 11, 13, 11, 13, 79, 17, 11, 3, 5, 5, 7, 11, 23, 13, 83, 19, 61, 23, 23, 3, 17, 17, 3, 5, 37, 37, 3, 5, 7, 3, 7, 3, 5, 7, 13, 11, 13, 3, 17, 7, 109, 3, 5, 3, 5, 7, 43, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 5, 139, 3, 5, 7, 47, 11, 37, 41, 23, 3, 59, 13, 31, 3, 29, 31, 3, 5, 37, 23, 31, 43, 71, 17, 73, 11, 13, 31]
private lemma chunk2 : checkBatch 202 100 wits2 = true := by rfl

private def wits3 : List ℕ := [47, 19, 61, 17, 19, 37, 53, 5, 79, 23, 53, 193, 59, 11, 61, 47, 59, 7, 71, 41, 3, 3, 5, 7, 83, 7, 79, 11, 43, 19, 101, 13, 127, 17, 73, 67, 83, 19, 109, 23, 23, 73, 89, 29, 151, 101, 89, 37, 101, 71, 97, 89, 67, 37, 113, 5, 103, 41, 73, 103, 107, 43, 109, 47, 79, 103, 137, 97, 127, 3, 53, 103, 131, 7, 151, 107, 137, 67, 173, 5, 151, 113, 127, 97, 3, 5, 3, 5, 7, 73, 137, 13, 331, 3, 5, 7, 149, 11, 13, 5]
private lemma chunk3 : checkBatch 302 100 wits3 = true := by rfl

private def wits4 : List ℕ := [17, 19, 149, 13, 151, 17, 89, 157, 11, 11, 13, 5, 31, 3, 173, 5, 163, 11, 29, 13, 23, 7, 37, 11, 41, 31, 29, 29, 31, 23, 41, 37, 47, 43, 181, 47, 23, 127, 41, 29, 193, 3, 29, 13, 191, 7, 223, 17, 131, 19, 227, 53, 199, 3, 5, 3, 59, 7, 13, 11, 13, 7, 17, 11, 3, 5, 17, 19, 83, 23, 313, 17, 11, 3, 89, 13, 79, 17, 31, 193, 83, 19, 229, 3, 5, 3, 5, 7, 3, 5, 13, 79, 11, 7, 109, 3, 19, 7, 3, 5]
private lemma chunk4 : checkBatch 402 100 wits4 = true := by rfl

private def wits5 : List ℕ := [7, 23, 17, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 11, 7, 17, 11, 13, 3, 17, 19, 11, 11, 13, 5, 7, 7, 23, 11, 43, 29, 29, 13, 23, 17, 37, 3, 31, 3, 5, 5, 7, 11, 41, 13, 11, 13, 43, 17, 47, 31, 17, 19, 313, 3, 37, 37, 23, 31, 73, 29, 43, 73, 53, 29, 31, 47, 61, 3, 3, 5, 37, 53, 67, 43, 71, 17, 43, 11, 13, 61, 71, 19, 97, 83, 79, 19, 83, 23, 79, 89, 97, 73]
private lemma chunk5 : checkBatch 502 100 wits5 = true := by rfl

private def wits6 : List ℕ := [107, 43, 157, 29, 31, 97, 113, 37, 67, 71, 37, 73, 131, 7, 103, 41, 43, 109, 137, 13, 127, 83, 97, 97, 239, 53, 373, 149, 131, 139, 113, 73, 139, 11, 109, 61, 389, 97, 127, 3, 67, 3, 5, 7, 139, 11, 73, 331, 11, 11, 13, 17, 79, 19, 149, 17, 19, 131, 149, 151, 23, 23, 157, 29, 139, 31, 29, 31, 127, 179, 157, 97, 131, 43, 181, 53, 163, 229, 41, 41, 43, 47, 109, 157, 179, 47, 439, 149, 163, 151, 197, 149, 151, 71, 191, 73, 179, 139, 313, 173]
private lemma chunk6 : checkBatch 602 100 wits6 = true := by rfl

private def wits7 : List ℕ := [127, 79, 191, 131, 163, 131, 193, 181, 191, 103, 193, 137, 139, 139, 173, 157, 199, 179, 211, 193, 83, 19, 211, 89, 151, 151, 89, 97, 211, 233, 157, 229, 191, 31, 193, 101, 227, 199, 197, 101, 103, 167, 229, 109, 233, 11, 499, 239, 223, 211, 353, 17, 211, 227, 229, 277, 239, 7, 241, 233, 307, 3, 251, 157, 283, 3, 257, 241, 131, 11, 373, 3, 5, 7, 233, 5, 3, 5, 11, 13, 11, 7, 241, 3, 19, 3, 5, 7, 151, 11, 17, 19, 281, 11, 13, 23, 29, 19, 17, 5]
private lemma chunk7 : checkBatch 702 100 wits7 = true := by rfl

private def wits8 : List ℕ := [3, 5, 29, 13, 293, 7, 37, 11, 11, 13, 41, 13, 31, 17, 311, 37, 419, 19, 181, 5, 23, 199, 41, 29, 43, 47, 29, 31, 47, 61, 193, 3, 59, 3, 5, 5, 7, 11, 71, 13, 71, 19, 61, 53, 71, 31, 593, 79, 79, 83, 83, 37, 71, 73, 313, 233, 59, 61, 347, 29, 31, 89, 367, 37, 359, 37, 37, 5, 71, 43, 233, 89, 367, 83, 379, 13, 47, 271, 97, 53, 107, 19, 101, 61, 103, 107, 113, 109, 59, 59, 61, 353, 379, 3, 353, 5, 127, 11, 101, 13]
private lemma chunk8 : checkBatch 802 100 wits8 = true := by rfl

private def wits9 : List ℕ := [3, 5, 7, 89, 11, 3, 5, 7, 79, 11, 13, 3, 17, 7, 373, 23, 409, 7, 17, 11, 151, 23, 149, 61, 29, 7, 97, 137, 163, 31, 293, 5, 7, 23, 41, 13, 167, 11, 13, 149, 431, 19, 17, 17, 19, 23, 149, 37, 23, 23, 181, 29, 449, 3, 461, 13, 127, 47, 433, 61, 191, 19, 61, 41, 71, 3, 5, 5, 7, 11, 11, 13, 47, 17, 73, 3, 67, 7, 53, 13, 211, 17, 17, 19, 23, 23, 349, 5, 29, 3, 761, 37, 211, 3, 5, 7, 3, 5, 7, 3]
private lemma chunk9 : checkBatch 902 100 wits9 = true := by rfl

private def wits10 : List ℕ := [7, 3, 5, 7, 13, 3, 13, 19, 3, 5, 13, 23, 239, 3, 5, 5, 7, 11, 11, 3, 5, 7, 31, 11, 59, 37, 3, 5, 7, 23, 11, 3, 41, 7, 19, 5, 7, 67, 17, 13, 3, 3, 5, 7, 23, 7, 1009, 11, 11, 3, 41, 17, 79, 23, 29, 3, 3, 5, 37, 23, 37, 37, 41, 17, 43, 47, 37, 109, 53, 31, 61, 17, 19, 19, 53, 23, 67, 47, 61, 73, 83, 29, 157, 29, 31, 31, 89, 17, 67, 3, 5, 7, 101, 11, 79, 41, 43, 19, 89, 61]
private lemma chunk10 : checkBatch 1002 100 wits10 = true := by rfl

private def wits11 : List ℕ := [271, 107, 79, 67, 83, 53, 337, 89, 79, 79, 113, 73, 97, 89, 29, 31, 107, 31, 97, 89, 83, 3, 107, 37, 109, 41, 103, 97, 107, 11, 733, 53, 47, 109, 173, 53, 139, 149, 101, 61, 131, 107, 127, 137, 131, 151, 317, 5, 139, 191, 97, 67, 179, 67, 181, 5, 7, 7, 167, 11, 163, 83, 149, 79, 191, 23, 157, 131, 179, 139, 677, 37, 211, 137, 149, 151, 659, 107, 157, 29, 31, 97, 257, 37, 193, 101, 37, 37, 167, 41, 181, 113, 107, 43, 179, 47, 367, 47, 113, 163]
private lemma chunk11 : checkBatch 1102 100 wits11 = true := by rfl

private def wits12 : List ℕ := [191, 59, 229, 53, 191, 127, 569, 61, 199, 179, 157, 157, 191, 79, 193, 137, 163, 67, 197, 5, 223, 137, 137, 73, 719, 83, 457, 149, 79, 79, 257, 83, 307, 197, 229, 181, 239, 89, 229, 89, 211, 283, 251, 97, 223, 227, 97, 211, 227, 103, 421, 167, 167, 7, 239, 41, 487, 107, 109, 181, 251, 127, 241, 113, 239, 3, 269, 149, 271, 191, 233, 277, 251, 11, 283, 5, 223, 7, 263, 5, 271, 227, 197, 13, 263, 23, 1033, 137, 139, 43, 317, 29, 277, 47, 241, 211, 467, 19, 307, 23]
private lemma chunk12 : checkBatch 1202 100 wits12 = true := by rfl

private def wits13 : List ℕ := [263, 223, 311, 89, 331, 281, 157, 61, 311, 31, 313, 227, 347, 37, 293, 41, 547, 47, 293, 331, 311, 107, 307, 173, 271, 271, 317, 181, 313, 53, 293, 277, 311, 281, 433, 251, 59, 61, 347, 61, 571, 263, 317, 73, 353, 227, 349, 317, 263, 199, 353, 73, 331, 269, 331, 277, 359, 271, 337, 89, 307, 337, 347, 293, 349, 311, 89, 349, 347, 283, 373, 347, 349, 103, 353, 97, 367, 101, 101, 103, 383, 103, 421, 107, 331, 307, 1163, 239, 397, 239, 113, 313, 431, 131, 421, 317, 359, 127, 383, 251]
private lemma chunk13 : checkBatch 1302 100 wits13 = true := by rfl

private def wits14 : List ℕ := [2, 347, 349, 127, 389, 127, 433, 131, 131, 3, 401, 137, 439, 137, 409, 331, 419, 139, 457, 149, 367, 409, 401, 17, 463, 431, 149, 151, 419, 151, 661, 419, 347, 157, 461, 317, 439, 167, 421, 163, 443, 167, 421, 197, 419, 421, 449, 41, 433, 173, 173, 367, 431, 179, 439, 467, 307, 211, 443, 181, 487, 383, 977, 313, 491, 251, 1069, 197, 191, 193, 701, 193, 571, 197, 421, 397, 479, 71, 457, 233, 331, 463, 491, 13, 1039, 431, 433, 211, 563, 19, 853, 509, 439, 223, 569, 281, 523, 419, 461, 463]
private lemma chunk14 : checkBatch 1402 100 wits14 = true := by rfl

private def wits15 : List ℕ := [863, 239, 487, 233, 419, 3, 677, 101, 499, 233, 233, 433, 587, 11, 1021, 491, 239, 241, 509, 241, 523, 467, 499, 373, 503, 251, 1279, 257, 443, 379, 521, 5, 631, 3, 521, 457, 1289, 11, 523, 3, 5, 3, 5, 7, 3, 5, 13, 541, 11, 13, 1153, 17, 19, 277, 563, 5, 7, 281, 409, 13, 1427, 43, 571, 293, 23, 487, 17, 17, 3, 5, 293, 37, 557, 31, 601, 17, 523, 37, 41, 41, 43, 47, 47, 313, 563, 37, 1093, 41, 439, 631, 593, 457, 571, 3, 29, 13, 59, 7, 607, 449]
private lemma chunk15 : checkBatch 1502 100 wits15 = true := by rfl

private def wits16 : List ℕ := [67, 3, 5, 7, 709, 11, 569, 331, 11, 13, 61, 17, 47, 67, 599, 17, 19, 71, 53, 61, 23, 59, 601, 29, 83, 67, 89, 29, 31, 71, 97, 37, 659, 67, 613, 53, 359, 7, 89, 73, 103, 83, 101, 61, 683, 103, 109, 89, 83, 3, 53, 5, 631, 59, 601, 61, 59, 11, 61, 101, 631, 3, 641, 17, 3, 3, 5, 7, 131, 11, 73, 17, 131, 19, 653, 137, 127, 137, 17, 19, 1283, 19, 661, 23, 151, 31, 677, 149, 151, 59, 541, 127, 677, 31, 673, 137, 643, 37, 101, 41]
private lemma chunk16 : checkBatch 1602 100 wits16 = true := by rfl

private def wits17 : List ℕ := [103, 47, 137, 109, 683, 43, 109, 47, 47, 79, 173, 53, 739, 59, 173, 61, 179, 167, 181, 443, 443, 127, 761, 61, 733, 131, 577, 67, 131, 71, 193, 5, 167, 7, 719, 173, 727, 11, 173, 13, 743, 79, 769, 83, 179, 151, 149, 151, 199, 89, 601, 193, 1367, 163, 829, 101, 479, 127, 743, 163, 163, 167, 197, 199, 743, 7, 229, 761, 107, 43, 173, 13, 751, 179, 233, 181, 227, 19, 229, 5, 503, 7, 857, 137, 769, 3, 509, 61, 191, 191, 193, 3, 131, 7, 773, 13, 3, 5, 7, 73]
private lemma chunk17 : checkBatch 1702 100 wits17 = true := by rfl

private def wits18 : List ℕ := [11, 13, 811, 17, 239, 7, 257, 5, 3, 5, 17, 13, 839, 7, 919, 11, 19, 31, 269, 5, 31, 3, 17, 19, 809, 11, 853, 41, 23, 31, 41, 29, 811, 11, 13, 31, 839, 19, 823, 293, 47, 43, 827, 47, 1303, 23, 53, 61, 251, 11, 61, 5, 31, 67, 1361, 5, 859, 59, 61, 13, 263, 7, 937, 11, 59, 43, 269, 29, 271, 23, 17, 19, 911, 23, 1093, 53, 23, 31, 89, 29, 331, 89, 29, 31, 863, 47, 1117, 101, 83, 3, 293, 53, 991, 71, 73, 97, 347, 59, 109, 101]
private lemma chunk18 : checkBatch 1802 100 wits18 = true := by rfl

private def wits19 : List ℕ := [103, 79, 881, 17, 1009, 53, 853, 109, 359, 89, 313, 59, 59, 61, 953, 13, 127, 71, 113, 73, 383, 67, 997, 3, 5, 3, 5, 5, 7, 11, 11, 13, 911, 7, 919, 11, 83, 139, 17, 5, 7, 23, 149, 13, 11, 13, 157, 17, 23, 163, 941, 17, 19, 3, 5, 7, 359, 7, 409, 11, 43, 19, 971, 13, 43, 17, 17, 19, 179, 19, 37, 23, 151, 7, 41, 43, 439, 11, 29, 31, 47, 47, 61, 3, 179, 7, 53, 61, 439, 59, 41, 43, 59, 43, 61, 5, 7, 31, 461, 13]
private lemma chunk19 : checkBatch 1902 100 wits19 = true := by rfl

private def wits20 : List ℕ := [3, 3, 5, 7, 23, 7, 73, 11, 19, 3, 1013, 5, 991, 3, 29, 31, 419, 11, 37, 23, 23, 43, 41, 29, 3, 3, 5, 7, 11, 11, 13, 17, 11, 13, 53, 17, 3, 5, 7, 3, 11, 7, 61, 11, 13, 3, 3, 5, 7, 3, 5, 7, 1151, 11, 13, 3, 17, 7, 29, 11, 13, 47, 17, 3, 3, 5, 37, 5, 7, 31, 17, 13, 19, 11, 13, 43, 23, 19, 31, 3, 31, 7, 29, 13, 43, 41, 37, 67, 41, 29, 73, 29, 31, 31, 53, 17, 19, 59, 61, 73]
private lemma chunk20 : checkBatch 2002 100 wits20 = true := by rfl

private def wits21 : List ℕ := [47, 47, 181, 53, 59, 3, 59, 59, 61, 3, 67, 67, 71, 11, 73, 5, 7, 7, 101, 11, 43, 89, 89, 73, 1163, 23, 79, 17, 19, 19, 53, 23, 211, 59, 113, 73, 59, 59, 61, 29, 31, 67, 1151, 37, 163, 83, 37, 37, 71, 41, 73, 89, 107, 79, 101, 53, 139, 47, 109, 163, 83, 53, 109, 89, 103, 7, 569, 97, 139, 3, 61, 127, 131, 67, 193, 5, 67, 19, 101, 5, 7, 107, 137, 13, 131, 11, 13, 29, 127, 19, 113, 89, 211, 131, 149, 37, 23, 127, 157, 29]
private lemma chunk21 : checkBatch 2102 100 wits21 = true := by rfl

private def wits22 : List ℕ := [151, 43, 149, 37, 151, 131, 157, 157, 131, 139, 163, 53, 167, 103, 41, 43, 139, 47, 157, 181, 47, 163, 1231, 53, 163, 181, 173, 61, 199, 71, 181, 193, 59, 61, 313, 191, 127, 967, 191, 73, 211, 3, 199, 193, 71, 71, 73, 89, 211, 79, 233, 13, 211, 227, 223, 241, 179, 179, 181, 101, 151, 103, 1361, 89, 331, 251, 277, 97, 191, 193, 97, 197, 211, 3, 101, 5, 199, 107, 233, 331, 107, 43, 229, 113, 223, 127, 113, 17, 241, 131, 257, 229, 239, 7, 373, 137, 257, 271, 251, 5]
private lemma chunk22 : checkBatch 2202 100 wits22 = true := by rfl

private def wits23 : List ℕ := [751, 3, 269, 271, 131, 11, 277, 137, 199, 139, 233, 263, 271, 239, 269, 13, 239, 17, 277, 149, 271, 163, 389, 29, 1399, 263, 283, 331, 251, 59, 157, 29, 31, 31, 281, 37, 163, 227, 37, 409, 167, 43, 1327, 41, 43, 43, 173, 47, 811, 179, 241, 193, 311, 53, 373, 197, 307, 199, 311, 59, 283, 317, 331, 367, 311, 71, 313, 257, 67, 379, 197, 73, 199, 71, 73, 313, 347, 79, 337, 269, 271, 439, 1361, 97, 211, 83, 353, 229, 359, 103, 337, 449, 331, 223, 1433, 157, 349, 347, 97, 241]
private lemma chunk23 : checkBatch 2302 100 wits23 = true := by rfl

private def wits24 : List ℕ := [347, 103, 1621, 293, 389, 331, 233, 337, 379, 239, 367, 379, 431, 127, 241, 113, 373, 397, 389, 349, 487, 263, 401, 409, 443, 131, 349, 401, 127, 271, 383, 137, 1951, 389, 389, 277, 359, 7, 397, 389, 401, 283, 1427, 13, 271, 401, 433, 277, 419, 151, 397, 389, 467, 151, 521, 347, 409, 461, 397, 409, 431, 167, 409, 293, 419, 421, 293, 389, 421, 359, 421, 397, 431, 307, 433, 317, 433, 307, 881, 179, 307, 179, 181, 181, 563, 191, 313, 461, 457, 331, 461, 193, 439, 191, 193, 193, 449, 67, 577, 479]
private lemma chunk24 : checkBatch 2402 100 wits24 = true := by rfl

private def wits25 : List ℕ := [457, 7, 461, 73, 463, 11, 467, 397, 971, 79, 433, 17, 211, 19, 1493, 467, 439, 347, 457, 523, 587, 443, 541, 29, 491, 31, 353, 227, 499, 3, 421, 499, 1511, 103, 1543, 491, 619, 487, 557, 109, 463, 47, 521, 433, 1553, 307, 373, 617, 503, 379, 521, 313, 379, 3, 509, 13, 383, 31, 1009, 3, 521, 7, 1571, 269, 1549, 263, 457, 409, 491, 43, 523, 269, 271, 31, 401, 277, 499, 467, 557, 541, 647, 487, 409, 89, 283, 523, 29, 31, 541, 431, 541, 547, 1571, 37, 541, 41, 547, 439, 521, 313]
private lemma chunk25 : checkBatch 2502 100 wits25 = true := by rfl

private def wits26 : List ℕ := [547, 59, 557, 109, 563, 47, 433, 569, 499, 439, 53, 317, 439, 59, 313, 571, 443, 59, 61, 449, 571, 67, 449, 97, 691, 83, 577, 457, 71, 73, 601, 587, 331, 607, 593, 337, 79, 479, 337, 619, 467, 499, 1741, 101, 601, 571, 593, 89, 571, 599, 601, 97, 1637, 223, 673, 593, 613, 487, 617, 389, 727, 359, 677, 601, 683, 107, 109, 617, 367, 619, 113, 113, 619, 179, 631, 631, 1907, 127, 601, 569, 571, 139, 1667, 383, 643, 641, 577, 577, 647, 389, 661, 149, 659, 631, 521, 401, 1699, 647, 397, 541]
private lemma chunk26 : checkBatch 2602 100 wits26 = true := by rfl

private def wits27 : List ℕ := [653, 463, 769, 149, 661, 631, 773, 157, 631, 719, 673, 769, 1811, 157, 673, 173, 677, 607, 641, 163, 163, 167, 661, 661, 1733, 431, 673, 569, 739, 733, 677, 557, 811, 191, 433, 193, 179, 181, 691, 761, 691, 727, 569, 193, 691, 191, 709, 709, 191, 193, 673, 197, 691, 709, 821, 653, 727, 587, 719, 709, 587, 467, 1789, 269, 719, 211, 593, 241, 727, 599, 727, 613, 1847, 599, 601, 281, 739, 607, 761, 229, 607, 479, 751, 613, 1811, 227, 229, 761, 983, 631, 233, 617, 619, 239, 761, 733, 719, 367, 769, 809]
private lemma chunk27 : checkBatch 2702 100 wits27 = true := by rfl

private def wits28 : List ℕ := [787, 499, 821, 277, 751, 263, 823, 757, 827, 509, 1021, 317, 751, 643, 761, 521, 643, 821, 709, 709, 263, 7, 1801, 269, 839, 331, 269, 271, 751, 659, 787, 673, 659, 19, 661, 281, 787, 727, 281, 283, 823, 683, 541, 733, 1871, 547, 673, 677, 547, 691, 773, 37, 919, 311, 809, 811, 827, 331, 811, 701, 751, 307, 809, 313, 823, 563, 827, 829, 821, 311, 313, 809, 811, 331, 701, 61, 823, 719, 829, 769, 827, 587, 709, 389, 839, 331, 809, 337, 331, 839, 853, 337, 911, 79, 1873, 353, 787, 739, 857, 613]
private lemma chunk28 : checkBatch 2802 100 wits28 = true := by rfl

private def wits29 : List ℕ := [727, 839, 857, 601, 1889, 733, 829, 797, 863, 919, 353, 617, 859, 359, 881, 421, 359, 359, 937, 761, 877, 367, 881, 109, 751, 383, 883, 757, 887, 379, 757, 389, 631, 439, 953, 641, 883, 827, 829, 769, 383, 383, 769, 389, 883, 787, 389, 397, 907, 929, 911, 457, 971, 523, 1993, 653, 907, 907, 401, 401, 2131, 419, 919, 409, 911, 151, 409, 857, 859, 919, 797, 673, 991, 419, 673, 433, 947, 677, 937, 809, 941, 439, 929, 947, 1063, 443, 877, 877, 941, 463, 1201, 947, 691, 823, 821, 181, 439, 827, 977, 1009]
private lemma chunk29 : checkBatch 2902 100 wits29 = true := by rfl

theorem OMA.solution : OMA.R_oeis_a230443_R1.H1 := by
  intro n hn1 hn2 hn1402 _
  have hw : ∃ p, checkWit n p = true := by
    by_cases h0 : n < 102
    · exact checkBatch_sound 2 100 wits0 chunk0 n (by omega) h0 hn1402
    by_cases h1 : n < 202
    · exact checkBatch_sound 102 100 wits1 chunk1 n (by omega) h1 hn1402
    by_cases h2 : n < 302
    · exact checkBatch_sound 202 100 wits2 chunk2 n (by omega) h2 hn1402
    by_cases h3 : n < 402
    · exact checkBatch_sound 302 100 wits3 chunk3 n (by omega) h3 hn1402
    by_cases h4 : n < 502
    · exact checkBatch_sound 402 100 wits4 chunk4 n (by omega) h4 hn1402
    by_cases h5 : n < 602
    · exact checkBatch_sound 502 100 wits5 chunk5 n (by omega) h5 hn1402
    by_cases h6 : n < 702
    · exact checkBatch_sound 602 100 wits6 chunk6 n (by omega) h6 hn1402
    by_cases h7 : n < 802
    · exact checkBatch_sound 702 100 wits7 chunk7 n (by omega) h7 hn1402
    by_cases h8 : n < 902
    · exact checkBatch_sound 802 100 wits8 chunk8 n (by omega) h8 hn1402
    by_cases h9 : n < 1002
    · exact checkBatch_sound 902 100 wits9 chunk9 n (by omega) h9 hn1402
    by_cases h10 : n < 1102
    · exact checkBatch_sound 1002 100 wits10 chunk10 n (by omega) h10 hn1402
    by_cases h11 : n < 1202
    · exact checkBatch_sound 1102 100 wits11 chunk11 n (by omega) h11 hn1402
    by_cases h12 : n < 1302
    · exact checkBatch_sound 1202 100 wits12 chunk12 n (by omega) h12 hn1402
    by_cases h13 : n < 1402
    · exact checkBatch_sound 1302 100 wits13 chunk13 n (by omega) h13 hn1402
    by_cases h14 : n < 1502
    · exact checkBatch_sound 1402 100 wits14 chunk14 n (by omega) h14 hn1402
    by_cases h15 : n < 1602
    · exact checkBatch_sound 1502 100 wits15 chunk15 n (by omega) h15 hn1402
    by_cases h16 : n < 1702
    · exact checkBatch_sound 1602 100 wits16 chunk16 n (by omega) h16 hn1402
    by_cases h17 : n < 1802
    · exact checkBatch_sound 1702 100 wits17 chunk17 n (by omega) h17 hn1402
    by_cases h18 : n < 1902
    · exact checkBatch_sound 1802 100 wits18 chunk18 n (by omega) h18 hn1402
    by_cases h19 : n < 2002
    · exact checkBatch_sound 1902 100 wits19 chunk19 n (by omega) h19 hn1402
    by_cases h20 : n < 2102
    · exact checkBatch_sound 2002 100 wits20 chunk20 n (by omega) h20 hn1402
    by_cases h21 : n < 2202
    · exact checkBatch_sound 2102 100 wits21 chunk21 n (by omega) h21 hn1402
    by_cases h22 : n < 2302
    · exact checkBatch_sound 2202 100 wits22 chunk22 n (by omega) h22 hn1402
    by_cases h23 : n < 2402
    · exact checkBatch_sound 2302 100 wits23 chunk23 n (by omega) h23 hn1402
    by_cases h24 : n < 2502
    · exact checkBatch_sound 2402 100 wits24 chunk24 n (by omega) h24 hn1402
    by_cases h25 : n < 2602
    · exact checkBatch_sound 2502 100 wits25 chunk25 n (by omega) h25 hn1402
    by_cases h26 : n < 2702
    · exact checkBatch_sound 2602 100 wits26 chunk26 n (by omega) h26 hn1402
    by_cases h27 : n < 2802
    · exact checkBatch_sound 2702 100 wits27 chunk27 n (by omega) h27 hn1402
    by_cases h28 : n < 2902
    · exact checkBatch_sound 2802 100 wits28 chunk28 n (by omega) h28 hn1402
    exact checkBatch_sound 2902 100 wits29 chunk29 n (by omega) (by omega) hn1402
  rcases hw with ⟨p, hp⟩
  exact checkWit_sound n p hn2 hp
