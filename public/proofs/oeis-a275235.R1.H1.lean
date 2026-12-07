import OMAReductions.R_oeis_a275235_R1

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

private def trialDiv (m : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => (m == d || m % d != 0) && trialDiv m ds

private def isPrimeFast (m : ℕ) : Bool :=
  1 < m && trialDiv m smallPrimes

private lemma trialDiv_sound (m q : ℕ) (ds : List ℕ)
    (hq_dvd : q ∣ m) (hq_mem : q ∈ ds)
    (h : trialDiv m ds = true) : q = m := by
  induction ds with
  | nil => simp at hq_mem
  | cons d ds ih =>
    unfold trialDiv at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases List.mem_cons.mp hq_mem with rfl | hmem
    · rcases h.1 with rfl | hne
      · rfl
      · exact absurd (Nat.mod_eq_zero_of_dvd hq_dvd) hne
    · exact ih hmem h.2

private lemma small_prime_mem {q : ℕ} (hq : q.Prime) (hq54 : q ≤ 54) : q ∈ smallPrimes := by
  have : ∀ x : Fin 55, (x : ℕ).Prime → (x : ℕ) ∈ smallPrimes := by decide
  exact this ⟨q, by omega⟩ hq

private lemma isPrimeFast_sound {m : ℕ} (hm : m < 3025) (hf : isPrimeFast m = true) : m.Prime := by
  unfold isPrimeFast at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  by_contra hnp
  have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hqd : m.minFac ∣ m := Nat.minFac_dvd m
  have hq54 : m.minFac ≤ 54 := by nlinarith
  have hmem : m.minFac ∈ smallPrimes := small_prime_mem hq hq54
  have heq : m.minFac = m := trialDiv_sound m m.minFac smallPrimes hqd hmem hf.2
  rw [heq] at hq
  exact hnp hq

private def thresh : ℕ → ℕ
  | 4 => 8
  | 5 => 13
  | 6 => 21
  | 7 => 34
  | 8 => 55
  | 9 => 91
  | 10 => 149
  | 11 => 246
  | 12 => 405
  | _ => 3001

private lemma thresh_pow_lt (k : ℕ) (hk4 : 4 ≤ k) (hk12 : k ≤ 12) :
    68 ^ k < (thresh k) ^ 2 * 25 ^ k := by
  have : ∀ j : Fin 13, 4 ≤ (j : ℕ) → 68 ^ (j : ℕ) < (thresh (j : ℕ)) ^ 2 * 25 ^ (j : ℕ) := by decide
  exact this ⟨k, by omega⟩ hk4

private lemma gap_lt_log_sq {n p k : ℕ} (hn : 0 < n) (hnp : n < p)
    (hk4 : 4 ≤ k) (hk12 : k ≤ 12) (ht : thresh k ≤ n) (hgap : 4 * (p - n) < k * k) :
    (p : ℝ) < (n : ℝ) + Real.log (n : ℝ) ^ 2 := by
  have hnat : 68 ^ k < n ^ 2 * 25 ^ k := by
    calc 68 ^ k < (thresh k) ^ 2 * 25 ^ k := thresh_pow_lt k hk4 hk12
      _ ≤ n ^ 2 * 25 ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 2)
  have hreal : ((68 : ℝ) / 25) ^ k < (n : ℝ) ^ 2 := by
    have hnatR : ((68 : ℝ) ^ k) < (n : ℝ) ^ 2 * (25 : ℝ) ^ k := by exact_mod_cast hnat
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact hnatR
  have hexp1 : Real.exp 1 < (68 : ℝ) / 25 := by linarith [Real.exp_one_lt_d9]
  have hexp_sq : (Real.exp ((k : ℝ) / 2)) ^ 2 < (n : ℝ) ^ 2 := by
    calc (Real.exp ((k : ℝ) / 2)) ^ 2
        = Real.exp ((2 : ℕ) * ((k : ℝ) / 2)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℕ) * (1 : ℝ)) := by congr 1; push_cast; ring
      _ = (Real.exp 1) ^ k := by rw [Real.exp_nat_mul]
      _ < ((68 : ℝ) / 25) ^ k := pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
      _ < (n : ℝ) ^ 2 := hreal
  have hexp_lt : Real.exp ((k : ℝ) / 2) < (n : ℝ) := by
    nlinarith [Real.exp_pos ((k : ℝ) / 2), show (0 : ℝ) < n by exact_mod_cast hn]
  have hlog : (k : ℝ) / 2 < Real.log (n : ℝ) :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast hn)).mpr hexp_lt
  have hlog_sq : ((k : ℝ) / 2) ^ 2 < Real.log (n : ℝ) ^ 2 :=
    sq_lt_sq' (by linarith [show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity]) hlog
  have hgapR : (p : ℝ) - (n : ℝ) < ((k : ℝ) / 2) ^ 2 := by
    have h1 : (4 : ℝ) * ((p : ℝ) - (n : ℝ)) < (k : ℝ) ^ 2 := by
      have hsub : ((p - n : ℕ) : ℝ) = (p : ℝ) - (n : ℝ) := Nat.cast_sub hnp.le
      have h2 : ((4 * (p - n) : ℕ) : ℝ) < ((k * k : ℕ) : ℝ) := by exact_mod_cast hgap
      push_cast at h2
      rw [hsub] at h2
      linarith
    linarith
  linarith

private def findPrime (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | fuel + 1 => if isPrimeFast m then m else findPrime (m + 1) fuel

private lemma findPrime_isPrimeFast (m fuel : ℕ) (h : 0 < findPrime m fuel) :
    isPrimeFast (findPrime m fuel) = true := by
  induction fuel generalizing m with
  | zero => simp [findPrime] at h
  | succ f ih =>
    unfold findPrime at h ⊢
    split at h
    · rename_i ht
      simpa [ht]
    · rename_i hf
      simpa [hf] using ih (m + 1) h

private def findK (gap k : ℕ) : ℕ → ℕ
  | 0 => 13
  | fuel + 1 => if 4 * gap < k * k then k else findK gap (k + 1) fuel

private def checkOne (n : ℕ) : Bool :=
  let p := findPrime (n + 1) 40
  let k := findK (p - n) 4 9
  n < p && p < 3025 && 4 ≤ k && k ≤ 12 && 4 * (p - n) < k * k && thresh k ≤ n

private lemma checkOne_sound {n : ℕ} (hn : 0 < n) (h : checkOne n = true) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < (n : ℝ) + Real.log (n : ℝ) ^ 2 := by
  unfold checkOne at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hnp, hp3025⟩, hk4⟩, hk12⟩, hgap⟩, ht⟩
  set p := findPrime (n + 1) 40
  set k := findK (p - n) 4 9
  have hp_pos : 0 < p := by omega
  have hpf : isPrimeFast p = true := findPrime_isPrimeFast (n + 1) 40 hp_pos
  have hprime : p.Prime := isPrimeFast_sound hp3025 hpf
  exact ⟨p, hprime, hnp, gap_lt_log_sq hn hnp hk4 hk12 ht hgap⟩

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => checkOne lo && checkRange (lo + 1) count

private lemma checkRange_sound (lo count n : ℕ) (h : checkRange lo count = true)
    (hlo : lo ≤ n) (hhi : n < lo + count) : checkOne n = true := by
  induction count generalizing lo with
  | zero => omega
  | succ c ih =>
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 hlt (by omega)

private lemma chunk_00 : checkRange 8 100 = true := by rfl
private lemma chunk_01 : checkRange 108 100 = true := by rfl
private lemma chunk_02 : checkRange 208 100 = true := by rfl
private lemma chunk_03 : checkRange 308 100 = true := by rfl
private lemma chunk_04 : checkRange 408 100 = true := by rfl
private lemma chunk_05 : checkRange 508 100 = true := by rfl
private lemma chunk_06 : checkRange 608 100 = true := by rfl
private lemma chunk_07 : checkRange 708 100 = true := by rfl
private lemma chunk_08 : checkRange 808 100 = true := by rfl
private lemma chunk_09 : checkRange 908 100 = true := by rfl
private lemma chunk_10 : checkRange 1008 100 = true := by rfl
private lemma chunk_11 : checkRange 1108 100 = true := by rfl
private lemma chunk_12 : checkRange 1208 100 = true := by rfl
private lemma chunk_13 : checkRange 1308 100 = true := by rfl
private lemma chunk_14 : checkRange 1408 100 = true := by rfl
private lemma chunk_15 : checkRange 1508 100 = true := by rfl
private lemma chunk_16 : checkRange 1608 100 = true := by rfl
private lemma chunk_17 : checkRange 1708 100 = true := by rfl
private lemma chunk_18 : checkRange 1808 100 = true := by rfl
private lemma chunk_19 : checkRange 1908 100 = true := by rfl
private lemma chunk_20 : checkRange 2008 100 = true := by rfl
private lemma chunk_21 : checkRange 2108 100 = true := by rfl
private lemma chunk_22 : checkRange 2208 100 = true := by rfl
private lemma chunk_23 : checkRange 2308 100 = true := by rfl
private lemma chunk_24 : checkRange 2408 100 = true := by rfl
private lemma chunk_25 : checkRange 2508 100 = true := by rfl
private lemma chunk_26 : checkRange 2608 100 = true := by rfl
private lemma chunk_27 : checkRange 2708 100 = true := by rfl
private lemma chunk_28 : checkRange 2808 100 = true := by rfl
private lemma chunk_29 : checkRange 2908 93 = true := by rfl

private lemma all_checked (n : ℕ) (hn7 : 7 < n) (hn3000 : n ≤ 3000) : checkOne n = true := by
  if h00 : n < 108 then
    exact checkRange_sound 8 100 n chunk_00 (by omega) h00
  else
  if h01 : n < 208 then
    exact checkRange_sound 108 100 n chunk_01 (by omega) h01
  else
  if h02 : n < 308 then
    exact checkRange_sound 208 100 n chunk_02 (by omega) h02
  else
  if h03 : n < 408 then
    exact checkRange_sound 308 100 n chunk_03 (by omega) h03
  else
  if h04 : n < 508 then
    exact checkRange_sound 408 100 n chunk_04 (by omega) h04
  else
  if h05 : n < 608 then
    exact checkRange_sound 508 100 n chunk_05 (by omega) h05
  else
  if h06 : n < 708 then
    exact checkRange_sound 608 100 n chunk_06 (by omega) h06
  else
  if h07 : n < 808 then
    exact checkRange_sound 708 100 n chunk_07 (by omega) h07
  else
  if h08 : n < 908 then
    exact checkRange_sound 808 100 n chunk_08 (by omega) h08
  else
  if h09 : n < 1008 then
    exact checkRange_sound 908 100 n chunk_09 (by omega) h09
  else
  if h10 : n < 1108 then
    exact checkRange_sound 1008 100 n chunk_10 (by omega) h10
  else
  if h11 : n < 1208 then
    exact checkRange_sound 1108 100 n chunk_11 (by omega) h11
  else
  if h12 : n < 1308 then
    exact checkRange_sound 1208 100 n chunk_12 (by omega) h12
  else
  if h13 : n < 1408 then
    exact checkRange_sound 1308 100 n chunk_13 (by omega) h13
  else
  if h14 : n < 1508 then
    exact checkRange_sound 1408 100 n chunk_14 (by omega) h14
  else
  if h15 : n < 1608 then
    exact checkRange_sound 1508 100 n chunk_15 (by omega) h15
  else
  if h16 : n < 1708 then
    exact checkRange_sound 1608 100 n chunk_16 (by omega) h16
  else
  if h17 : n < 1808 then
    exact checkRange_sound 1708 100 n chunk_17 (by omega) h17
  else
  if h18 : n < 1908 then
    exact checkRange_sound 1808 100 n chunk_18 (by omega) h18
  else
  if h19 : n < 2008 then
    exact checkRange_sound 1908 100 n chunk_19 (by omega) h19
  else
  if h20 : n < 2108 then
    exact checkRange_sound 2008 100 n chunk_20 (by omega) h20
  else
  if h21 : n < 2208 then
    exact checkRange_sound 2108 100 n chunk_21 (by omega) h21
  else
  if h22 : n < 2308 then
    exact checkRange_sound 2208 100 n chunk_22 (by omega) h22
  else
  if h23 : n < 2408 then
    exact checkRange_sound 2308 100 n chunk_23 (by omega) h23
  else
  if h24 : n < 2508 then
    exact checkRange_sound 2408 100 n chunk_24 (by omega) h24
  else
  if h25 : n < 2608 then
    exact checkRange_sound 2508 100 n chunk_25 (by omega) h25
  else
  if h26 : n < 2708 then
    exact checkRange_sound 2608 100 n chunk_26 (by omega) h26
  else
  if h27 : n < 2808 then
    exact checkRange_sound 2708 100 n chunk_27 (by omega) h27
  else
  if h28 : n < 2908 then
    exact checkRange_sound 2808 100 n chunk_28 (by omega) h28
  else
    exact checkRange_sound 2908 93 n chunk_29 (by omega) (by omega)

theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := by
  intro n hn7 hn3000
  exact checkOne_sound (by omega) (all_checked n hn7 hn3000)
