import OMAReductions.R_oeis_a303934_R1

/-!
Proof of `OMA.R_oeis_a303934_R1.H1` by explicit witness table for `2 ≤ n ≤ 300`.
-/

private def checkSqfUp (x d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > x then true
    else x % (d * d) != 0 && checkSqfUp x (d + 1) fuel

private theorem checkSqfUp_sound {x d fuel : ℕ} (h : checkSqfUp x d fuel = true) :
    ∀ y, d ≤ y → y * y ≤ x → ¬ (y * y ∣ x) := by
  induction fuel generalizing d with
  | zero => simp [checkSqfUp] at h
  | succ f ih =>
    intro y hdy hysq hdvd
    simp only [checkSqfUp] at h
    split_ifs at h with hgt
    · have : d * d ≤ y * y := Nat.mul_le_mul hdy hdy
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hdy with rfl | hlt
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 y hlt hysq hdvd

private theorem squarefree_of_checkSqfUp {x : ℕ} (hx : 0 < x)
    (h : checkSqfUp x 2 25 = true) : Squarefree x := by
  intro y hy
  rcases Nat.lt_trichotomy y 1 with hy0 | rfl | hy2
  · have : y = 0 := by omega
    subst this
    simp at hy
    omega
  · exact isUnit_one
  · exfalso
    exact checkSqfUp_sound h y hy2 (Nat.le_of_dvd hx hy) hy

private def checkPrimeUp (p d : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if d * d > p then true
    else p % d != 0 && checkPrimeUp p (d + 1) fuel

private theorem checkPrimeUp_sound {p d fuel : ℕ} (h : checkPrimeUp p d fuel = true) :
    ∀ y, d ≤ y → y * y ≤ p → ¬ (y ∣ p) := by
  induction fuel generalizing d with
  | zero => simp [checkPrimeUp] at h
  | succ f ih =>
    intro y hdy hysq hdvd
    simp only [checkPrimeUp] at h
    split_ifs at h with hgt
    · have : d * d ≤ y * y := Nat.mul_le_mul hdy hdy
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases eq_or_lt_of_le hdy with rfl | hlt
      · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih h.2 y hlt hysq hdvd

private theorem prime_of_checkPrimeUp {p : ℕ} (hp1 : 1 < p)
    (h : checkPrimeUp p 2 25 = true) : p.Prime := by
  by_contra hnp
  have hmf_prime : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  exact checkPrimeUp_sound h p.minFac hmf_prime.two_le hmf_sq (Nat.minFac_dvd p)

private def checkOne (n : ℕ) (km : ℕ × ℕ) : Bool :=
  let s := 2 ^ km.1 + 5 ^ km.2
  s + 1 < 2 * n && checkSqfUp s 2 25 && checkPrimeUp (2 * n - s) 2 25

private theorem checkOne_sound {n k m : ℕ} (h : checkOne n (k, m) = true) :
    ∃ p k' m' : ℕ, p.Prime ∧ Squarefree (2 ^ k' + 5 ^ m') ∧ 2 * n = p + 2 ^ k' + 5 ^ m' := by
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq] at h
  have hlt : 2 ^ k + 5 ^ m + 1 < 2 * n := h.1.1
  have hsqf_b : checkSqfUp (2 ^ k + 5 ^ m) 2 25 = true := h.1.2
  have hprime_b : checkPrimeUp (2 * n - (2 ^ k + 5 ^ m)) 2 25 = true := h.2
  have hs_pos : 0 < 2 ^ k + 5 ^ m := Nat.add_pos_right _ (Nat.pow_pos (by omega))
  refine ⟨2 * n - (2 ^ k + 5 ^ m), k, m, ?_, ?_, ?_⟩
  · exact prime_of_checkPrimeUp (by omega) hprime_b
  · exact squarefree_of_checkSqfUp hs_pos hsqf_b
  · omega

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | km :: rest => checkOne n km && checkAll (n + 1) rest

private theorem checkAll_sound :
    ∀ (L : List (ℕ × ℕ)) (a n : ℕ),
      checkAll a L = true → a ≤ n → n < a + L.length →
      ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m
  | [], _, _, _, _, hn => by simp at hn; omega
  | (k, m) :: rest, a, n, hchk, ha, hn => by
    simp only [checkAll, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exact checkOne_sound hchk.1
    · exact checkAll_sound rest (a + 1) n hchk.2 hlt (by simp at hn; omega)

private def ws0 : List (ℕ × ℕ) := [(0, 0), (1, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0)]

private theorem ws0_len : ws0.length = 30 := by decide

private theorem ws0_ok : checkAll 2 ws0 = true := by decide

private def ws1 : List (ℕ × ℕ) := [(1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (5, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (3, 1)]

private theorem ws1_len : ws1.length = 30 := by decide

private theorem ws1_ok : checkAll 32 ws1 = true := by decide

private def ws2 : List (ℕ × ℕ) := [(4, 0), (3, 1), (4, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (1, 0), (2, 0), (1, 1), (4, 0), (3, 1), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0)]

private theorem ws2_len : ws2.length = 30 := by decide

private theorem ws2_ok : checkAll 62 ws2 = true := by decide

private def ws3 : List (ℕ × ℕ) := [(1, 0), (2, 0), (1, 1), (4, 0), (3, 1), (1, 0), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 1), (4, 0), (3, 1), (3, 1), (1, 0), (2, 0), (1, 1), (4, 1), (2, 2), (3, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0)]

private theorem ws3_len : ws3.length = 30 := by decide

private theorem ws3_ok : checkAll 92 ws3 = true := by decide

private def ws4 : List (ℕ × ℕ) := [(1, 0), (2, 0), (1, 1), (4, 0), (3, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 1), (4, 1), (3, 1), (1, 0), (2, 0), (1, 1), (4, 1)]

private theorem ws4_len : ws4.length = 30 := by decide

private theorem ws4_ok : checkAll 122 ws4 = true := by decide

private def ws5 : List (ℕ × ℕ) := [(4, 1), (3, 1), (5, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (3, 1), (4, 0), (3, 1), (4, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (2, 2), (4, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0)]

private theorem ws5_len : ws5.length = 30 := by decide

private theorem ws5_ok : checkAll 152 ws5 = true := by decide

private def ws6 : List (ℕ × ℕ) := [(2, 0), (1, 1), (4, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 3), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (3, 1), (1, 0), (2, 0), (1, 1), (4, 0), (5, 1), (1, 0)]

private theorem ws6_len : ws6.length = 30 := by decide

private theorem ws6_ok : checkAll 182 ws6 = true := by decide

private def ws7 : List (ℕ × ℕ) := [(1, 0), (2, 0), (1, 1), (4, 1), (3, 1), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (5, 1), (1, 0), (2, 0), (1, 0), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (3, 1), (4, 0), (3, 1), (1, 0)]

private theorem ws7_len : ws7.length = 30 := by decide

private theorem ws7_ok : checkAll 212 ws7 = true := by decide

private def ws8 : List (ℕ × ℕ) := [(2, 0), (1, 1), (4, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (3, 1), (1, 0), (2, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (5, 2), (4, 0), (3, 1), (1, 0), (1, 0), (2, 0), (1, 1), (2, 2), (3, 1), (3, 1), (4, 0), (4, 0), (4, 1)]

private theorem ws8_len : ws8.length = 30 := by decide

private theorem ws8_ok : checkAll 242 ws8 = true := by decide

private def ws9 : List (ℕ × ℕ) := [(1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (3, 2), (4, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (1, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1), (4, 0), (4, 0), (1, 0), (2, 0), (1, 1), (1, 0), (2, 0), (1, 1)]

private theorem ws9_len : ws9.length = 29 := by decide

private theorem ws9_ok : checkAll 272 ws9 = true := by decide

theorem OMA.solution : OMA.R_oeis_a303934_R1.H1 := by
  intro n hn300 hn1
  exact
  if h0 : n < 32 then
    checkAll_sound ws0 2 n ws0_ok (by omega) (by rw [ws0_len]; omega)
  else
  if h1 : n < 62 then
    checkAll_sound ws1 32 n ws1_ok (by omega) (by rw [ws1_len]; omega)
  else
  if h2 : n < 92 then
    checkAll_sound ws2 62 n ws2_ok (by omega) (by rw [ws2_len]; omega)
  else
  if h3 : n < 122 then
    checkAll_sound ws3 92 n ws3_ok (by omega) (by rw [ws3_len]; omega)
  else
  if h4 : n < 152 then
    checkAll_sound ws4 122 n ws4_ok (by omega) (by rw [ws4_len]; omega)
  else
  if h5 : n < 182 then
    checkAll_sound ws5 152 n ws5_ok (by omega) (by rw [ws5_len]; omega)
  else
  if h6 : n < 212 then
    checkAll_sound ws6 182 n ws6_ok (by omega) (by rw [ws6_len]; omega)
  else
  if h7 : n < 242 then
    checkAll_sound ws7 212 n ws7_ok (by omega) (by rw [ws7_len]; omega)
  else
  if h8 : n < 272 then
    checkAll_sound ws8 242 n ws8_ok (by omega) (by rw [ws8_len]; omega)
  else
    checkAll_sound ws9 272 n ws9_ok (by omega) (by rw [ws9_len]; omega)
