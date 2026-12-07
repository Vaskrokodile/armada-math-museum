import OMAStatements.S_oeis_a131012
import Mathlib

private lemma ofDigits_le_ten_mul_pow (b : ℕ) (hb : 10 ≤ b) :
    ∀ ds : List ℕ, ds ≠ [] → (∀ d ∈ ds, d < 10) →
      Nat.ofDigits b ds + 1 ≤ 10 * b ^ (ds.length - 1) := by
  intro ds hne hlt
  induction ds with
  | nil => exact absurd rfl hne
  | cons d tl ih =>
    cases tl with
    | nil =>
      have hd : d < 10 := hlt d (by simp)
      simp
      omega
    | cons d' tl' =>
      have hd : d < 10 := hlt d (by simp)
      have htl := ih (by simp) (fun x hx => hlt x (List.mem_cons_of_mem d hx))
      simp only [Nat.ofDigits_cons, List.length_cons, Nat.add_sub_cancel] at htl ⊢
      have hmul : b * (d' + b * Nat.ofDigits b tl' + 1) ≤ b * (10 * b ^ tl'.length) :=
        Nat.mul_le_mul_left b htl
      have heq : b * (10 * b ^ tl'.length) = 10 * (b * b ^ tl'.length) := by ring
      rw [pow_succ']
      linarith

private lemma pow_length_sub_one_le_ofDigits (b : ℕ) :
    ∀ ds : List ℕ, (hne : ds ≠ []) → 1 ≤ ds.getLast hne →
      b ^ (ds.length - 1) ≤ Nat.ofDigits b ds := by
  intro ds hne hlast
  induction ds with
  | nil => exact absurd rfl hne
  | cons d tl ih =>
    cases tl with
    | nil =>
      simp at hlast
      simp [hlast]
    | cons d' tl' =>
      have hlast' : 1 ≤ (d' :: tl').getLast (by simp) := by simpa using hlast
      have htl := ih (by simp) hlast'
      simp only [Nat.ofDigits_cons, List.length_cons, Nat.add_sub_cancel] at htl ⊢
      have hmul : b * b ^ tl'.length ≤ b * (d' + b * Nat.ofDigits b tl') :=
        Nat.mul_le_mul_left b htl
      rw [pow_succ']
      linarith

private lemma readDecimal_lt {b m : ℕ} (hb : 10 ≤ b) (hm : 1 ≤ m) :
    OMA.S_oeis_a131012.readDecimal b m ≤ 10 * b ^ (Nat.log 10 m) := by
  dsimp only [OMA.S_oeis_a131012.readDecimal]
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have hlt : ∀ d ∈ Nat.digits 10 m, d < 10 := fun d hd => Nat.digits_lt_base (by decide) hd
  have hbound := ofDigits_le_ten_mul_pow b hb (Nat.digits 10 m) hne hlt
  have hlen : (Nat.digits 10 m).length = Nat.log 10 m + 1 := Nat.digits_len 10 m (by decide) hm0
  rw [hlen, Nat.add_sub_cancel] at hbound
  omega

private lemma pow_log_le_readDecimal {b m : ℕ} (hm : 1 ≤ m) :
    b ^ (Nat.log 10 m) ≤ OMA.S_oeis_a131012.readDecimal b m := by
  dsimp only [OMA.S_oeis_a131012.readDecimal]
  have hm0 : m ≠ 0 := by omega
  have hne : Nat.digits 10 m ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hm0
  have hlast_ne : (Nat.digits 10 m).getLast hne ≠ 0 := Nat.getLast_digit_ne_zero 10 hm0
  have hle := pow_length_sub_one_le_ofDigits b (Nat.digits 10 m) hne (by omega)
  have hlen : (Nat.digits 10 m).length = Nat.log 10 m + 1 := Nat.digits_len 10 m (by decide) hm0
  rwa [hlen, Nat.add_sub_cancel] at hle

private lemma dl_ge_ten (n : ℕ) : 10 ≤ OMA.S_oeis_a131012.descendingLeft n := by
  induction n with
  | zero => decide
  | succ n ih =>
    dsimp only [OMA.S_oeis_a131012.descendingLeft]
    have hpow := pow_log_le_readDecimal (b := OMA.S_oeis_a131012.descendingLeft n) (m := n + 11) (by omega)
    have hlog : 1 ≤ Nat.log 10 (n + 11) := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      omega
    have h10 : 10 ≤ OMA.S_oeis_a131012.descendingLeft n ^ Nat.log 10 (n + 11) := by
      calc 10 ≤ OMA.S_oeis_a131012.descendingLeft n := ih
        _ = OMA.S_oeis_a131012.descendingLeft n ^ 1 := (pow_one _).symm
        _ ≤ OMA.S_oeis_a131012.descendingLeft n ^ Nat.log 10 (n + 11) :=
            Nat.pow_le_pow_right (by omega) hlog
    exact h10.trans hpow

private lemma dl_12 : OMA.S_oeis_a131012.descendingLeft 12 = 444 := by decide

private lemma dr_12 : OMA.S_oeis_a131012.descendingRight 12 = 249459 := by decide

private lemma separation (k : ℕ) :
    ∃ A L : ℕ, 3 ≤ A ∧ A + 2 ≤ L ∧
      OMA.S_oeis_a131012.descendingLeft (12 + k) ≤ 10 ^ A ∧
      10 ^ L ≤ OMA.S_oeis_a131012.descendingRight (12 + k) := by
  induction k with
  | zero =>
    refine ⟨3, 5, le_rfl, by decide, ?_, ?_⟩
    · rw [Nat.add_zero, dl_12]; decide
    · rw [Nat.add_zero, dr_12]; decide
  | succ k ih =>
    rcases ih with ⟨A, L, hA3, hAL, hdl, hdr⟩
    let m := 12 + k + 11
    let t := Nat.log 10 m
    have hm1 : 1 ≤ m := by omega
    have ht1 : 1 ≤ t := by
      rw [Nat.le_log_iff_pow_le (by decide) (by omega)]
      omega
    have hdl_step : OMA.S_oeis_a131012.descendingLeft (12 + (k + 1)) ≤ 10 ^ (t * A + 1) := by
      change OMA.S_oeis_a131012.readDecimal (OMA.S_oeis_a131012.descendingLeft (12 + k)) m ≤ 10 ^ (t * A + 1)
      have h1 := readDecimal_lt (dl_ge_ten (12 + k)) hm1
      have h2 : OMA.S_oeis_a131012.descendingLeft (12 + k) ^ t ≤ (10 ^ A) ^ t :=
        Nat.pow_le_pow_left hdl t
      rw [← pow_mul, mul_comm A t] at h2
      calc OMA.S_oeis_a131012.readDecimal (OMA.S_oeis_a131012.descendingLeft (12 + k)) m
          ≤ 10 * OMA.S_oeis_a131012.descendingLeft (12 + k) ^ t := h1
        _ ≤ 10 * 10 ^ (t * A) := Nat.mul_le_mul_left 10 h2
        _ = 10 ^ (t * A + 1) := by rw [pow_succ']
    have hdr_ge_1 : 1 ≤ OMA.S_oeis_a131012.descendingRight (12 + k) := by
      have : 1 ≤ 10 ^ L := Nat.one_le_pow _ _ (by decide)
      omega
    have hL_log : L ≤ Nat.log 10 (OMA.S_oeis_a131012.descendingRight (12 + k)) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hdr
    have hdr_pow : m ^ L ≤ OMA.S_oeis_a131012.descendingRight (12 + (k + 1)) := by
      change m ^ L ≤ OMA.S_oeis_a131012.readDecimal m (OMA.S_oeis_a131012.descendingRight (12 + k))
      have h1 := pow_log_le_readDecimal (b := m) hdr_ge_1
      have h2 : m ^ L ≤ m ^ Nat.log 10 (OMA.S_oeis_a131012.descendingRight (12 + k)) :=
        Nat.pow_le_pow_right hm1 hL_log
      exact h2.trans h1
    by_cases ht2 : t = 1
    · refine ⟨t * A + 1, L + 1, by nlinarith, by nlinarith, hdl_step, ?_⟩
      have hm20 : 20 ≤ m := by omega
      have h20L : 20 ^ L ≤ m ^ L := Nat.pow_le_pow_left hm20 L
      have hL5 : 5 ≤ L := by omega
      have h2_5 : 10 ≤ 2 ^ L := by
        calc 10 ≤ 2 ^ 5 := by decide
          _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL5
      have h10L : 10 ^ (L + 1) ≤ 20 ^ L := by
        calc 10 ^ (L + 1) = 10 * 10 ^ L := by rw [pow_succ']
          _ ≤ 2 ^ L * 10 ^ L := Nat.mul_le_mul_right _ h2_5
          _ = (2 * 10) ^ L := by rw [mul_pow]
          _ = 20 ^ L := by norm_num
      exact h10L.trans (h20L.trans hdr_pow)
    · have ht_ge2 : 2 ≤ t := by omega
      refine ⟨t * A + 1, t * L, by nlinarith, by nlinarith, hdl_step, ?_⟩
      have h10t : 10 ^ t ≤ m := Nat.pow_log_le_self 10 (by omega)
      have hpow : 10 ^ (t * L) ≤ m ^ L := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left h10t L
      exact hpow.trans hdr_pow

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131012.main) := by
  rintro ⟨N, hN⟩
  let k := N
  have hk := hN (12 + k) (by omega)
  rcases separation k with ⟨A, L, _, hAL, hdl, hdr⟩
  have h10 : 10 ^ A < 10 ^ L := Nat.pow_lt_pow_right (by decide) (by omega)
  have hlt : OMA.S_oeis_a131012.descendingLeft (12 + k) < OMA.S_oeis_a131012.descendingRight (12 + k) :=
    lt_of_le_of_lt hdl (lt_of_lt_of_le h10 hdr)
  omega
