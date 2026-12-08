import OMAStatements.S_mo_400612
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: flagship_phys_150m
raw_decoded_dsl: <ACT><TOOL=MOD_OBSTRUCT>even=mod3;odd=ord3>n</ACT><OBS><OK=1><SOLVED=1>even=mod3;
-/

open OMA.S_mo_400612

private def powMod (a k d : ℕ) : ℕ :=
  match k with
  | 0 => 1 % d
  | k + 1 => (a * powMod a k d) % d

private lemma powMod_eq (a k d : ℕ) : powMod a k d = a ^ k % d := by
  induction k with
  | zero => simp [powMod]
  | succ k ih =>
    rw [powMod, ih, pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

private def checkOrder (p n : ℕ) : Bool :=
  (List.range' 1 n).all (fun m => powMod 3 m p != 1)

private lemma no_dvd_of_checkOrder {p n m : ℕ} (hp : 1 < p) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hchk : checkOrder p n = true) (hdvd : p ∣ (3 ^ m - 1)) : False := by
  have hmem : m ∈ List.range' 1 n := by
    rw [List.mem_range']
    exact ⟨m - 1, by omega, by omega⟩
  have hall := List.all_eq_true.mp hchk m hmem
  have hne : powMod 3 m p ≠ 1 := by simpa using hall
  rw [powMod_eq] at hne
  have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  have hmod0 : (3 ^ m - 1) % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have h1 : 3 ^ m = (3 ^ m - 1) + 1 := (Nat.sub_add_cancel hge).symm
  have hmod1 : 3 ^ m % p = 1 := by
    rw [h1, Nat.add_mod, hmod0, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hp]
  exact hne hmod1

private lemma two_pow_even_sub_one_dvd_three (k : ℕ) : 3 ∣ (2 ^ (2 * k) - 1) := by
  have h : 2 ^ (2 * k) % 3 = 1 := by
    rw [pow_mul]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      norm_num
  have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_pow _ 2 (by norm_num)
  omega

theorem OMA.solution : type_of% @OMA.S_mo_400612.main := by
  intro n m hn2 hn25 hm1 hdvd
  by_contra hlt
  push_neg at hlt
  by_cases heven : n % 2 = 0
  · have h3dvd : 3 ∣ (2 ^ n - 1) := by
      have hk : n = 2 * (n / 2) := by omega
      rw [hk]
      exact two_pow_even_sub_one_dvd_three (n / 2)
    have h3m : 3 ∣ (3 ^ m - 1) := dvd_trans h3dvd hdvd
    have h3pow : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
    have hge : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    have h1 : 3 ∣ 1 := by
      have := (Nat.dvd_sub_iff_right hge h3pow).mp h3m
      exact this
    omega
  · have hge_pow : 2 ^ n - 1 ≤ 3 ^ m - 1 := by
      have hpos : 0 < 3 ^ m - 1 := by
        have : 3 ^ 1 ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
        omega
      exact Nat.le_of_dvd hpos hdvd
    interval_cases n
    · omega
    · exact no_dvd_of_checkOrder (p := 7) (n := 3) (by norm_num) hm1 hlt (by decide) hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 31) (n := 5) (by norm_num) hm1 hlt (by decide) hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 127) (n := 7) (by norm_num) hm1 hlt (by decide) hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 73) (n := 9) (by norm_num) hm1 hlt (by decide)
        (dvd_trans (by norm_num : 73 ∣ 2 ^ 9 - 1) hdvd)
    · omega
    · exact no_dvd_of_checkOrder (p := 89) (n := 11) (by norm_num) hm1 hlt (by decide)
        (dvd_trans (by norm_num : 89 ∣ 2 ^ 11 - 1) hdvd)
    · omega
    · have hm9 : 9 ≤ m := by
        by_contra hc; push_neg at hc
        have : 3 ^ m ≤ 3 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hge_pow this; omega
      interval_cases m <;> norm_num at hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 31) (n := 15) (by norm_num) hm1 hlt (by decide)
        (dvd_trans (by norm_num : 31 ∣ 2 ^ 15 - 1) hdvd)
    · omega
    · have hm11 : 11 ≤ m := by
        by_contra hc; push_neg at hc
        have : 3 ^ m ≤ 3 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hge_pow this; omega
      interval_cases m <;> norm_num at hdvd
    · omega
    · have hm12 : 12 ≤ m := by
        by_contra hc; push Not at hc
        have : 3 ^ m ≤ 3 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hge_pow this; omega
      interval_cases m <;> norm_num at hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 127) (n := 21) (by norm_num) hm1 hlt (by decide)
        (dvd_trans (by norm_num : 127 ∣ 2 ^ 21 - 1) hdvd)
    · omega
    · have hm15 : 15 ≤ m := by
        by_contra hc; push_neg at hc
        have : 3 ^ m ≤ 3 ^ 14 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at hge_pow this; omega
      interval_cases m <;> norm_num at hdvd
    · omega
    · exact no_dvd_of_checkOrder (p := 31) (n := 25) (by norm_num) hm1 hlt (by decide)
        (dvd_trans (by norm_num : 31 ∣ 2 ^ 25 - 1) hdvd)
