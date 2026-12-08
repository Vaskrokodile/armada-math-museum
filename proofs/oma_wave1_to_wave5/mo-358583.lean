import OMAStatements.S_mo_358583
import Mathlib

open OMA.S_mo_358583

theorem OMA.solution : type_of% @OMA.S_mo_358583.main := by
  intro p hp hp5
  dsimp only
  have hp2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hp3 : ¬ 3 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  set q := p / 24
  set r := p % 24
  have hpqr : p = 24 * q + r := by omega
  have hr_lt : r < 24 := by omega
  have hr2 : r % 2 ≠ 0 := by
    intro h
    apply hp2
    exact ⟨12 * q + r / 2, by omega⟩
  have hr3 : r % 3 ≠ 0 := by
    intro h
    apply hp3
    exact ⟨8 * q + r / 3, by omega⟩
  have hr1 : 1 ≤ r := by omega
  have hr23 : r ≤ 23 := by omega
  have hr_dvd : 24 * ((r ^ 2 - 1) / 24) = r ^ 2 - 1 := by
    interval_cases r <;> omega
  have hp2_eq : p ^ 2 = 24 * (24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24) + 1 := by
    have hr1sq : 1 ≤ r ^ 2 := by nlinarith
    zify [hr1sq] at hr_dvd ⊢
    nlinarith [hpqr, hr_dvd]
  have hdiv24 : (p ^ 2 - 1) / 24 = 24 * q ^ 2 + 2 * q * r + (r ^ 2 - 1) / 24 := by
    omega
  have hpq : p * q = 24 * q ^ 2 + q * r := by
    nlinarith [hpqr]
  have h2qr : 2 * q * r = q * r + q * r := by ring
  set x := (p ^ 2 - 1) / 24 - p * q
  have hx_eq : x = q * r + (r ^ 2 - 1) / 24 := by
    omega
  have h24x : 24 * x + 1 = p * r := by
    have hr1sq : 1 ≤ r ^ 2 := by nlinarith
    zify [hr1sq] at hr_dvd ⊢
    nlinarith [hpqr, hx_eq, hr_dvd]
  have hx1 : 1 ≤ x := by nlinarith
  have h24lt : 24 * x < 24 * p := by nlinarith
  have hxp : x ≤ p - 1 := by omega
  have hpdvd : p ∣ 24 * x + 1 := ⟨r, h24x⟩
  refine ⟨hx1, hxp, hpdvd, ?_⟩
  intro y hy1 hyx hdiv
  rcases hdiv with ⟨k, hk⟩
  have hkr : k < r := by nlinarith
  have hpxy : p ∣ 24 * (x - y) := by
    refine ⟨r - k, ?_⟩
    zify [le_of_lt hyx, le_of_lt hkr]
    linarith
  have hnot24 : ¬ p ∣ 24 := by
    intro h24
    have h1 : p ∣ 8 ∨ p ∣ 3 := hp.dvd_mul.mp (show p ∣ 8 * 3 from h24)
    rcases h1 with h8 | h3
    · have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h8)
      have := Nat.le_of_dvd (by decide) h2
      omega
    · have := Nat.le_of_dvd (by decide) h3
      omega
  have hpxy' : p ∣ x - y := (hp.dvd_mul.mp hpxy).resolve_left hnot24
  have hle : p ≤ x - y := Nat.le_of_dvd (by omega) hpxy'
  omega
