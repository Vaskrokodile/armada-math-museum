import OMAStatements.S_mo_208147
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=MOD_OBSTRUCT>bezout=gcd(a,b)|n;scale=n/g</ACT><EOS>

open OMA.S_mo_208147

theorem OMA.solution : type_of% @OMA.S_mo_208147.main := by
  intro a b n
  constructor
  · rintro ⟨x, y, hxy⟩
    have h1 : (a.gcd b : ℤ) ∣ a := Int.gcd_dvd_left a b
    have h2 : (a.gcd b : ℤ) ∣ b := Int.gcd_dvd_right a b
    have h3 : (a.gcd b : ℤ) ∣ a * x + b * y :=
      dvd_add (dvd_mul_of_dvd_left h1 x) (dvd_mul_of_dvd_left h2 y)
    rw [hxy] at h3
    exact Int.ofNat_dvd.mp h3
  · rintro ⟨k, hk⟩
    refine ⟨a.gcdA b * (k : ℤ), a.gcdB b * (k : ℤ), ?_⟩
    have hbez : (a.gcd b : ℤ) = a * a.gcdA b + b * a.gcdB b := Int.gcd_eq_gcd_ab a b
    calc
      a * (a.gcdA b * (k : ℤ)) + b * (a.gcdB b * (k : ℤ))
          = (a * a.gcdA b + b * a.gcdB b) * (k : ℤ) := by ring
      _ = (a.gcd b : ℤ) * (k : ℤ) := by rw [← hbez]
      _ = (n : ℤ) := by exact_mod_cast hk.symm
