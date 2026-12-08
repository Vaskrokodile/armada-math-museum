import OMAStatements.S_mo_431996
import Mathlib

open OMA.S_mo_431996

theorem OMA.solution : type_of% @OMA.S_mo_431996.main := by
  intro n a b c s ha hb hc hab hs0 hs1
  apply Finset.sum_le_sum
  intro i _
  have hcc : 0 ≤ c i * c i := mul_self_nonneg (c i)
  have hcac : c i * a i * c i = (c i * c i) * a i := by ring
  have hcbc : c i * b i * c i = (c i * c i) * b i := by ring
  have hcac_nn : 0 ≤ c i * a i * c i := by rw [hcac]; exact mul_nonneg hcc (ha i)
  have h1s : (1 : ℝ) + s ≠ 0 := by linarith
  rw [Real.rpow_add' hcac_nn h1s, Real.rpow_one]
  have hterm : (c i * a i * c i) ^ s * b i ≤ (c i * b i * c i) ^ s := by
    rw [hcac, hcbc, Real.mul_rpow hcc (ha i), Real.mul_rpow hcc (hb i), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hcc s)
    have ha1 : a i ≤ 1 := by linarith [hb i, hab i]
    have hb1 : b i ≤ 1 := by linarith [ha i, hab i]
    have has : a i ^ s ≤ 1 := Real.rpow_le_one (ha i) ha1 (le_of_lt hs0)
    have h1 : a i ^ s * b i ≤ b i := by
      calc a i ^ s * b i ≤ 1 * b i := mul_le_mul_of_nonneg_right has (hb i)
        _ = b i := one_mul (b i)
    have h2 : b i ≤ b i ^ s := by
      rcases eq_or_lt_of_le (hb i) with hb0 | hbpos
      · rw [← hb0]; exact Real.rpow_nonneg (le_refl 0) s
      · calc b i = b i ^ (1 : ℝ) := (Real.rpow_one (b i)).symm
          _ ≤ b i ^ s := Real.rpow_le_rpow_of_exponent_ge hbpos hb1 (le_of_lt hs1)
    exact le_trans h1 h2
  calc c i * a i * c i * (c i * a i * c i) ^ s * b i
      = c i * a i * c i * ((c i * a i * c i) ^ s * b i) := by ring
    _ ≤ c i * a i * c i * (c i * b i * c i) ^ s := mul_le_mul_of_nonneg_left hterm hcac_nn
    _ = (c i * b i * c i) ^ s * (c i * a i * c i) := by ring
