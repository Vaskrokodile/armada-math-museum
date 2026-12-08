import OMAStatements.S_mo_410216
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-410216
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=POLY_CHECK>bezout=1;sophie=2;deg=2</ACT><OBS><OK=1><SOLVED=1>bezout=
-/

open OMA.S_mo_410216

theorem OMA.solution : type_of% @OMA.S_mo_410216.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨Polynomial.C (-1 / 2 : ℚ), Polynomial.C (1 / 4 : ℚ) * Polynomial.X, ?_⟩
    have h2 : (2 : Polynomial ℚ) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    have h1 : (1 : Polynomial ℚ) = Polynomial.C 1 := (map_one Polynomial.C).symm
    rw [h2, h1]
    calc
      Polynomial.C (-1 / 2 : ℚ) * (Polynomial.X ^ 2 - Polynomial.C 2) +
          Polynomial.C (1 / 4 : ℚ) * Polynomial.X * (Polynomial.C 2 * Polynomial.X)
        = (Polynomial.C (-1 / 2 : ℚ) + Polynomial.C (1 / 4 : ℚ) * Polynomial.C 2) *
            Polynomial.X ^ 2 - Polynomial.C (-1 / 2 : ℚ) * Polynomial.C 2 := by ring
      _ = Polynomial.C ((-1 / 2 : ℚ) + (1 / 4 : ℚ) * 2) * Polynomial.X ^ 2 -
            Polynomial.C ((-1 / 2 : ℚ) * 2) := by
          simp only [← Polynomial.C_mul, ← Polynomial.C_add]
      _ = Polynomial.C 1 := by norm_num
  · ring
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hc0 : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1 : (Polynomial.X ^ 2 - 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 1 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    linarith
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hc0 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hc1 : (Polynomial.X ^ 2 + 2 * Polynomial.X + 2 : Polynomial ℚ).coeff 2 = 1 := by
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]
    linarith
