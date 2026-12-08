import OMAStatements.S_mo_270860
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-270860
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>eig=lam;lam2=-ab;nz=a</ACT><EOS>
-/

open OMA.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  constructor
  · intro hv
    have h0 : Complex.I * (a : ℂ) = 0 := congr_fun hv 0
    rcases mul_eq_zero.mp h0 with hI | ha0
    · exact Complex.I_ne_zero hI
    · exact ha (Complex.ofReal_eq_zero.mp ha0)
  · ext i
    fin_cases i
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    · simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have hI2 : Complex.I * Complex.I = -1 := by simpa [sq] using Complex.I_sq
      linear_combination (a : ℂ) * (b : ℂ) * hI2 - hlam
