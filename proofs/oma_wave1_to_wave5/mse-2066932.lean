import OMAStatements.S_mse_2066932
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mse-2066932
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=GROUP_SEMIs2=2;s3=3;s7=7;s11=11</OBS><EOS>
-/

open OMA.S_mse_2066932

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1s_ne : 1 + Real.sqrt 2 ≠ 0 := by linarith
    constructor
    · have hinv : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by
        linear_combination hs2
      have hu : 9 * (1 - 2 * Real.sqrt 2) ^ 2 / (1 + Real.sqrt 2) ^ 4 =
          2241 - 1584 * Real.sqrt 2 := by
        rw [div_eq_iff (pow_ne_zero 4 h1s_ne)]
        have hp1 : (1 - 2 * Real.sqrt 2) ^ 2 = 9 - 4 * Real.sqrt 2 := by
          linear_combination 4 * hs2
        have hp2 : (Real.sqrt 2 - 1) ^ 2 = 3 - 2 * Real.sqrt 2 := by
          linear_combination hs2
        have hp4 : (Real.sqrt 2 - 1) ^ 4 = 17 - 12 * Real.sqrt 2 := by
          calc
            (Real.sqrt 2 - 1) ^ 4 = ((Real.sqrt 2 - 1) ^ 2) ^ 2 := by ring
            _ = (3 - 2 * Real.sqrt 2) ^ 2 := by rw [hp2]
            _ = 17 - 12 * Real.sqrt 2 := by linear_combination 4 * hs2
        have hprod : 9 * (1 - 2 * Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ 4 =
            2241 - 1584 * Real.sqrt 2 := by
          rw [hp1, hp4]
          linear_combination 432 * hs2
        calc
          9 * (1 - 2 * Real.sqrt 2) ^ 2
              = 9 * (1 - 2 * Real.sqrt 2) ^ 2 * ((1 + Real.sqrt 2) * (Real.sqrt 2 - 1)) ^ 4 := by
                rw [hinv]; ring
          _ = (9 * (1 - 2 * Real.sqrt 2) ^ 2 * (Real.sqrt 2 - 1) ^ 4) * (1 + Real.sqrt 2) ^ 4 := by
                ring
          _ = (2241 - 1584 * Real.sqrt 2) * (1 + Real.sqrt 2) ^ 4 := by rw [hprod]
      rw [hu]
      linear_combination (1584 ^ 2 : ℝ) * hs2
    · have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hs2_pos
      field_simp [hs2_ne]
      linear_combination -144 * hs2
  · have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    linear_combination 9 * hs3
  · have hs7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)
    linear_combination 4 * hs7
  · have hs11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)
    have hss11 : Real.sqrt (Real.sqrt 11) ^ 2 = Real.sqrt 11 :=
      Real.sq_sqrt (Real.sqrt_nonneg 11)
    calc
      256 * (3 * Real.sqrt (Real.sqrt 11) / 4) ^ 4
          = 81 * (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 := by ring
      _ = 81 * Real.sqrt 11 ^ 2 := by rw [hss11]
      _ = 891 := by rw [hs11]; norm_num
