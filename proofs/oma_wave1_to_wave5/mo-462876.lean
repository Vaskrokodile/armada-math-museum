import OMAStatements.S_mo_462876
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-462876
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>A=[[1,1],[1,1]];tr=2;det=0</ACT><EOS>
-/

open OMA.S_mo_462876

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  · simp [A, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.scalar_apply]
    have hC2 : Polynomial.C (2 : ℚ) = 2 := by
      rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, map_natCast]
      norm_num
    rw [hC2]
    ring
