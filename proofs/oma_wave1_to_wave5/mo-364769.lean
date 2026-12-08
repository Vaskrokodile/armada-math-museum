import OMAStatements.S_mo_364769
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_phys_25m
raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>PQ=1;QBP=[[-1,-1],[4,3]]</OBS><EOS>
-/

open OMA.S_mo_364769

theorem OMA.solution : type_of% @OMA.S_mo_364769.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
