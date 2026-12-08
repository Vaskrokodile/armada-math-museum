import OMAStatements.S_mo_172837
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-172837
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>sub2x2=ab+ad3+bd2+bd3+d2d3</ACT><OBS><OK=1><SOLVED=1>sub2
-/

open OMA.S_mo_172837

theorem OMA.solution : type_of% @OMA.S_mo_172837.main := by
  intro a b d₁ d₂ d₃
  rw [Matrix.det_fin_two]
  simp [Matrix.submatrix, perturbedPath]
  ring
