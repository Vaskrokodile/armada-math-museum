import OMAStatements.S_mo_424665
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=BLOCK_MAT8>u=[(0,4,4,4,4,4,4,3,4,4,4,4,4,2,4,4,4,4,4,4,

open OMA.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  refine ⟨fun x => x + 2, ?_, ?_⟩
  · intro x
    fin_cases x <;> decide
  · decide
