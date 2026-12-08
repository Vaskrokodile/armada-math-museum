import OMAStatements.S_mo_250671
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=MOD_OBSTRUCT>mod=4;sq=[0,1,0,1];set={0,1}</ACT><EOS>

open OMA.S_mo_250671

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have hcast : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    rw [show (4 : ZMod 4) = 0 by decide]
    ring
  rw [hcast]
  generalize (b : ZMod 4) = r
  fin_cases r <;> decide
