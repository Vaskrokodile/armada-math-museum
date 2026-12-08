import OMAStatements.S_mo_138287
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 31):
- problem_id: mo-138287
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>bool=2;cases=2a+b,a+2b</ACT><EOS>
- verified_math_object: {"bool_cases": true}
-/

open OMA.S_mo_138287

theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w huv hvw
  cases u <;> cases v <;> cases w <;> first | exact absurd rfl huv | exact absurd rfl hvw | skip
  · dsimp [weight]
    exact le_max_of_le_right (by linarith)
  · dsimp [weight]
    exact le_max_of_le_left (by linarith)
