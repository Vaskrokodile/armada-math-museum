import OMAStatements.S_mo_401078
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=MOD_OBSTRUCT>pq>=(x+1)^2;gt=n^2+1;ndvd=1</ACT><EOS>

open OMA.S_mo_401078

theorem OMA.solution : type_of% @OMA.S_mo_401078.main := by
  intro x n p q hx hnx hxp hxq hdvd
  have hle : p * q ≤ n ^ 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  nlinarith
