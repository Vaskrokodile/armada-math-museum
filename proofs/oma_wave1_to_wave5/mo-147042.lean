import OMAStatements.S_mo_147042
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=IDENTITY_CHECK>multinom=1^k;sum=s^n</ACT><EOS>

open OMA.S_mo_147042

theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simpa using h.symm
