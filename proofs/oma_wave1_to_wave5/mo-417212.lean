import OMAStatements.S_mo_417212
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=MOD_OBSTRUCT>forbid=1;even_b=0;odd_b=1;base=3</ACT><EOS>

open OMA.S_mo_417212

theorem OMA.solution : type_of% @OMA.S_mo_417212.main := by
  intro n
  constructor
  · rintro ⟨a, b, rfl⟩
    omega
  · intro hn
    by_cases he : n % 2 = 0
    · exact ⟨n / 2, 0, by omega⟩
    · exact ⟨(n - 3) / 2, 1, by omega⟩
