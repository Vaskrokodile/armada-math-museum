import OMAStatements.S_oeis_a103673

-- Reduction oeis-a103673.R1 of A103673: If in binary representation n! contains 5! then 1 else 0.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range 65 < n ≤ 1000 (checkable by `decide +kernel` in chunks);
-- H2 is the open tail n > 1000.

namespace OMA.R_oeis_a103673_R1

open OMA.S_oeis_a103673

/-- Finite range: the binary digits of `5! = 120` occur in those of `n!` for `65 < n ≤ 1000`. -/
def H1 : Prop := ∀ n : ℕ, 65 < n → n ≤ 1000 → a n = 1

/-- Open tail: the same for every `n > 1000`. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n → a n = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103673.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 1000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a103673_R1
