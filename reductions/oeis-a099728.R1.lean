import OMAStatements.S_oeis_a099728

-- Reduction oeis-a099728.R1 of oeis-a099728.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 300); H2 is the open tail n > 300.
-- Search (kit/search/b12.py, gmpy2 + sympy): no counterexample for 1 ≤ n ≤ 835 (witness b < 3000).
-- H1 is the finite range n ≤ 300; H2 (n > 300) is the open tail.

namespace OMA.R_oeis_a099728_R1

open OMA.S_oeis_a099728

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 300 → ∃ b : ℕ, isGoodB n b

/-- Open tail: the statement for every `n > 300`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ b : ℕ, isGoodB n b

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099728.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a099728_R1
