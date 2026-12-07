import OMAStatements.S_oeis_a389517

-- Reduction oeis-a389517.R1 of oeis-a389517.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3286 < n, n ≤ 5000); H2 is the open tail n > 5000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 3286 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a389517_R1

open OMA.S_oeis_a389517

/-- Finite range: the statement for `3286 < n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 3286 < n → n ≤ 5000 → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → ∃ a b c d : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d ∧ 2 * n = prime (a ^ 2) + prime (b ^ 2) + prime (c ^ 2) + prime (d ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389517.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a389517_R1
