import OMAStatements.S_oeis_a235644

-- Reduction oeis-a235644.R1 of oeis-a235644.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 500); H2 is the open tail n > 500.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): a witness p exists for n ≤ 1400.
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a235644_R1

open OMA.S_oeis_a235644

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 500 → 1 ≤ a (3 * n ^ 2)

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → 1 ≤ a (3 * n ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235644.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a235644_R1
