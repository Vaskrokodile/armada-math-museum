import OMAStatements.S_oeis_a120934

-- Reduction oeis-a120934.R1 of oeis-a120934.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 3); H2 is the open tail n > 3.
-- Search (kit/search/b13.py, gmpy2 + numpy sieve): no counterexample for 1 ≤ n ≤ 5 (counts 1..5 occur among the first 2·10^5 primes).
-- H1 is the finite range n ≤ 3; H2 (n > 3) is the open tail.

namespace OMA.R_oeis_a120934_R1

open OMA.S_oeis_a120934

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 3`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ p : ℕ, Nat.Prime p ∧ primesInLogInterval p = n

/-- Open tail: the statement for every `n > 3`. -/
def H2 : Prop := ∀ n : ℕ, 3 < n → ∃ p : ℕ, Nat.Prime p ∧ primesInLogInterval p = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a120934.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a120934_R1
