import OMAStatements.S_oeis_a275235

-- Reduction oeis-a275235.R1 of oeis-a275235.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (7 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b8.py, exact sieve + gmpy2): no counterexample for 7 < n ≤ 2·10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a275235_R1

open OMA.S_oeis_a275235

/-- Finite range: the statement for `7 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275235.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a275235_R1
