import OMAStatements.S_oeis_a246781

-- Reduction oeis-a246781.R1 of oeis-a246781.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b23.py, exact integers; sieve to 4·10^7): Firoozbakht-type inequality pr(n+1) < pr(n)^(1+1/n) holds for n ≤ 10^6 (200-bit logs, min log margin 0.077).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a246781_R1

open OMA.S_oeis_a246781

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → ∃ p : ℕ, p.Prime ∧ pr n < p ∧ (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ p : ℕ, p.Prime ∧ pr n < p ∧ (p : ℝ) < (pr n : ℝ) ^ (1 + 1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246781.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a246781_R1
