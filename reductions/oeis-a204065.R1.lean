import OMAStatements.S_oeis_a204065

-- Reduction oeis-a204065.R1 of oeis-a204065.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b16.py, gmpy2/numpy): a witness k exists for every non-excluded n ≤ 10^5 (no witness within 1e-6 of the real bound).
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a204065_R1

open OMA.S_oeis_a204065

/-- Finite range: the statement for `0 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 3000 → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → n ≠ 1 → n ≠ 21 → n ≠ 326 → n ≠ 341 → n ≠ 626 → ∃ k : ℕ, (k : ℝ) < Real.sqrt n * Real.log n ∧ (n + k).Prime ∧ (n + k ^ 2).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a204065.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a204065_R1
