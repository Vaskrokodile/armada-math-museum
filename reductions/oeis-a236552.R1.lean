import OMAStatements.S_oeis_a236552

-- Reduction oeis-a236552.R1 of oeis-a236552.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (3 < n, n ≤ 3000); H2 is the open tail n > 3000.
-- Search (kit/search/b20.py, exact integers; sieve to 4·10^7): a witness exists for 4 ≤ n ≤ 10^5.
-- H1 is the finite range n ≤ 3000; H2 (n > 3000) is the open tail.

namespace OMA.R_oeis_a236552_R1

open OMA.S_oeis_a236552

/-- Finite range: the statement for `3 < n` and `n ≤ 3000`. -/
def H1 : Prop := ∀ n : ℕ, 3 < n → n ≤ 3000 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (Nat.nth Nat.Prime (n - k - 1) + 6).Prime

/-- Open tail: the statement for every `n > 3000`. -/
def H2 : Prop := ∀ n : ℕ, 3000 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (6 * k + 5).Prime ∧ (Nat.nth Nat.Prime (n - k - 1) + 6).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236552.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 3000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a236552_R1
