import OMAStatements.S_oeis_a357039
import Mathlib

/-!
# Reduction oeis-a357039.R1: the range n ≤ 100 and the tail n > 100

The statement is a claim about every natural number n. I split it at n = 100:

* H1: the claim for n ≤ 100, a finite range that can be settled case by case.
* H2: the claim for every n > 100.
-/

namespace OMA.R_oeis_a357039_R1

open OMA.S_oeis_a357039

/-- The finite range n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → 2 ≤ n → ∃ x : ℕ, ad x = 2 * n

/-- The tail n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → ∃ x : ℕ, ad x = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357039.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge 100 n with h | h
  · exact h2 n h
  · exact h1 n h

end OMA.R_oeis_a357039_R1
