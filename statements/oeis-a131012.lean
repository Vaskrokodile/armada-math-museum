import Mathlib

namespace OMA.S_oeis_a131012

def readDecimal (base number : ℕ) : ℕ :=
  Nat.ofDigits base (Nat.digits 10 number)

/-- At index zero both dungeon constructions begin with their value at 10. -/
def descendingLeft : ℕ → ℕ
  | 0 => 10
  | n + 1 => readDecimal (descendingLeft n) (n + 11)

def descendingRight : ℕ → ℕ
  | 0 => 10
  | n + 1 => readDecimal (n + 11) (descendingRight n)

theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      0 ≤ (descendingLeft n : ℤ) - descendingRight n := by
  sorry

end OMA.S_oeis_a131012
