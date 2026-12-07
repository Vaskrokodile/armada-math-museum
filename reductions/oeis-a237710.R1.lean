import OMAStatements.S_oeis_a237710

-- Reduction oeis-a237710.R1 of A237710 (Zhi-Wei Sun: pi(n - p) is a square for some prime p < n)
-- Credit: @richardhazinski-create
-- Split at n = 100: H1 is the finite range 2 < n <= 100, H2 is the open part n > 100.

namespace OMA.R_oeis_a237710_R1

/-- The finite part `2 < n ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 100 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))

/-- The open part `n > 100`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → 100 < n →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ IsSquare (Nat.primeCounting (n - p))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237710.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge 100 n with hb | hb
  · exact h2 n hn hb
  · exact h1 n hn hb

end OMA.R_oeis_a237710_R1
