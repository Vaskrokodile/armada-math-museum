import OMAStatements.S_oeis_a330078
import Mathlib

/-! A330078 records the Erdos-Nicolas conjecture: for every n > 5040 the rational number
H n = sum over pairs a < b of divisors of n of 1/(b - a) satisfies H n < d n, where d n is the
number of divisors of n. The values of n for which H n >= d n are known to be exactly the fourteen
integers 12, 24, 60, 120, 180, 240, 360, 420, 720, 840, 1260, 1680, 2520, 5040, all of them at
most 5040, so the conjecture is the statement that no further exception exists. This reduction
splits the assertion into a finite range, which is a bounded rational computation over the
divisors of the integers up to 20000, and the remaining tail n > 20000, which is the genuinely
open analytic part: bounding the divisor reciprocal-difference sum by the divisor count. -/

namespace OMA.R_oeis_a330078_R1

open OMA.S_oeis_a330078

/-- The finite range: below 20001 the inequality of the conjecture holds beyond 5040. This is a
bounded computation over divisor sets and rational arithmetic, checkable case by case. -/
def H1 : Prop :=
  ∀ n : ℕ, 5040 < n → n ≤ 20000 → H n < ((n.divisors.card : ℕ) : ℚ)

/-- The tail: the inequality holds for every n beyond 20000. This is the open part, where no
finite amount of computation suffices and an analytic bound on the divisor sum is required. -/
def H2 : Prop :=
  ∀ n : ℕ, 20000 < n → H n < ((n.divisors.card : ℕ) : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330078.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a330078_R1
