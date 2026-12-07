import Mathlib

/-!
# A356810: the root of x^(x^(((log(x))^(x-1) - 1)/(log(x) - 1))) = x+1

Source: https://oeis.org/A356810

Name (from the entry): Decimal expansion of the unique root of the equation
x^(x^(((log(x))^(x-1) - 1)/(log(x) - 1))) = x+1 for x in the interval [1,2].
The constant is 1.8441629749016...

Conjecture (comment section of the entry, Aug 2022): There are no other real solutions.

Formalization notes.
* log is the natural logarithm (as in the PARI program of the entry, solve(x=3/2, 2, ...)).
* The left-hand side is a real number exactly when x >= 1 and x is not e: for x <= 0 the
  power x^(...) and log(x) are not defined; for 0 < x < 1 we have log(x) < 0, and
  (log(x))^(x-1) is a negative number raised to the non-integer power x - 1 (since
  -1 < x - 1 < 0), which is not real; for x = e the denominator log(x) - 1 vanishes. For
  x >= 1, x is not e, every power has a positive base or (at x = 1) the base 0 with exponent
  0, so it is the real power `Real.rpow` (with 0 ^ 0 = 1).
* The conjecture, together with the existence of the root in [1,2] asserted by the name, is
  stated as: there is exactly one real x with x >= 1 and x is not e solving the equation.
-/

namespace OMA.S_oeis_a356810

/-- The left-hand side x^(x^(((log x)^(x-1) - 1)/(log x - 1))). -/
noncomputable def lhs (x : ℝ) : ℝ :=
  x ^ (x ^ ((Real.log x ^ (x - 1) - 1) / (Real.log x - 1)))

/-- The equation has exactly one real solution (in its real domain x >= 1, x not e). -/
theorem main : ∃! x : ℝ, 1 ≤ x ∧ x ≠ Real.exp 1 ∧ lhs x = x + 1 := by
  sorry

end OMA.S_oeis_a356810
