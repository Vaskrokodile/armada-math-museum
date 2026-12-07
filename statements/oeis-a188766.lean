import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

/-!
# A188766: Numbers n such that the number of decompositions of 2n into sum of two primes (counting 1 as a prime) is 1 or a composite.

Source: https://oeis.org/A188766
Credit: @stoyanov-x

The source counts unordered decompositions.  We take the smaller summand `p` in
`0 <= p <= n`, and count it when both `p` and `2n - p` are prime or equal to one.
-/

namespace OMA.S_oeis_a188766

/-- A summand is allowed to be a prime, with `1` counted as prime as in the source. -/
def PrimeOrOne (m : ℕ) : Prop :=
  m = 1 ∨ m.Prime

/-- Number of unordered decompositions `2n = p + q`, with `p <= q` and both
summands prime or one. -/
noncomputable def goldbachCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun p =>
    PrimeOrOne p ∧ PrimeOrOne (2 * n - p)).card

/-- A natural number is composite in the usual sense. -/
def IsComposite (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime

/-- The OEIS sequence: positive `n` for which the allowed decomposition count
is exactly one or composite. -/
def InSeq (n : ℕ) : Prop :=
  1 ≤ n ∧ (goldbachCount n = 1 ∨ IsComposite (goldbachCount n))

/-- A188766: the terms are exactly the positive indices whose prime-or-one
decomposition count is one or composite. -/
theorem main : ∀ n : ℕ,
    InSeq n ↔ 1 ≤ n ∧ goldbachCount n ≠ 0 ∧ ¬ (goldbachCount n).Prime := by
  sorry

end OMA.S_oeis_a188766

