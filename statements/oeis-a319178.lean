import Mathlib

/-!
# A319178: a(n) is the number of decompositions of 2n into an unordered sum of two odd primes p
and q such that at least one number among p-6 and q-6 is also prime, and both p and q are
greater than 3

Source: https://oeis.org/A319178
Credit: @trnorga

The OEIS entry conjectures (quote): It is conjectured that a(n) > 0 for n >= 8 (Conjecture 1). `main`
states exactly that (the entry notes that this conjecture implies Goldbach's conjecture).

Counting convention. An unordered decomposition of `2*n` is a pair `(p, q)` with `p <= q` and
`p + q = 2*n`; it is counted when `p` and `q` are prime, both exceed `3`, and `p - 6` or `q - 6`
is prime. Since `p <= q` forces `p <= n`, the count runs over the smaller member `p` in
`5, ..., n`, so each unordered pair is counted once. This reproduces the entry's own program
(the Mathematica code counts primes `p <= 2n - p` with `2n - p` prime and `p - 6` or
`(2n - p) - 6` prime) and its data: a(1..20) = 0,0,0,0,0,0,0,1,2,1,2,3,2,2,3,1,3,3,1,2, and
a(8) = 1 from 16 = 5 + 11 with 11 - 6 = 5 prime, a(18) = 3 from 36 = 7 + 29 = 13 + 23 = 17 + 19.
-/

namespace OMA.S_oeis_a319178

/-- `(p, 2*n - p)` is one of the decompositions counted by OEIS A319178: `p` and `2*n - p` are
odd primes greater than `3`, and `p - 6` or `2*n - p - 6` is prime. -/
def IsCounted (n p : ℕ) : Prop :=
  p.Prime ∧ 3 < p ∧ (2 * n - p).Prime ∧ 3 < 2 * n - p ∧
    ((p - 6).Prime ∨ (2 * n - p - 6).Prime)

/-- `a n`, OEIS A319178: the number of unordered decompositions of `2*n` into two odd primes
`p <= q`, both greater than `3`, such that at least one of `p - 6`, `q - 6` is prime. -/
noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 5 n).filter (fun p => IsCounted n p)).card

/-- Conjecture 1 of OEIS A319178: `a n > 0` for every `n >= 8`. -/
theorem main : ∀ n : ℕ, 8 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a319178
