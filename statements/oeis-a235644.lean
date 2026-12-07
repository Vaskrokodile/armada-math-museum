import Mathlib

/-!
# OEIS A235644: decompositions of 12n into two twin prime pairs

Source: https://oeis.org/A235644
Credit: Sudharsan Rajendiran

A235644(n) (offset 1) is the number of decompositions of `12n` into the sum of two (not necessarily
distinct) twin prime pairs, i.e. `12n = p + (p + 2) + q + (q + 2)` with `p, p + 2, q, q + 2` prime
and `p ≤ q`. Data: 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2, 2, 2, 0, ...
The entry reports Liang's conjecture (1980s) that `(6n)^2 = p_1 + p_2 + p_3 + p_4` where
`(p_1, p_2)` and `(p_3, p_4)` are twin prime pairs. As `(6n)^2 = 12 * (3n^2)`, and the pair
`(3, 5)` can never occur in such a decomposition (it would force `q + 2 = 18n^2 - 3`, a multiple
of `3` larger than `3`), this is the statement `A235644(3n^2) ≥ 1` for all `n ≥ 1`.
(The entry also remarks that there seem to be at least 2 decompositions of `12n` for `n > 701`;
this fails, e.g. `A235644(1641) = 1`, so it is not stated.)

Formalization conventions: a decomposition is determined by its smaller lesser twin `p`, with
`q = 6n - 2 - p` and `p ≤ q` (i.e. `2p + 2 ≤ 6n`); every such `p` is below `6n`.
-/

namespace OMA.S_oeis_a235644

/-- A235644(n): the number of decompositions of `12n` into two twin prime pairs
`(p, p+2)`, `(q, q+2)` with `p ≤ q`. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (6 * n)).filter (fun p => 2 * p + 2 ≤ 6 * n ∧ p.Prime ∧ (p + 2).Prime ∧
    (6 * n - 2 - p).Prime ∧ (6 * n - p).Prime)).card

theorem main : ∀ n : ℕ, 1 ≤ n → 1 ≤ a (3 * n ^ 2) := by
  sorry

end OMA.S_oeis_a235644
