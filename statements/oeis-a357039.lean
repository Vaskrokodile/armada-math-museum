import Mathlib

/-!
# OEIS A357039: solutions of `x' = 2n` for the arithmetic derivative

Source: https://oeis.org/A357039
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of integer solutions to `x' = 2n`, where `x'` is the arithmetic derivative of
`x` (offset 1: `0, 1, 1, 1, 2, 2, 2, 3, …`; e.g. `12' = 39' = 55' = 16`, so `a(8) = 3`). The entry
states the conjecture: all terms are positive with the exception of `a(1)`.

Conventions:
* The arithmetic derivative (A003415) satisfies `0' = 1' = 0`, `p' = 1` for primes `p` and
  `(ab)' = a'b + ab'`; for `x ≥ 1` it is `x' = Σ_{p^e ∥ x} e · x / p`, which is `ad` below (and
  `ad 0 = 0`). On negative integers it is extended by `(-x)' = -(x')`, so a solution of
  `x' = 2n > 0` is a positive integer; it suffices to search among natural numbers.
* `a(n) > 0` means that `x' = 2n` has a solution.
-/

namespace OMA.S_oeis_a357039

/-- The arithmetic derivative of a natural number: `Σ_{p ∣ x} (x / p) · v_p(x)`. -/
def ad (x : ℕ) : ℕ :=
  ∑ p ∈ x.primeFactors, (x / p) * x.factorization p

/-- The conjecture stated in the entry: for every `n ≥ 2` the equation `x' = 2n` has a
solution. -/
theorem main : ∀ n : ℕ, 2 ≤ n → ∃ x : ℕ, ad x = 2 * n := by
  sorry

end OMA.S_oeis_a357039
