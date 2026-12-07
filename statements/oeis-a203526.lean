import Mathlib

/-!
# OEIS A203526: v(n)/A000178(n) with v = A203524 (odd primes)

Source: https://oeis.org/A203526
Credit: Sudharsan Rajendiran

A203526(n) (offset 1) is `v(n)/A000178(n)`, where `v = A203524` is
`v(n) = Product_{1 <= i < j <= n} (f(i) + f(j))` with `f(j) = prime(j+1)` (so `f = 3, 5, 7, 11, ...`), and the superfactorial in the entry's
program is `0! * 1! * ... * (n-1)!`. The entry (Clark Kimberling) conjectures that every term is an
integer; we state that `0! * 1! * ... * (n-1)!` divides `v(n)` for every `n ≥ 1`.

Conventions: the indexing follows the entry's Mathematica program, where the divisor is
`d[n] = Product[(i - 1)!, {i, 1, n}]` and `v[n] = Product[Product[f[k] + f[j], {j, 1, k - 1}], {k, 2, n}]`
(both empty products equal `1` for `n = 1`); the listed data are reproduced by these
definitions. In the standard offset-0 indexing of A000178 this divisor is A000178(n-1). `Nat.nth Nat.Prime` is 0-indexed, so `prime(j+1) = Nat.nth Nat.Prime j`.
-/

namespace OMA.S_oeis_a203526

/-- The base sequence: `f(j) = prime(j+1)` (so `f = 3, 5, 7, 11, ...`). -/
noncomputable def f (j : ℕ) : ℕ := Nat.nth Nat.Prime j

/-- A203524(n) = Product_{1 <= j < k <= n} (f(k) + f(j)). -/
noncomputable def v (n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Ico 1 k, (f k + f j)

/-- The superfactorial `0! * 1! * ... * (n-1)!` used in the entry. -/
def d (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.factorial i

theorem main : ∀ n : ℕ, 1 ≤ n → d n ∣ v n := by
  sorry

end OMA.S_oeis_a203526
