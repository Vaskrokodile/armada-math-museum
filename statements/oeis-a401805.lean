import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A401805: exceptions with the smaller twin prime as anchor

Source: https://oeis.org/A401805
Conjecture: Serhat Güven.

The entry conjectures that its twelve listed primes exhaust the exceptions.
For a prime p congruent to 1 modulo 6, a representation uses a positive
k and the smaller prime q of a twin pair, with p = k*(k+1) + q.
Any such k is at most sqrt(p). A value k*(k+1) exceeding p makes the
natural difference zero, which fails the primality test.
-/

namespace OMA.S_oeis_a401805

def HasRepresentation (p : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 p.sqrt,
    let q := p - k * (k + 1)
    q.Prime ∧ (q + 2).Prime

def IsException (p : ℕ) : Prop :=
  p.Prime ∧ p % 6 = 1 ∧ ¬ HasRepresentation p

theorem main :
    {p : ℕ | IsException p} =
      ({739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807} :
        Set ℕ) := by
  sorry

end OMA.S_oeis_a401805
