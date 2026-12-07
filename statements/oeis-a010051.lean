import Mathlib

/-!
# OEIS A010051: Characteristic function of primes

Source: https://oeis.org/A010051
Credit: Sudharsan Rajendiran

A010051(n) (offset 1) is 1 if n is prime and 0 otherwise. Gary Detlefs observed (Sep 12 2010)
that it appears that a(n) = (H(n) * H(n + 1)) mod n, where H(n) = n! * Sum_{k=1..n} 1/k = A000254(n)
(unsigned Stirling numbers of the first kind s(n+1, 2)). We state this for all n ≥ 1.

Conventions: H(n) is computed in ℕ as Sum_{k=1..n} n!/k (each division is exact since k ∣ n!);
the sequence term is `if n.Prime then 1 else 0`.
-/

namespace OMA.S_oeis_a010051

/-- A010051(n): 1 if n is prime, else 0. -/
def a (n : ℕ) : ℕ := if n.Prime then 1 else 0

/-- A000254(n) = n! * H_n = Sum_{k=1..n} n!/k. -/
def H (n : ℕ) : ℕ := ∑ k ∈ Finset.Icc 1 n, Nat.factorial n / k

theorem main : ∀ n : ℕ, 1 ≤ n → a n = (H n * H (n + 1)) % n := by
  sorry

end OMA.S_oeis_a010051
