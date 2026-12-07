import Mathlib

/-!
# OEIS A224480: bound on the least prime q making x^n + p_1 x^(n-1) + ... + p_n irreducible mod q

Source: https://oeis.org/A224480

Credit: @max-otc

Claim: for every n ≥ 1, some prime q ≤ (n+4)*(n+5)+1 makes x^n + sum_{k=1}^n p_k x^(n-k) irreducible modulo q, where p_k is the k-th prime. This is the same as a(n) ≤ (n+4)*(n+5)+1.
Conventions: offset 1, and p_1 = 2 (given by Nat.nth Nat.Prime 0). The polynomial is built over ℤ and reduced mod q.
The statement is phrased as existence of such a prime q, so it also asserts that the set of such primes is nonempty.
-/

namespace OMA.S_oeis_a224480

open Polynomial

/-- The integer polynomial x^n + sum_{k=1}^n p_k x^(n-k), with p_k the k-th prime. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  X ^ n + ∑ k ∈ Finset.Icc 1 n, C ((Nat.nth Nat.Prime (k - 1) : ℕ) : ℤ) * X ^ (n - k)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, q.Prime ∧ q ≤ (n + 4) * (n + 5) + 1 ∧
    Irreducible ((P n).map (Int.castRingHom (ZMod q))) := by
  sorry

end OMA.S_oeis_a224480
