import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
import Mathlib

/-!
# Locating the small primes in a factor (`Erdos396.R2.H2.R2.H2.R2.H2.R1`)

The step asks for `B`, `T` and a small exceptional set `E` such that, with `n = M (t + 1) - 1`,
at the primes `B < p ≤ 2 k` dividing the falling factorial `n (n - 1) ⋯ (n - k)` there is a
carry `p ^ j ≤ 2 (n % p ^ j)` (`j ≥ 1`), and at the primes `p > 2 k` the carry condition holds on
the cofactor `(n - i) / p` of every factor `n - i` that `p` divides.

`H1` locates the prime: a prime dividing the falling factorial `n.descFactorial (k + 1)` divides
one of its factors `n - i` with `i ≤ k`.

`H2` is the step with the clause at the primes `B < p ≤ 2 k` also stated factor by factor: for
each `i ≤ k` with `p ∣ n - i` there is a carry of `n`. Both clauses of the core now quantify over
the individual factors `n - i` rather than over the product.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1

/-- A prime dividing a falling factorial divides one of its factors. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- The core with the small-prime clause stated factor by factor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hs, hb⟩ := hgood t ht htE p hp hBp
  refine ⟨fun hle hdvd => ?_, hb⟩
  obtain ⟨i, hi, hpi⟩ := h1 (M * (t + 1) - 1) k p hp hdvd
  exact hs hle i hi hpi

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1
