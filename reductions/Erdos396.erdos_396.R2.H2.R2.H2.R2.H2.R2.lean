import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
import Mathlib

/-!
# Divisibility of a shifted factor is a last-digit condition (`Erdos396.R2.H2.R2.H2.R2.H2.R2`)

The step asks for `B`, `T` and a small exceptional set `E` such that, with `n = M (t + 1) - 1`,
at the primes `B < p ≤ 2 k` dividing the falling factorial `n (n - 1) ⋯ (n - k)` there is a
carry `p ^ j ≤ 2 (n % p ^ j)` (`j ≥ 1`), and at the primes `p > 2 k` the carry condition holds on
the cofactor `(n - i) / p` of every factor `n - i` that `p` divides.

When `i < p` and `i ≤ n`, the divisibility `p ∣ n - i` forces the last base-`p` digit of `n` to
be `i`: `n % p = i`. This is `H1`. (In the large-prime clause `i ≤ k < 2 k < p`, and
`n ≥ M - 1 > k ≥ i`.)

`H2` is the step with the hypothesis `p ∣ n - i` of the large-prime clause replaced by
`n % p = i`: that clause is now indexed by the residue of `n` modulo `p`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2

/-- If `p ∣ n - i` with `i < p` and `i ≤ n`, then the last base-`p` digit of `n` is `i`. -/
def H1 : Prop :=
  ∀ n p i : ℕ, i < p → i ≤ n → p ∣ n - i → n % p = i

/-- The core with the large-prime clause indexed by the residue `n % p`. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, E, hE, hcard, hgood⟩ := h M hM hsmooth
  refine ⟨T, E, hE, hcard, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hs, hb⟩ := hgood t ht htE p hp hBp
  refine ⟨hs, fun hkp i hi hdvd => ?_⟩
  have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
  exact hb hkp i hi (h1 (M * (t + 1) - 1) p i (by omega) (by omega) hdvd)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2
