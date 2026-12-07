import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R2 of Erdos396.erdos_396.R2.H2.R2.H2
-- Credit: @Salofe

/-!
# Erdős 396, remainder form: large primes read off the cofactor

The target asks, for primes `p > B` dividing the falling factorial `n (n-1) ... (n-k)` with
`n = M (t+1) - 1`, for a carry in base `p`: some `j ≥ 1` with `p ^ j ≤ 2 * (n % p ^ j)`.

Let `p > 2k` be such a prime. It divides some factor `n - i` with `i ≤ k`, so the last base-`p`
digit of `n` is `i < p / 2`. That digit never carries, and the higher digits of `n` are exactly
the digits of the cofactor `(n - i) / p`. So the carry condition becomes a condition on the
cofactor alone.

* `H1` (a lemma on base-`p` digits, proved): for `p > 1`, `2 i < p`, `i ≤ n` and `p ∣ n - i`,
  some `j ≥ 1` has `p ^ j ≤ 2 * (n % p ^ j)` iff some `j ≥ 1` has
  `p ^ j ≤ 2 * (((n - i) / p) % p ^ j)`.
* `H2` (the open core, an equivalent form): the target with, at the primes `p > 2k`, the
  condition stated on the cofactor `(n - i) / p` of every factor `n - i` that `p` divides, and
  at the primes `B < p ≤ 2k` the original condition. Given `H1` the two statements are
  equivalent, so `H2` is not stronger than the target. Whether such `B`, `T`, `E` exist for every
  `k` is open: it is the arithmetic core of Erdős 396.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2

/-- A carry of `n + n` in base `p` is a carry of the cofactor when the last digit is small. -/
def H1 : Prop :=
  ∀ p i n : ℕ, 1 < p → 2 * i < p → i ≤ n → p ∣ n - i →
    ((∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j)) ↔
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((n - i) / p) % p ^ j))

/-- The open half with the condition at the primes `p > 2k` stated on the cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 →
    OMA.R_Erdos396_erdos_396_R2_H2_R2.H2 := by
  intro hdig hcore k
  obtain ⟨B, hB2, hkB, hall⟩ := hcore k
  refine ⟨B, hB2, hkB, fun M hkM hsm => ?_⟩
  obtain ⟨T, E, hET, hEc, hgood⟩ := hall M hkM hsm
  refine ⟨T, E, hET, hEc, fun t htT htE p hp hBp hdvd => ?_⟩
  obtain ⟨hsmallp, hbigp⟩ := hgood t htT htE p hp hBp
  rcases le_or_gt p (2 * k) with hle | hgt
  · exact hsmallp hle hdvd
  · have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    rw [Nat.descFactorial_eq_prod_range] at hdvd
    obtain ⟨i, hir, hpi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
    exact (hdig p i (M * (t + 1) - 1) hp.one_lt (by omega) (by omega) hpi).mpr
      (hbigp hgt i hik hpi)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2
