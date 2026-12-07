import OMAReductions.R_Erdos396_erdos_396_R2
import Mathlib

/-!
# Kummer Remainder-Threshold & Complementary Bad-Set Reduction for Erdős 396 (`R2.H2.R2`)

We reduce `OMA.R_Erdos396_erdos_396_R2.H2` into:
1. `H1` (Kummer prime-power remainder criterion): if `1 ≤ j` and `p ^ j ≤ 2 * (n % p ^ j)`
   for a prime `p`, then `p ∣ n.centralBinom`.
2. `H2` (Complementary exceptional-set sieve bound): for every `k`, there exists `B > k` (`2 ≤ B`)
   such that for every `B`-smooth `M > k + 1`, the exceptional set `E ⊆ range T` of parameters
   failing the Kummer remainder condition at some large prime divisor `p > B` has cardinality
   strictly below `T - (k + 1) * (T / B + Nat.sqrt (M * T) + 1)`.
-/

-- Credit: @DPS0340

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2

open Finset

/-- Kummer prime-power remainder criterion for central binomial divisibility. -/
def H1 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (n % p ^ j) → p ∣ n.centralBinom

/-- Complementary exceptional-set upper bound for uncarried large prime divisors. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * ((M * (t + 1) - 1) % p ^ j)

lemma card_sdiff_range_gt {T m : ℕ} {E : Finset ℕ}
    (hE : E ⊆ range T) (hbound : E.card + m < T) :
    m < (range T \ E).card := by
  have hsum := Finset.card_sdiff_add_card_eq_card hE
  rw [Finset.card_range] at hsum
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, h2B, hkB, hBM⟩ := h2 k
  refine ⟨B, h2B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hgood⟩ := hBM M hkM hsmooth
  refine ⟨T, range T \ E, Finset.sdiff_subset, card_sdiff_range_gt hET hEcard, ?_⟩
  intro t ht p hp hBp
  dsimp only
  intro hdvd
  rw [Finset.mem_sdiff, Finset.mem_range] at ht
  obtain ⟨j, hj1, hjrem⟩ := hgood t ht.1 ht.2 p hp hBp hdvd
  exact h1 (M * (t + 1) - 1) p j hp hj1 hjrem

end OMA.R_Erdos396_erdos_396_R2_H2_R2
