import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
import Mathlib

/-!
Cofactor quotient normalization, high-digit carry lifting, and survival-fraction duality for Erdos396 [62].R2.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n p i : ℕ, n % p = i → (n - i) / p = n / p

def H2 : Prop :=
  ∀ p c r : ℕ, p.Prime → p ≤ 2 * ((c / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (c % p ^ (r + 1))

def H3 : Prop :=
  ∀ A B : Finset ℕ, A ⊆ B → B.card ≤ 2 * (B \ A).card → A.card ≤ B.card / 2

def H4 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      S.card ≤ 2 * (S.filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i →
          ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p / p ^ r) % p))).card

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 k B hB2 hB2k M hkM hMs T
  dsimp only
  intro hScard
  let S := (Finset.range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
      (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
  let A := S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
    (M * (t + 1) - 1) % p = i →
      ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))
  let G := S.filter (fun t => ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
    (M * (t + 1) - 1) % p = i →
      ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1) / p / p ^ r) % p))
  have h4' := h4 k B hB2 hB2k M hkM hMs T
  dsimp only at h4'
  have hGcard : S.card ≤ 2 * G.card := h4' hScard
  have hGsub : G ⊆ S \ A := by
    intro t ht
    obtain ⟨htS, hdig⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_sdiff.mpr ⟨htS, ?_⟩
    intro htA
    apply (Finset.mem_filter.mp htA).2
    intro p hp hBp i hi hmod
    obtain ⟨r, hr⟩ := hdig p hp hBp i hi hmod
    refine ⟨r + 1, by omega, ?_⟩
    rw [h1 (M * (t + 1) - 1) p i hmod]
    exact h2 p ((M * (t + 1) - 1) / p) r hp hr
  exact h3 A S (Finset.filter_subset _ _) (hGcard.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card hGsub)))

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R2
