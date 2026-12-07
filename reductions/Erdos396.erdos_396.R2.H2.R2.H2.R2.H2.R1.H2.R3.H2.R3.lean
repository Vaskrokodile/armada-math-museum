import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
Good-set duality and Kummer high-digit criterion eliminating centralBinom for Erdos396 [44].R3.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

open Finset

def H1 : Prop :=
  ∀ T C : ℕ, ∀ G : Finset ℕ, G ⊆ Finset.range T → C < G.card →
    ∃ E : Finset ℕ, E ⊆ Finset.range T ∧ E.card + C < T ∧ ∀ t < T, t ∉ E → t ∈ G

def H2 : Prop :=
  ∀ p m j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (m % p ^ j) → p ∣ m.centralBinom

def H3 : Prop :=
  ∀ p m r : ℕ, p.Prime → p ≤ 2 * ((m / p ^ r) % p) → p ^ (r + 1) ≤ 2 * (m % p ^ (r + 1))

def H4 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ G : Finset ℕ, G ⊆ Finset.range T ∧
      (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card ∧
      ∀ t ∈ G, ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        p ∣ M * (t + 1) - 1 - i →
        ∃ r : ℕ, p ≤ 2 * (((M * (t + 1) - 1 - i) / p / p ^ r) % p)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 h3 h4 k
  obtain ⟨B, hBk, hM⟩ := h4 k
  refine ⟨B, by omega, by omega, fun M hkM hMs => ?_⟩
  obtain ⟨T, G, hG, hcard, hgood⟩ := hM M hkM hMs
  obtain ⟨E, hE, hEcard, hEmem⟩ := h1 T ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) G hG hcard
  refine ⟨T, E, hE, hEcard, fun t ht htE p hp hBp => ?_⟩
  refine ⟨fun hp2k => by omega, fun _ i hi hdvd => ?_⟩
  obtain ⟨r, hr⟩ := hgood t (hEmem t ht htE) p hp hBp i hi hdvd
  exact h2 p ((M * (t + 1) - 1 - i) / p) (r + 1) hp (by omega) (h3 p _ r hp hr)

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3
