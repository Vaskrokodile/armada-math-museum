import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2

-- Reduction Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1
-- Strengthens the cutoff choice from k < B to 2 * k ≤ B (with 2 ≤ B), which vacuously
-- eliminates the entire p ≤ 2 * k conjunct for all primes p > B.
-- Decouples the remaining 2 * k < p cofactor-carry target into:
-- (1) H1: smooth-survivor lower bound > 2 * (k + 1) * (T / B + sqrt(M * T) + 1) on range T;
-- (2) H2: cofactor-carry failure bound ≤ S.card / 2 on the full smooth set S ⊆ range T.

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ 2 * k ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) <
        ((Finset.range T).filter (fun t =>
          ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
            (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card

def H2 : Prop :=
  ∀ k B : ℕ, 2 ≤ B → 2 * k ≤ B → ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ T : ℕ,
      let S := (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
          (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
      2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < S.card →
      (S.filter (fun t => ¬ ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
        (M * (t + 1) - 1) % p = i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))).card ≤ S.card / 2

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hB2k, hH1⟩ := h1 k
  refine ⟨B, hB2, by omega, ?_⟩
  intro M hMk hMsmooth
  obtain ⟨T, hScard⟩ := hH1 M hMk hMsmooth
  let S := (Finset.range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
      (M * (t + 1) - 1) % p = i → p ^ 2 ≤ 2 * (M * (t + 1) - 1))
  let Carry : ℕ → Prop := fun t =>
    ∀ p : ℕ, p.Prime → B < p → ∀ i : ℕ, i ≤ k →
      (M * (t + 1) - 1) % p = i →
        ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j)
  have hBad : (S.filter (fun t => ¬ Carry t)).card ≤ S.card / 2 :=
    h2 k B hB2 hB2k M hMk hMsmooth T hScard
  let G := S.filter Carry
  have hpart : G.card + (S.filter (fun t => ¬ Carry t)).card = S.card := by
    have hdisj : Disjoint G (S.filter (fun t => ¬ Carry t)) := by
      apply Finset.disjoint_left.mpr
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    have hunion : G ∪ S.filter (fun t => ¬ Carry t) = S := by
      ext x
      simp only [G, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hS_le_2G : S.card ≤ 2 * G.card := by omega
  have hGgt : (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < G.card := by
    have h1' : 2 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1)) < 2 * G.card := by
      calc 2 * ((k + 1) * (T / B + Nat.sqrt (M * T) + 1))
          = 2 * (k + 1) * (T / B + Nat.sqrt (M * T) + 1) := by ring
        _ < S.card := hScard
        _ ≤ 2 * G.card := hS_le_2G
    omega
  let E := (Finset.range T) \ G
  have hGsub : G ⊆ Finset.range T := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hEG : E.card + G.card = T := by
    dsimp only [E]
    rw [Finset.card_sdiff_of_subset hGsub, Finset.card_range]
    have hle : G.card ≤ T := by simpa [Finset.card_range] using Finset.card_le_card hGsub
    omega
  refine ⟨T, E, Finset.sdiff_subset, by omega, ?_⟩
  intro t htT htE p hp hBp
  have htG : t ∈ G := by
    by_contra hnotG
    exact htE (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr htT, hnotG⟩)
  have htCarry : Carry t := (Finset.mem_filter.mp htG).2
  constructor
  · intro hp2k _
    omega
  · intro _ i hik hmod
    exact htCarry p hp hBp i hik hmod

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1
