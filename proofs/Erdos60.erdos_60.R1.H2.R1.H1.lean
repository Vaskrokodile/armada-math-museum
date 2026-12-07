import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

/-!
Double-counting proof of `OMA.R_Erdos60_erdos_60_R1_H2_R1.H1`.
-/

namespace OMA.Erdos60R1H2R1H1

open Finset SimpleGraph
open scoped BigOperators

private lemma point_ineq (m : ℕ) :
    2 * m ≤ 2 * (if 0 < m then 1 else 0) + (m * m - m) := by
  rcases m with _ | _ | m
  · simp
  · simp
  · simp only [Nat.zero_lt_succ, ↓reduceIte, mul_one]
    have hsub : (m + 2) + ((m + 2) * (m + 2) - (m + 2)) = (m + 2) * (m + 2) :=
      Nat.add_sub_of_le (Nat.le_mul_self (m + 2))
    nlinarith

private lemma h1_proof : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 := by
  intro n G _
  let c : Fin n × Fin n → ℕ := fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
  let offU : Finset (Fin n × Fin n) := (univ : Finset (Fin n)).offDiag
  have hP : (∑ y : Fin n, (G.degree y * G.degree y - G.degree y)) = ∑ p ∈ offU, c p := by
    have hstep : ∀ y : Fin n,
        G.degree y * G.degree y - G.degree y =
          ∑ p ∈ offU, if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
      intro y
      rw [← G.card_neighborFinset_eq_degree y, ← Finset.offDiag_card]
      rw [← Finset.card_filter (p := fun p : Fin n × Fin n =>
        y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2)]
      congr 1
      ext p
      simp only [offU, Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_filter,
        Finset.mem_inter, mem_neighborFinset]
      constructor
      · rintro ⟨hp1, hp2, hne⟩
        exact ⟨hne, hp1.symm, hp2.symm⟩
      · rintro ⟨hne, hp1, hp2⟩
        exact ⟨hp1.symm, hp2.symm, hne⟩
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext y
    simp [mem_neighborFinset]
  have hU : ((offU.filter fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card) =
      ∑ p ∈ offU, if 0 < c p then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [c, Finset.card_pos]
  have hT : ((Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card) =
      ∑ p ∈ offU, (c p * c p - c p) := by
    have hsig : (∑ p ∈ offU, (c p * c p - c p)) =
        (offU.sigma fun p => (G.neighborFinset p.1 ∩ G.neighborFinset p.2).offDiag).card := by
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.offDiag_card]
    rw [hsig]
    refine Finset.card_bij (fun t _ => ⟨(t.1, t.2.2.1), (t.2.1, t.2.2.2)⟩) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨_, h13, _, _, h24, _, e12, e23, e34, e41⟩
      simp only [Finset.mem_sigma, offU, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_neighborFinset]
      exact ⟨h13, ⟨e12, e23.symm⟩, ⟨e41.symm, e34⟩, h24⟩
    · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
      have h13 : (a₁, c₁) = (a₂, c₂) := congrArg Sigma.fst heq
      have h24 : (b₁, d₁) = (b₂, d₂) := congrArg Sigma.snd heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h13
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h24
      rfl
    · intro x hx
      simp only [Finset.mem_sigma, offU, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_inter, mem_neighborFinset] at hx
      rcases hx with ⟨h13, ⟨e12, e32⟩, ⟨e14, e34⟩, h24⟩
      refine ⟨(x.1.1, x.2.1, x.1.2, x.2.2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨G.ne_of_adj e12, h13, G.ne_of_adj e14, G.ne_of_adj e32.symm, h24,
          G.ne_of_adj e34, e12, e32.symm, e34, e14.symm⟩
      · rfl
  dsimp only
  rw [hP, hU, hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  exact point_ineq (c p)

end OMA.Erdos60R1H2R1H1

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 :=
  OMA.Erdos60R1H2R1H1.h1_proof
