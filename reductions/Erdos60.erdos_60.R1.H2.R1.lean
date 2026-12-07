import OMAReductions.R_Erdos60_erdos_60_R1

/-!
Count length-two paths by their endpoints. An ordered pair with m common neighbors
contributes m paths and m(m-1) oriented four-cycles, so twice the number of
paths beyond the first is at most the number of such cycles. The formal
partition uses only graphs with exactly one more edge than the extremal number.
It leaves the range of small path redundancy, at most half the integer square
root of the order. The double count uses no extremal hypothesis.
-/

-- Reduction Erdos60.erdos_60.R1.H2.R1 of step Erdos60.erdos_60.R1.H2
-- Credit: @wesleyfei1

namespace OMA.R_Erdos60_erdos_60_R1_H2_R1

open Finset SimpleGraph
open scoped BigOperators

/-- Each repeated common neighbor accounts for two orientations of a cycle. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card
    let P := ∑ y, (G.degree y * G.degree y - G.degree y)
    let T := (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
    2 * P ≤ 2 * U + T

/-- The unresolved range at exactly one edge above the extremal number. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card
      let P := ∑ y, (G.degree y * G.degree y - G.degree y)
      let T := (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      P ≤ U + n.sqrt / 2 → n ≤ K * T ^ 2

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_R1.H2 := by
  classical
  intro count residual
  obtain ⟨K, N, hK, hres⟩ := residual
  refine ⟨K, N, hK, ?_⟩
  intro n hn G inst he
  obtain ⟨s, hsub, hs⟩ := Finset.exists_subset_card_eq
    (show extremalNumber n (cycleGraph 4) + 1 ≤ G.edgeFinset.card by omega)
  let J : SimpleGraph (Fin n) := fromEdgeSet (s : Set (Sym2 (Fin n)))
  let : DecidableRel J.Adj := Classical.decRel _
  have hcard (I : Fintype J.edgeSet) : @edgeFinset _ J I = s := by
    ext e
    simp only [J, mem_edgeFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe,
      Sym2.mem_diagSet]
    exact ⟨And.left, fun h => ⟨h, G.not_isDiag_of_mem_edgeFinset (hsub h)⟩⟩
  have hJG : J ≤ G := by
    apply edgeFinset_subset_edgeFinset.mp
    simpa only [hcard] using hsub
  let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
    (J.neighborFinset p.1 ∩ J.neighborFinset p.2).Nonempty).card
  let P := ∑ y, (J.degree y * J.degree y - J.degree y)
  let T (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj] :=
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      Q.Adj t.1 t.2.1 ∧ Q.Adj t.2.1 t.2.2.1 ∧
      Q.Adj t.2.2.1 t.2.2.2 ∧ Q.Adj t.2.2.2 t.1).card
  have hmono : T J ≤ T G := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨hm, h₁, h₂, h₃, h₄, h₅, h₆, e₁, e₂, e₃, e₄⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr
      ⟨hm, h₁, h₂, h₃, h₄, h₅, h₆, hJG e₁, hJG e₂, hJG e₃, hJG e₄⟩
  have hJ : n ≤ K * T J ^ 2 := by
    by_cases hsmall : P ≤ U + n.sqrt / 2
    · apply hres n hn J ?_ hsmall
      simpa only [hcard] using hs
    · have hcount : 2 * P ≤ 2 * U + T J := count n J
      have hsqrt : n.sqrt + 1 ≤ T J := by omega
      have hpow := Nat.pow_le_pow_left hsqrt 2
      exact ((Nat.lt_succ_sqrt' n).le.trans hpow).trans (Nat.le_mul_of_pos_left _ hK)
  exact hJ.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hmono 2))

end OMA.R_Erdos60_erdos_60_R1_H2_R1
