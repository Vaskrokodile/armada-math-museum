import OMAStatements.S_oeis_a029766
import Mathlib

namespace OeisA029766Disproof

open OMA.S_oeis_a029766

private def edgeBool (es : List (Fin 8 × Fin 8)) (u v : Fin 8) : Bool :=
  (u != v) && es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private lemma edgeBool_symm (es : List (Fin 8 × Fin 8)) (u v : Fin 8) :
    edgeBool es u v = edgeBool es v u := by
  have hb : (u != v) = (v != u) := by revert u v; decide
  have ha : es.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u)) =
      es.any (fun p => (p.1 == v && p.2 == u) || (p.1 == u && p.2 == v)) := by
    induction es with
    | nil => rfl
    | cons p l ih =>
      simp only [List.any_cons, ih]
      congr 1
      rcases p with ⟨a, b⟩
      exact Bool.or_comm _ _
  simp only [edgeBool, hb, ha]

private lemma edgeBool_loopless (es : List (Fin 8 × Fin 8)) (u : Fin 8) :
    edgeBool es u u = false := by
  simp [edgeBool]

private def mkG (es : List (Fin 8 × Fin 8)) : SimpleGraph (Fin 8) where
  Adj u v := edgeBool es u v = true
  symm := ⟨fun u v h => by rw [edgeBool_symm]; exact h⟩
  loopless := ⟨fun u h => by rw [edgeBool_loopless] at h; exact Bool.false_ne_true h⟩

private instance (es : List (Fin 8 × Fin 8)) : DecidableRel (mkG es).Adj :=
  fun u v => inferInstanceAs (Decidable (edgeBool es u v = true))

private def es0 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,7)]
private def es1 : List (Fin 8 × Fin 8) := [(1,0),(0,2),(2,3),(3,4),(4,5),(5,6),(6,7)]
private def es2 : List (Fin 8 × Fin 8) := [(0,1),(1,2),(1,3),(3,4),(3,5),(5,6),(6,7)]
private def es3 : List (Fin 8 × Fin 8) := [(1,0),(0,2),(2,3),(3,4),(3,5),(5,6),(6,7)]
private def es4 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(2,3),(0,4),(4,5),(4,6),(6,7)]
private def es5 : List (Fin 8 × Fin 8) := [(0,1),(0,2),(1,3),(1,4),(4,5),(4,6),(5,7)]

private def par0 : Fin 8 → Fin 8 := ![0, 0, 1, 2, 3, 4, 5, 6]
private def par1 : Fin 8 → Fin 8 := ![0, 0, 0, 2, 3, 4, 5, 6]
private def par2 : Fin 8 → Fin 8 := ![0, 0, 1, 1, 3, 3, 5, 6]
private def par3 : Fin 8 → Fin 8 := ![0, 0, 0, 2, 3, 3, 5, 6]
private def par4 : Fin 8 → Fin 8 := ![0, 0, 0, 2, 0, 4, 4, 6]
private def par5 : Fin 8 → Fin 8 := ![0, 0, 0, 1, 1, 4, 4, 5]

private def baseEdges : Fin 6 → List (Fin 8 × Fin 8)
  | 0 => es0
  | 1 => es1
  | 2 => es2
  | 3 => es3
  | 4 => es4
  | 5 => es5

private def baseG (k : Fin 6) : SimpleGraph (Fin 8) := mkG (baseEdges k)

private instance (k : Fin 6) : DecidableRel (baseG k).Adj :=
  inferInstanceAs (DecidableRel (mkG (baseEdges k)).Adj)

private lemma reach_iter (G : SimpleGraph (Fin 8)) (par : Fin 8 → Fin 8)
    (h0 : par 0 = 0) (hstep : ∀ v, v = 0 ∨ G.Adj v (par v)) :
    ∀ n v, G.Reachable v (par^[n] v)
  | 0, v => SimpleGraph.Reachable.refl v
  | n + 1, v => by
    have ih := reach_iter G par h0 hstep n v
    rw [Function.iterate_succ_apply']
    rcases hstep (par^[n] v) with hw | hadj
    · rwa [hw, h0, ← hw]
    · exact ih.trans hadj.reachable

private lemma isTree_of_par (G : SimpleGraph (Fin 8)) [DecidableRel G.Adj]
    (par : Fin 8 → Fin 8) (h0 : par 0 = 0)
    (hstep : ∀ v, v = 0 ∨ G.Adj v (par v)) (h7 : ∀ v, par^[7] v = 0)
    (hcard : G.edgeFinset.card = 7) : G.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => ?_⟩, ?_⟩
  · have hu : G.Reachable u 0 := by simpa [h7 u] using reach_iter G par h0 hstep 7 u
    have hv : G.Reachable v 0 := by simpa [h7 v] using reach_iter G par h0 hstep 7 v
    exact hu.trans hv.symm
  · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, hcard, Nat.card_eq_fintype_card,
      Fintype.card_fin]

private lemma fin6_cases (k : Fin 6) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by
  fin_cases k <;> simp

private lemma fin8_cases (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  fin_cases x <;> simp

private lemma baseG_isTree (k : Fin 6) : (baseG k).IsTree := by
  rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl
  · exact isTree_of_par (baseG 0) par0 (by decide) (by decide) (by decide) (by decide)
  · exact isTree_of_par (baseG 1) par1 (by decide) (by decide) (by decide) (by decide)
  · exact isTree_of_par (baseG 2) par2 (by decide) (by decide) (by decide) (by decide)
  · exact isTree_of_par (baseG 3) par3 (by decide) (by decide) (by decide) (by decide)
  · exact isTree_of_par (baseG 4) par4 (by decide) (by decide) (by decide) (by decide)
  · exact isTree_of_par (baseG 5) par5 (by decide) (by decide) (by decide) (by decide)

private lemma baseG_deg_le : ∀ (k : Fin 6) (v : Fin 8), (baseG k).degree v ≤ 3 := by
  decide

private def permIso (G : SimpleGraph (Fin 8)) (σ : Equiv.Perm (Fin 8)) :
    G.comap σ.symm ≃g G where
  toEquiv := σ.symm
  map_rel_iff' := Iff.rfl

private def embedFn (p : Fin 6 × Equiv.Perm (Fin 8)) : UnaryBinary 8 :=
  ⟨((baseG p.1).comap p.2.symm, p.2 0), by
    refine ⟨?_, ?_⟩
    · exact ((permIso (baseG p.1) p.2).isTree_iff).mpr (baseG_isTree p.1)
    · intro v
      rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
      rw [← (permIso (baseG p.1) p.2).degree_eq v]
      exact baseG_deg_le p.1 (p.2.symm v)⟩

private lemma deg3_count_eq {G₁ G₂ : SimpleGraph (Fin 8)} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : G₁ ≃g G₂) :
    (Finset.univ.filter (fun v => G₁.degree v = 3)).card =
      (Finset.univ.filter (fun v => G₂.degree v = 3)).card := by
  refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rw [e.degree_eq v, hv]
  · intro a _ b _ h
    exact e.injective h
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← e.degree_eq (e.symm w), e.apply_symm_apply w, hw]

private lemma aut_baseG_0 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 0).Adj x y ↔ (baseG 0).Adj (τ x) (τ y)) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 1 2).mp (by decide); rw [h1] at ha
    have hn : τ 2 ≠ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h3 : τ 3 = 3 := by
    have ha := (hadj 2 3).mp (by decide); rw [h2] at ha
    have hn : τ 3 ≠ 1 := by rw [← h1]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h4 : τ 4 = 4 := by
    have ha := (hadj 3 4).mp (by decide); rw [h3] at ha
    have hn : τ 4 ≠ 2 := by rw [← h2]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h5 : τ 5 = 5 := by
    have ha := (hadj 4 5).mp (by decide); rw [h4] at ha
    have hn : τ 5 ≠ 3 := by rw [← h3]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h6 : τ 6 = 6 := by
    have ha := (hadj 5 6).mp (by decide); rw [h5] at ha
    have hn : τ 6 ≠ 4 := by rw [← h4]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h7 : τ 7 = 7 := by
    have ha := (hadj 6 7).mp (by decide); rw [h6] at ha
    have hn : τ 7 ≠ 5 := by rw [← h5]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma aut_baseG_1 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 1).Adj x y ↔ (baseG 1).Adj (τ x) (τ y))
    (hdeg : ∀ x, (baseG 1).degree (τ x) = (baseG 1).degree x) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    have hd := hdeg 1
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 0 2).mp (by decide); rw [h0] at ha
    have hd := hdeg 2
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h3 : τ 3 = 3 := by
    have ha := (hadj 2 3).mp (by decide); rw [h2] at ha
    have hn : τ 3 ≠ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h4 : τ 4 = 4 := by
    have ha := (hadj 3 4).mp (by decide); rw [h3] at ha
    have hn : τ 4 ≠ 2 := by rw [← h2]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h5 : τ 5 = 5 := by
    have ha := (hadj 4 5).mp (by decide); rw [h4] at ha
    have hn : τ 5 ≠ 3 := by rw [← h3]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h6 : τ 6 = 6 := by
    have ha := (hadj 5 6).mp (by decide); rw [h5] at ha
    have hn : τ 6 ≠ 4 := by rw [← h4]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h7 : τ 7 = 7 := by
    have ha := (hadj 6 7).mp (by decide); rw [h6] at ha
    have hn : τ 7 ≠ 5 := by rw [← h5]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma aut_baseG_2 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 2).Adj x y ↔ (baseG 2).Adj (τ x) (τ y))
    (hdeg : ∀ x, (baseG 2).degree (τ x) = (baseG 2).degree x) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 1 2).mp (by decide); rw [h1] at ha
    have hd := hdeg 2
    have hn : τ 2 ≠ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide)) | exact absurd h hn
  have h3 : τ 3 = 3 := by
    have ha := (hadj 1 3).mp (by decide); rw [h1] at ha
    have hd := hdeg 3
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h4 : τ 4 = 4 := by
    have ha := (hadj 3 4).mp (by decide); rw [h3] at ha
    have hd := hdeg 4
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h5 : τ 5 = 5 := by
    have ha := (hadj 3 5).mp (by decide); rw [h3] at ha
    have hd := hdeg 5
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h6 : τ 6 = 6 := by
    have ha := (hadj 5 6).mp (by decide); rw [h5] at ha
    have hn : τ 6 ≠ 3 := by rw [← h3]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h7 : τ 7 = 7 := by
    have ha := (hadj 6 7).mp (by decide); rw [h6] at ha
    have hn : τ 7 ≠ 5 := by rw [← h5]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma aut_baseG_3 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 3).Adj x y ↔ (baseG 3).Adj (τ x) (τ y))
    (hdeg : ∀ x, (baseG 3).degree (τ x) = (baseG 3).degree x) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    have hd := hdeg 1
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 0 2).mp (by decide); rw [h0] at ha
    have hd := hdeg 2
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h3 : τ 3 = 3 := by
    have ha := (hadj 2 3).mp (by decide); rw [h2] at ha
    have hn : τ 3 ≠ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h4 : τ 4 = 4 := by
    have ha := (hadj 3 4).mp (by decide); rw [h3] at ha
    have hd := hdeg 4
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h5 : τ 5 = 5 := by
    have ha := (hadj 3 5).mp (by decide); rw [h3] at ha
    have hd := hdeg 5
    have hn : τ 5 ≠ 2 := by rw [← h2]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide)) | exact absurd h hn
  have h6 : τ 6 = 6 := by
    have ha := (hadj 5 6).mp (by decide); rw [h5] at ha
    have hn : τ 6 ≠ 3 := by rw [← h3]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h7 : τ 7 = 7 := by
    have ha := (hadj 6 7).mp (by decide); rw [h6] at ha
    have hn : τ 7 ≠ 5 := by rw [← h5]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma aut_baseG_4 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 4).Adj x y ↔ (baseG 4).Adj (τ x) (τ y))
    (hdeg : ∀ x, (baseG 4).degree (τ x) = (baseG 4).degree x) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    have hd := hdeg 1
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 0 2).mp (by decide); rw [h0] at ha
    have hd := hdeg 2
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h4 : τ 4 = 4 := by
    have ha := (hadj 0 4).mp (by decide); rw [h0] at ha
    have hd := hdeg 4
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h3 : τ 3 = 3 := by
    have ha := (hadj 2 3).mp (by decide); rw [h2] at ha
    have hn : τ 3 ≠ 0 := by rw [← h0]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  have h5 : τ 5 = 5 := by
    have ha := (hadj 4 5).mp (by decide); rw [h4] at ha
    have hd := hdeg 5
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h6 : τ 6 = 6 := by
    have ha := (hadj 4 6).mp (by decide); rw [h4] at ha
    have hd := hdeg 6
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h7 : τ 7 = 7 := by
    have ha := (hadj 6 7).mp (by decide); rw [h6] at ha
    have hn : τ 7 ≠ 4 := by rw [← h4]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma aut_baseG_5 {τ : Equiv.Perm (Fin 8)} (h0 : τ 0 = 0)
    (hadj : ∀ x y, (baseG 5).Adj x y ↔ (baseG 5).Adj (τ x) (τ y))
    (hdeg : ∀ x, (baseG 5).degree (τ x) = (baseG 5).degree x) : τ = 1 := by
  have h1 : τ 1 = 1 := by
    have ha := (hadj 0 1).mp (by decide); rw [h0] at ha
    have hd := hdeg 1
    rcases fin8_cases (τ 1) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h2 : τ 2 = 2 := by
    have ha := (hadj 0 2).mp (by decide); rw [h0] at ha
    have hd := hdeg 2
    rcases fin8_cases (τ 2) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h3 : τ 3 = 3 := by
    have ha := (hadj 1 3).mp (by decide); rw [h1] at ha
    have hd := hdeg 3
    rcases fin8_cases (τ 3) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h4 : τ 4 = 4 := by
    have ha := (hadj 1 4).mp (by decide); rw [h1] at ha
    have hd := hdeg 4
    rcases fin8_cases (τ 4) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h5 : τ 5 = 5 := by
    have ha := (hadj 4 5).mp (by decide); rw [h4] at ha
    have hd := hdeg 5
    rcases fin8_cases (τ 5) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h6 : τ 6 = 6 := by
    have ha := (hadj 4 6).mp (by decide); rw [h4] at ha
    have hd := hdeg 6
    rcases fin8_cases (τ 6) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | (rw [h] at hd; exact absurd hd (by decide))
  have h7 : τ 7 = 7 := by
    have ha := (hadj 5 7).mp (by decide); rw [h5] at ha
    have hn : τ 7 ≠ 4 := by rw [← h4]; exact τ.injective.ne (by decide)
    rcases fin8_cases (τ 7) with h | h | h | h | h | h | h | h <;>
      first | exact h | (rw [h] at ha; exact absurd ha (by decide)) | exact absurd h hn
  refine Equiv.ext fun x => ?_
  rcases fin8_cases x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h1, h2, h3, h4, h5, h6, h7]

private lemma embedFn_injective : Function.Injective embedFn := by
  rintro ⟨k₁, σ₁⟩ ⟨k₂, σ₂⟩ h
  have hg : (baseG k₁).comap σ₁.symm = (baseG k₂).comap σ₂.symm :=
    congrArg (fun t => t.1.1) h
  have hr : σ₁ 0 = σ₂ 0 := congrArg (fun t => t.1.2) h
  let τ : Equiv.Perm (Fin 8) := σ₂.symm * σ₁
  have hτ0 : τ 0 = 0 := by simp [τ, hr]
  have hadj : ∀ x y, (baseG k₁).Adj x y ↔ (baseG k₂).Adj (τ x) (τ y) := by
    intro x y
    have := congrArg (fun G : SimpleGraph (Fin 8) => G.Adj (σ₁ x) (σ₁ y)) hg
    simpa [SimpleGraph.comap_adj, τ] using this
  let e : baseG k₁ ≃g baseG k₂ :=
    { toEquiv := τ
      map_rel_iff' := fun {x y} => (hadj x y).symm }
  have hdeg0 : (baseG k₁).degree 0 = (baseG k₂).degree 0 := by
    have h0 := (e.degree_eq 0).symm
    change (baseG k₁).degree 0 = (baseG k₂).degree (τ 0) at h0
    rwa [hτ0] at h0
  have hdeg3 : (Finset.univ.filter (fun v => (baseG k₁).degree v = 3)).card =
      (Finset.univ.filter (fun v => (baseG k₂).degree v = 3)).card := deg3_count_eq e
  have hk : k₁ = k₂ := by
    rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases k₂ with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd hdeg0 (by decide)
        | exact absurd hdeg3 (by decide)
  subst hk
  have hdeg : ∀ x, (baseG k₁).degree (τ x) = (baseG k₁).degree x := fun x => e.degree_eq x
  have hτ1 : τ = 1 := by
    rcases fin6_cases k₁ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact aut_baseG_0 hτ0 hadj
    · exact aut_baseG_1 hτ0 hadj hdeg
    · exact aut_baseG_2 hτ0 hadj hdeg
    · exact aut_baseG_3 hτ0 hadj hdeg
    · exact aut_baseG_4 hτ0 hadj hdeg
    · exact aut_baseG_5 hτ0 hadj hdeg
  have hσ : σ₁ = σ₂ := by
    refine Equiv.ext fun x => ?_
    have hx := congrArg (fun p : Equiv.Perm (Fin 8) => p x) hτ1
    simp only [τ, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at hx
    exact (Equiv.symm_apply_eq σ₂).mp hx
  subst hσ
  rfl

end OeisA029766Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a029766.main) := by
  intro H
  have h8 := H 8 (by decide)
  have hbp0 : OMA.S_oeis_a029766.binaryPartitions 0 = 1 := by
    rw [OMA.S_oeis_a029766.binaryPartitions]; simp
  have hbp1 : OMA.S_oeis_a029766.binaryPartitions 1 = 1 := by
    rw [OMA.S_oeis_a029766.binaryPartitions]; simp
  have hbp2 : OMA.S_oeis_a029766.binaryPartitions 2 = 2 := by
    rw [OMA.S_oeis_a029766.binaryPartitions]; norm_num [hbp1]
  have hbp3 : OMA.S_oeis_a029766.binaryPartitions 3 = 3 := by
    rw [OMA.S_oeis_a029766.binaryPartitions]; norm_num [hbp2, hbp1]
  have hbp4 : OMA.S_oeis_a029766.binaryPartitions 4 = 5 := by
    rw [OMA.S_oeis_a029766.binaryPartitions]; norm_num [hbp3, hbp2]
  have hrhs : Nat.factorial 8 * OMA.S_oeis_a029766.a040039 (8 - 1) = 201600 := by
    have h4 : OMA.S_oeis_a029766.a040039 (8 - 1) = 5 := by
      unfold OMA.S_oeis_a029766.a040039
      norm_num [hbp4]
    rw [h4]
    decide
  have hcard : 241920 ≤ Nat.card (OMA.S_oeis_a029766.UnaryBinary 8) := by
    haveI : Finite (OMA.S_oeis_a029766.UnaryBinary 8) := by
      unfold OMA.S_oeis_a029766.UnaryBinary
      infer_instance
    haveI : Fintype (OMA.S_oeis_a029766.UnaryBinary 8) := Fintype.ofFinite _
    have hinj := Fintype.card_le_of_injective OeisA029766Disproof.embedFn
      OeisA029766Disproof.embedFn_injective
    have hdom : Fintype.card (Fin 6 × Equiv.Perm (Fin 8)) = 241920 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin]
      decide
    rw [Nat.card_eq_fintype_card]
    omega
  omega
