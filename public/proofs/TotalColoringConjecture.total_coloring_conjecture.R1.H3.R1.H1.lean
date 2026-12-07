import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1

/-!
# Proof of `OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H1`

Iterated graph-doubling Δ-regularization and `Fin n` canonicalization for total colouring.
-/

namespace OMA.TotalColoringR1H3R1H1

open SimpleGraph

private def mapGraph {V W : Type} (e : V ≃ W) (G : SimpleGraph V) : SimpleGraph W where
  Adj x y := G.Adj (e.symm x) (e.symm y)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

private def mapGraphEmb {V W : Type} (e : V ≃ W) (G : SimpleGraph V) : G ↪g mapGraph e G where
  toFun := e
  inj' := e.injective
  map_rel_iff' := by
    intro a b
    simp [mapGraph]

private lemma mapGraph_degree {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel (mapGraph e G).Adj]
    (w : W) : (mapGraph e G).degree w = G.degree (e.symm w) := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
  · intro x hx
    rw [mem_neighborFinset] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact e.symm.injective h
  · intro y hy
    refine ⟨e y, ?_, e.symm_apply_apply y⟩
    rw [mem_neighborFinset] at hy ⊢
    simpa [mapGraph] using hy

private lemma totalColorable_of_embedding {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : G ↪g H) {k : ℕ} (hc : H.TotalColorable k) : G.TotalColorable k := by
  obtain ⟨c, hc1, hc2, hc3⟩ := hc
  have hmem : ∀ e : G.edgeSet, Sym2.map f (e : Sym2 V) ∈ H.edgeSet := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      change Sym2.map f s(u, v) ∈ H.edgeSet
      simpa using (f.map_adj_iff).mpr he
  let mapEdge : G.edgeSet → H.edgeSet := fun e => ⟨Sym2.map f (e : Sym2 V), hmem e⟩
  have hmapEdge_inj : Function.Injective mapEdge := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ h
    have h' : Sym2.map f e₁ = Sym2.map f e₂ := congrArg Subtype.val h
    exact Subtype.ext (Sym2.map.injective f.injective h')
  refine ⟨Sum.elim (fun v => c (Sum.inl (f v))) (fun e => c (Sum.inr (mapEdge e))), ?_, ?_, ?_⟩
  · intro u v huv
    exact hc1 (f u) (f v) ((f.map_adj_iff).mpr huv)
  · rintro e₁ e₂ hne ⟨v, hv₁, hv₂⟩
    apply hc2 (mapEdge e₁) (mapEdge e₂) (fun h => hne (hmapEdge_inj h))
    exact ⟨f v, Sym2.mem_map.mpr ⟨v, hv₁, rfl⟩, Sym2.mem_map.mpr ⟨v, hv₂, rfl⟩⟩
  · intro v e hv
    exact hc3 (f v) (mapEdge e) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)

private lemma totalChromaticNumber_le_of_embedding {V W : Type} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel H.Adj]
    (f : G ↪g H) : G.totalChromaticNumber ≤ H.totalChromaticNumber := by
  have hne : {n | H.TotalColorable n}.Nonempty := ⟨_, H.totalColorable_card_add_card⟩
  have hcol : H.TotalColorable H.totalChromaticNumber := Nat.sInf_mem hne
  exact Nat.sInf_le (totalColorable_of_embedding G H f hcol)

private def prodBoolEquivSum {α : Type} : α × Bool ≃ α ⊕ α where
  toFun x := if x.2 then Sum.inr x.1 else Sum.inl x.1
  invFun s := match s with
    | Sum.inl a => (a, false)
    | Sum.inr a => (a, true)
  left_inv x := by
    rcases x with ⟨a, b⟩
    cases b <;> rfl
  right_inv s := by
    rcases s with a | a <;> rfl

private def doubleProd {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (Δ : ℕ) :
    SimpleGraph (Fin n × Bool) where
  Adj x y := if x.2 = y.2 then H.Adj x.1 y.1 else x.1 = y.1 ∧ H.degree x.1 < Δ
  symm := ⟨fun x y h => by
    by_cases hb : x.2 = y.2
    · simp only [hb, if_true] at h
      simp only [hb.symm, if_true]
      exact h.symm
    · have hb' : y.2 ≠ x.2 := Ne.symm hb
      simp only [hb, if_false] at h
      simp only [hb', if_false]
      exact ⟨h.1.symm, h.1 ▸ h.2⟩⟩
  loopless := ⟨fun x h => by
    simp only [if_true] at h
    exact H.loopless.irrefl x.1 h⟩

private def doubleProdEmb {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (Δ : ℕ) :
    H ↪g doubleProd H Δ where
  toFun v := (v, false)
  inj' u v h := (Prod.ext_iff.mp h).1
  map_rel_iff' := by
    intro a b
    rfl

private lemma doubleProd_degree {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (Δ : ℕ)
    [DecidableRel (doubleProd H Δ).Adj] (x : Fin n × Bool) :
    (doubleProd H Δ).degree x = if H.degree x.1 < Δ then H.degree x.1 + 1 else H.degree x.1 := by
  rcases x with ⟨v, b⟩
  dsimp only
  have hnb : b ≠ !b := by cases b <;> simp
  by_cases hlt : H.degree v < Δ
  · rw [if_pos hlt]
    have h_eq : (doubleProd H Δ).neighborFinset (v, b) =
        insert (v, !b) ((H.neighborFinset v).image (fun u => (u, b))) := by
      ext y
      rcases y with ⟨u, c⟩
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
      by_cases hbc : b = c
      · subst hbc
        simp [doubleProd, mem_neighborFinset, hnb]
      · have hcb : c = !b := by cases b <;> cases c <;> simp_all
        subst hcb
        simp [doubleProd, hnb, hlt, eq_comm]
    have hnot : (v, !b) ∉ (H.neighborFinset v).image (fun u => (u, b)) := by
      simp
    rw [← card_neighborFinset_eq_degree, h_eq, Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.ext_iff.mp h).1),
      card_neighborFinset_eq_degree]
  · rw [if_neg hlt]
    have h_eq : (doubleProd H Δ).neighborFinset (v, b) =
        (H.neighborFinset v).image (fun u => (u, b)) := by
      ext y
      rcases y with ⟨u, c⟩
      rw [mem_neighborFinset, Finset.mem_image]
      by_cases hbc : b = c
      · subst hbc
        simp [doubleProd, mem_neighborFinset]
      · simp [doubleProd, hbc, hlt]
    rw [← card_neighborFinset_eq_degree, h_eq,
      Finset.card_image_of_injective _ (fun u₁ u₂ h => (Prod.ext_iff.mp h).1),
      card_neighborFinset_eq_degree]

private lemma regularize_fin (Δ : ℕ) :
    ∀ (k n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      (∀ v, H.degree v ≤ Δ) → (∀ v, Δ - H.degree v ≤ k) →
      ∃ (m : ℕ) (H' : SimpleGraph (Fin m)) (_ : DecidableRel H'.Adj),
        Nonempty (H ↪g H') ∧ (∀ w, H'.degree w = Δ) := by
  intro k
  induction k with
  | zero =>
    intro n H _ hle hgap
    refine ⟨n, H, inferInstance, ⟨RelEmbedding.refl _⟩, fun v => ?_⟩
    have h1 := hle v
    have h2 := hgap v
    omega
  | succ k ih =>
    intro n H _ hle hgap
    classical
    let e : Fin n × Bool ≃ Fin (n + n) := prodBoolEquivSum.trans finSumFinEquiv
    let H₁ : SimpleGraph (Fin (n + n)) := mapGraph e (doubleProd H Δ)
    have hle₁ : ∀ w, H₁.degree w ≤ Δ := by
      intro w
      rw [mapGraph_degree, doubleProd_degree]
      have hv := hle (e.symm w).1
      split_ifs <;> omega
    have hgap₁ : ∀ w, Δ - H₁.degree w ≤ k := by
      intro w
      rw [mapGraph_degree, doubleProd_degree]
      have h1 := hle (e.symm w).1
      have h2 := hgap (e.symm w).1
      split_ifs <;> omega
    obtain ⟨m, H', inst', ⟨emb'⟩, hreg'⟩ := ih (n + n) H₁ hle₁ hgap₁
    refine ⟨m, H', inst', ⟨(doubleProdEmb H Δ).trans ((mapGraphEmb e (doubleProd H Δ)).trans emb')⟩, hreg'⟩

end OMA.TotalColoringR1H3R1H1

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1.H1 := by
  intro h V _ _ G _ hΔ
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ : SimpleGraph (Fin (Fintype.card V)) := OMA.TotalColoringR1H3R1H1.mapGraph e G
  have hle : ∀ i, G₀.degree i ≤ G.maxDegree := by
    intro i
    rw [OMA.TotalColoringR1H3R1H1.mapGraph_degree]
    exact G.degree_le_maxDegree (e.symm i)
  have hgap : ∀ i, G.maxDegree - G₀.degree i ≤ G.maxDegree := fun i => Nat.sub_le _ _
  obtain ⟨m, H', inst', ⟨emb⟩, hreg⟩ :=
    OMA.TotalColoringR1H3R1H1.regularize_fin G.maxDegree G.maxDegree (Fintype.card V) G₀ hle hgap
  have hG_emb : G ↪g H' := (OMA.TotalColoringR1H3R1H1.mapGraphEmb e G).trans emb
  have hmono : G.totalChromaticNumber ≤ H'.totalChromaticNumber :=
    @OMA.TotalColoringR1H3R1H1.totalChromaticNumber_le_of_embedding _ _ _ G H' inst' hG_emb
  have hH' := @h m G.maxDegree H' inst' hΔ hreg
  exact hmono.trans hH'
