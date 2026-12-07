import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

-- Proof of BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H1

/-!
Proves `BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H1`: decomposes `G` into
connected components, solves every 3-edge-colourable component directly by repeating its three
colour-class perfect matchings twice, applies the Handshaking Lemma (`3 * |C| = 2 * |E|`) to each
non-3-edge-colourable component to get even order `2 * m`, rules out `m ≤ 2` (using an explicit
3-edge-colouring of every simple graph on `Fin 4`), transports each remaining component to
`Fin (2 * m)`, applies the hypothesis, and combines the per-component covers disjointly on `G`.
-/

open SimpleGraph BergeFulkersonConjecture

private def colorClass {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) : G.Subgraph where
  verts := Set.univ
  Adj u v := ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j
  adj_sub := fun ⟨h, _⟩ => h
  edge_vert := fun _ => Set.mem_univ _
  symm := ⟨fun u v ⟨h, hc⟩ => ⟨h.symm, by rw [← hc]; congr 1; exact Subtype.ext Sym2.eq_swap⟩⟩

private lemma colorClass_adj {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {u v : V} :
    (colorClass c j).Adj u v ↔ ∃ h : G.Adj u v, c ⟨s(u, v), h⟩ = j := Iff.rfl

private lemma mem_colorClass {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {c : G.lineGraph.Coloring (Fin 3)} {j : Fin 3} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    e ∈ (colorClass c j).edgeSet ↔ c ⟨e, he⟩ = j := by
  induction e using Sym2.ind with
  | h u v =>
    rw [Subgraph.mem_edgeSet, colorClass_adj]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

private lemma colorClass_perfect {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc : IsCubic G) (c : G.lineGraph.Coloring (Fin 3)) (j : Fin 3) :
    (colorClass c j).IsPerfectMatching := by
  refine ⟨fun v _ => ?_, fun v => Set.mem_univ v⟩
  let col : V → Fin 3 := fun w => if h : G.Adj v w then c ⟨s(v, w), h⟩ else 0
  have inj : Set.InjOn col (G.neighborFinset v : Set V) := by
    intro w hw w' hw' heq
    by_contra hne
    simp only [Finset.mem_coe, mem_neighborFinset] at hw hw'
    simp only [col, dif_pos hw, dif_pos hw'] at heq
    refine c.valid ?_ heq
    rw [lineGraph_adj_iff_exists]
    refine ⟨fun h => hne ?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    have := congrArg Subtype.val h
    simp only [Sym2.eq_iff] at this
    rcases this with ⟨-, h⟩ | ⟨rfl, rfl⟩
    · exact h
    · rfl
  have himg : (G.neighborFinset v).image col = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn inj, card_neighborFinset_eq_degree, hc v]
    rfl
  obtain ⟨w, hw, hwj⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_univ j)
  have hw' : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
  refine ⟨w, colorClass_adj.mpr ⟨hw', by simpa [col, hw'] using hwj⟩, fun w' hw'' => ?_⟩
  obtain ⟨h', hc'⟩ := colorClass_adj.mp hw''
  exact inj ((mem_neighborFinset _ _ _).mpr h') hw (by simp [col, h', hc', ← hwj, hw'])

private lemma cover_of_lineGraph_colorable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : IsCubic G) (hcol : G.lineGraph.Colorable 3) :
    ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M := by
  classical
  obtain ⟨c⟩ := hcol
  refine ⟨fun i => colorClass c ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩,
    fun i => colorClass_perfect hc c _, fun e he => ?_⟩
  simp only [mem_colorClass he]
  generalize c ⟨e, he⟩ = j
  fin_cases j <;> decide

private def k4PairColor (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private lemma k4PairColor_symm : ∀ a b : Fin 4, k4PairColor a b = k4PairColor b a := by decide

private lemma k4PairColor_ne :
    ∀ v a b : Fin 4, a ≠ v → b ≠ v → a ≠ b → k4PairColor v a ≠ k4PairColor v b := by decide

private def k4EdgeColor : Sym2 (Fin 4) → Fin 3 :=
  Sym2.lift ⟨k4PairColor, k4PairColor_symm⟩

private lemma k4_lineGraph_colorable (G : SimpleGraph (Fin 4)) : G.lineGraph.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (fun e => k4EdgeColor e.1) ?_⟩
  intro e₁ e₂ hadj
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  obtain ⟨a, ha⟩ := Sym2.mem_iff_exists.mp hv1
  obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.mp hv2
  have hva : a ≠ v := by
    have hadj1 : G.Adj v a := by simpa [ha] using e₁.2
    exact hadj1.ne.symm
  have hvb : b ≠ v := by
    have hadj2 : G.Adj v b := by simpa [hb] using e₂.2
    exact hadj2.ne.symm
  have hab : a ≠ b := by
    intro h
    apply hne
    apply Subtype.ext
    rw [ha, hb, h]
  have hc1 : k4EdgeColor e₁.1 = k4PairColor v a := by rw [ha]; rfl
  have hc2 : k4EdgeColor e₂.1 = k4PairColor v b := by rw [hb]; rfl
  rw [hc1, hc2]
  exact k4PairColor_ne v a b hva hvb hab

private def liftWalkDel {V : Type} {G : SimpleGraph V} (C : G.ConnectedComponent)
    (a b : C) {x y : V} (hx : x ∈ C.supp) (hy : y ∈ C.supp)
    (p : (G.deleteEdges {s(a.val, b.val)}).Walk x y) :
    (C.toSimpleGraph.deleteEdges {s(a, b)}).Walk ⟨x, hx⟩ ⟨y, hy⟩ :=
  match y, hy, p with
  | _, _, .nil => .nil
  | _, hy, @SimpleGraph.Walk.cons _ _ _ z _ hadj p' =>
    have hz : z ∈ C.supp := C.mem_supp_of_adj_mem_supp hx hadj.1
    have hadj' : (C.toSimpleGraph.deleteEdges {s(a, b)}).Adj ⟨x, hx⟩ ⟨z, hz⟩ :=
      ⟨hadj.1, fun hmem => hadj.2
        ⟨Set.mem_singleton_iff.mpr (congrArg (Sym2.map Subtype.val) (Set.mem_singleton_iff.mp hmem.1)),
         hadj.1.ne⟩⟩
    SimpleGraph.Walk.cons hadj' (liftWalkDel C a b hz hy p')

private lemma component_cubic {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hcub : IsCubic G) (C : G.ConnectedComponent)
    [Fintype C] [DecidableRel C.toSimpleGraph.Adj] : IsCubic C.toSimpleGraph := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (C.toSimpleGraph.neighborFinset u).card = (G.neighborFinset u.val).card := by
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw
      exact (G.mem_neighborFinset u.val w.val).mpr ((C.toSimpleGraph.mem_neighborFinset u w).mp hw)
    · intro w₁ _ w₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hadj : G.Adj u.val w := (G.mem_neighborFinset u.val w).mp hw
      have hwC : w ∈ C.supp := C.mem_supp_of_adj_mem_supp u.2 hadj
      exact ⟨⟨w, hwC⟩, (C.toSimpleGraph.mem_neighborFinset u ⟨w, hwC⟩).mpr hadj, rfl⟩
  rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hcub u.val]

private lemma component_bridgeless {V : Type} (G : SimpleGraph V)
    (hbr : G.IsBridgeless) (C : G.ConnectedComponent) : C.toSimpleGraph.IsBridgeless := by
  intro e he
  induction e using Sym2.inductionOn with
  | _ u v =>
    have huv : G.Adj u.val v.val := he
    have hnotb : ¬ G.IsBridge s(u.val, v.val) := hbr s(u.val, v.val) huv
    rw [SimpleGraph.isBridge_iff, not_not] at hnotb
    obtain ⟨p⟩ := hnotb
    rw [SimpleGraph.isBridge_iff, not_not]
    exact ⟨liftWalkDel C u v u.2 v.2 p⟩

private lemma transport_cover {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {G : SimpleGraph α} {H : SimpleGraph β} (f : G ≃g H)
    {M : Fin 6 → H.Subgraph} (hM : IsPerfectMatchingCover H 6 2 M) :
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
  classical
  let N : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj u v := (M i).Adj (f u) (f v)
      adj_sub := fun h => f.map_adj_iff.mp ((M i).adj_sub h)
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => (M i).adj_symm h⟩ }
  refine ⟨N, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp (hM.1 i)) (f u)
    refine ⟨f.symm w, ?_, fun z hz => ?_⟩
    · change (M i).Adj (f u) (f (f.symm w))
      simpa only [RelIso.apply_symm_apply] using hw
    · have hfz : f z = w := huniq (f z) hz
      exact f.injective (hfz.trans (f.apply_symm_apply w).symm)
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hfv : s(f u, f v) ∈ H.edgeSet := f.map_adj_iff.mpr he
      convert hM.2 s(f u, f v) hfv using 1
      congr 1

private lemma lineGraph_colorable_of_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G ≃g H) (hcol : H.lineGraph.Colorable 3) : G.lineGraph.Colorable 3 := by
  obtain ⟨c⟩ := hcol
  have map_mem : ∀ {e : Sym2 α}, e ∈ G.edgeSet → Sym2.map f e ∈ H.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v => exact f.map_adj_iff.mpr he
  refine ⟨SimpleGraph.Coloring.mk (fun e => c ⟨Sym2.map f e.1, map_mem e.2⟩) ?_⟩
  intro e₁ e₂ hadj
  rw [lineGraph_adj_iff_exists] at hadj
  obtain ⟨hne, v, hv1, hv2⟩ := hadj
  apply c.valid
  rw [lineGraph_adj_iff_exists]
  refine ⟨fun heq => hne ?_, f v, Sym2.mem_map.mpr ⟨v, hv1, rfl⟩, Sym2.mem_map.mpr ⟨v, hv2, rfl⟩⟩
  apply Subtype.ext
  have h1 := congrArg (Sym2.map f.symm) (congrArg Subtype.val heq)
  simpa [Sym2.map_map] using h1

theorem OMA.solution :
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1.H1 := by
  classical
  intro hmain V _ _ G _ hcub hbr _
  have hcomp_cover : ∀ C : G.ConnectedComponent,
      ∃ MC : Fin 6 → C.toSimpleGraph.Subgraph, IsPerfectMatchingCover C.toSimpleGraph 6 2 MC := by
    intro C
    let GC : SimpleGraph C := C.toSimpleGraph
    have hCconn : GC.Connected := C.connected_toSimpleGraph
    have hCcub : IsCubic GC := component_cubic G hcub C
    have hCbr : GC.IsBridgeless := component_bridgeless G hbr C
    by_cases hC3c : GC.lineGraph.Colorable 3
    · exact cover_of_lineGraph_colorable GC hCcub hC3c
    · have hCeven : Even (Fintype.card C) := by
        have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (G := GC)
        have h3n : ∑ v : C, GC.degree v = 3 * Fintype.card C := by
          calc ∑ v : C, GC.degree v = ∑ _v : C, (3 : ℕ) :=
                Finset.sum_congr rfl (fun v _ => hCcub v)
            _ = 3 * Fintype.card C := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        rw [h3n] at hsum
        exact ⟨GC.edgeFinset.card - Fintype.card C, by omega⟩
      let m : ℕ := Fintype.card C / 2
      have hm_eq : Fintype.card C = 2 * m := by
        obtain ⟨k, hk⟩ := hCeven
        omega
      let eC : C ≃ Fin (2 * m) := Fintype.equivFinOfCardEq hm_eq
      let G' : SimpleGraph (Fin (2 * m)) := GC.comap eC.symm
      let fC : GC ≃g G' := ⟨eC, fun {a b} => by simp [G', SimpleGraph.comap_adj]⟩
      have hG'conn : G'.Connected :=
        { preconnected := fun u v => by
            obtain ⟨p⟩ := hCconn.preconnected (eC.symm u) (eC.symm v)
            exact ⟨(p.map fC.toHom).copy (eC.apply_symm_apply u) (eC.apply_symm_apply v)⟩
          nonempty := ⟨eC hCconn.nonempty.some⟩ }
      have hG'cub : IsCubic G' := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hcard : (G'.neighborFinset v).card = (GC.neighborFinset (eC.symm v)).card := by
          refine Finset.card_bij (fun w _ => eC.symm w) ?_ ?_ ?_
          · intro w hw
            exact (GC.mem_neighborFinset _ _).mpr ((G'.mem_neighborFinset _ _).mp hw)
          · intro a _ b _ h; exact eC.symm.injective h
          · intro w hw
            refine ⟨eC w, ?_, eC.symm_apply_apply w⟩
            exact (G'.mem_neighborFinset _ _).mpr (by
              change GC.Adj (eC.symm v) (eC.symm (eC w))
              rw [eC.symm_apply_apply]
              exact (GC.mem_neighborFinset _ _).mp hw)
        rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, hCcub (eC.symm v)]
      have hG'br : G'.IsBridgeless := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          have huv : GC.Adj (eC.symm u) (eC.symm v) := he
          have hnotb := hCbr s(eC.symm u, eC.symm v) huv
          rw [SimpleGraph.isBridge_iff, not_not] at hnotb ⊢
          obtain ⟨p⟩ := hnotb
          let hom : GC.deleteEdges {s(eC.symm u, eC.symm v)} →g G'.deleteEdges {s(u, v)} :=
            { toFun := eC
              map_rel' := fun {a b} hab => by
                refine ⟨by simpa [G', SimpleGraph.comap_adj] using hab.1, fun hmem => hab.2 ?_⟩
                have hmap := congrArg (Sym2.map eC.symm) (Set.mem_singleton_iff.mp hmem.1)
                exact ⟨Set.mem_singleton_iff.mpr (by simpa [Sym2.map_mk] using hmap), hab.1.ne⟩ }
          exact ⟨(p.map hom).copy (eC.apply_symm_apply u) (eC.apply_symm_apply v)⟩
      have hG'n3c : ¬ G'.lineGraph.Colorable 3 :=
        fun hcol => hC3c (lineGraph_colorable_of_iso fC hcol)
      have hm3 : 3 ≤ m := by
        by_contra hlt
        have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases hcases with hm0 | hm1 | hm2
        · have : Nonempty C := hCconn.nonempty
          have hpos : 0 < Fintype.card C := Fintype.card_pos
          omega
        · let v0 : Fin (2 * m) := ⟨0, by omega⟩
          have hlt2 := G'.degree_lt_card_verts v0
          rw [hG'cub v0, Fintype.card_fin] at hlt2
          omega
        · let e4 : Fin (2 * m) ≃ Fin 4 := finCongr (by omega)
          let G4 : SimpleGraph (Fin 4) := G'.comap e4.symm
          let f4 : G' ≃g G4 := ⟨e4, fun {a b} => by simp [G4, SimpleGraph.comap_adj]⟩
          exact hG'n3c (lineGraph_colorable_of_iso f4 (k4_lineGraph_colorable G4))
      obtain ⟨M', hM'⟩ := hmain m G' hm3 hG'conn hG'cub hG'br hG'n3c
      exact transport_cover fC hM'
  let MC : ∀ C : G.ConnectedComponent, Fin 6 → C.toSimpleGraph.Subgraph :=
    fun C => Classical.choose (hcomp_cover C)
  have hMC : ∀ C : G.ConnectedComponent, IsPerfectMatchingCover C.toSimpleGraph 6 2 (MC C) :=
    fun C => Classical.choose_spec (hcomp_cover C)
  let M : Fin 6 → G.Subgraph := fun i =>
    { verts := Set.univ
      Adj u v := ∃ h : G.connectedComponentMk u = G.connectedComponentMk v,
        (MC (G.connectedComponentMk u) i).Adj ⟨u, rfl⟩ ⟨v, h.symm⟩
      adj_sub := fun ⟨h, hadj⟩ => (MC (G.connectedComponentMk _) i).adj_sub hadj
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun u v ⟨h, hadj⟩ => by
        refine ⟨h.symm, ?_⟩
        have hsym : ∀ {C₁ C₂ : G.ConnectedComponent} (heq : C₁ = C₂)
            (hu : G.connectedComponentMk u = C₁) (hv : G.connectedComponentMk v = C₂),
            (MC C₁ i).Adj ⟨u, hu⟩ ⟨v, heq ▸ hv⟩ → (MC C₂ i).Adj ⟨v, hv⟩ ⟨u, heq.symm ▸ hu⟩ := by
          rintro C₁ _ rfl hu hv ha
          exact (MC C₁ i).adj_symm ha
        exact hsym h rfl rfl hadj⟩ }
  refine ⟨M, ?_, ?_⟩
  · intro i
    rw [Subgraph.isPerfectMatching_iff]
    intro u
    obtain ⟨w, hw, huniq⟩ := (Subgraph.isPerfectMatching_iff.mp ((hMC (G.connectedComponentMk u)).1 i)) ⟨u, rfl⟩
    refine ⟨w.val, ⟨w.2.symm, hw⟩, fun v ⟨hv, hadj⟩ => ?_⟩
    have hsub : (⟨v, hv.symm⟩ : G.connectedComponentMk u) = w := huniq ⟨v, hv.symm⟩ hadj
    exact congrArg Subtype.val hsub
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have huv : G.Adj u v := he
      have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.sound huv.reachable
      let C : G.ConnectedComponent := G.connectedComponentMk u
      have heC : s((⟨u, rfl⟩ : C), (⟨v, hcomp.symm⟩ : C)) ∈ C.toSimpleGraph.edgeSet := huv
      convert (hMC C).2 _ heC using 1
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subgraph.mem_edgeSet]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hcomp, h⟩⟩
