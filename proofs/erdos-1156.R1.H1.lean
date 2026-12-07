import OMAReductions.R_erdos_1156_R1

namespace OMA.Erdos1156R1H1

open Classical

private abbrev D (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

private abbrev Seed (n b : ℕ) := {s : Finset (Fin n) // s.card = b}

private noncomputable def graphEquiv (n : ℕ) : SimpleGraph (Fin n) ≃ (D n → Bool) where
  toFun G e := decide (e.1 ∈ G.edgeSet)
  invFun f := SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, f ⟨e, h⟩ = true}
  left_inv G := by
    apply SimpleGraph.edgeSet_inj.mp
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Sym2.mem_diagSet, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, he⟩, _⟩
      exact he
    · intro he
      exact ⟨⟨G.not_isDiag_of_mem_edgeSet he, he⟩, G.not_isDiag_of_mem_edgeSet he⟩
  right_inv f := by
    funext e
    simp [SimpleGraph.edgeSet_fromEdgeSet, e.2]

private lemma card_simpleGraph (n : ℕ) :
    Fintype.card (SimpleGraph (Fin n)) = 2 ^ (n.choose 2) := by
  rw [Fintype.card_congr (graphEquiv n), Fintype.card_fun, Fintype.card_bool,
    Sym2.card_subtype_not_diag, Fintype.card_fin]

private lemma card_seed (n b : ℕ) :
    Fintype.card (Seed n b) = n.choose b := by
  let e : Seed n b ≃ {s : Finset (Fin n) // s ∈ (Finset.univ : Finset (Fin n)).powersetCard b} :=
    { toFun := fun ⟨s, hs⟩ => ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
      invFun := fun ⟨s, hs⟩ => ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private lemma seed_nonempty {n b : ℕ} (hb : b ≤ n) : Nonempty (Seed n b) := by
  obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (by simpa using hb)
  exact ⟨⟨t, ht⟩⟩

private noncomputable def edgeSubset {n : ℕ} (s : Finset (Fin n)) : Finset (D n) :=
  Finset.univ.filter fun e => ∀ v ∈ e.1, v ∈ s

private lemma card_edgeSubset {n : ℕ} (s : Finset (Fin n)) :
    (edgeSubset s).card = s.card.choose 2 := by
  have hinj : Function.Injective (Subtype.val : D n → Sym2 (Fin n)) := Subtype.coe_injective
  rw [← Finset.card_image_of_injective (edgeSubset s) hinj]
  have himg : (edgeSubset s).image Subtype.val = s.offDiag.image (Function.uncurry Sym2.mk) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_image, edgeSubset, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, Finset.mem_offDiag]
      constructor
      · rintro ⟨x, hdiag, hx, rfl⟩
        rw [Sym2.mk_isDiag_iff] at hdiag
        exact ⟨(a, b), ⟨hx a (by simp), hx b (by simp), hdiag⟩, rfl⟩
      · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv⟩, h⟩
        refine ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv, ?_, h⟩
        intro w hw
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
  rw [himg, Sym2.card_image_offDiag]

private lemma edgeSubset_inter {n : ℕ} (s t : Finset (Fin n)) :
    edgeSubset (s ∩ t) = edgeSubset s ∩ edgeSubset t := by
  ext e
  simp only [edgeSubset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2⟩
  · rintro ⟨hs, ht⟩ v hv
    exact ⟨hs v hv, ht v hv⟩

private lemma card_fun_bool_restrict_false {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) :
    Fintype.card {f : ι → Bool // ∀ e ∈ S, f e = false} = 2 ^ (Fintype.card ι - S.card) := by
  let eqv : {f : ι → Bool // ∀ e ∈ S, f e = false} ≃ ({e : ι // e ∉ S} → Bool) :=
    { toFun := fun f e => f.1 e.1
      invFun := fun g => ⟨fun e => if h : e ∈ S then false else g ⟨e, h⟩, fun e he => dif_pos he⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext e
        by_cases he : e ∈ S
        · simp [he, hf e he]
        · simp [he]
      right_inv := fun g => by
        funext e
        simp [e.2] }
  rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_coe]

private lemma card_fun_bool_override {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f₁ : ι → Bool) (hf₁ : ∀ e ∈ S, f₁ e = false) :
    Fintype.card {f : ι → Bool // (fun e => if e ∈ S then false else f e) = f₁} = 2 ^ S.card := by
  let eqv : {f : ι → Bool // (fun e => if e ∈ S then false else f e) = f₁} ≃
      ({e : ι // e ∈ S} → Bool) :=
    { toFun := fun f e => f.1 e.1
      invFun := fun g => ⟨fun e => if h : e ∈ S then g ⟨e, h⟩ else f₁ e, by
        funext e
        by_cases he : e ∈ S
        · simp [he, hf₁ e he]
        · simp [he]⟩
      left_inv := fun ⟨f, hf⟩ => by
        ext e
        by_cases he : e ∈ S
        · simp [he]
        · have := congrFun hf e
          simpa [he] using this.symm
      right_inv := fun g => by
        funext e
        simp [e.2] }
  rw [Fintype.card_congr eqv, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private def step {n b : ℕ} (G : SimpleGraph (Fin n)) (s : Seed n b) : SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∀ v ∈ e, v ∈ s.1}

private noncomputable def Indep {n b : ℕ} (H : SimpleGraph (Fin n)) (s : Seed n b) : Prop :=
  ∀ e ∈ edgeSubset s.1, graphEquiv n H e = false

private noncomputable def X {n b : ℕ} (H : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter fun s : Seed n b => Indep H s).card

private lemma graphEquiv_step {n b : ℕ} (G : SimpleGraph (Fin n)) (s : Seed n b) (e : D n) :
    graphEquiv n (step G s) e =
      if e ∈ edgeSubset s.1 then false else graphEquiv n G e := by
  simp only [step, graphEquiv, Equiv.coe_fn_mk, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
    Set.mem_ofPred_eq, edgeSubset, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : ∀ v ∈ e.1, v ∈ s.1
  · rw [if_pos h, decide_eq_false_iff_not]
    exact fun hc => hc.2 h
  · rw [if_neg h]
    simp [h]

private lemma step_eq_iff {n b : ℕ} (G H : SimpleGraph (Fin n)) (s : Seed n b) :
    step G s = H ↔
      (fun e => if e ∈ edgeSubset s.1 then false else graphEquiv n G e) = graphEquiv n H := by
  rw [← (graphEquiv n).apply_eq_iff_eq]
  constructor
  · intro h
    funext e
    rw [← graphEquiv_step, h]
  · intro h
    funext e
    rw [graphEquiv_step]
    exact congrFun h e

private lemma card_fiber_step {n b : ℕ} (H : SimpleGraph (Fin n)) :
    (Finset.univ.filter fun p : SimpleGraph (Fin n) × Seed n b => step p.1 p.2 = H).card =
      X (n := n) (b := b) H * 2 ^ (b.choose 2) := by
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  have hinner (s : Seed n b) :
      (∑ G : SimpleGraph (Fin n), if step G s = H then 1 else 0) =
        if Indep H s then 2 ^ (b.choose 2) else 0 := by
    by_cases hs : Indep H s
    · rw [if_pos hs, ← Finset.card_filter, ← Fintype.card_subtype]
      have eqv : {G : SimpleGraph (Fin n) // step G s = H} ≃
          {f : D n → Bool // (fun e => if e ∈ edgeSubset s.1 then false else f e) =
            graphEquiv n H} :=
        { toFun := fun ⟨G, hG⟩ => ⟨graphEquiv n G, (step_eq_iff G H s).mp hG⟩
          invFun := fun ⟨f, hf⟩ => ⟨(graphEquiv n).symm f, by
            rw [step_eq_iff, (graphEquiv n).apply_symm_apply]
            exact hf⟩
          left_inv := fun ⟨G, _⟩ => Subtype.ext ((graphEquiv n).symm_apply_apply G)
          right_inv := fun ⟨f, _⟩ => Subtype.ext ((graphEquiv n).apply_symm_apply f) }
      rw [Fintype.card_congr eqv, card_fun_bool_override _ _ hs, card_edgeSubset, s.2]
    · rw [if_neg hs]
      refine Finset.sum_eq_zero fun G _ => ?_
      rw [if_neg]
      intro hG
      apply hs
      intro e he
      have h1 := congrFun ((step_eq_iff G H s).mp hG) e
      simpa [he] using h1.symm
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rfl

private lemma card_indep_graph {n b : ℕ} (s : Seed n b) :
    (Finset.univ.filter fun H : SimpleGraph (Fin n) => Indep H s).card =
      2 ^ (n.choose 2 - b.choose 2) := by
  rw [← Fintype.card_subtype]
  have eqv : {H : SimpleGraph (Fin n) // Indep H s} ≃
      {f : D n → Bool // ∀ e ∈ edgeSubset s.1, f e = false} :=
    { toFun := fun ⟨H, hH⟩ => ⟨graphEquiv n H, hH⟩
      invFun := fun ⟨f, hf⟩ => ⟨(graphEquiv n).symm f, by
        intro e he
        simpa [Equiv.apply_symm_apply] using hf e he⟩
      left_inv := fun ⟨H, _⟩ => Subtype.ext ((graphEquiv n).symm_apply_apply H)
      right_inv := fun ⟨f, _⟩ => Subtype.ext ((graphEquiv n).apply_symm_apply f) }
  rw [Fintype.card_congr eqv, card_fun_bool_restrict_false, Sym2.card_subtype_not_diag,
    Fintype.card_fin, card_edgeSubset, s.2]

private lemma sum_X {n b : ℕ} :
    ∑ H : SimpleGraph (Fin n), X (n := n) (b := b) H =
      n.choose b * 2 ^ (n.choose 2 - b.choose 2) := by
  simp_rw [X, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner (s : Seed n b) :
      (∑ H : SimpleGraph (Fin n), if Indep H s then 1 else 0) = 2 ^ (n.choose 2 - b.choose 2) := by
    rw [← Finset.card_filter, card_indep_graph]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, card_seed, smul_eq_mul]

private lemma card_indep_pair {n b : ℕ} (s t : Seed n b) :
    (Finset.univ.filter fun H : SimpleGraph (Fin n) => Indep H s ∧ Indep H t).card =
      2 ^ (n.choose 2 - (2 * b.choose 2 - (s.1 ∩ t.1).card.choose 2)) := by
  rw [← Fintype.card_subtype]
  have hiff (H : SimpleGraph (Fin n)) :
      (Indep H s ∧ Indep H t) ↔ ∀ e ∈ edgeSubset s.1 ∪ edgeSubset t.1, graphEquiv n H e = false := by
    simp only [Indep, Finset.mem_union]
    constructor
    · rintro ⟨hs, ht⟩ e (he | he)
      · exact hs e he
      · exact ht e he
    · intro h
      exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  have eqv : {H : SimpleGraph (Fin n) // Indep H s ∧ Indep H t} ≃
      {f : D n → Bool // ∀ e ∈ edgeSubset s.1 ∪ edgeSubset t.1, f e = false} :=
    { toFun := fun ⟨H, hH⟩ => ⟨graphEquiv n H, (hiff H).mp hH⟩
      invFun := fun ⟨f, hf⟩ => ⟨(graphEquiv n).symm f, (hiff _).mpr fun e he => by
        simpa [Equiv.apply_symm_apply] using hf e he⟩
      left_inv := fun ⟨H, _⟩ => Subtype.ext ((graphEquiv n).symm_apply_apply H)
      right_inv := fun ⟨f, _⟩ => Subtype.ext ((graphEquiv n).apply_symm_apply f) }
  rw [Fintype.card_congr eqv, card_fun_bool_restrict_false, Sym2.card_subtype_not_diag,
    Fintype.card_fin]
  have hinc := Finset.card_union_add_card_inter (edgeSubset s.1) (edgeSubset t.1)
  rw [← edgeSubset_inter, card_edgeSubset, card_edgeSubset, card_edgeSubset, s.2, t.2] at hinc
  have hsub : (edgeSubset s.1 ∪ edgeSubset t.1).card =
      2 * b.choose 2 - (s.1 ∩ t.1).card.choose 2 := by omega
  rw [hsub]

private lemma card_seed_inter_eq {n b j : ℕ} (s : Seed n b) (hj : j ≤ b) :
    (Finset.univ.filter fun t : Seed n b => (s.1 ∩ t.1).card = j).card =
      b.choose j * (n - b).choose (b - j) := by
  rw [← Fintype.card_subtype]
  let P₁ := {u : Finset (Fin n) // u ∈ s.1.powersetCard j}
  let P₂ := {v : Finset (Fin n) // v ∈ (Finset.univ \ s.1).powersetCard (b - j)}
  let eqv : {t : Seed n b // (s.1 ∩ t.1).card = j} ≃ P₁ × P₂ :=
    { toFun := fun ⟨t, ht⟩ =>
        (⟨s.1 ∩ t.1, Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, ht⟩⟩,
         ⟨t.1 \ s.1, Finset.mem_powersetCard.mpr
           ⟨fun x hx => by
             simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hx ⊢
             exact hx.2,
            by
             have hd : Disjoint (s.1 ∩ t.1) (t.1 \ s.1) :=
               Finset.disjoint_left.mpr fun x hx1 hx2 =>
                 (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
             have hu : (s.1 ∩ t.1) ∪ (t.1 \ s.1) = t.1 := by
               ext x
               simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
               tauto
             have hc := Finset.card_union_of_disjoint hd
             rw [hu, t.2, ht] at hc
             omega⟩⟩)
      invFun := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ =>
        let hu' := Finset.mem_powersetCard.mp hu
        let hv' := Finset.mem_powersetCard.mp hv
        have hdis : Disjoint u v := Finset.disjoint_left.mpr fun x hxu hxv =>
          (Finset.mem_sdiff.mp (hv'.1 hxv)).2 (hu'.1 hxu)
        ⟨⟨u ∪ v, by
          rw [Finset.card_union_of_disjoint hdis, hu'.2, hv'.2]
          omega⟩,
         by
          have hinter : s.1 ∩ (u ∪ v) = u := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hxs, hxu | hxv⟩
              · exact hxu
              · exact absurd hxs (Finset.mem_sdiff.mp (hv'.1 hxv)).2
            · intro hxu
              exact ⟨hu'.1 hxu, Or.inl hxu⟩
          rw [hinter, hu'.2]⟩
      left_inv := fun ⟨⟨t, ht1⟩, ht2⟩ => by
        refine Subtype.ext (Subtype.ext ?_)
        ext x
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
      right_inv := fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ => by
        have hu' := (Finset.mem_powersetCard.mp hu).1
        have hv' := (Finset.mem_powersetCard.mp hv).1
        apply Prod.ext
        · refine Subtype.ext ?_
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hxs, hxu | hxv⟩
            · exact hxu
            · exact absurd hxs (Finset.mem_sdiff.mp (hv' hxv)).2
          · intro hxu
            exact ⟨hu' hxu, Or.inl hxu⟩
        · refine Subtype.ext ?_
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hxu | hxv, hnxs⟩
            · exact absurd (hu' hxu) hnxs
            · exact hxv
          · intro hxv
            exact ⟨Or.inr hxv, (Finset.mem_sdiff.mp (hv' hxv)).2⟩ }
  rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_powersetCard, s.2,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, s.2]

private lemma sum_overlap {n b : ℕ} (s : Seed n b) :
    ∑ t : Seed n b, 2 ^ (s.1 ∩ t.1).card.choose 2 =
      ∑ j ∈ Finset.range (b + 1), b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2 := by
  have hmaps : ∀ t ∈ (Finset.univ : Finset (Seed n b)),
      (s.1 ∩ t.1).card ∈ Finset.range (b + 1) := fun t _ => by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact (Finset.card_le_card Finset.inter_subset_left).trans s.2.le
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcongr : ∑ t ∈ Finset.univ.filter (fun t : Seed n b => (s.1 ∩ t.1).card = j),
      2 ^ (s.1 ∩ t.1).card.choose 2 =
      ∑ _t ∈ Finset.univ.filter (fun t : Seed n b => (s.1 ∩ t.1).card = j), 2 ^ j.choose 2 :=
    Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, card_seed_inter_eq s hjb]

private lemma sum_X_sq {n b : ℕ} :
    (∑ H : SimpleGraph (Fin n), (X (n := n) (b := b) H) ^ 2) * 2 ^ (2 * b.choose 2) =
      2 ^ (n.choose 2) * (n.choose b *
        ∑ j ∈ Finset.range (b + 1), b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2) := by
  have hsq (H : SimpleGraph (Fin n)) :
      (X (n := n) (b := b) H) ^ 2 =
        ∑ s : Seed n b, ∑ t : Seed n b, if Indep H s ∧ Indep H t then 1 else 0 := by
    rw [sq, X, Finset.card_filter, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> simp_all
  have hinner (s t : Seed n b) :
      (∑ H : SimpleGraph (Fin n), if Indep H s ∧ Indep H t then 1 else 0) * 2 ^ (2 * b.choose 2) =
        2 ^ (n.choose 2) * 2 ^ (s.1 ∩ t.1).card.choose 2 := by
    rw [← Finset.card_filter, card_indep_pair, ← pow_add, ← pow_add]
    congr 1
    have hle1 : (edgeSubset s.1 ∪ edgeSubset t.1).card ≤ n.choose 2 := by
      calc (edgeSubset s.1 ∪ edgeSubset t.1).card
          ≤ (Finset.univ : Finset (D n)).card := Finset.card_le_univ _
        _ = n.choose 2 := by rw [Finset.card_univ, Sym2.card_subtype_not_diag, Fintype.card_fin]
    have hinc := Finset.card_union_add_card_inter (edgeSubset s.1) (edgeSubset t.1)
    rw [← edgeSubset_inter, card_edgeSubset, card_edgeSubset, card_edgeSubset, s.2, t.2] at hinc
    omega
  calc (∑ H : SimpleGraph (Fin n), (X (n := n) (b := b) H) ^ 2) * 2 ^ (2 * b.choose 2)
      = (∑ H : SimpleGraph (Fin n), ∑ s : Seed n b, ∑ t : Seed n b,
          if Indep H s ∧ Indep H t then 1 else 0) * 2 ^ (2 * b.choose 2) := by
          simp_rw [hsq]
    _ = (∑ s : Seed n b, ∑ t : Seed n b, ∑ H : SimpleGraph (Fin n),
          if Indep H s ∧ Indep H t then 1 else 0) * 2 ^ (2 * b.choose 2) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ s : Seed n b, ∑ t : Seed n b,
          (∑ H : SimpleGraph (Fin n), if Indep H s ∧ Indep H t then 1 else 0) *
            2 ^ (2 * b.choose 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
    _ = ∑ s : Seed n b, ∑ t : Seed n b, 2 ^ (n.choose 2) * 2 ^ (s.1 ∩ t.1).card.choose 2 := by
          simp_rw [hinner]
    _ = 2 ^ (n.choose 2) * (n.choose b *
          ∑ j ∈ Finset.range (b + 1), b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2) := by
          simp_rw [← Finset.mul_sum, sum_overlap, Finset.sum_const, Finset.card_univ, card_seed,
            smul_eq_mul]

private lemma one_step_bound {n b : ℕ} (hb : b ≤ n) (E : SimpleGraph (Fin n) → Prop) :
    let A := ∑ j ∈ Finset.range (b + 1), b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let freq1 := fun P : SimpleGraph (Fin n) × Seed n b → Prop =>
      ((Finset.univ.filter P).card : ℝ) / Fintype.card (SimpleGraph (Fin n) × Seed n b)
    0 ≤ (A : ℝ) / n.choose b - 1 ∧
      |freq1 (fun p => E (step p.1 p.2)) - freq1 (fun p => E p.1)| ≤
        Real.sqrt (((A : ℝ) / n.choose b - 1) / 4) := by
  intro A freq1
  have hNS_pos_nat : 0 < n.choose b := Nat.choose_pos hb
  have hNS_pos : (0 : ℝ) < n.choose b := by exact_mod_cast hNS_pos_nat
  have hNG_pos : (0 : ℝ) < (2 ^ (n.choose 2) : ℝ) := by positivity
  have hble : b.choose 2 ≤ n.choose 2 := Nat.choose_le_choose 2 hb
  let q : SimpleGraph (Fin n) → ℝ := fun H =>
    (X (n := n) (b := b) H : ℝ) * (2 ^ (b.choose 2) : ℝ) / (n.choose b : ℝ)
  let d : SimpleGraph (Fin n) → ℝ := fun H => q H - 1
  have hsum_q : ∑ H : SimpleGraph (Fin n), q H = (2 ^ (n.choose 2) : ℝ) := by
    simp only [q, ← Finset.sum_div, ← Finset.sum_mul]
    have hX : (∑ H : SimpleGraph (Fin n), (X (n := n) (b := b) H : ℝ)) =
        (n.choose b : ℝ) * (2 ^ (n.choose 2 - b.choose 2) : ℝ) := by
      exact_mod_cast sum_X (n := n) (b := b)
    rw [hX, mul_assoc, ← pow_add, Nat.sub_add_cancel hble]
    field_simp
  have hsum_d : ∑ H : SimpleGraph (Fin n), d H = 0 := by
    simp only [d, Finset.sum_sub_distrib, hsum_q, Finset.sum_const, Finset.card_univ,
      card_simpleGraph, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hsum_q_sq : ∑ H : SimpleGraph (Fin n), (q H) ^ 2 =
      (2 ^ (n.choose 2) : ℝ) * ((A : ℝ) / (n.choose b : ℝ)) := by
    have hq2 (H : SimpleGraph (Fin n)) :
        (q H) ^ 2 = ((X (n := n) (b := b) H : ℝ) ^ 2 * (2 ^ (2 * b.choose 2) : ℝ)) /
          ((n.choose b : ℝ) ^ 2) := by
      simp only [q, div_pow, mul_pow]
      congr 1
      rw [← pow_mul, mul_comm (b.choose 2) 2]
    simp_rw [hq2, ← Finset.sum_div, ← Finset.sum_mul]
    have hX2 : (∑ H : SimpleGraph (Fin n), (X (n := n) (b := b) H : ℝ) ^ 2) *
        (2 ^ (2 * b.choose 2) : ℝ) =
        (2 ^ (n.choose 2) : ℝ) * ((n.choose b : ℝ) * (A : ℝ)) := by
      exact_mod_cast sum_X_sq (n := n) (b := b)
    rw [hX2]
    field_simp
  have hsum_d_sq : ∑ H : SimpleGraph (Fin n), (d H) ^ 2 =
      (2 ^ (n.choose 2) : ℝ) * ((A : ℝ) / (n.choose b : ℝ) - 1) := by
    have hd2 (H : SimpleGraph (Fin n)) : (d H) ^ 2 = (q H) ^ 2 - 2 * q H + 1 := by
      dsimp [d]; ring
    simp_rw [hd2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_q_sq,
      hsum_q, Finset.sum_const, Finset.card_univ, card_simpleGraph, nsmul_eq_mul, mul_one]
    push_cast
    ring
  have hnonneg : 0 ≤ (A : ℝ) / (n.choose b : ℝ) - 1 := by
    have hsq : 0 ≤ ∑ H : SimpleGraph (Fin n), (d H) ^ 2 :=
      Finset.sum_nonneg fun H _ => sq_nonneg _
    rw [hsum_d_sq] at hsq
    exact nonneg_of_mul_nonneg_right hsq hNG_pos
  refine ⟨hnonneg, ?_⟩
  have hcard1 : (Finset.univ.filter fun p : SimpleGraph (Fin n) × Seed n b => E (step p.1 p.2)).card =
      ∑ H ∈ Finset.univ.filter E, X (n := n) (b := b) H * 2 ^ (b.choose 2) := by
    rw [Finset.card_filter]
    have hpt (p : SimpleGraph (Fin n) × Seed n b) :
        (if E (step p.1 p.2) then (1 : ℕ) else 0) =
          ∑ H ∈ Finset.univ.filter E, if step p.1 p.2 = H then 1 else 0 := by
      have h : (∑ H ∈ Finset.univ.filter E, if H = step p.1 p.2 then (1 : ℕ) else 0) =
          if step p.1 p.2 ∈ Finset.univ.filter E then 1 else 0 := Finset.sum_ite_eq' _ _ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [← h]
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [eq_comm]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Finset.card_filter, card_fiber_step]
  have hcard2 : (Finset.univ.filter fun p : SimpleGraph (Fin n) × Seed n b => E p.1).card =
      (Finset.univ.filter E).card * n.choose b := by
    have hf : (Finset.univ.filter fun p : SimpleGraph (Fin n) × Seed n b => E p.1) =
        (Finset.univ.filter E) ×ˢ (Finset.univ : Finset (Seed n b)) := by
      ext p; simp
    rw [hf, Finset.card_product, Finset.card_univ, card_seed]
  have hden : (Fintype.card (SimpleGraph (Fin n) × Seed n b) : ℝ) =
      (2 ^ (n.choose 2) : ℝ) * (n.choose b : ℝ) := by
    rw [Fintype.card_prod, card_simpleGraph, card_seed]
    push_cast
    ring
  have hdiff : freq1 (fun p => E (step p.1 p.2)) - freq1 (fun p => E p.1) =
      (∑ H ∈ Finset.univ.filter E, d H) / (2 ^ (n.choose 2) : ℝ) := by
    dsimp [freq1]
    rw [hcard1, hcard2, hden]
    push_cast
    simp only [d, q, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Finset.sum_div, ← Finset.sum_mul]
    field_simp
  rw [hdiff, abs_div, abs_of_pos hNG_pos]
  let S := Finset.univ.filter E
  have hsplit : ∑ H ∈ S, d H + ∑ H ∈ Sᶜ, d H = 0 := by
    rw [Finset.sum_add_sum_compl, hsum_d]
  have h1 : |∑ H ∈ S, d H| ≤ ∑ H ∈ S, |d H| := Finset.abs_sum_le_sum_abs _ _
  have h2 : |∑ H ∈ S, d H| ≤ ∑ H ∈ Sᶜ, |d H| := by
    have heq : ∑ H ∈ S, d H = - ∑ H ∈ Sᶜ, d H := eq_neg_of_add_eq_zero_left hsplit
    rw [heq, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have hhalf : 2 * |∑ H ∈ S, d H| ≤ ∑ H : SimpleGraph (Fin n), |d H| := by
    calc 2 * |∑ H ∈ S, d H| = |∑ H ∈ S, d H| + |∑ H ∈ S, d H| := two_mul _
      _ ≤ ∑ H ∈ S, |d H| + ∑ H ∈ Sᶜ, |d H| := add_le_add h1 h2
      _ = ∑ H : SimpleGraph (Fin n), |d H| := Finset.sum_add_sum_compl _ _
  have hcs : (∑ H : SimpleGraph (Fin n), |d H|) ^ 2 ≤
      (2 ^ (n.choose 2) : ℝ) ^ 2 * ((A : ℝ) / (n.choose b : ℝ) - 1) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SimpleGraph (Fin n)))
      (fun H => |d H|) (fun _ => (1 : ℝ))
    simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, card_simpleGraph,
      nsmul_eq_mul, hsum_d_sq] at h
    push_cast at h
    calc (∑ H : SimpleGraph (Fin n), |d H|) ^ 2
        ≤ (2 ^ (n.choose 2) : ℝ) * ((A : ℝ) / (n.choose b : ℝ) - 1) * (2 ^ (n.choose 2) : ℝ) := h
      _ = (2 ^ (n.choose 2) : ℝ) ^ 2 * ((A : ℝ) / (n.choose b : ℝ) - 1) := by ring
  have hsq_le : (|∑ H ∈ S, d H| / (2 ^ (n.choose 2) : ℝ)) ^ 2 ≤
      ((A : ℝ) / (n.choose b : ℝ) - 1) / 4 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)]
    calc |∑ H ∈ S, d H| ^ 2 * 4 = (2 * |∑ H ∈ S, d H|) ^ 2 := by ring
      _ ≤ (∑ H : SimpleGraph (Fin n), |d H|) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hhalf 2
      _ ≤ (2 ^ (n.choose 2) : ℝ) ^ 2 * ((A : ℝ) / (n.choose b : ℝ) - 1) := hcs
      _ = ((A : ℝ) / (n.choose b : ℝ) - 1) * (2 ^ (n.choose 2) : ℝ) ^ 2 := by ring
  exact Real.le_sqrt_of_sq_le hsq_le

private def plantK {n b : ℕ} (k : ℕ) (G : SimpleGraph (Fin n)) (f : Fin k → Seed n b) :
    SimpleGraph (Fin n) :=
  G.deleteEdges {e | ∃ i : Fin k, ∀ v ∈ e, v ∈ (f i).1}

private lemma plantK_zero {n b : ℕ} (G : SimpleGraph (Fin n)) (f : Fin 0 → Seed n b) :
    plantK 0 G f = G := by
  apply SimpleGraph.edgeSet_inj.mp
  rw [plantK, SimpleGraph.edgeSet_deleteEdges]
  ext e
  simp

private lemma plantK_succ {n b k : ℕ} (G : SimpleGraph (Fin n)) (s : Seed n b)
    (g : Fin k → Seed n b) :
    plantK (k + 1) G (Fin.cons s g) = plantK k (step G s) g := by
  apply SimpleGraph.edgeSet_inj.mp
  simp only [plantK, step, SimpleGraph.edgeSet_deleteEdges]
  ext e
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_exists, Fin.forall_fin_succ, Fin.cons_zero,
    Fin.cons_succ]
  tauto

private lemma hybrid_bound {n b : ℕ} (hb : b ≤ n) :
    let A := ∑ j ∈ Finset.range (b + 1), b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let δ := Real.sqrt (((A : ℝ) / n.choose b - 1) / 4)
    ∀ (k : ℕ) (E : SimpleGraph (Fin n) → Prop),
      let freqK := fun P : SimpleGraph (Fin n) × (Fin k → Seed n b) → Prop =>
        ((Finset.univ.filter P).card : ℝ) / Fintype.card (SimpleGraph (Fin n) × (Fin k → Seed n b))
      |freqK (fun z => E (plantK k z.1 z.2)) - freqK (fun z => E z.1)| ≤ (k : ℝ) * δ := by
  intro A δ k
  have : Nonempty (Seed n b) := seed_nonempty hb
  induction k with
  | zero =>
    intro E freqK
    have heq : (fun z : SimpleGraph (Fin n) × (Fin 0 → Seed n b) => E (plantK 0 z.1 z.2)) =
        (fun z => E z.1) := by
      funext z
      rw [plantK_zero]
    rw [heq, sub_self, abs_zero]
    simp
  | succ k ih =>
    intro E freqK
    let eqv : SimpleGraph (Fin n) × (Fin (k + 1) → Seed n b) ≃
        (SimpleGraph (Fin n) × Seed n b) × (Fin k → Seed n b) :=
      { toFun := fun ⟨G, f⟩ => ((G, f 0), fun i => f i.succ)
        invFun := fun ⟨⟨G, s⟩, g⟩ => (G, Fin.cons s g)
        left_inv := fun ⟨G, f⟩ => Prod.ext rfl (Fin.cons_self_tail f)
        right_inv := fun ⟨⟨G, s⟩, g⟩ => rfl }
    let Ω' := (SimpleGraph (Fin n) × Seed n b) × (Fin k → Seed n b)
    let freq' : (Ω' → Prop) → ℝ := fun P =>
      ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω'
    have htrans (P : SimpleGraph (Fin n) × (Fin (k + 1) → Seed n b) → Prop) :
        freqK P = freq' (fun w => P (eqv.symm w)) := by
      dsimp [freqK, freq']
      congr 1
      · norm_cast
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨eqv x, by simpa using hx⟩
            invFun := fun ⟨w, hw⟩ => ⟨eqv.symm w, hw⟩
            left_inv := fun ⟨x, _⟩ => Subtype.ext (eqv.symm_apply_apply x)
            right_inv := fun ⟨w, _⟩ => Subtype.ext (eqv.apply_symm_apply w) }
      · norm_cast
        exact Fintype.card_congr eqv
    let P₁ : Ω' → Prop := fun w => E (plantK k (step w.1.1 w.1.2) w.2)
    let P₂ : Ω' → Prop := fun w => E (plantK k w.1.1 w.2)
    let P₃ : Ω' → Prop := fun w => E w.1.1
    have hE1 : freqK (fun z => E (plantK (k + 1) z.1 z.2)) = freq' P₁ := by
      rw [htrans]
      congr 1
      funext ⟨⟨G, s⟩, g⟩
      exact propext (by simp [eqv, P₁, plantK_succ])
    have hE3 : freqK (fun z => E z.1) = freq' P₃ := by
      rw [htrans]
      rfl
    have h12 : |freq' P₁ - freq' P₂| ≤ δ := by
      let freq1 : (SimpleGraph (Fin n) × Seed n b → Prop) → ℝ := fun Q =>
        ((Finset.univ.filter Q).card : ℝ) / Fintype.card (SimpleGraph (Fin n) × Seed n b)
      have havg (Q : Ω' → Prop) :
          freq' Q = (∑ g : Fin k → Seed n b, freq1 (fun p => Q (p, g))) /
            Fintype.card (Fin k → Seed n b) := by
        dsimp [freq', freq1]
        rw [Finset.card_filter, Fintype.sum_prod_type_right]
        simp_rw [← Finset.card_filter]
        push_cast
        rw [Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]
      rw [havg P₁, havg P₂, ← sub_div, ← Finset.sum_sub_distrib, abs_div]
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin k → Seed n b) := by
        rw [Fintype.card_fun, card_seed]
        have := Nat.choose_pos hb
        positivity
      rw [abs_of_pos hcard_pos, div_le_iff₀ hcard_pos]
      calc |∑ g : Fin k → Seed n b, (freq1 (fun p => P₁ (p, g)) - freq1 (fun p => P₂ (p, g)))|
          ≤ ∑ g : Fin k → Seed n b, |freq1 (fun p => P₁ (p, g)) - freq1 (fun p => P₂ (p, g))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _g : Fin k → Seed n b, δ := by
            refine Finset.sum_le_sum fun g _ => ?_
            exact (one_step_bound hb (fun H => E (plantK k H g))).2
        _ = δ * Fintype.card (Fin k → Seed n b) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    have h23 : |freq' P₂ - freq' P₃| ≤ (k : ℝ) * δ := by
      let eqv2 : Ω' ≃ (SimpleGraph (Fin n) × (Fin k → Seed n b)) × Seed n b :=
        { toFun := fun ⟨⟨G, s⟩, g⟩ => ((G, g), s)
          invFun := fun ⟨⟨G, g⟩, s⟩ => ((G, s), g)
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
      have hm (Q : SimpleGraph (Fin n) × (Fin k → Seed n b) → Prop) :
          freq' (fun w => Q (w.1.1, w.2)) =
            ((Finset.univ.filter Q).card : ℝ) / Fintype.card (SimpleGraph (Fin n) × (Fin k → Seed n b)) := by
        dsimp [freq']
        have hcardQ : (Finset.univ.filter fun w : Ω' => Q (w.1.1, w.2)).card =
            (Finset.univ.filter Q).card * Fintype.card (Seed n b) := by
          rw [← Fintype.card_subtype]
          have eqvQ : {w : Ω' // Q (w.1.1, w.2)} ≃
              {z : SimpleGraph (Fin n) × (Fin k → Seed n b) // Q z} × Seed n b :=
            { toFun := fun ⟨⟨⟨G, s⟩, g⟩, h⟩ => (⟨(G, g), h⟩, s)
              invFun := fun ⟨⟨⟨G, g⟩, h⟩, s⟩ => ⟨((G, s), g), h⟩
              left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
              right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl }
          rw [Fintype.card_congr eqvQ, Fintype.card_prod, Fintype.card_subtype]
        have hcardΩ : Fintype.card Ω' =
            Fintype.card (SimpleGraph (Fin n) × (Fin k → Seed n b)) * Fintype.card (Seed n b) := by
          rw [Fintype.card_congr eqv2, Fintype.card_prod]
        rw [hcardQ, hcardΩ]
        push_cast
        have hpos : (Fintype.card (Seed n b) : ℝ) ≠ 0 := by
          rw [card_seed]
          exact_mod_cast (Nat.choose_pos hb).ne'
        exact mul_div_mul_right _ _ hpos
      rw [hm (fun z => E (plantK k z.1 z.2)), hm (fun z => E z.1)]
      exact ih E
    rw [hE1, hE3]
    calc |freq' P₁ - freq' P₃|
        = |(freq' P₁ - freq' P₂) + (freq' P₂ - freq' P₃)| := by ring_nf
      _ ≤ |freq' P₁ - freq' P₂| + |freq' P₂ - freq' P₃| := abs_add_le _ _
      _ ≤ δ + (k : ℝ) * δ := add_le_add h12 h23
      _ = ((k + 1 : ℕ) : ℝ) * δ := by push_cast; ring

theorem main : OMA.R_erdos_1156_R1.H1 := by
  intro n b h hb A Seeds Ω plant freq hbudget E
  have hnonneg := (one_step_bound hb E).1
  have hA_le : n.choose b ≤ A := by
    have hNS_pos : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
    have : (1 : ℝ) ≤ (A : ℝ) / n.choose b := by linarith
    exact_mod_cast (one_le_div hNS_pos).mp this
  have hbound := hybrid_bound (n := n) (b := b) hb h E
  have hcast : ((A - n.choose b : ℕ) : ℝ) = (A : ℝ) - n.choose b := by
    rw [Nat.cast_sub hA_le]
  have hbudR : 16 * (h : ℝ) ^ 2 * ((A : ℝ) - n.choose b) ≤ n.choose b := by
    have hle : ((16 * h ^ 2 * (A - n.choose b) : ℕ) : ℝ) ≤ (n.choose b : ℝ) := by
      exact_mod_cast hbudget
    push_cast at hle
    rw [hcast] at hle
    exact hle
  have hNS_pos : (0 : ℝ) < n.choose b := by exact_mod_cast Nat.choose_pos hb
  have hsq : ((h : ℝ) * Real.sqrt (((A : ℝ) / n.choose b - 1) / 4)) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hexp : (h : ℝ) ^ 2 * (((A : ℝ) / n.choose b - 1) / 4) =
        (16 * (h : ℝ) ^ 2 * ((A : ℝ) - n.choose b)) / (64 * n.choose b) := by
      field_simp
      ring
    rw [hexp, div_le_iff₀ (by positivity)]
    linarith
  have hmul_le : (h : ℝ) * Real.sqrt (((A : ℝ) / n.choose b - 1) / 4) ≤ 1 / 8 := by
    nlinarith [Real.sqrt_nonneg (((A : ℝ) / n.choose b - 1) / 4)]
  exact hbound.trans hmul_le

end OMA.Erdos1156R1H1

theorem OMA.solution : OMA.R_erdos_1156_R1.H1 := OMA.Erdos1156R1H1.main
