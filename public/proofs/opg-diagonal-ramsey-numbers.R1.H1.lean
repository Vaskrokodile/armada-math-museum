import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private lemma ramsey_exists :
    ∀ s t : ℕ, ∃ N : ℕ, ∀ (V : Type) [Fintype V], N ≤ Fintype.card V →
      ∀ G : SimpleGraph V,
        (∃ S : Finset V, G.IsNClique s S) ∨ (∃ T : Finset V, Gᶜ.IsNClique t T)
  | 0, _ => ⟨0, fun _ _ _ G => Or.inl ⟨∅, SimpleGraph.isNClique_empty.mpr rfl⟩⟩
  | _ + 1, 0 => ⟨0, fun _ _ _ G => Or.inr ⟨∅, SimpleGraph.isNClique_empty.mpr rfl⟩⟩
  | s + 1, t + 1 => by
      classical
      obtain ⟨N₁, hN₁⟩ := ramsey_exists s (t + 1)
      obtain ⟨N₂, hN₂⟩ := ramsey_exists (s + 1) t
      refine ⟨N₁ + N₂ + 1, fun V _ hcard G => ?_⟩
      have hpos : 0 < Fintype.card V := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      let A : Finset V := (Finset.univ.erase v).filter (fun w => G.Adj v w)
      let B : Finset V := (Finset.univ.erase v).filter (fun w => ¬ G.Adj v w)
      have hsum : A.card + B.card = (Finset.univ.erase v).card :=
        Finset.card_filter_add_card_filter_not (fun w => G.Adj v w)
      have herase : (Finset.univ.erase v).card = Fintype.card V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hAB : N₁ + N₂ ≤ A.card + B.card := by omega
      by_cases hA : N₁ ≤ A.card
      · have hcardA : N₁ ≤ Fintype.card {w : V // w ∈ A} := by simpa [Fintype.card_coe] using hA
        rcases hN₁ {w : V // w ∈ A} hcardA (G.induce (A : Set V)) with ⟨S, hS⟩ | ⟨T, hT⟩
        · refine Or.inl ⟨insert v (S.map (Function.Embedding.subtype _)), ?_⟩
          have hv_not_mem : v ∉ S.map (Function.Embedding.subtype _) := by
            simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
            intro w _ hw
            have hwA : w.1 ∈ A := w.2
            simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hwA
            exact hwA.1 hw
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
              Function.Embedding.coe_subtype] at hx hy
            rcases hx with rfl | ⟨⟨x', hx'A⟩, hx'S, rfl⟩
            · rcases hy with rfl | ⟨⟨y', hy'A⟩, hy'S, rfl⟩
              · exact (hxy rfl).elim
              · simp only [A, Finset.mem_filter, Finset.mem_erase] at hy'A
                exact hy'A.2
            · rcases hy with rfl | ⟨⟨y', hy'A⟩, hy'S, rfl⟩
              · simp only [A, Finset.mem_filter, Finset.mem_erase] at hx'A
                exact G.adj_symm hx'A.2
              · have hne : (⟨x', hx'A⟩ : {w : V // w ∈ A}) ≠ ⟨y', hy'A⟩ := by
                  intro h; exact hxy (congrArg Subtype.val h)
                exact hS.isClique hx'S hy'S hne
          · rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map, hS.card_eq]
        · refine Or.inr ⟨T.map (Function.Embedding.subtype _), ?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
            rcases hx with ⟨⟨x', hx'A⟩, hx'T, rfl⟩
            rcases hy with ⟨⟨y', hy'A⟩, hy'T, rfl⟩
            have hne : (⟨x', hx'A⟩ : {w : V // w ∈ A}) ≠ ⟨y', hy'A⟩ := by
              intro h; exact hxy (congrArg Subtype.val h)
            have hadj := hT.isClique hx'T hy'T hne
            exact ⟨hxy, hadj.2⟩
          · rw [Finset.card_map, hT.card_eq]
      · have hB : N₂ ≤ B.card := by omega
        have hcardB : N₂ ≤ Fintype.card {w : V // w ∈ B} := by simpa [Fintype.card_coe] using hB
        rcases hN₂ {w : V // w ∈ B} hcardB (G.induce (B : Set V)) with ⟨S, hS⟩ | ⟨T, hT⟩
        · refine Or.inl ⟨S.map (Function.Embedding.subtype _), ?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
            rcases hx with ⟨⟨x', hx'B⟩, hx'S, rfl⟩
            rcases hy with ⟨⟨y', hy'B⟩, hy'S, rfl⟩
            have hne : (⟨x', hx'B⟩ : {w : V // w ∈ B}) ≠ ⟨y', hy'B⟩ := by
              intro h; exact hxy (congrArg Subtype.val h)
            exact hS.isClique hx'S hy'S hne
          · rw [Finset.card_map, hS.card_eq]
        · refine Or.inr ⟨insert v (T.map (Function.Embedding.subtype _)), ?_⟩
          have hv_not_mem : v ∉ T.map (Function.Embedding.subtype _) := by
            simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
            intro w _ hw
            have hwB : w.1 ∈ B := w.2
            simp only [B, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hwB
            exact hwB.1 hw
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map,
              Function.Embedding.coe_subtype] at hx hy
            rcases hx with rfl | ⟨⟨x', hx'B⟩, hx'T, rfl⟩
            · rcases hy with rfl | ⟨⟨y', hy'B⟩, hy'T, rfl⟩
              · exact (hxy rfl).elim
              · simp only [B, Finset.mem_filter, Finset.mem_erase] at hy'B
                exact ⟨hxy, hy'B.2⟩
            · rcases hy with rfl | ⟨⟨y', hy'B⟩, hy'T, rfl⟩
              · simp only [B, Finset.mem_filter, Finset.mem_erase] at hx'B
                exact ⟨hxy, fun hadj => hx'B.2 (G.adj_symm hadj)⟩
              · have hne : (⟨x', hx'B⟩ : {w : V // w ∈ B}) ≠ ⟨y', hy'B⟩ := by
                  intro h; exact hxy (congrArg Subtype.val h)
                have hadj := hT.isClique hx'T hy'T hne
                exact ⟨hxy, hadj.2⟩
          · rw [Finset.card_insert_of_notMem hv_not_mem, Finset.card_map, hT.card_eq]

private lemma one_le_diagonalRamsey (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ diagonalRamsey k := by
  let S : Set ℕ := {N : ℕ | ∀ C : SimpleGraph (Fin N),
    (⊤ : SimpleGraph (Fin k)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ}
  have hne : S.Nonempty := by
    obtain ⟨N, hN⟩ := ramsey_exists k k
    refine ⟨N, fun C => ?_⟩
    have hcard : N ≤ Fintype.card (Fin N) := by simp
    rcases hN (Fin N) hcard C with ⟨cl, hcl⟩ | ⟨cl, hcl⟩
    · left
      rw [← SimpleGraph.completeGraph_eq_top]
      exact (SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hcl.not_cliqueFree
    · right
      rw [← SimpleGraph.completeGraph_eq_top]
      exact (SimpleGraph.not_cliqueFree_iff_top_isContained k).mp hcl.not_cliqueFree
  have hmem : diagonalRamsey k ∈ S := Nat.sInf_mem hne
  have hpos : diagonalRamsey k ≠ 0 := by
    intro h0
    have h0mem : 0 ∈ S := h0 ▸ hmem
    rcases h0mem (⊥ : SimpleGraph (Fin 0)) with hbot | hbot
    · obtain ⟨f⟩ := hbot
      exact Fin.elim0 (f ⟨0, hk⟩)
    · obtain ⟨f⟩ := hbot
      exact Fin.elim0 (f ⟨0, hk⟩)
  omega

theorem OMA.solution : OMA.R_opg_diagonal_ramsey_numbers_R1.H1 := by
  intro h
  let a : ℕ → ℝ := fun k => Real.log (diagonalRamsey k : ℝ) / (k : ℝ)
  have hcauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h m
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN j k hj hk) hm
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hexp : Tendsto (fun k : ℕ => Real.exp (a k)) atTop (𝓝 (Real.exp L₀)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hL₀
  refine ⟨Real.exp L₀, hexp.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hRpos : (0 : ℝ) < (diagonalRamsey k : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_diagonalRamsey k hk)
  rw [Real.rpow_def_of_pos hRpos]
  congr 1
  simp only [a]
  ring
