import OMAStatements.S_mo_236203
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-236203
- discovered_by_model: spec_grp_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>ferrers=conj_inv;pos3=pos1</ACT><OBS><OK=1><SOLVED=1>ferr
-/

open OMA.S_mo_236203

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  have hpos_ge_one : ∀ (g : ℕ → ℕ) (x : ℕ), 1 ≤ x → 1 ≤ Pos g x := by
    intro g x hx
    unfold Pos
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx, le_rfl⟩, rfl⟩⟩
  have hexists_nth : ∀ (A : Finset ℕ) (c : ℕ), 1 ≤ c → c ≤ A.card →
      ∃ x ∈ A, (A.filter (· ≤ x)).card = c := by
    intro A c hc1 hcA
    let e := A.orderEmbOfFin rfl
    have hlt : c - 1 < A.card := by omega
    refine ⟨e ⟨c - 1, hlt⟩, Finset.orderEmbOfFin_mem A rfl ⟨c - 1, hlt⟩, ?_⟩
    have hbij : (A.filter (· ≤ e ⟨c - 1, hlt⟩)).card =
        ((Finset.univ : Finset (Fin A.card)).filter (fun i => i.1 ≤ c - 1)).card := by
      symm
      apply Finset.card_bij (fun i _ => e i)
      · intro i hi
        rw [Finset.mem_filter] at hi ⊢
        refine ⟨Finset.orderEmbOfFin_mem A rfl i, ?_⟩
        exact e.monotone (show i ≤ ⟨c - 1, hlt⟩ from hi.2)
      · intro i₁ _ i₂ _ h
        exact e.injective h
      · intro b hb
        rw [Finset.mem_filter] at hb
        obtain ⟨i, rfl⟩ : ∃ i : Fin A.card, e i = b := by
          have hmem : b ∈ Set.range e := by
            rw [Finset.range_orderEmbOfFin]
            exact hb.1
          exact hmem
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
        exact (e.le_iff_le.mp hb.2)
    rw [hbij]
    have hcard : ((Finset.univ : Finset (Fin A.card)).filter (fun i => i.1 ≤ c - 1)).card =
        (Finset.range c).card := by
      apply Finset.card_bij (fun i _ => i.1)
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        omega
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨⟨k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    rw [hcard, Finset.card_range]
  have hferrers : ∀ (g : ℕ → ℕ) (m c : ℕ), 1 ≤ c →
      ((Finset.Icc 1 m).filter (fun x => Pos g x = c)).card =
      (((Finset.Icc 1 m).image g).filter
        (fun y => c ≤ ((Finset.Icc 1 m).filter (fun z => g z = y)).card)).card := by
    intro g m c hc1
    apply Finset.card_bij (fun x _ => g x)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_image.mpr ⟨x, hx.1, rfl⟩, ?_⟩
      rw [← hx.2]
      unfold Pos
      apply Finset.card_le_card
      intro z hz
      rw [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
      rw [Finset.mem_Icc] at hx
      exact ⟨⟨hz.1.1, le_trans hz.1.2 hx.1.2⟩, hz.2⟩
    · intro x₁ hx₁ x₂ hx₂ hgx
      rw [Finset.mem_filter] at hx₁ hx₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hss : (Finset.Icc 1 x₁).filter (fun z => g z = g x₁) ⊂
            (Finset.Icc 1 x₂).filter (fun z => g z = g x₂) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            rw [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
            exact ⟨⟨hz.1.1, le_trans hz.1.2 (le_of_lt hlt)⟩, hz.2.trans hgx⟩
          · intro heq
            have hx2_mem : x₂ ∈ (Finset.Icc 1 x₂).filter (fun z => g z = g x₂) := by
              rw [Finset.mem_filter, Finset.mem_Icc]
              rw [Finset.mem_Icc] at hx₂
              exact ⟨⟨hx₂.1.1, le_rfl⟩, rfl⟩
            rw [← heq, Finset.mem_filter, Finset.mem_Icc] at hx2_mem
            omega
        have hlt_card : Pos g x₁ < Pos g x₂ := Finset.card_lt_card hss
        omega
      · have hss : (Finset.Icc 1 x₂).filter (fun z => g z = g x₂) ⊂
            (Finset.Icc 1 x₁).filter (fun z => g z = g x₁) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro z hz
            rw [Finset.mem_filter, Finset.mem_Icc] at hz ⊢
            exact ⟨⟨hz.1.1, le_trans hz.1.2 (le_of_lt hlt)⟩, hz.2.trans hgx.symm⟩
          · intro heq
            have hx1_mem : x₁ ∈ (Finset.Icc 1 x₁).filter (fun z => g z = g x₁) := by
              rw [Finset.mem_filter, Finset.mem_Icc]
              rw [Finset.mem_Icc] at hx₁
              exact ⟨⟨hx₁.1.1, le_rfl⟩, rfl⟩
            rw [← heq, Finset.mem_filter, Finset.mem_Icc] at hx1_mem
            omega
        have hlt_card : Pos g x₂ < Pos g x₁ := Finset.card_lt_card hss
        omega
    · intro y hy
      rw [Finset.mem_filter] at hy
      obtain ⟨x, hxA, hxcard⟩ := hexists_nth ((Finset.Icc 1 m).filter (fun z => g z = y)) c hc1 hy.2
      rw [Finset.mem_filter] at hxA
      refine ⟨x, Finset.mem_filter.mpr ⟨hxA.1, ?_⟩, hxA.2⟩
      unfold Pos
      rw [hxA.2, ← hxcard]
      congr 1
      ext z
      simp only [Finset.mem_filter, Finset.mem_Icc]
      rw [Finset.mem_Icc] at hxA
      constructor
      · intro ⟨⟨h1, h2⟩, hgz⟩
        exact ⟨⟨⟨h1, le_trans h2 hxA.1.2⟩, hgz⟩, h2⟩
      · intro ⟨⟨⟨h1, _⟩, hgz⟩, h2⟩
        exact ⟨⟨h1, h2⟩, hgz⟩
  intro f n hn
  set k := Pos f n
  have hk1 : 1 ≤ k := hpos_ge_one f n hn
  have hpp1 : 1 ≤ Pos (Pos f) n := hpos_ge_one (Pos f) n hn
  have hstep1 : Pos (Pos (Pos f)) n =
      (((Finset.Icc 1 n).image (Pos f)).filter
        (fun c => Pos (Pos f) n ≤ ((Finset.Icc 1 n).filter (fun x => Pos f x = c)).card)).card := by
    unfold Pos
    exact hferrers (Pos f) n (Pos (Pos f) n) hpp1
  rw [hstep1]
  have hset_eq :
      (((Finset.Icc 1 n).image (Pos f)).filter
        (fun c => Pos (Pos f) n ≤ ((Finset.Icc 1 n).filter (fun x => Pos f x = c)).card)) =
      Finset.Icc 1 k := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro ⟨hcmem, hcle⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hcmem
      rw [Finset.mem_Icc] at hx
      have hc1 : 1 ≤ Pos f x := hpos_ge_one f x hx.1
      refine ⟨hc1, ?_⟩
      by_contra hgt
      push_neg at hgt
      have h1 := hferrers f n (Pos f x) hc1
      have h2 := hferrers f n k hk1
      have hpp_eq : Pos (Pos f) n = ((Finset.Icc 1 n).filter (fun z => Pos f z = k)).card := rfl
      rw [hpp_eq, h2, h1] at hcle
      have hss : (((Finset.Icc 1 n).image f).filter
            (fun y => Pos f x ≤ ((Finset.Icc 1 n).filter (fun z => f z = y)).card)) ⊂
          (((Finset.Icc 1 n).image f).filter
            (fun y => k ≤ ((Finset.Icc 1 n).filter (fun z => f z = y)).card)) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro y hy
          rw [Finset.mem_filter] at hy ⊢
          exact ⟨hy.1, le_trans (le_of_lt hgt) hy.2⟩
        · intro heq
          have hfn_mem : f n ∈ (((Finset.Icc 1 n).image f).filter
              (fun y => k ≤ ((Finset.Icc 1 n).filter (fun z => f z = y)).card)) := by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, rfl⟩, le_rfl⟩
          rw [← heq, Finset.mem_filter] at hfn_mem
          have hmult_fn : ((Finset.Icc 1 n).filter (fun z => f z = f n)).card = k := rfl
          omega
      have hlt_card := Finset.card_lt_card hss
      omega
    · intro ⟨hc1, hck⟩
      have hcmem : c ∈ (Finset.Icc 1 n).image (Pos f) := by
        have hfn_card : c ≤ ((Finset.Icc 1 n).filter (fun z => f z = f n)).card := hck
        obtain ⟨x, hxA, hxcard⟩ := hexists_nth ((Finset.Icc 1 n).filter (fun z => f z = f n)) c hc1 hfn_card
        rw [Finset.mem_filter] at hxA
        refine Finset.mem_image.mpr ⟨x, hxA.1, ?_⟩
        unfold Pos
        rw [hxA.2, ← hxcard]
        congr 1
        ext z
        simp only [Finset.mem_filter, Finset.mem_Icc]
        rw [Finset.mem_Icc] at hxA
        constructor
        · intro ⟨⟨h1, h2⟩, hfz⟩
          exact ⟨⟨⟨h1, le_trans h2 hxA.1.2⟩, hfz⟩, h2⟩
        · intro ⟨⟨⟨h1, _⟩, hfz⟩, h2⟩
          exact ⟨⟨h1, h2⟩, hfz⟩
      refine ⟨hcmem, ?_⟩
      have h1 := hferrers f n c hc1
      have h2 := hferrers f n k hk1
      have hpp_eq : Pos (Pos f) n = ((Finset.Icc 1 n).filter (fun z => Pos f z = k)).card := rfl
      rw [hpp_eq, h2, h1]
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, le_trans hck hy.2⟩
  rw [hset_eq, Nat.card_Icc]
  omega
