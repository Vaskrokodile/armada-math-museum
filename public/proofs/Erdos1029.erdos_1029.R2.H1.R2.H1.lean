import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2
import Mathlib

open Finset SimpleGraph
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  intro M m k B H hkm hmM hbound
  let bad : Finset (Fin M) → Prop := fun S =>
    H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M))
  let U : Finset (Finset (Fin M)) := (Finset.univ : Finset (Fin M)).powersetCard m
  let Ksets : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter bad
  have hU_card : U.card = M.choose m := by
    simp [U]
  have hdouble :
      ∑ T ∈ U, ((T.powersetCard k).filter bad).card =
        ∑ S ∈ Ksets, (U.filter (fun T => S ⊆ T)).card := by
    calc
      ∑ T ∈ U, ((T.powersetCard k).filter bad).card
        = ∑ T ∈ U, (Ksets.filter (fun S => S ⊆ T)).card := by
            refine Finset.sum_congr rfl fun T _ => ?_
            congr 1
            ext S
            simp [Ksets, Finset.mem_powersetCard, and_comm, and_left_comm, and_assoc]
      _ = ∑ T ∈ U, ∑ S ∈ Ksets, if S ⊆ T then 1 else 0 := by
            refine Finset.sum_congr rfl fun T _ => ?_
            rw [Finset.card_filter]
      _ = ∑ S ∈ Ksets, ∑ T ∈ U, if S ⊆ T then 1 else 0 := Finset.sum_comm
      _ = ∑ S ∈ Ksets, (U.filter (fun T => S ⊆ T)).card := by
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.card_filter]
  have hsubset_count : ∀ S ∈ Ksets, (U.filter (fun T => S ⊆ T)).card = (M - k).choose (m - k) := by
    intro S hS
    have hScard : S.card = k := by
      simp [Ksets, Finset.mem_powersetCard] at hS
      exact hS.1
    have hbij :
        (U.filter (fun T => S ⊆ T)).card =
          ((Finset.univ \ S).powersetCard (m - k)).card := by
      refine Finset.card_bij (fun T _ => T \ S) ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, U, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT
        rcases hT with ⟨hTm, hST⟩
        refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hST, hTm, hScard]
      · intro T₁ hT₁ T₂ hT₂ heq
        simp only [Finset.mem_filter] at hT₁ hT₂
        rw [← Finset.union_sdiff_of_subset hT₁.2, ← Finset.union_sdiff_of_subset hT₂.2, heq]
      · intro R hR
        rw [Finset.mem_powersetCard] at hR
        rcases hR with ⟨hRsub, hRcard⟩
        have hdisj : Disjoint S R := by
          rw [Finset.disjoint_left]
          intro x hxS hxR
          exact (Finset.mem_sdiff.mp (hRsub hxR)).2 hxS
        refine ⟨S ∪ R, ?_, Finset.union_sdiff_cancel_left hdisj⟩
        simp only [Finset.mem_filter, U, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨?_, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hScard, hRcard]
        omega
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
  have hsum_eq :
      ∑ T ∈ U, ((T.powersetCard k).filter bad).card =
        Ksets.card * (M - k).choose (m - k) := by
    rw [hdouble]
    calc
      ∑ S ∈ Ksets, (U.filter (fun T => S ⊆ T)).card
        = ∑ _S ∈ Ksets, (M - k).choose (m - k) := Finset.sum_congr rfl hsubset_count
      _ = Ksets.card * (M - k).choose (m - k) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hbinom : M.choose k * (M - k).choose (m - k) = M.choose m * m.choose k :=
    (Nat.choose_mul hkm : M.choose m * m.choose k = M.choose k * (M - k).choose (m - k)).symm
  have hsum_mul :
      M.choose k * ∑ T ∈ U, ((T.powersetCard k).filter bad).card ≤
        M.choose k * (U.card * B) := by
    calc
      M.choose k * ∑ T ∈ U, ((T.powersetCard k).filter bad).card
        = M.choose k * (Ksets.card * (M - k).choose (m - k)) := by rw [hsum_eq]
      _ = (M.choose k * (M - k).choose (m - k)) * Ksets.card := by ring
      _ = (M.choose m * m.choose k) * Ksets.card := by rw [hbinom]
      _ = M.choose m * (m.choose k * Ksets.card) := by ring
      _ ≤ M.choose m * (B * M.choose k) := Nat.mul_le_mul_left _ hbound
      _ = M.choose k * (M.choose m * B) := by ring
      _ = M.choose k * (U.card * B) := by rw [hU_card]
  have hkM_pos : 0 < M.choose k := Nat.choose_pos (le_trans hkm hmM)
  have hsum_le : ∑ T ∈ U, ((T.powersetCard k).filter bad).card ≤ ∑ _T ∈ U, B := by
    calc
      ∑ T ∈ U, ((T.powersetCard k).filter bad).card
        ≤ U.card * B := Nat.le_of_mul_le_mul_left hsum_mul hkM_pos
      _ = ∑ _T ∈ U, B := by rw [Finset.sum_const, smul_eq_mul]
  have hU_nonempty : U.Nonempty := by
    rw [← Finset.card_pos, hU_card]
    exact Nat.choose_pos hmM
  obtain ⟨T, hTU, hTB⟩ := Finset.exists_le_of_sum_le hU_nonempty hsum_le
  have hTcard : T.card = m := by
    simp only [U, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hTU
    exact hTU
  let e : Fin m ↪ Fin M := (T.orderEmbOfFin hTcard).toEmbedding
  let G : SimpleGraph (Fin m) := H.comap e
  refine ⟨G, ?_⟩
  let KG : Finset (Finset (Fin m)) :=
    ((Finset.univ : Finset (Fin m)).powersetCard k).filter
      (fun S' : Finset (Fin m) => G.IsClique (S' : Set (Fin m)) ∨ Gᶜ.IsClique (S' : Set (Fin m)))
  have himg_sub : KG.image (Finset.image e) ⊆ (T.powersetCard k).filter bad := by
    intro R hR
    rw [Finset.mem_image] at hR
    rcases hR with ⟨S', hS', rfl⟩
    simp only [KG, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS'
    rcases hS' with ⟨hS'card, hS'clique⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem T hTcard i
    · rw [Finset.card_image_of_injective S' e.injective, hS'card]
    · rcases hS'clique with hcl | hcl
      · left
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h => hxy (congrArg e h)
        exact hcl hu hv huv
      · right
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with ⟨u, hu, rfl⟩
        rcases hy with ⟨v, hv, rfl⟩
        have huv : u ≠ v := fun h => hxy (congrArg e h)
        have hGcomp : Gᶜ.Adj u v := hcl hu hv huv
        exact ⟨hxy, hGcomp.2⟩
  calc
    KG.card
      = (KG.image (Finset.image e)).card :=
          (Finset.card_image_of_injective KG (Finset.image_injective e.injective)).symm
    _ ≤ ((T.powersetCard k).filter bad).card := Finset.card_le_card himg_sub
    _ ≤ B := hTB
