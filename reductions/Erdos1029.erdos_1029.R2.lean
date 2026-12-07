import FormalConjectures.ErdosProblems.«1029»
import Mathlib

-- Reduction Erdos1029.erdos_1029.R2 of Erdős Problem 1029
-- Credit: @Saschadss

/-!
# Vertex-deletion (alteration) and quasimonotonicity reduction for Erdős Problem 1029

Reduces `Erdos1029.erdos_1029` (`R(k) / (k * 2 ^ (k / 2)) → ∞`) to two genuinely
independent combinatorial milestones:

* `H1` (Super-Spencer alteration graphs on infinitely many scales): for every `a` and `K`,
  there exists `k ≥ K` and a graph `G` on `M = 2 * ⌊a * k * 2^(k/2)⌋₊` vertices having at most
  `⌊a * k * 2^(k/2)⌋₊` monochromatic `k`-cliques (red or blue).
* `H2` (Quasimonotonicity of the normalized Ramsey ratio): there exists `C > 0` such that
  eventually for all `k ≤ m`, `R(k) / (k * 2^(k/2)) ≤ C * (R(m) / (m * 2^(m/2)))`.

Inside `main`, we prove completely in Lean 4:
1. Hitting-set lemma for nonempty finite set families (`exists_hitting_set`).
2. Erdős's Vertex-Deletion (Alteration) Theorem (`exists_cliqueFree_of_bad_cliques`):
   deleting one vertex from each monochromatic `k`-clique of a graph on `M` vertices with
   at most `B` monochromatic `k`-cliques yields a `K_k`-free and `K_k`-independent-set-free
   induced subgraph on `M - B` vertices.
3. Exact lower-bound criterion `lt_diagonalRamsey_of_cliqueFree` via Erdős–Szekeres finiteness.
4. Combination of unboundedness (`H1` + alteration) and quasimonotonicity (`H2`) to deduce
   `Tendsto (fun k => (diagonalRamsey k : ℝ) / (k * 2 ^ (k / 2))) atTop atTop`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2

open Filter Finset SimpleGraph
open scoped Classical

/-- Super-Spencer vertex-deletion graphs on infinitely many clique sizes `k`:
on `2 * ⌊a * k * 2^(k/2)⌋₊` vertices there is a graph with at most `⌊a * k * 2^(k/2)⌋₊`
monochromatic `k`-cliques (in `G` or `Gᶜ`). -/
def H1 : Prop :=
  ∀ a K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ G : SimpleGraph (Fin (2 * n)),
      (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
        (fun S : Finset (Fin (2 * n)) =>
          G.IsClique (S : Set (Fin (2 * n))) ∨ Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n

/-- Quasimonotonicity of the normalized diagonal Ramsey ratio `R(k) / (k * 2^(k/2))`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ m : ℕ, k ≤ m →
    (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) ≤
      C * ((SimpleGraph.diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2)))

lemma exists_hitting_set {α : Type*} (bad : Finset (Finset α))
    (hne : ∀ S ∈ bad, S.Nonempty) :
    ∃ hit : Finset α, hit.card ≤ bad.card ∧ ∀ S ∈ bad, ∃ v ∈ hit, v ∈ S := by
  induction bad using Finset.induction_on with
  | empty =>
    exact ⟨∅, le_rfl, by simp⟩
  | @insert S bad hS ih =>
    obtain ⟨hit, hcard, hhit⟩ := ih (fun T hT => hne T (Finset.mem_insert_of_mem hT))
    obtain ⟨v, hv⟩ := hne S (Finset.mem_insert_self S bad)
    refine ⟨insert v hit, ?_, ?_⟩
    · calc
        (insert v hit).card ≤ hit.card + 1 := Finset.card_insert_le v hit
        _ ≤ bad.card + 1 := Nat.add_le_add_right hcard 1
        _ = (insert S bad).card := (Finset.card_insert_of_notMem hS).symm
    · intro T hT
      rcases Finset.mem_insert.mp hT with rfl | hTbad
      · exact ⟨v, Finset.mem_insert_self v hit, hv⟩
      · obtain ⟨w, hw_hit, hw_T⟩ := hhit T hTbad
        exact ⟨w, Finset.mem_insert_of_mem hw_hit, hw_T⟩

lemma exists_cliqueFree_of_bad_cliques {M k B : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin M))
    (hbad : (((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)) ∨ Gᶜ.IsClique (S : Set (Fin M)))).card ≤ B) :
    ∃ G' : SimpleGraph (Fin (M - B)), G'.CliqueFree k ∧ G'ᶜ.CliqueFree k := by
  let bad : Finset (Finset (Fin M)) :=
    ((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) => G.IsClique (S : Set (Fin M)) ∨ Gᶜ.IsClique (S : Set (Fin M)))
  have hne : ∀ S ∈ bad, S.Nonempty := by
    intro S hS
    have hcard : S.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨hit, hhit_card, hhit⟩ := exists_hitting_set bad hne
  let keep : Finset (Fin M) := Finset.univ \ hit
  have hkeep_card : M - B ≤ keep.card := by
    have hsdiff : keep.card = M - hit.card := by
      dsimp [keep]
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : hit.card ≤ B := hhit_card.trans hbad
    omega
  let e : Fin (M - B) ↪ Fin M :=
    (Fin.castLEEmb hkeep_card).trans
      ((keep.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _))
  have he_keep : ∀ x : Fin (M - B), e x ∈ keep := fun x =>
    (keep.equivFin.symm (Fin.castLEEmb hkeep_card x)).property
  let G' : SimpleGraph (Fin (M - B)) := G.comap e
  refine ⟨G', ?_, ?_⟩
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : G.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      exact hT.1 hx hy hxy
    have hSbad : S ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, Or.inl hScl⟩
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit
  · intro T hT
    let S : Finset (Fin M) := T.image e
    have hScard : S.card = k := by
      rw [Finset.card_image_of_injective T e.injective, hT.2]
    have hScl : Gᶜ.IsClique (S : Set (Fin M)) := by
      intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
      have hxy : x ≠ y := fun h => huv (congrArg e h)
      have hadj : G'ᶜ.Adj x y := hT.1 hx hy hxy
      rw [SimpleGraph.compl_adj] at hadj ⊢
      exact ⟨huv, hadj.2⟩
    have hSbad : S ∈ bad :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩, Or.inr hScl⟩
    obtain ⟨v, hv_hit, hv_S⟩ := hhit S hSbad
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hv_S
    exact (Finset.mem_sdiff.mp (he_keep x)).2 hv_hit

lemma forcesClique_mono {n m k : ℕ} (hnm : n ≤ m)
    (hn : ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)) :
    ∀ G : SimpleGraph (Fin m), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let e : Fin n ↪ Fin m := Fin.castLEEmb hnm
  let H := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  exact hn H ⟨hG.1.comap f.isContained, hG.2.comap f.complEquiv.isContained⟩

lemma forcesClique_choose (k : ℕ) :
    ∀ G : SimpleGraph (Fin ((k + k).choose k)), ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k) := by
  intro G hG
  let c (s : Finset (Fin ((k + k).choose k))) : Bool :=
    decide (G.IsClique (s : Set _))
  rcases Combinatorics.Diagonal.hasRamseyProperty_choose k k c Finset.univ (by simp)
    with ⟨s, _, hs, hm⟩ | ⟨s, _, hs, hm⟩
  · apply hG.2 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    have hn : ¬ G.Adj x y := by simpa [c, hxy] using hc
    exact (G.compl_adj x y).2 ⟨hxy, hn⟩
  · apply hG.1 s
    refine ⟨?_, hs⟩
    intro x hx y hy hxy
    have hc := hm {x, y}
      (Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)) (Finset.card_pair hxy)
    simpa [c, hxy] using hc

lemma lt_diagonalRamsey_of_cliqueFree {n k : ℕ}
    (hG : ∃ G : SimpleGraph (Fin n), G.CliqueFree k ∧ Gᶜ.CliqueFree k) :
    n < SimpleGraph.diagonalRamsey k := by
  have heq : SimpleGraph.diagonalRamsey k = sInf {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} := by
    simp only [SimpleGraph.diagonalRamsey, SimpleGraph.classicalRamsey, SimpleGraph.graphRamsey,
      not_and_or, SimpleGraph.not_cliqueFree_iff_top_isContained]
  have hmem : SimpleGraph.diagonalRamsey k ∈ {m | ∀ G : SimpleGraph (Fin m),
      ¬ (G.CliqueFree k ∧ Gᶜ.CliqueFree k)} :=
    heq ▸ Nat.sInf_mem ⟨_, forcesClique_choose k⟩
  by_contra hle
  push Not at hle
  obtain ⟨G, hG1, hG2⟩ := hG
  exact forcesClique_mono hle hmem G ⟨hG1, hG2⟩

theorem main : H1 → H2 → type_of% @Erdos1029.erdos_1029 := by
  intro h1 h2
  obtain ⟨C, hC, hquasi⟩ := h2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hquasi
  refine tendsto_atTop.mpr fun B => ?_
  obtain ⟨a, ha⟩ := exists_nat_ge (C * max B 0)
  obtain ⟨k, hk, G, hbad⟩ := h1 a (max 1 K₀)
  have hk1 : 1 ≤ k := le_trans (le_max_left _ _) hk
  have hkK₀ : K₀ ≤ k := le_trans (le_max_right _ _) hk
  let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
  have hdel := exists_cliqueFree_of_bad_cliques hk1 G hbad
  have hsub : 2 * n - n = n := by omega
  have hG' : ∃ G' : SimpleGraph (Fin n), G'.CliqueFree k ∧ G'ᶜ.CliqueFree k := by
    rw [← hsub]
    exact hdel
  have hlt : n < SimpleGraph.diagonalRamsey k := lt_diagonalRamsey_of_cliqueFree hG'
  have hscale_pos : 0 < (k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2) := by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    positivity
  have hlt_real : (a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) < (SimpleGraph.diagonalRamsey k : ℝ) :=
    Nat.lt_of_floor_lt hlt
  have hfk : (a : ℝ) < (SimpleGraph.diagonalRamsey k : ℝ) / ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
    (lt_div_iff₀ hscale_pos).mpr hlt_real
  refine eventually_atTop.mpr ⟨k, fun m hm => ?_⟩
  have hqm := hK₀ k hkK₀ m hm
  have hCB : C * B ≤ (a : ℝ) := (mul_le_mul_of_nonneg_left (le_max_left B 0) hC.le).trans ha
  have hmul : C * B ≤ C * ((SimpleGraph.diagonalRamsey m : ℝ) / ((m : ℝ) * (2 : ℝ) ^ ((m : ℝ) / 2))) :=
    le_trans hCB (le_trans hfk.le hqm)
  exact le_of_mul_le_mul_left hmul hC

end OMA.R_Erdos1029_erdos_1029_R2
