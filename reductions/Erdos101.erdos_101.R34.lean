import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R34 of Erdős Problem 101

/-!
# Pappus Mystic Hexagon Collinearity and `S`-Disjoint Line-Pair Supersaturation (`R34`)

We reduce Erdős Problem 101 via **Pappus's Hexagon Theorem** applied across the `Ω(ε² |S|⁴)` ordered
pairs of `S`-disjoint four-point lines in `(S, B)`:

1. **Planar Pappus Hexagon Collinearity & `S`-Disjoint Sub-Hexagon Theorem (`H1`)**:
   - for any distinct lines `L₁ = line[ℝ, a₁, a₂] ≠ L₂ = line[ℝ, b₁, b₂]` with three pairwise
     distinct vertices `a₁, a₂, a₃ ∈ L₁ \ L₂` and three pairwise distinct vertices
     `b₁, b₂, b₃ ∈ L₂ \ L₁`, whenever the three opposite cross-join pairs `(a₁b₂, a₂b₁)`,
     `(a₁b₃, a₃b₁)`, `(a₂b₃, a₃b₂)` intersect at `p₁₂, p₁₃, p₂₃ ∈ ℝ²`, the Pappus triple
     `{p₁₂, p₁₃, p₂₃}` is collinear (`Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²)`);
   - consequently, for every `S`-disjoint pair `(L₁, L₂)` of four-point lines (`S ∩ L₁ ∩ L₂ = ∅`),
     every choice of `3` distinct vertices from `S ∩ L₁` and `3` distinct vertices from `S ∩ L₂`
     (`4 × 4 = 16` sub-hexagons per pair) satisfies the Pappus collinearity law.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Quartic `S`-Disjoint Pair Supersaturation (`main`)**:
   - `12 * |B| ≤ |S| * (|S| - 1)` closes all `1 / 12 ≤ ε` unconditionally;
   - bounding on-`S` hinges via `3 * deg_B(p) ≤ |S| - 1` proves
     `9 * (|B| * (|B| - 1)) ≤ 9 * |DisjPairs(S, B)| + |S|³`, forcing
     `(ε² / 2) * |S|⁴ < |DisjPairs(S, B)|` whenever `ε * |S|² < |B|` for large `|S|`.
-/

namespace OMA.R_Erdos101_erdos_101_R34

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Planar Pappus Hexagon Theorem on distinct lines `L₁ ≠ L₂` and induced collinearity of opposite
cross-join intersections on every `S`-disjoint pair of four-point lines `(L₁, L₂) ∈ B.offDiag`. -/
def H1 : Prop :=
  (∀ (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²),
    a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
    b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
    a₃ ∈ line[ℝ, a₁, a₂] → b₃ ∈ line[ℝ, b₁, b₂] →
    a₁ ∉ line[ℝ, b₁, b₂] → a₂ ∉ line[ℝ, b₁, b₂] → a₃ ∉ line[ℝ, b₁, b₂] →
    b₁ ∉ line[ℝ, a₁, a₂] → b₂ ∉ line[ℝ, a₁, a₂] → b₃ ∉ line[ℝ, a₁, a₂] →
    p₁₂ ∈ line[ℝ, a₁, b₂] → p₁₂ ∈ line[ℝ, a₂, b₁] →
    p₁₃ ∈ line[ℝ, a₁, b₃] → p₁₃ ∈ line[ℝ, a₃, b₁] →
    p₂₃ ∈ line[ℝ, a₂, b₃] → p₂₃ ∈ line[ℝ, a₃, b₂] →
    Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²)) ∧
  ∀ (S : Finset ℝ²) (L₁ L₂ : AffineSubspace ℝ ℝ²),
    L₁ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    L₂ ∈ linesWithPointsFor 4 (S : Set ℝ²) →
    L₁ ≠ L₂ →
    Disjoint (S.filter (fun p => p ∈ L₁)) (S.filter (fun p => p ∈ L₂)) →
    ∀ (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²),
      a₁ ∈ S → a₁ ∈ L₁ → a₂ ∈ S → a₂ ∈ L₁ → a₃ ∈ S → a₃ ∈ L₁ →
      b₁ ∈ S → b₁ ∈ L₂ → b₂ ∈ S → b₂ ∈ L₂ → b₃ ∈ S → b₃ ∈ L₂ →
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      p₁₂ ∈ line[ℝ, a₁, b₂] → p₁₂ ∈ line[ℝ, a₂, b₁] →
      p₁₃ ∈ line[ℝ, a₁, b₃] → p₁₃ ∈ line[ℝ, a₃, b₁] →
      p₂₃ ∈ line[ℝ, a₂, b₃] → p₂₃ ∈ line[ℝ, a₃, b₂] →
      Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²)

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|`, `(ε² / 2) * |S|⁴ < |DisjPairs(S, B)|` ordered `S`-disjoint pairs of
four-point lines, and the Pappus cross-join collinearity law across every `S`-disjoint pair. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (DisjPairs : Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²)),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      DisjPairs = B.offDiag.filter (fun P =>
        Disjoint (S.filter (fun p => p ∈ P.1)) (S.filter (fun p => p ∈ P.2))) →
      9 * (B.card * (B.card - 1)) ≤ 9 * DisjPairs.card + S.card ^ 3 →
      (ε ^ 2 / 2) * (S.card : ℝ) ^ 4 < (DisjPairs.card : ℝ) →
      (∀ P ∈ DisjPairs,
        ∀ (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²),
          a₁ ∈ S → a₁ ∈ P.1 → a₂ ∈ S → a₂ ∈ P.1 → a₃ ∈ S → a₃ ∈ P.1 →
          b₁ ∈ S → b₁ ∈ P.2 → b₂ ∈ S → b₂ ∈ P.2 → b₃ ∈ S → b₃ ∈ P.2 →
          a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
          b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
          p₁₂ ∈ line[ℝ, a₁, b₂] → p₁₂ ∈ line[ℝ, a₂, b₁] →
          p₁₃ ∈ line[ℝ, a₁, b₃] → p₁₃ ∈ line[ℝ, a₃, b₁] →
          p₂₃ ∈ line[ℝ, a₂, b₃] → p₂₃ ∈ line[ℝ, a₃, b₂] →
          Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²)) →
      False

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p; simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma pair_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * B.card ≤ S.card * (S.card - 1) := by
  let pairsOf : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L =>
    (S.filter (fun p => p ∈ L)).offDiag
  have hdisj : (B : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairsOf := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun pq h1 h2 => ?_
    obtain ⟨hp1, hq1, hpq_ne⟩ := Finset.mem_offDiag.mp h1
    obtain ⟨hp2, hq2, _⟩ := Finset.mem_offDiag.mp h2
    have e1 := line_through (hB L1 hL1) (Finset.mem_filter.mp hp1).2
      (Finset.mem_filter.mp hq1).2 hpq_ne
    have e2 := line_through (hB L2 hL2) (Finset.mem_filter.mp hp2).2
      (Finset.mem_filter.mp hq2).2 hpq_ne
    exact hne (e1.symm.trans e2)
  have hcard12 : ∀ L ∈ B, (pairsOf L).card = 12 := by
    intro L hL; dsimp [pairsOf]; rw [Finset.offDiag_card, four_points (hB L hL)]
  have hsub : B.biUnion pairsOf ⊆ S.offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  calc
    12 * B.card = ∑ L ∈ B, (pairsOf L).card := by
      rw [Finset.sum_congr rfl hcard12, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (B.biUnion pairsOf).card := (Finset.card_biUnion hdisj).symm
    _ ≤ S.offDiag.card := Finset.card_le_card hsub
    _ = S.card * S.card - S.card := S.offDiag_card
    _ = S.card * (S.card - 1) := (Nat.mul_sub_one S.card S.card).symm

lemma pencil_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {a : ℝ²} (haS : a ∈ S) :
    3 * (B.filter (fun L => a ∈ L)).card ≤ S.card - 1 := by
  let A := B.filter (fun L => a ∈ L)
  let fib : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase a
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint fib := by
    intro L1 hL1 L2 hL2 hne
    refine Finset.disjoint_left.mpr fun q hq1 hq2 => ?_
    obtain ⟨hqa, hqL1_f⟩ := Finset.mem_erase.mp hq1
    obtain ⟨_, hqL2_f⟩ := Finset.mem_erase.mp hq2
    have e1 := line_through (hB L1 (Finset.mem_filter.mp hL1).1)
      (Finset.mem_filter.mp hL1).2 (Finset.mem_filter.mp hqL1_f).2 hqa.symm
    have e2 := line_through (hB L2 (Finset.mem_filter.mp hL2).1)
      (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hqL2_f).2 hqa.symm
    exact hne (e1.symm.trans e2)
  have hcard3 : ∀ L ∈ A, (fib L).card = 3 := by
    intro L hL
    have ha_mem : a ∈ S.filter (fun q => q ∈ L) :=
      Finset.mem_filter.mpr ⟨haS, (Finset.mem_filter.mp hL).2⟩
    have hc4 := four_points (hB L (Finset.mem_filter.mp hL).1)
    have h1 := Finset.card_erase_add_one ha_mem
    dsimp [fib]; omega
  have hsub : A.biUnion fib ⊆ S.erase a := by
    intro q hq
    obtain ⟨L, _, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqa, hqf⟩ := Finset.mem_erase.mp hqL
    exact Finset.mem_erase.mpr ⟨hqa, (Finset.mem_filter.mp hqf).1⟩
  calc
    3 * A.card = ∑ L ∈ A, (fib L).card := by
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (A.biUnion fib).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase a).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem haS

lemma disjoint_pairs_bound {S : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hB : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    9 * (B.card * (B.card - 1)) ≤
      9 * (B.offDiag.filter (fun P =>
        Disjoint (S.filter (fun p => p ∈ P.1)) (S.filter (fun p => p ∈ P.2)))).card +
      S.card ^ 3 := by
  let DisjP : AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² → Prop := fun P =>
    Disjoint (S.filter (fun p => p ∈ P.1)) (S.filter (fun p => p ∈ P.2))
  let DisjPairs := B.offDiag.filter DisjP
  let HitPairs := B.offDiag.filter (fun P => ¬ DisjP P)
  have hpart : DisjPairs.card + HitPairs.card = B.card * (B.card - 1) := by
    have hf := Finset.sum_filter_add_sum_filter_not B.offDiag DisjP (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hf
    rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hf
    exact hf
  have hsub_hit : HitPairs ⊆ S.biUnion (fun p => (B.filter (fun L => p ∈ L)).offDiag) := by
    intro P hP
    obtain ⟨hP_off, hnot_disj⟩ := Finset.mem_filter.mp hP
    obtain ⟨h1B, h2B, hne12⟩ := Finset.mem_offDiag.mp hP_off
    obtain ⟨p, hp1f, hp2f⟩ := Finset.not_disjoint_iff.mp hnot_disj
    obtain ⟨hpS, hp1⟩ := Finset.mem_filter.mp hp1f
    obtain ⟨_, hp2⟩ := Finset.mem_filter.mp hp2f
    exact Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_offDiag.mpr
      ⟨Finset.mem_filter.mpr ⟨h1B, hp1⟩, Finset.mem_filter.mpr ⟨h2B, hp2⟩, hne12⟩⟩
  have hhit_le : 9 * HitPairs.card ≤ S.card ^ 3 := by
    have hc1 := Finset.card_le_card hsub_hit
    have hc2 := Finset.card_biUnion_le (s := S) (t := fun p => (B.filter (fun L => p ∈ L)).offDiag)
    have h9_term : ∀ p ∈ S, 9 * ((B.filter (fun L => p ∈ L)).offDiag).card ≤ S.card ^ 2 := by
      intro p hp
      have hpen := pencil_bound hB hp
      set m := (B.filter (fun L => p ∈ L)).card
      have h3le : 3 * m ≤ S.card := hpen.trans (Nat.sub_le S.card 1)
      have hoff : ((B.filter (fun L => p ∈ L)).offDiag).card ≤ m * m := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le (m * m) m
      calc
        9 * ((B.filter (fun L => p ∈ L)).offDiag).card
          ≤ 9 * (m * m) := Nat.mul_le_mul_left 9 hoff
        _ = (3 * m) * (3 * m) := by ring
        _ ≤ S.card * S.card := Nat.mul_le_mul h3le h3le
        _ = S.card ^ 2 := by ring
    calc
      9 * HitPairs.card ≤ 9 * ∑ p ∈ S, ((B.filter (fun L => p ∈ L)).offDiag).card := by omega
      _ = ∑ p ∈ S, 9 * ((B.filter (fun L => p ∈ L)).offDiag).card := by rw [Finset.mul_sum]
      _ ≤ ∑ _p ∈ S, S.card ^ 2 := Finset.sum_le_sum h9_term
      _ = S.card ^ 3 := by simp; ring
  change 9 * (B.card * (B.card - 1)) ≤ 9 * DisjPairs.card + S.card ^ 3
  omega

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  rintro ⟨_, h1_disj⟩ h2
  apply IsLittleO.of_bound
  intro ε ep
  by_cases hε_ge : (1 / 12 : ℝ) ≤ ε
  · filter_upwards [eventually_ge_atTop 0] with n _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, _cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => hfin.mem_toFinset.mp hL
      have hpair := pair_bound hB_mem
      have hle_n2 : 12 * B.card ≤ n ^ 2 := by
        calc
          12 * B.card ≤ S.card * (S.card - 1) := hpair
          _ ≤ S.card * S.card := Nat.mul_le_mul_left S.card (Nat.sub_le S.card 1)
          _ = n ^ 2 := by rw [sc, sq]
      have hle_r : 12 * (B.card : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle_n2
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      change (B.card : ℝ) ≤ ε * (n : ℝ) ^ 2
      have hn2_nn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))
  · push Not at hε_ge
    obtain ⟨N₀, hN₀⟩ := h2 ε ep hε_ge
    let N₁ : ℕ := max (max N₀ 5) (⌈max (4 / ε) (16 / (9 * ε ^ 2))⌉₊ + 5)
    filter_upwards [eventually_ge_atTop N₁] with n large
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have upper : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
      apply csSup_le'
      rintro _ ⟨U, uc, finite, cap, rfl⟩
      let S := finite.toFinset
      have eq : (S : Set ℝ²) = U := finite.coe_toFinset
      have sc : S.card = n := (Set.ncard_eq_toFinset_card U finite).symm.trans uc
      let hfin := four_lines_finite S
      let B := hfin.toFinset
      have hB_iff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun _ => hfin.mem_toFinset
      have hB_mem : ∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
        fun L hL => (hB_iff L).mp hL
      rw [← eq, Set.ncard_eq_toFinset_card _ hfin]
      apply Nat.le_floor
      by_contra! hgt
      change ε * (n : ℝ) ^ 2 < (B.card : ℝ) at hgt
      rw [← sc] at hgt
      have hSN₁ : N₁ ≤ S.card := sc ▸ large
      have hSN₀ : N₀ ≤ S.card := (le_max_left _ _).trans ((le_max_left _ _).trans hSN₁)
      have hS5 : 5 ≤ S.card := (le_max_right _ _).trans ((le_max_left _ _).trans hSN₁)
      have hceil_le : ⌈max (4 / ε) (16 / (9 * ε ^ 2))⌉₊ + 5 ≤ S.card :=
        (le_max_right _ _).trans hSN₁
      have hS_pos_r : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmax_le : max (4 / ε) (16 / (9 * ε ^ 2)) ≤ (S.card : ℝ) := by
        calc
          max (4 / ε) (16 / (9 * ε ^ 2))
            ≤ (⌈max (4 / ε) (16 / (9 * ε ^ 2))⌉₊ : ℝ) := Nat.le_ceil _
          _ ≤ (S.card : ℝ) := by
              exact_mod_cast (show ⌈max (4 / ε) (16 / (9 * ε ^ 2))⌉₊ ≤ S.card by omega)
      have h4_le_eS : 4 ≤ ε * (S.card : ℝ) := by
        have hdiv : 4 / ε ≤ (S.card : ℝ) := (le_max_left _ _).trans hmax_le
        have h := (div_le_iff₀ ep).mp hdiv
        linarith
      have h16_le : 16 ≤ 9 * ε ^ 2 * (S.card : ℝ) := by
        have hdiv : 16 / (9 * ε ^ 2) ≤ (S.card : ℝ) := (le_max_right _ _).trans hmax_le
        have h9ep : (0 : ℝ) < 9 * ε ^ 2 := by positivity
        have h := (div_le_iff₀ h9ep).mp hdiv
        linarith
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      let DisjPairs := B.offDiag.filter (fun P =>
        Disjoint (S.filter (fun p => p ∈ P.1)) (S.filter (fun p => p ∈ P.2)))
      have h9bound := disjoint_pairs_bound hB_mem
      have hquartic : (ε ^ 2 / 2) * (S.card : ℝ) ^ 4 < (DisjPairs.card : ℝ) := by
        have h1_le_q : 1 ≤ (1 / 4) * ε * (S.card : ℝ) ^ 2 := by
          have hm : 4 * (S.card : ℝ) ≤ (ε * (S.card : ℝ)) * (S.card : ℝ) :=
            mul_le_mul_of_nonneg_right h4_le_eS hS_pos_r.le
          nlinarith
        have hB_ge1 : 1 ≤ B.card := by
          have hBr : (1 : ℝ) < (B.card : ℝ) := by linarith
          exact_mod_cast hBr.le
        have h9_r : (9 : ℝ) * ((B.card : ℝ) * ((B.card : ℝ) - 1)) ≤
            9 * (DisjPairs.card : ℝ) + (S.card : ℝ) ^ 3 := by
          have hsub_cast : ((B.card - 1 : ℕ) : ℝ) = (B.card : ℝ) - 1 := by
            rw [Nat.cast_sub hB_ge1]; norm_num
          have hcast : ((9 * (B.card * (B.card - 1)) : ℕ) : ℝ) ≤
              ((9 * DisjPairs.card + S.card ^ 3 : ℕ) : ℝ) := by exact_mod_cast h9bound
          push_cast at hcast
          rw [hsub_cast] at hcast
          exact hcast
        have hBm1 : (3 / 4) * ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) - 1 := by linarith
        have hprod_gt :
            ((3 / 4) * ε * (S.card : ℝ) ^ 2) * ((3 / 4) * ε * (S.card : ℝ) ^ 2) <
              (B.card : ℝ) * ((B.card : ℝ) - 1) := by
          have hposL : 0 < (3 / 4) * ε * (S.card : ℝ) ^ 2 := by positivity
          have hBl : (3 / 4) * ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) := by linarith
          exact mul_lt_mul'' hBl hBm1 hposL.le hposL.le
        have hS3_le : (S.card : ℝ) ^ 3 ≤ (9 / 16) * ε ^ 2 * (S.card : ℝ) ^ 4 := by
          have hm := mul_le_mul_of_nonneg_right h16_le (pow_nonneg hS_pos_r.le 3)
          linarith [show (9 * ε ^ 2 * (S.card : ℝ)) * (S.card : ℝ) ^ 3 =
            9 * ε ^ 2 * (S.card : ℝ) ^ 4 by ring]
        nlinarith
      have hpappus_all : ∀ P ∈ DisjPairs,
          ∀ (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²),
            a₁ ∈ S → a₁ ∈ P.1 → a₂ ∈ S → a₂ ∈ P.1 → a₃ ∈ S → a₃ ∈ P.1 →
            b₁ ∈ S → b₁ ∈ P.2 → b₂ ∈ S → b₂ ∈ P.2 → b₃ ∈ S → b₃ ∈ P.2 →
            a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
            b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
            p₁₂ ∈ line[ℝ, a₁, b₂] → p₁₂ ∈ line[ℝ, a₂, b₁] →
            p₁₃ ∈ line[ℝ, a₁, b₃] → p₁₃ ∈ line[ℝ, a₃, b₁] →
            p₂₃ ∈ line[ℝ, a₂, b₃] → p₂₃ ∈ line[ℝ, a₃, b₂] →
            Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²) := by
        intro P hP
        obtain ⟨hP_off, hP_disj⟩ := Finset.mem_filter.mp hP
        obtain ⟨h1B, h2B, hne12⟩ := Finset.mem_offDiag.mp hP_off
        exact h1_disj S P.1 P.2 (hB_mem P.1 h1B) (hB_mem P.2 h2B) hne12 hP_disj
      exact hN₀ S B DisjPairs hSN₀ hnc hB_iff hpair hgt rfl h9bound hquartic hpappus_all
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R34
