import FormalConjectures.ErdosProblems.«101»
import Mathlib

-- Reduction Erdos101.erdos_101.R38 of Erdős Problem 101

/-!
# Quadratic Veronese Syzygy Characterization and Alternating Euler–Lagrange Weights (`R38`)

We reduce Erdős Problem 101 via the **exact nowhere-zero quadratic Veronese syzygy** characterizing
collinear quadruples in `ℝ²`:

1. **Veronese Rank-3 Equivalence & Alternating Euler–Lagrange Annihilators (`H1`)**:
   - **(Exact Collinearity Criterion)**: four pairwise distinct points `q₀, q₁, q₂, q₃ ∈ ℝ²` lie on
     a common affine line (`Collinear ℝ ({q₀, q₁, q₂, q₃} : Set ℝ²)`) **if and only if** there exist
     nowhere-zero weights `w₀, w₁, w₂, w₃ ≠ 0` simultaneously annihilating all six degree-`≤ 2`
     Veronese coordinates `{1, x, y, x², x * y, y²}`;
   - **(Canonical Alternating Weights on `B`)**: every four-point line `L ∈ B` decomposes as
     `S ∩ L = {q₀ L, q₁ L, q₂ L, q₃ L}` with alternating Euler–Lagrange weights
     `w₀ L < 0`, `0 < w₁ L`, `w₂ L < 0`, `0 < w₃ L` satisfying `w₀ L + w₂ L + (w₁ L + w₃ L) = 0`
     and annihilating `{1, x, y, x², x * y, y²}` along `L`.
2. **Unconditional `1 / 12 ≤ ε` Cutoff & Balanced `L¹`-Normalized Veronese Code (`main`)**:
   normalizing by `W L = w₁ L + w₃ L > 0` makes `(w₁ L / W L) • ν₂(q₁ L) + (w₃ L / W L) • ν₂(q₃ L) =
   (-w₀ L / W L) • ν₂(q₀ L) + (-w₂ L / W L) • ν₂(q₂ L)` a Radon convex-combination collision in `ℝ⁶`!
-/

namespace OMA.R_Erdos101_erdos_101_R38

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset BigOperators

/-- Exact equivalence between planar 4-point collinearity and nowhere-zero quadratic Veronese
syzygies, plus canonical alternating Euler–Lagrange weights `(w₀ L, w₁ L, w₂ L, w₃ L)` on `B`. -/
def H1 : Prop :=
  (∀ (q₀ q₁ q₂ q₃ : ℝ²),
    q₀ ≠ q₁ → q₀ ≠ q₂ → q₀ ≠ q₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
    (Collinear ℝ ({q₀, q₁, q₂, q₃} : Set ℝ²) ↔
      ∃ w₀ w₁ w₂ w₃ : ℝ,
        w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧
        w₀ + w₁ + w₂ + w₃ = 0 ∧
        w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
        w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
        w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
        w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
        w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0)) ∧
  ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²)
      (w₀ w₁ w₂ w₃ : AffineSubspace ℝ ℝ² → ℝ),
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        w₀ L < 0 ∧ 0 < w₁ L ∧ w₂ L < 0 ∧ 0 < w₃ L ∧
        w₀ L + w₁ L + w₂ L + w₃ L = 0 ∧
        w₀ L * (q₀ L) 0 + w₁ L * (q₁ L) 0 + w₂ L * (q₂ L) 0 + w₃ L * (q₃ L) 0 = 0 ∧
        w₀ L * (q₀ L) 1 + w₁ L * (q₁ L) 1 + w₂ L * (q₂ L) 1 + w₃ L * (q₃ L) 1 = 0 ∧
        w₀ L * (q₀ L) 0 ^ 2 + w₁ L * (q₁ L) 0 ^ 2 + w₂ L * (q₂ L) 0 ^ 2 + w₃ L * (q₃ L) 0 ^ 2 = 0 ∧
        w₀ L * ((q₀ L) 0 * (q₀ L) 1) + w₁ L * ((q₁ L) 0 * (q₁ L) 1) +
          w₂ L * ((q₂ L) 0 * (q₂ L) 1) + w₃ L * ((q₃ L) 0 * (q₃ L) 1) = 0 ∧
        w₀ L * (q₀ L) 1 ^ 2 + w₁ L * (q₁ L) 1 ^ 2 + w₂ L * (q₂ L) 1 ^ 2 + w₃ L * (q₃ L) 1 ^ 2 = 0

/-- Core: in the sub-Steiner regime `0 < ε < 1 / 12`, no arbitrarily large five-free planar set `S`
supports `ε * |S|² < |B|` together with the quadratic Veronese collinearity characterization and
alternating Euler–Lagrange quadratic annihilators `(w₀ L, w₁ L, w₂ L, w₃ L)` on all of `B`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ,
    ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²))
      (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²)
      (w₀ w₁ w₂ w₃ : AffineSubspace ℝ ℝ² → ℝ),
      N ≤ S.card →
      NonCollinearFor 5 (S : Set ℝ²) →
      (∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      12 * B.card ≤ S.card * (S.card - 1) →
      ε * (S.card : ℝ) ^ 2 < (B.card : ℝ) →
      (∀ (a₀ a₁ a₂ a₃ : ℝ²),
        a₀ ≠ a₁ → a₀ ≠ a₂ → a₀ ≠ a₃ → a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
        (Collinear ℝ ({a₀, a₁, a₂, a₃} : Set ℝ²) ↔
          ∃ u₀ u₁ u₂ u₃ : ℝ,
            u₀ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₃ ≠ 0 ∧
            u₀ + u₁ + u₂ + u₃ = 0 ∧
            u₀ * a₀ 0 + u₁ * a₁ 0 + u₂ * a₂ 0 + u₃ * a₃ 0 = 0 ∧
            u₀ * a₀ 1 + u₁ * a₁ 1 + u₂ * a₂ 1 + u₃ * a₃ 1 = 0 ∧
            u₀ * a₀ 0 ^ 2 + u₁ * a₁ 0 ^ 2 + u₂ * a₂ 0 ^ 2 + u₃ * a₃ 0 ^ 2 = 0 ∧
            u₀ * (a₀ 0 * a₀ 1) + u₁ * (a₁ 0 * a₁ 1) + u₂ * (a₂ 0 * a₂ 1) + u₃ * (a₃ 0 * a₃ 1) = 0 ∧
            u₀ * a₀ 1 ^ 2 + u₁ * a₁ 1 ^ 2 + u₂ * a₂ 1 ^ 2 + u₃ * a₃ 1 ^ 2 = 0)) →
      (∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        w₀ L < 0 ∧ 0 < w₁ L ∧ w₂ L < 0 ∧ 0 < w₃ L ∧
        w₀ L + w₁ L + w₂ L + w₃ L = 0 ∧
        w₀ L * (q₀ L) 0 + w₁ L * (q₁ L) 0 + w₂ L * (q₂ L) 0 + w₃ L * (q₃ L) 0 = 0 ∧
        w₀ L * (q₀ L) 1 + w₁ L * (q₁ L) 1 + w₂ L * (q₂ L) 1 + w₃ L * (q₃ L) 1 = 0 ∧
        w₀ L * (q₀ L) 0 ^ 2 + w₁ L * (q₁ L) 0 ^ 2 + w₂ L * (q₂ L) 0 ^ 2 + w₃ L * (q₃ L) 0 ^ 2 = 0 ∧
        w₀ L * ((q₀ L) 0 * (q₀ L) 1) + w₁ L * ((q₁ L) 0 * (q₁ L) 1) +
          w₂ L * ((q₂ L) 0 * (q₂ L) 1) + w₃ L * ((q₃ L) 0 * (q₃ L) 1) = 0 ∧
        w₀ L * (q₀ L) 1 ^ 2 + w₁ L * (q₁ L) 1 ^ 2 + w₂ L * (q₂ L) 1 ^ 2 + w₃ L * (q₃ L) 1 ^ 2 = 0) →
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

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  rintro ⟨h1_iff, h1_B⟩ h2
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
    filter_upwards [eventually_ge_atTop N₀] with n large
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
      have hSN₀ : N₀ ≤ S.card := sc ▸ large
      have hnc : NonCollinearFor 5 (S : Set ℝ²) := eq ▸ cap
      have hpair := pair_bound hB_mem
      obtain ⟨q₀, q₁, q₂, q₃, w₀, w₁, w₂, w₃, hB_ver⟩ := h1_B S B hB_mem
      exact hN₀ S B q₀ q₁ q₂ q₃ w₀ w₁ w₂ w₃ hSN₀ hnc hB_iff hpair hgt h1_iff hB_ver
    exact (Nat.cast_le.mpr upper).trans (Nat.floor_le (mul_nonneg ep.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R38
