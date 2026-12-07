import OMAReductions.R_Erdos1029_erdos_1029_R2
import Mathlib

-- Reduction Erdos1029.erdos_1029.R2.H1.R2 of step Erdos1029.erdos_1029.R2.H1
-- Credit: @alpofreely

/-!
# Ramsey Multiplicity / Uniform Hypergeometric Subsampling Reduction for `Erdos1029.erdos_1029.R2.H1`

Reduces `Erdos1029.erdos_1029.R2.H1` (finding infinitely many scales `k` with a graph on `2n`
vertices having at most `n` monochromatic `k`-cliques, `n = ⌊a * k * 2^(k/2)⌋₊`) to the
Ramsey multiplicity density of arbitrarily large host graphs `H` on `M ≥ 2n` vertices:

* `H1` (Uniform Hypergeometric Vertex-Subsampling Theorem, standalone provable theorem):
  averaging over all `m`-vertex induced subgraphs of a graph `H` on `Fin M` (`k ≤ m ≤ M`),
  if `m.choose k * #(mono k-cliques in H) ≤ B * M.choose k`, then some induced subgraph `G`
  on `Fin m` has at most `B` monochromatic `k`-cliques.
* `H2` (Super-Spencer Ramsey Multiplicity on Large Host Graphs):
  for every `a ≥ 1` and `K`, there exist `k ≥ max 1 K`, `M ≥ 2n`, and a graph `H` on `Fin M`
  whose monochromatic `k`-clique density is at most `n / (2n).choose k`.
  Lossless: any witness graph on `Fin (2 * n)` satisfies `H2` with `M = 2 * n`.
-/

namespace OMA.R_Erdos1029_erdos_1029_R2_H1_R2

open Finset SimpleGraph
open scoped Classical

/-- Uniform Hypergeometric Vertex-Subsampling Theorem for monochromatic `k`-cliques:
if `k ≤ m ≤ M` and a host graph `H` on `Fin M` satisfies
`m.choose k * #(mono k-cliques in H) ≤ B * M.choose k`, then there exists a graph `G` on `Fin m`
with at most `B` monochromatic `k`-cliques. -/
def H1 : Prop :=
  ∀ (M m k B : ℕ) (H : SimpleGraph (Fin M)),
    k ≤ m → m ≤ M →
    m.choose k * (((Finset.univ : Finset (Fin M)).powersetCard k).filter
      (fun S : Finset (Fin M) =>
        H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))).card ≤
      B * M.choose k →
    ∃ G : SimpleGraph (Fin m),
      (((Finset.univ : Finset (Fin m)).powersetCard k).filter
        (fun S : Finset (Fin m) =>
          G.IsClique (S : Set (Fin m)) ∨ Gᶜ.IsClique (S : Set (Fin m)))).card ≤ B

/-- Super-Spencer Ramsey multiplicity on arbitrarily large host graphs:
for every `a ≥ 1` and `K`, there exist `k ≥ max 1 K`, `M ≥ 2n` with
`n = ⌊a * k * 2^(k/2)⌋₊`, and a graph `H` on `Fin M` with
`(2n).choose k * #(mono k-cliques in H) ≤ n * M.choose k`. -/
def H2 : Prop :=
  ∀ a K : ℕ, 1 ≤ a → ∃ k : ℕ, max 1 K ≤ k ∧
    let n : ℕ := ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
    ∃ (M : ℕ) (H : SimpleGraph (Fin M)),
      2 * n ≤ M ∧
      (2 * n).choose k * (((Finset.univ : Finset (Fin M)).powersetCard k).filter
        (fun S : Finset (Fin M) =>
          H.IsClique (S : Set (Fin M)) ∨ Hᶜ.IsClique (S : Set (Fin M)))).card ≤
        n * M.choose k

lemma le_two_mul_floor_scale {a k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    k ≤ 2 * ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊ := by
  have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_le : (k : ℝ) ≤ (a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) := by
    calc
      (k : ℝ) = 1 * ((k : ℝ) * 1) := by ring
      _ ≤ (a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2)) :=
        mul_le_mul h1a (mul_le_mul_of_nonneg_left hpow hk_nonneg) (by positivity) (by positivity)
  have hfloor : k ≤ ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊ :=
    Nat.le_floor hk_le
  omega

lemma zero_scale_witness (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧
      let n : ℕ := ⌊((0 : ℕ) : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊
      ∃ G : SimpleGraph (Fin (2 * n)),
        (((Finset.univ : Finset (Fin (2 * n))).powersetCard k).filter
          (fun S : Finset (Fin (2 * n)) =>
            G.IsClique (S : Set (Fin (2 * n))) ∨ Gᶜ.IsClique (S : Set (Fin (2 * n))))).card ≤ n := by
  refine ⟨max 1 K, le_max_right 1 K, ?_⟩
  have hn : ⌊((0 : ℕ) : ℝ) * (((max 1 K : ℕ) : ℝ) * (2 : ℝ) ^ (((max 1 K : ℕ) : ℝ) / 2))⌋₊ = 0 := by
    simp
  dsimp only
  rw [hn]
  obtain ⟨G⟩ : Nonempty (SimpleGraph (Fin (2 * 0))) := ⟨⊥⟩
  refine ⟨G, (Finset.card_filter_le _ _).trans ?_⟩
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact le_of_eq (Nat.choose_eq_zero_of_lt (by omega))

theorem main : H1 → H2 → OMA.R_Erdos1029_erdos_1029_R2.H1 := by
  intro hSub hMult a K
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact zero_scale_witness K
  · obtain ⟨k, hk, M, H, h2nM, hdens⟩ := hMult a K ha
    refine ⟨k, le_trans (le_max_right 1 K) hk, ?_⟩
    exact hSub M (2 * ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊) k
      ⌊(a : ℝ) * ((k : ℝ) * (2 : ℝ) ^ ((k : ℝ) / 2))⌋₊ H
      (le_two_mul_floor_scale ha (le_trans (le_max_left 1 K) hk)) h2nM hdens

end OMA.R_Erdos1029_erdos_1029_R2_H1_R2
