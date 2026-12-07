import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1

-- Reduction BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1 of step BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Connected Even-Order Snark Reduction (`6 ≤ 2 * m`) for the Berge–Fulkerson Conjecture

Decomposes any finite bridgeless cubic non-3-edge-colourable graph `G` into connected components,
solves every 3-edge-colourable (Class 1) component directly by doubling its three colour-class
perfect matchings, applies the Handshaking Lemma (`3 * |C| = 2 * |E|`) to canonicalize each
remaining snark component to `Fin (2 * m)`, and discharges `m ≤ 2` (`m = 0` empty, `m = 1`
impossible since `deg < 2`, and `m = 2` since every simple graph on `Fin 4` is 3-edge-colourable).
-/

open SimpleGraph BergeFulkersonConjecture

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M) →
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M)

def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      ∃ M : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 M

theorem main : H1 → H2 → OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1
