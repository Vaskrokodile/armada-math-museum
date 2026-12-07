import FormalConjectures.ErdosProblems.«60»

-- Reduction Erdos60.erdos_60.R1 of Erdős Problem 60
-- Credit: @Oceanswave

/-!
# Ordered 4-Cycle Tuple & Pure-`ℕ` Quadratic Reduction of Erdős Problem 60

Reduces Erdős Problem 60 (every `n`-vertex graph with `> ex(n; C_4)` edges contains `≫ √n` copies
of `C_4` as subgraphs) into two exact, lossless components:
1. `H1`: **`C_4`-Subgraph Construction, Fiber Bound (`≤ 256`) & Pure-`ℕ` Square-Root Bridge** —
   maps every ordered 4-cycle tuple `(a, b, c, d)` of pairwise distinct vertices to an explicit
   subgraph `H' : G.Subgraph` isomorphic to `cycleGraph 4`, bounds the fiber cardinality over each
   `H'` by `4 ^ 4 = 256` (since `H'.verts` has cardinality 4), and lifts the pure-`ℕ` quadratic
   bound `n ≤ K * (#tuples)^2` to `(1 / (256 * √K)) * √n ≤ #{H' | H'.coe ≃g cycleGraph 4}`.
2. `H2`: **Pure-`ℕ` Ordered 4-Cycle Count Core** — eliminates `G.Subgraph`, `≃g`, `Nonempty`,
   `Set.ncard`, `ℝ`, `Real.sqrt`, and `Filter.atTop`: there exist `K ≥ 1` and `N` such that for
   every `n ≥ N` and graph `G` on `Fin n` with `> ex(n; C_4)` edges, `n ≤ K * (#4-cycle tuples)^2`.
-/

namespace OMA.R_Erdos60_erdos_60_R1

open SimpleGraph Filter
open scoped Real Classical

/-- `C_4`-subgraph construction, fiber bound, and pure-`ℕ` square-root bridge: a pure-`ℕ` quadratic
lower bound on ordered 4-cycle tuples in graphs exceeding `ex(n; C_4)` implies `Erdos60.erdos_60`. -/
def H1 : Prop :=
  (∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      n ≤ K * ((Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card) ^ 2) →
  ∃ c : ℝ, c > 0 ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
        c * Real.sqrt (n : ℝ) ≤
          ({ H' : G.Subgraph | Nonempty (H'.coe ≃g cycleGraph 4) }.ncard : ℝ)

/-- Pure-`ℕ` ordered 4-cycle count core: there exist `K ≥ 1` and `N` such that for every `n ≥ N`
and every graph `G` on `Fin n` with more than `ex(n; C_4)` edges, the number of ordered 4-cycles
`(a, b, c, d)` of pairwise distinct vertices satisfies `n ≤ K * (#tuples)^2`. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
      n ≤ K * ((Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card) ^ 2

theorem main : H1 → H2 → type_of% @Erdos60.erdos_60 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos60_erdos_60_R1
