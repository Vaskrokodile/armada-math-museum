import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1

-- Reduction TotalColoringConjecture.total_coloring_conjecture.R1.H3.R1 of step TotalColoringConjecture.total_coloring_conjecture.R1.H3
-- Credit: @Oceanswave

/-!
# Iterated Doubling Δ-Regularization and `Fin n` Canonicalization for Total Colouring (`Δ ≥ 6`)

Applies the classical graph-doubling construction repeatedly (`G ↦ G ⊔ G` with a matching joining
copies of every vertex of degree `< Δ`) to embed any finite simple graph `G` of maximum degree
`Δ ≥ 6` into a `Δ`-regular simple graph on `Fin n` without decreasing `totalChromaticNumber`,
reducing `TotalColoringConjecture.R1.H3` to `Δ`-regular graphs on `Fin n` (`6 ≤ Δ`).
-/

open SimpleGraph

namespace OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1

def H1 : Prop :=
  (∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) → G.totalChromaticNumber ≤ Δ + 2) →
  (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ G.maxDegree → G.totalChromaticNumber ≤ G.maxDegree + 2)

def H2 : Prop :=
  ∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    6 ≤ Δ → (∀ v : Fin n, G.degree v = Δ) → G.totalChromaticNumber ≤ Δ + 2

theorem main : H1 → H2 → OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R1
