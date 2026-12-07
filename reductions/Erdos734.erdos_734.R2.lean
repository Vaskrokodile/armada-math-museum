import FormalConjectures.ErdosProblems.«734»

/-!
# Erdős Problem 734: an integer core for the `√n` bound

The target asks for a real `C > 0` such that, for all large `n`, some pairwise balanced design on `n` points
with proper blocks has at most `C √n` blocks of each size. `H2` is the integer core: a natural `C` with, eventually,
such a design whose block-size counts satisfy `count² ≤ C n`. `H1` is the bridge: taking square roots,
`count ≤ √(C n) = √C √n ≤ (√C + 1) √n`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos734_erdos_734_R2

open Filter Asymptotics

/-- Bridge: the integer bound `count² ≤ C n` gives `count ≤ (√C + 1) √n`. -/
def H1 : Prop :=
  (∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card : ℝ) ≤ C * Real.sqrt n

/-- Integer core: a natural `C` with, eventually, a design whose block-size counts satisfy `count² ≤ C n`. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop,
    ∃ H : Finset (Finset (Fin n)), H.IsPairwiseBalancedDesign ∧
      (∀ e ∈ H, e.card < n) ∧ ∀ t : ℕ,
        ({e ∈ H | e.card = t}.card) ^ 2 ≤ C * n

theorem main : H1 → H2 → type_of% @Erdos734.erdos_734 := fun h1 h2 => h1 h2

end OMA.R_Erdos734_erdos_734_R2
