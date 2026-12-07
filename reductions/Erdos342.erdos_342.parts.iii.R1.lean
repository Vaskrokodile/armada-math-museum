import FormalConjectures.ErdosProblems.«342»

-- Reduction Erdos342.erdos_342.parts.iii.R1 of Erdős Problem 342 (part iii)
-- Credit: @Oceanswave

/-!
# Reciprocal-Growth Density Reduction of Erdős Problem 342 (part iii, Ulam Sequence)

Reduces Erdős Problem 342 part (iii) (`Set.upperDensity (Set.range a) = 0` for the Ulam sequence)
into two exact, lossless components:
1. `H1`: **Reciprocal-Growth Zero Upper Density Criterion** — every strictly increasing sequence
   `a : ℕ → ℕ` with superlinear growth (`∀ M, ∀ᶠ n, M * n ≤ a n`) has `Set.upperDensity (Set.range a) = 0`.
2. `H2`: **Superlinear Growth of Ulam's Sequence** — every Ulam sequence satisfies
   `∀ M, ∀ᶠ n, M * n ≤ a n`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1

open Filter
open scoped Classical

/-- Reciprocal-growth zero upper density criterion: any strictly increasing sequence `a : ℕ → ℕ`
that eventually exceeds every linear multiple `M * n` has upper density `0`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a →
    (∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n) →
    Set.upperDensity (Set.range a) = 0

/-- Superlinear growth of Ulam's sequence: for every `M : ℕ`, eventually `M * n ≤ a n`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n

lemma ulam_strictMono {a : ℕ → ℕ} (ha : Erdos342.IsUlamSequence a) : StrictMono a := by
  obtain ⟨ha0, ha1, hstep⟩ := ha
  refine strictMono_nat_of_lt_succ fun n => ?_
  cases n with
  | zero => rw [ha0, ha1]; decide
  | succ m => exact (hstep (m + 2) (by omega)).1

theorem main : H1 → H2 → type_of% @Erdos342.erdos_342.parts.iii := by
  intro h1 h2 a ha
  exact h1 a (ulam_strictMono ha) (h2 a ha)

end OMA.R_Erdos342_erdos_342_parts_iii_R1
