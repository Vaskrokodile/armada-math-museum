import FormalConjectures.ErdosProblems.«1206»

-- Reduction Erdos1206.erdos_1206.parts.i.R1 of Erdős Problem 1206 (part i)
-- Credit: @Oceanswave

/-!
# Cube-Preimage & Pure-`ℕ` Universal Sidon Reduction of Erdős Problem 1206 (part i)

Reduces Erdős Problem 1206 part (i) (`∃ c > 0, ∀ᶠ N, ∃ S ⊆ {1^3, ..., N^3}, IsSidon S ∧ c * N ≤ |S|`)
into two exact, lossless components:
1. `H1`: **Cube-Injectivity, `IsSidon`-Image & Reciprocal-Constant Bridge** — maps preimage sets
   `A ⊆ Finset.Icc 1 N` to cube-image Sidon sets `S = A.image (· ^ 3)` via strict monotonicity of
   `n ↦ n ^ 3`, preserving cardinality and lifting `N ≤ K * A.card` to `c * N ≤ S.card` with
   `c = 1 / K`.
2. `H2`: **Pure-`ℕ` Cube-Sidon Preimage Core** — eliminates `ℝ`, `Filter.atTop`, `IsSidon`, and
   image sets completely: there exists `K ≥ 1` such that every `N ≥ 1` admits `A ⊆ Finset.Icc 1 N`
   with `N ≤ K * A.card` and no nontrivial cube-sum collisions `a^3 + b^3 = c^3 + d^3`.
-/

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R1

open Filter

/-- Cube-injectivity, `IsSidon`-image, and reciprocal-constant bridge: a pure-`ℕ` cube-Sidon
preimage bound implies `Erdos1206.erdos_1206.parts.i`. -/
def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      N ≤ K * A.card) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in Filter.atTop, ∃ S : Finset ℕ,
    S ⊆ (Finset.Icc 1 N).image (fun n => n ^ 3) ∧
    IsSidon (S : Set ℕ) ∧ c * (N : ℝ) ≤ (S.card : ℝ)

/-- Pure-`ℕ` cube-Sidon preimage core: there exists `K ≥ 1` such that for every `N ≥ 1` there is
`A ⊆ {1, ..., N}` of size at least `N / K` whose cubes form a Sidon set. -/
def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
      N ≤ K * A.card

theorem main : H1 → H2 → type_of% @Erdos1206.erdos_1206.parts.i := by
  intro h1 h2
  exact h1 h2

end OMA.R_Erdos1206_erdos_1206_parts_i_R1
