import FormalConjectures.GreensOpenProblems.«60»

/-!
# Green's problem 60: an integer core for `|A + A| ≥ |A|^(1+c)`

The target asks for a real `c > 0` with the real power `|A|^(1+c)`. `H2` is the integer core with
`c = 1/k`: a natural `k ≥ 1` with `|A|^(k+1) ≤ |A + A|^k` for every set of squares with
`|A| ≥ 2`. `H1` is the bridge: `(|A|^(1+1/k))^k = |A|^(k+1)`, and `k`-th roots are monotone.
-/

-- Credit: @dogaozden

namespace OMA.R_Green60_green_60_R2

open scoped Pointwise

/-- Bridge: the integer `k`-th power bound gives the real `|A|^(1+1/k)` bound. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
      A.card ^ (k + 1) ≤ (A + A).card ^ k) →
    ∃ c > (0 : ℝ),
      ∀ (A : Finset ℕ),
        (∀ a ∈ A, IsSquare a) →
        2 ≤ A.card →
          ((A + A).card : ℝ) ≥ (A.card : ℝ) ^ (1 + c)

/-- Integer core: `|A|^(k+1) ≤ |A + A|^k` for sets of squares with `|A| ≥ 2`, for some `k ≥ 1`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ (A : Finset ℕ), (∀ a ∈ A, IsSquare a) → 2 ≤ A.card →
    A.card ^ (k + 1) ≤ (A + A).card ^ k

theorem main : H1 → H2 → type_of% @Green60.green_60 := fun h1 h2 => h1 h2

end OMA.R_Green60_green_60_R2
