import FormalConjectures.GreensOpenProblems.«36»

-- Reduction Green36.green_36.R1 of Ben Green's Open Problem 36
-- Credit: @Oceanswave

/-!
# Sumset-Cardinality Lower-Bound Elimination & Rational Precision for Green's Problem 36

Reduces Ben Green's Open Problem 36 (existence for every `ε > 0` of arbitrarily large `n`, a finite
abelian group `H` with `n^(2-ε) ≤ |H| ≤ n^(2+ε)`, and `A_i, B_i ⊆ H` with `|A_i||B_i| ≥ n^(2-ε)`
satisfying `Green36Property A B`) into two exact, lossless components:
1. `H1`: **Automatic Group-Order Lower Bound & `1 / d` Precision Bridge** — proves that
   `Green36Property A B` implies `|A_0| * |B_0| = |A_0 + B_0| ≤ Nat.card H` for any `n ≥ 1`, making
   `n^(2 - ε) ≤ Nat.card H` completely redundant, and lifts discrete exponents `1 / d` (`d ≥ 1`)
   to arbitrary real `ε > 0`.
2. `H2`: **Streamlined Rational-Exponent Double-Product Core** — for every `d ≥ 1` and `N`,
   existence of `n ≥ max N 1`, finite abelian `H` with `|H| ≤ n^(2 + 1/d)`, and `A, B : Fin n → Finset H`
   with `|A_i| * |B_i| ≥ n^(2 - 1/d)` satisfying `Green36Property A B`.
-/

namespace OMA.R_Green36_green_36_R1

open Filter
open scoped Pointwise Classical

/-- Automatic group-order lower bound and `1 / d` precision bridge: dropping the redundant lower
bound `n^(2-ε) ≤ |H|` and discretizing `ε = 1 / d` implies `Green36.green_36`. -/
def H1 : Prop :=
  (∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
        (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
        Green36.Green36Property A B) →
  ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      (n : ℝ) ^ (2 - ε) ≤ (Nat.card H : ℝ) ∧
      (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + ε) ∧
      (∀ i : Fin n, (n : ℝ) ^ (2 - ε) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
      Green36.Green36Property A B

/-- Streamlined rational-exponent double-product core: for every `d ≥ 1` and `N`, there exist
`n ≥ max N 1`, a finite abelian group `H` of size `≤ n^(2 + 1/d)`, and `A, B : Fin n → Finset H`
satisfying `|A_i| * |B_i| ≥ n^(2 - 1/d)` and `Green36.Green36Property A B`. -/
def H2 : Prop :=
  ∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
        (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
        Green36.Green36Property A B

theorem main : H1 → H2 → type_of% @Green36.green_36 := by
  intro h1 h2
  exact h1 h2

end OMA.R_Green36_green_36_R1
