import OMAReductions.R_Green36_green_36_R1

-- Reduction Green36.green_36.R1.H2.R1 of step Green36.green_36.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Ben Green's Open Problem 36 (`Green36`)

Reduces `OMA.R_Green36_green_36_R1.H2` (`|H| ≤ n ^ (2 + 1 / d)` and
`n ^ (2 - 1 / d) ≤ |A_i| * |B_i|`) completely out of `ℝ`, `Real.rpow`, `/`, and `-` into
exact `ℕ` integer-power inequalities: `(Nat.card H) ^ d ≤ n ^ (2 * d + 1)` and
`∀ i : Fin n, n ^ (2 * d - 1) ≤ ((A i).card * (B i).card) ^ d`.
-/

namespace OMA.R_Green36_green_36_R1_H2_R1

open Filter
open scoped Pointwise Classical

def H1 : Prop :=
  (∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H) ^ d ≤ n ^ (2 * d + 1) ∧
        (∀ i : Fin n, n ^ (2 * d - 1) ≤ ((A i).card * (B i).card) ^ d) ∧
        Green36.Green36Property A B) →
  (
    ∀ d N : ℕ, 1 ≤ d →
      ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
        ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
          (Nat.card H : ℝ) ≤ (n : ℝ) ^ (2 + (1 : ℝ) / (d : ℝ)) ∧
          (∀ i : Fin n, (n : ℝ) ^ (2 - (1 : ℝ) / (d : ℝ)) ≤ ((A i).card : ℝ) * ((B i).card : ℝ)) ∧
          Green36.Green36Property A B
  )

def H2 : Prop :=
  ∀ d N : ℕ, 1 ≤ d →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H) ^ d ≤ n ^ (2 * d + 1) ∧
        (∀ i : Fin n, n ^ (2 * d - 1) ≤ ((A i).card * (B i).card) ^ d) ∧
        Green36.Green36Property A B

theorem main : H1 → H2 → OMA.R_Green36_green_36_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Green36_green_36_R1_H2_R1
