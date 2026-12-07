import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1

-- Reduction Erdos342.erdos_342.parts.iii.R1.H2.R1 of step Erdos342.erdos_342.parts.iii.R1.H2
-- Credit: @Oceanswave

/-!
# Dyadic Subsequence Reduction of Erdős Problem 342 part (iii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos342_erdos_342_parts_iii_R1.H2` (`∀ M, ∀ᶠ n in atTop, M * n ≤ a n` for every
Ulam sequence `a`) out of `Filter.atTop` and from all indices `n` down to the dyadic subsequence
`n = 2 ^ k`: using strict monotonicity of Ulam sequences (`ulam_strictMono`) and dyadic
bracketing `2 ^ k ≤ n < 2 ^ (k + 1)`, superlinear growth at powers of two (`(2 * M) * 2 ^ k ≤ a (2 ^ k)`)
forces `M * n ≤ a n` for all `n ≥ 2 ^ K`.
-/

namespace OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

open Filter
open scoped Classical

def H1 : Prop :=
  (∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M * 2 ^ k ≤ a (2 ^ k)) →
  (
    ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
      ∀ M : ℕ, ∀ᶠ n : ℕ in atTop, M * n ≤ a n
  )

def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a →
    ∀ M : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → M * 2 ^ k ≤ a (2 ^ k)

theorem main : H1 → H2 → OMA.R_Erdos342_erdos_342_parts_iii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1
