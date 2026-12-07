import OMAReductions.R_Erdos1109_erdos_1109_R1

-- Reduction Erdos1109.erdos_1109.R1.H2.R1 of step Erdos1109.erdos_1109.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 1109 (`R1.H2.R1`)

Reduces `OMA.R_Erdos1109_erdos_1109_R1.H2` completely out of `ℝ`, `Real.rpow`, Vinogradov
notation `≪`, `Filter.atTop`, and the real exponent `ε ∈ (0, 3 / 4]` into the pure-`ℕ`
integer-power bound `(f N) ^ m ≤ C * N` for every integer `m ≥ 2`, lifting back via
`m = max 2 ⌈1 / ε⌉₊` and `m`-th roots.
-/

namespace OMA.R_Erdos1109_erdos_1109_R1_H2_R1

open Filter Asymptotics Erdos1109

def H1 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    (f N) ^ m ≤ C * N) →
  (
    ∀ ε : ℝ, 0 < ε → ε ≤ 3 / 4 →
      (fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε
  )

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    (f N) ^ m ≤ C * N

theorem main : H1 → H2 → OMA.R_Erdos1109_erdos_1109_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1109_erdos_1109_R1_H2_R1
