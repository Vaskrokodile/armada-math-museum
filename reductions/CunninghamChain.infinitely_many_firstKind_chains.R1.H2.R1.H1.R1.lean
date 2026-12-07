import OMAReductions.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1

-- Reduction CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1.R1 of step CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
# Closed-Form Mod-6 Congruence Reduction of First-Kind Cunningham Chains (`CunninghamChain`)

Eliminates the recursive `CunninghamChain.firstKindTerm` definition and incorporates the necessary
mod-6 congruence `p ≡ 5 (mod 6)` (setting `p = 6 * k - 1`, `1 ≤ k`): since
`firstKindTerm p i + 1 = 2 ^ i * (p + 1)`, the prefix primality problem reduces equivalently to
the closed-form exponential prime pattern `∀ i < L, (6 * k * 2 ^ i - 1).Prime`.
-/

namespace OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1

open CunninghamChain

def H1 : Prop :=
  (∀ L : ℕ, 1 ≤ L → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime) →
  (∀ L : ℕ, ∃ p : ℕ, ∀ i < L, (firstKindTerm p i).Prime)

def H2 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ k : ℕ, 1 ≤ k ∧ ∀ i < L, (6 * k * 2 ^ i - 1).Prime

theorem main : H1 → H2 → OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_CunninghamChain_infinitely_many_firstKind_chains_R1_H2_R1_H1_R1
