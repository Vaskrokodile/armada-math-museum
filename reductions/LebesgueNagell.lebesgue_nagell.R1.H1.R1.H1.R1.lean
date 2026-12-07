import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1

-- Reduction LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1.R1 of step LebesgueNagell.lebesgue_nagell.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Division-Free Paired-Term Thue Normalization (`LebesgueNagell`)

Eliminates `Odd p` (writing `p = 2 * m + 1` with `1 ≤ m`) and the floor division `k / 2` in
`OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1.H1` by pairing the adjacent even and odd binomial
terms `k = 2 * j` and `k = 2 * j + 1` that share the exact power `2 ^ j`.
-/

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1

def H1 : Prop :=
  (∀ (m : ℕ), 1 ≤ m → (2 * m + 1).Prime → ∀ (a b : ℤ),
    ∑ j ∈ Finset.range (m + 1),
      (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) * 2 ^ j = 1 →
      a = 1 ∧ b = 0) →
  (∀ (p : ℕ), p.Prime → Odd p → ∀ (a b : ℤ),
    ∑ k ∈ Finset.range (p + 1), (p.choose k : ℤ) * a ^ (p - k) * b ^ k * 2 ^ (k / 2) = 1 →
      a = 1 ∧ b = 0)

def H2 : Prop :=
  ∀ (m : ℕ), 1 ≤ m → (2 * m + 1).Prime → ∀ (a b : ℤ),
    ∑ j ∈ Finset.range (m + 1),
      (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
        ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) * 2 ^ j = 1 →
      a = 1 ∧ b = 0

theorem main : H1 → H2 → OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1
