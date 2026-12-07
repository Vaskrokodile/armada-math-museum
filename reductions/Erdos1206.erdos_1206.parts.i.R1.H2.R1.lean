import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1

namespace OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1

open Filter

/--
Reduces the Pure-`ℕ` Cube-Sidon Preimage Core `OMA.R_Erdos1206_erdos_1206_parts_i_R1.H2` by:
1. dyadic-scale reduction to powers of two `N = 2 ^ m` (at a 2x constant factor `2 * K`);
2. symmetry-breaking the 4-variable Sidon condition `a^3 + b^3 = c^3 + d^3` into strictly ordered
   nontrivial collisions `a < c ∧ c ≤ d ∧ d < b`.
-/
def H1 : Prop :=
  (∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3) ∧
      2 ^ m ≤ K * A.card) →
  (
    ∃ K : ℕ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
          a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
        N ≤ K * A.card
  )

def H2 : Prop :=
  ∃ K : ℕ, 1 ≤ K ∧ ∀ m : ℕ,
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (2 ^ m) ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3) ∧
      2 ^ m ≤ K * A.card

theorem main : H1 → H2 → OMA.R_Erdos1206_erdos_1206_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1
