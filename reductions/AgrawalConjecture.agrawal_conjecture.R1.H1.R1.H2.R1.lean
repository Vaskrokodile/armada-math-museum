import OMAReductions.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1

-- Reduction AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2.R1 of step AgrawalConjecture.agrawal_conjecture.R1.H1.R1.H2
-- Credit: @Oceanswave

/-!
# Residue-Window Normalization and Explicit Prime-Power Witness (`AgrawalConjecture`)

Strengthens the arithmetic hypotheses of `OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1.H2`
by deriving `3 ≤ n.minFac`, `21 ≤ n`, and `p % 6 = 1 ∨ p % 6 = 5`, combining `n.Coprime p` with
`¬ p ∣ n ^ 2 - 1` into the subtraction-free residue window `2 ≤ n % p ∧ n % p + 2 ≤ p`, and
unpacking `IsPrimePow m` into explicit prime-power witnesses `q ^ k` (`q.Prime ∧ 1 ≤ k`).
-/

namespace OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1

open Polynomial Finset

def H1 : Prop :=
  (∀ n p : ℕ, 21 ≤ n → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)) →
  (∀ n p : ℕ, 1 < n → ¬ n.Prime → Odd n → p.Prime → 5 ≤ p → n.Coprime p →
    (p + 2) * n.minFac ≤ n → ¬ p ∣ n ^ 2 - 1 →
    ∃ m : ℕ, IsPrimePow m ∧ m ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod m)[X]) ∣ (X - 1) ^ n - (X ^ n - 1))

def H2 : Prop :=
  ∀ n p : ℕ, 21 ≤ n → ¬ n.Prime → Odd n → 3 ≤ n.minFac →
    p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → 2 ≤ n % p → n % p + 2 ≤ p →
    (p + 2) * n.minFac ≤ n →
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ n ∧
      ¬ (X ^ p - 1 : (ZMod (q ^ k))[X]) ∣ (X - 1) ^ n - (X ^ n - 1)

theorem main : H1 → H2 → OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_AgrawalConjecture_agrawal_conjecture_R1_H1_R1_H2_R1
