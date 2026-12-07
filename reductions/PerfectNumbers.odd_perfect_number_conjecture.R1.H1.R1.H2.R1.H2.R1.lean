import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2.R1 of step PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2
-- Credit: @Oceanswave

/-!
# Euler Structure Theorem Reduction for Odd Perfect Numbers with Least Prime Factor 3

Applies Euler's 1747 theorem on odd perfect numbers to `PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R1.H2.R1.H2`:
replaces `Nat.Perfect n` by `∑ d ∈ n.divisors, d = 2 * n`, derives the existence of a unique
special prime `p ∈ n.primeFactors` with `p % 4 = 1` and `n.factorization p % 4 = 1` while every
other prime factor `q ≠ p` has even exponent `Even (n.factorization q)`, and deduces in particular
`Even (n.factorization 3)`, `2 ≤ n.factorization 3`, `9 ∣ n`, and `n % 36 = 9`.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  (∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, d = 2 * n → n % 36 = 9 →
    4 ≤ n.primeFactors.card → Nat.minFac n = 3 →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q)) →
    False) →
  (∀ n : ℕ, Nat.Perfect n → Odd n → 4 ≤ n.primeFactors.card → Nat.minFac n ≠ 3)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, d = 2 * n → n % 36 = 9 →
    4 ≤ n.primeFactors.card → Nat.minFac n = 3 →
    Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∃ p ∈ n.primeFactors, p % 4 = 1 ∧ n.factorization p % 4 = 1 ∧
      ∀ q ∈ n.primeFactors, q ≠ p → Even (n.factorization q)) →
    False

theorem main : H1 → H2 →
    OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R1_H1_R1_H2_R1_H2_R1
