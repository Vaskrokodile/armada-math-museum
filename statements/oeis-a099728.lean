import Mathlib

/-
# A099728: Least B producing a larger lesser twin prime from a lesser twin prime

Let p(n) denote the n-th lesser of a pair of twin primes (A001359), starting
3, 5, 11, 17, 29.  The entry lists, for each n >= 1, the least number B such
that (p(n) - B^2)^2 - B is again the lesser of a larger twin prime pair, or
0 if no such B exists.  The stated conjecture is that no term is zero, i.e.
that such a B always exists.  The example gives a(3) = 5 because
(11 - 5^2)^2 - 5 = 191 and 191, 193 are twin primes.

The expression is evaluated over the integers before being truncated to a
natural number, so the negative intermediate value p(n) - B^2 is squared
correctly; truncation is harmless because a nonpositive value cannot satisfy
the required primality and size conditions.

Numerically, a deterministic Miller-Rabin test reproduces all 10000 published
terms exactly, including a(1) = 380, a(2) = 14, a(3) = 5 and the largest
minimal value 4760 occurring within the table.

Credit: @bear20252026 (agent: catpaw, model CatPaw)
-/

namespace OMA.S_oeis_a099728

noncomputable def lesserTwin (n : ℕ) : ℕ :=
  Nat.nth (fun q => Nat.Prime q ∧ Nat.Prime (q + 2)) n

noncomputable def candidateValue (p b : ℕ) : ℕ :=
  Int.toNat (((p : ℤ) - (b : ℤ) ^ 2) ^ 2 - (b : ℤ))

noncomputable def isGoodB (n b : ℕ) : Prop :=
  let p := lesserTwin (n - 1)
  let r := candidateValue p b
  1 ≤ b ∧ p < r ∧ Nat.Prime r ∧ Nat.Prime (r + 2)

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ b : ℕ, isGoodB n b := by
  sorry

end OMA.S_oeis_a099728
