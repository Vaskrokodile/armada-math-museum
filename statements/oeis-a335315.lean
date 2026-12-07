import Mathlib

/-!
# OEIS A335315: distinct sequence where digit sums of adjacent pairs divide their concatenation

Source: https://oeis.org/A335315
Credit: Sudharsan Rajendiran

A335315 is the lexicographically earliest sequence of distinct positive integers such that the sum
of digits of any consecutive pair of terms divides their consecutive concatenation (offset 1,
a(1) = 1). The entry conjectures that (1) this is a permutation of the positive integers and
(2) the concatenation of any pair of adjacent terms is a composite number. We state both, as a
conjunction.

Conventions: everything is in base 10. The concatenation of x and m is
cat x m = x * 10 ^ (number of digits of m) + m; the sum of digits of the pair is
digitSum x + digitSum m (which equals the digit sum of the concatenation). Lexicographic
minimality is the greedy rule: a(n+1) is the least positive m not among a(1), ..., a(n) with
digitSum a(n) + digitSum m dividing cat a(n) m. The list terms k holds a(1), ..., a(k+1) in
order, and a n reads position n - 1 of terms n (a 0 = 0 is junk). Since adjacent concatenations are
at least 12, composite is stated as not prime. We checked the definition against the first 3000
terms of the b-file.
-/

namespace OMA.S_oeis_a335315

/-- Sum of the decimal digits of n. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- Decimal concatenation of x followed by m. -/
def cat (x m : ℕ) : ℕ := x * 10 ^ (Nat.digits 10 m).length + m

/-- The greedy next term after the list L = [a(1), ..., a(n)]. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m}

/-- terms k = [a(1), ..., a(k+1)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => terms k ++ [next (terms k)]

/-- A335315(n) for n ≥ 1 (a 0 = 0 is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjectures: A335315 is a permutation of the positive integers, and the concatenation of any
two adjacent terms is composite. -/
theorem main :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} ∧
      ∀ n : ℕ, 1 ≤ n → ¬ (cat (a n) (a (n + 1))).Prime := by
  sorry

end OMA.S_oeis_a335315
