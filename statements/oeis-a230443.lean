import Mathlib
/-
# A230443: Goldbach pairs whose prime difference has few binary runs

Source: https://oeis.org/A230443

For `2n`, count unordered representations `2n = p1 + p2` with
`p1 <= p2` primes such that the binary expansion of `p2 - p1` has at
most `4` runs of equal digits.  This is a tightened form of Goldbach's
conjecture; it is hypothesized that the only indices `n > 1` with no
such representation are `n = 1402` and `n = 27242`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We state that hypothesis.  An independent sieve computation reproduced
all `9999` published counts, and a scan to `n = 100000` found exactly the
two predicted zero terms.  The body remains `sorry` pending human review.
-/
namespace OMA.S_oeis_a230443

/-- Number of maximal blocks of equal digits in the binary expansion. -/
def bitRuns (k : ℕ) : ℕ :=
  let ds := Nat.digits 2 k
  1 + (((ds.zip ds.tail).map (fun p => decide (p.1 ≠ p.2))).count true)

/-- Unordered Goldbach representations of `2n` whose difference has at
most `4` binary runs. -/
noncomputable def goldbachRunsCount (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 n).filter
    (fun p => Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ p ≤ 2 * n - p ∧
      bitRuns (2 * n - 2 * p) ≤ 4)).card

theorem main :
    ∀ n : ℕ, 1 < n → n ≠ 1402 → n ≠ 27242 →
      0 < goldbachRunsCount n := by
  sorry

end OMA.S_oeis_a230443
