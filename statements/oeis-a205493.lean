import Mathlib

/-!
# OEIS A205493: third row or column of the zig-zag Eulerian table A205497

Source: https://oeis.org/A205493
Credit: Sudharsan Rajendiran

A205493 is the third row (or column) of the array `M` underlying A205497, the zig-zag Eulerian
number triangle `T(n, k)`. By the entry A205497 (Kyle Petersen, 2024), `T(n, k)` is the number of
up-down permutations of length `n` with exactly `k` big returns, where a big return is a pair
`(i, i+1)` such that `i` appears more than one place to the right of `i+1`. Dropping the first two
rows of the triangle, `M(r, c) = T(r + c + 2, c)`, so `a(n) = M(3, n) = M(n, 3) = T(n + 5, 3)` (offset 0;
data 1, 14, 109, 623, 2951, 12331, ...). The symmetry `M(n, 3) = M(3, n)` (Conjecture 1 of the entry)
follows from the known symmetry of zig-zag Eulerian polynomials, so we state only Conjecture 2 of
L. Edson Jeffery (Jan 2012): with `w = 2 cos(π/9)`, `a(n+1)/a(n) → w^3 - 2w`.

Conventions: a permutation of length `n` is `σ : Equiv.Perm (Fin n)`, read as the word
`σ 0, σ 1, ..., σ (n-1)` with letters `0..n-1`; up-down means `σ i < σ (i+1)` for even `i` and
`σ i > σ (i+1)` for odd `i`; the position of letter `j` is `σ.symm j`, and `(j, j+1)` is a big return
when `σ.symm j > σ.symm (j+1) + 1`.
-/

namespace OMA.S_oeis_a205493

/-- The word `σ 0, σ 1, ...` is up-down: it rises at even positions and falls at odd positions. -/
abbrev IsUpDown {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 → (Even i.val → σ i < σ j) ∧ (Odd i.val → σ j < σ i)

/-- Number of big returns: letters `j` such that `j` appears more than one place to the right of
`j + 1`. -/
def bigReturns {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.2.val = p.1.val + 1 ∧ (σ.symm p.2).val + 1 < (σ.symm p.1).val).card

/-- The zig-zag Eulerian number `T(n, k)` (A205497): up-down permutations of length `n` with
exactly `k` big returns. -/
def T (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => IsUpDown σ ∧ bigReturns σ = k).card

/-- A205493(n) = M(3, n) = T(n + 5, 3), offset 0. -/
def a (n : ℕ) : ℕ := T (n + 5) 3

/-- Conjecture 2 of A205493: `a(n+1)/a(n) → w^3 - 2w` with `w = 2 cos(π/9)`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) Filter.atTop
      (nhds ((2 * Real.cos (Real.pi / 9)) ^ 3 - 2 * (2 * Real.cos (Real.pi / 9)))) := by
  sorry

end OMA.S_oeis_a205493
