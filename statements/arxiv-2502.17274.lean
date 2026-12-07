import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2502_17274

noncomputable def scaledPower (k : ℕ) (a : ℂ) : Polynomial ℂ :=
  Polynomial.C (a ^ k / (k.factorial : ℂ)) * Polynomial.X ^ k

noncomputable def negativeUnitPolynomial (n : ℕ) : Polynomial ℂ :=
  (∑ j ∈ Finset.range (n + 1), scaledPower (n - j) ((j : ℂ) + 1)) +
    (∑ j ∈ Finset.range n, scaledPower (n - 1 - j) ((j : ℂ) + 1)) -
    scaledPower n (-1)

/-- The real, negative, simple zeros in Theorem 1 and the finite-order zero-free interval. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
        z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0) ∧
    (∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ)) := by
  sorry

end OMA.S_arxiv_2502_17274
