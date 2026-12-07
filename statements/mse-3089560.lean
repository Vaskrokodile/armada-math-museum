import Mathlib

/-!
# Graceful labeling of every finite path

Source: https://math.stackexchange.com/questions/3089560
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For a path indexed by vertices 0 through n, the labeling is a bijection
onto 0 through n. The labeling gives the edge from i to i+1 the
difference n-i, so the edge differences are exactly 1 through n.
-/

namespace OMA.S_mse_3089560

def label (n i : ℕ) : ℕ :=
  if i % 2 = 0 then i/2 else n-i/2

theorem main : ∀ (n : ℕ),
    (∀ i ≤ n, label n i ≤ n) ∧
    (∀ i j, i ≤ n → j ≤ n → label n i = label n j → i = j) ∧
    (∀ v ≤ n, ∃ i ≤ n, label n i = v) ∧
    (∀ i < n,
      ((label n (i+1) : ℤ) - label n i).natAbs = n-i) := by
  sorry

end OMA.S_mse_3089560
