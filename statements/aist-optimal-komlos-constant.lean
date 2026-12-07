import Mathlib

/-!
# Optimal constant in the Komlós vector-balancing theorem

Source: https://arxiv.org/abs/2609.27172 (Akbas and Sra, 2026); question collected by
Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: let `K*` be the least `K` such that for all `m, n`
and all `v₁, …, vₙ ∈ ℝᵐ` with `‖vᵢ‖₂ ≤ 1` there are signs `εᵢ ∈ {−1, 1}` with
`‖∑ εᵢ vᵢ‖_∞ ≤ K`. Determine `K*`. The Komlós conjecture `K* < ∞` was claimed proved in
Sept 2026: `K* < 3√(2π) ≈ 7.52` (Guo, Fang and Lu, arXiv:2609.11189, proof found by an AI
agent), an elementary proof with constant 36 (Karingula and Lovett, arXiv:2609.20979), and
`K* < 6.9013` (Akbas and Sra, arXiv:2609.27172). The best lower bound is
`K* ≥ 1 + √2 ≈ 2.414` (Kunisky, arXiv:2111.02974).

Modelling choices:
* The problem asks to determine `K*`, and the source gives no conjectured value. Statement
  files here cannot carry an answer placeholder, so, as in the merged statement
  `aist-difference-bases-constant`, `main` records the best bounds the catalogue states:
  `1 + √2 ≤ K* < 6.9013`. The upper bound is the catalogue's claimed Sept 2026 result
  (it implies the Komlós conjecture); determining `K*` itself is not expressible without a
  conjectured value.
* `Balances K` says the constant `K` works for every `m`, `n` and every family of vectors.
  The bounds are stated through it rather than through an infimum, so that nothing depends
  on how `sInf` treats an empty set: `K* < 6.9013` is `∃ K < 6.9013, Balances K`, and
  `K* ≥ 1 + √2` is `∀ K < 1 + √2, ¬ Balances K`. Both readings agree with the catalogue's
  least `K`, since the set of working constants is upward closed.
* Vectors in `ℝᵐ` are functions `Fin m → ℝ`; `‖vᵢ‖₂ ≤ 1` is `∑ j, vᵢ(j)² ≤ 1`, and
  `‖∑ εᵢ vᵢ‖_∞ ≤ K` is `|∑ i, εᵢ vᵢ(j)| ≤ K` for every coordinate `j`. Signs are real
  numbers equal to `1` or `-1`.
* The upper bound is written with the exact decimal `69013/10000` printed by the catalogue.
-/

namespace OMA.S_aist_optimal_komlos_constant

/-- The constant `K` works in the Komlós problem: for all `m, n` and all `v₁, …, vₙ ∈ ℝᵐ` with
Euclidean norm at most 1, some choice of signs makes every coordinate of `∑ εᵢ vᵢ` at most
`K` in absolute value. -/
def Balances (K : ℝ) : Prop :=
  ∀ m n : ℕ, ∀ v : Fin n → Fin m → ℝ, (∀ i, ∑ j, v i j ^ 2 ≤ 1) →
    ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ j, |∑ i, ε i * v i j| ≤ K

/-- The bounds recorded by the catalogue: `1 + √2 ≤ K* < 6.9013` (Kunisky; Akbas and Sra). -/
theorem main :
    (∃ K : ℝ, K < 69013 / 10000 ∧ Balances K) ∧
      ∀ K : ℝ, K < 1 + Real.sqrt 2 → ¬ Balances K := by
  sorry

end OMA.S_aist_optimal_komlos_constant
