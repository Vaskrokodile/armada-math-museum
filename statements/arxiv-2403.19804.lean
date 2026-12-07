import Mathlib

/-!
# The Fibonacci trees of the Kronecker quiver Grassmannians have Fibonacci many vertices

Source: https://arxiv.org/abs/2403.19804, the unnumbered Lemma inside the Example with label
`example20240110`, section "The Fibonacci trees" (Ulysses Alvarez and Kyungyong Lee, "An explicit
description for quiver Grassmannians of the Kronecker quiver")

For `1 ≤ ν ≤ μ ≤ n` the paper defines `F_1^{(ν,μ)}` as the set of tuples `(m_0, ..., m_β)` with
`β ∈ [0, 2n - 1]` and entries in `[ν, μ]` such that `m_0 = μ` and
`m_0 ≥ m_1 > m_2 ≥ m_3 > ⋯` (a weak step from an even position, a strict step from an odd
position), and `F_2^{(ν,μ)}` in the same way with `m_0 > m_1 ≥ m_2 > m_3 ≥ ⋯` (a strict step
from an even position, a weak step from an odd one). The vertices of the Fibonacci tree
`F_η^{(ν,μ)}(P)` are the elements of `F_η^{(ν,μ)}`, and the lemma says that their number is a
Fibonacci number (its proof is "Straightforward."). Stated here is the precise form, with the
index of the Fibonacci number: `|F_1^{(ν,μ)}| = F_{2(μ-ν)+3}` and `|F_2^{(ν,μ)}| = F_{2(μ-ν)+2}`
(`Nat.fib`, with `F_1 = F_2 = 1`). The paper's example `n = 3`, `(ν, μ) = (1, 3)` lists `13` and
`8` tuples.

A tuple `(m_0, ..., m_β)` is the list `[m_0, ..., m_β]` of length `β + 1`, and
`F n ν μ η` is `F_η^{(ν,μ)}` (`η = 1, 2`): position `i` is followed by a strict step exactly when
`i + η` is even. The set is finite, so `Set.ncard` is its number of elements.

Credit: @yhay81

Not stated: the tree structure, the framed trees, and the paper's results on quiver
Grassmannians of the Kronecker quiver.
-/

namespace OMA.S_arxiv_2403_19804

/-- `F_η^{(ν,μ)}` for the parameter `n`: lists `[m_0, ..., m_β]` with `0 ≤ β ≤ 2n - 1`,
`m_0 = μ`, entries in `[ν, μ]`, and `m_{i+1} < m_i` if `i + η` is even, `m_{i+1} ≤ m_i`
otherwise. -/
def F (n ν μ η : ℕ) : Set (List ℕ) :=
  {l | 1 ≤ l.length ∧ l.length ≤ 2 * n ∧ l.head? = some μ ∧ (∀ m ∈ l, ν ≤ m ∧ m ≤ μ) ∧
    ∀ i (h : i + 1 < l.length), if Even (i + η) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]}

theorem main : ∀ n ν μ : ℕ, 1 ≤ ν → ν ≤ μ → μ ≤ n →
    (F n ν μ 1).ncard = Nat.fib (2 * (μ - ν) + 3) ∧
      (F n ν μ 2).ncard = Nat.fib (2 * (μ - ν) + 2) := by
  sorry

end OMA.S_arxiv_2403_19804
