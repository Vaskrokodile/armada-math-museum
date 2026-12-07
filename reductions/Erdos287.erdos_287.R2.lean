import FormalConjectures.ErdosProblems.«287»

/-! Reduction of Erdős Problem 287 through the documented prime-input route.  The pieces are
prime distribution, transfer to large arities, and finite small-arity exceptions. -/

namespace OMA.R_Erdos287_erdos_287_R2

open Erdos287

/-- For all large `N`, some prime `p ∈ [N, 2N]` has `(p + 1) / 2` prime. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2)

/-- The prime input implies the largest-gap statement for every sufficiently large arity. -/
def H2 : Prop :=
  (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∃ p : ℕ, Nat.Prime p ∧ N ≤ p ∧ p ≤ 2 * N ∧ Nat.Prime ((p + 1) / 2)) →
  ∃ k₀ : ℕ, ∀ (k : ℕ) (hk₀ : k₀ ≤ k) (hk : 2 ≤ k) (s : Fin k → ℕ),
    StrictMono s → 1 < s ⟨0, by omega⟩ →
    ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
    3 ≤ max_gap k s

/-- The finitely many arities below any transfer threshold also satisfy the largest-gap
statement. -/
def H3 : Prop :=
  ∀ k₀ : ℕ,
    (∀ (k : ℕ) (hk₀ : k₀ ≤ k) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      3 ≤ max_gap k s) →
    ∀ (k : ℕ) (hk₀ : k < k₀) (hk : 2 ≤ k) (s : Fin k → ℕ),
      StrictMono s → 1 < s ⟨0, by omega⟩ →
      ∑ i : Fin k, 1 / (s i : ℝ) = 1 →
      3 ≤ max_gap k s

theorem main : H1 → H2 → H3 → type_of% @Erdos287.erdos_287 := by
  intro hprime htransfer hfinite k hk s hs h0 hsum
  obtain ⟨k₀, hk₀⟩ := htransfer hprime
  by_cases hlarge : k₀ ≤ k
  · exact hk₀ k hlarge hk s hs h0 hsum
  · exact hfinite k₀ hk₀ k (by omega) hk s hs h0 hsum

end OMA.R_Erdos287_erdos_287_R2
