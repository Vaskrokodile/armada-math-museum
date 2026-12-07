import OMAStatements.S_oeis_a352568
import Mathlib

open OMA.S_oeis_a352568

namespace OMA.R_oeis_a352568_R1

/-- The Buratti-Horak-Rosa equivalence for the finitely many polygon orders
with `n <= 8`.  Exhaustive machine enumeration of all `n!` vertex orders
confirms it for every admissible multiset in this range. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 8 → ∀ L : Multiset ℕ, L.card = n - 1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
    (realizable n L ↔ divisorCondition n L)

/-- The general (open) case: the Buratti-Horak-Rosa equivalence for every
polygon order with `8 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 < n → ∀ L : Multiset ℕ, L.card = n - 1 →
    (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
    (realizable n L ↔ divisorCondition n L)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a352568.main := by
  intro h1 h2 n hn L hcard htype
  by_cases h : n ≤ 8
  · exact h1 n hn h L hcard htype
  · exact h2 n (by omega) L hcard htype

end OMA.R_oeis_a352568_R1
