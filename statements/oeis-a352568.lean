import Mathlib.Data.Nat.Dist
import Mathlib.Data.Multiset.Filter

/-!
# The Buratti–Horak–Rosa conjecture in OEIS A352568

Source: https://oeis.org/A352568 (Brendan McKay's comment of 14 May 2022).
Reference: https://arxiv.org/abs/2205.06004 (McKay and Peters).
Credit: @G-briel-cyber (formal statement).

A352568 counts realizable multisets of segment types. The conjecture quoted
in the entry characterizes each such multiset. For a regular polygon, sorting
chord lengths increasingly gives the same type numbers as the shorter cyclic
separations of the endpoints. The sequence starts at one vertex.
-/

namespace OMA.S_oeis_a352568

/-- Type of a chord between labels `u` and `v` in the cyclic order on `n` vertices. -/
def edgeType (n u v : ℕ) : ℕ :=
  min (Nat.dist u v) (n - Nat.dist u v)

/-- Consecutive chord types of a path; there is no edge from the end back to the start. -/
def steps (n : ℕ) : List ℕ → List ℕ
  | u :: v :: t => edgeType n u v :: steps n (v :: t)
  | _ => []

/-- The vertex list traverses each label exactly once; the step order is unrestricted. -/
def realizable (n : ℕ) (L : Multiset ℕ) : Prop :=
  ∃ w : List ℕ, w.Perm (List.range n) ∧ (↑(steps n w) : Multiset ℕ) = L

/-- At most `n - d` entries, counted with multiplicity, are divisible by `d`. -/
def divisorCondition (n : ℕ) (L : Multiset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d ∣ n → (L.filter (fun s => d ∣ s)).card ≤ n - d

/-- For every polygon order and every multiset of the allowable size and types,
realizability is equivalent to the divisor condition. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∀ L : Multiset ℕ, L.card = n - 1 →
      (∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2) →
      (realizable n L ↔ divisorCondition n L) := by
  sorry

end OMA.S_oeis_a352568
