import Mathlib

namespace OMA.S_oeis_a029766

/-- Labelled rooted trees as simple graphs on a fixed vertex set. The
degree constraint is the one in the A029766 entry. -/
def UnaryBinary (n : ℕ) :=
  { t : SimpleGraph (Fin n) × Fin n //
    t.1.IsTree ∧ ∀ v : Fin n, Nat.card (t.1.neighborSet v) ≤ 3 }

/-- A033485; A040039 repeats each of its terms twice. -/
def binaryPartitions (n : ℕ) : ℕ :=
  if h : n ≤ 1 then 1
  else binaryPartitions (n-1) + binaryPartitions (n/2)
termination_by n
decreasing_by
  all_goals first | omega | exact Nat.div_lt_self (by omega) (by decide)

def a040039 (n : ℕ) : ℕ := binaryPartitions (n/2+1)

theorem main : ∀ n : ℕ, 0 < n →
    Nat.card (UnaryBinary n) = n.factorial * a040039 (n-1) := by
  sorry

end OMA.S_oeis_a029766
