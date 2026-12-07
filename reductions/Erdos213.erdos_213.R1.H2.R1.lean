import OMAReductions.R_Erdos213_erdos_213_R1

/-!
# Reduction of Erdős 213 (all n except 7) into the small hereditary cases and the open core

`Erdos213.Erdos213For n` asks for n points in the plane, no three collinear, no four
concyclic, with all pairwise distances integral. The conditions are hereditary to
subsets, so the seven-point Kreisel–Kurz construction (proved as the merged step
`Erdos213.erdos_213.R1.H1`) yields every n ≤ 7 by passing to subsets; that covers
n ∈ {4, 5, 6} here. The remaining range n ≥ 8 is the open core of Erdős Problem 213:
no integral point set in general position with eight or more points is known
(the Kreisel–Kurz record n = 7 has stood since 2008; the parent is tagged
`research open` in FormalConjectures).

* `H1`: the small cases n ∈ {4, 5, 6}. Provable from the merged H1 construction:
  every subset of a witness for n = 7 is again finite, non-trilinear, free of concyclic
  quadruples, and pairwise integral.
* `H2`: the open core, n ≥ 8.
-/

-- Reduction Erdos213.erdos_213.R1.H2.R1 of step Erdos213.erdos_213.R1.H2
-- Credit: @theopavlove

namespace OMA.R_Erdos213_erdos_213_R1_H2_R1

/-- The hereditary small cases: general-position integral point sets with 4, 5, or 6 points. -/ 
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 6 → Erdos213.Erdos213For n

/-- The open core: general-position integral point sets with 8 or more points. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → Erdos213.Erdos213For n

theorem main : H1 → H2 → OMA.R_Erdos213_erdos_213_R1.H2 := by
  intro h1 h2 n hn hne
  rcases Nat.lt_or_ge n 7 with h | h
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_Erdos213_erdos_213_R1_H2_R1
