import Mathlib

/-!
# Counting the subsets stable under T or under RT

Source: https://arxiv.org/abs/2609.32065, Corollary 3.4 together with the counting argument
before it, based on Lemma 3.3 (José Felipe Voloch, Recovering curves from isogeny classes of
Prym varieties)

In Section 3 the paper uses the commuting involutions T(a) = (v²a - 1)/(a - v²) and R(a) = 1/a
and a family of roots a_1, ..., a_{4r} grouped in blocks of four, with
a_{4j+2} = T(a_{4j+1}), a_{4j+3} = R(a_{4j+1}), a_{4j+4} = R(T(a_{4j+1})) for j = 0, ..., r - 1.
So on each block, T swaps a_{4j+1} with a_{4j+2} and a_{4j+3} with a_{4j+4}, while RT swaps
a_{4j+1} with a_{4j+4} and a_{4j+2} with a_{4j+3}. By Lemma 3.3, every nonempty set S of these
roots with T(S) = S or RT(S) = S gives a pair of double covers with isogenous Pryms, and the
paper counts these sets by inclusion-exclusion: 4^r - 1 nonempty T-stable sets, 4^r - 1
nonempty RT-stable sets, 2^r - 1 nonempty sets stable under both, hence 2·4^r - 2^r - 1 sets,
the number of isogenous Pryms stated in Corollary 3.4.

Only this combinatorial count is formalized. The Prym varieties, double covers and isogenies,
and the algebraic identities of Lemma 3.3, are not formalized. The root a_{4j+k+1} is indexed
by the pair (j, k) in Fin r × Fin 4, and T and RT act on the indices as the permutations
described above.
-/

namespace OMA.S_arxiv_2609_32065

/-- The action of T on the position inside a block: it swaps 0 with 1 and 2 with 3. -/
def tPos : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The action of RT on the position inside a block: it swaps 0 with 3 and 1 with 2. -/
def rtPos : Fin 4 → Fin 4 := ![3, 2, 1, 0]

/-- The action of T on the indices (j, k) of the roots a_{4j+k+1}. -/
def tAct {r : ℕ} (p : Fin r × Fin 4) : Fin r × Fin 4 := (p.1, tPos p.2)

/-- The action of RT on the indices (j, k) of the roots a_{4j+k+1}. -/
def rtAct {r : ℕ} (p : Fin r × Fin 4) : Fin r × Fin 4 := (p.1, rtPos p.2)

/-- Corollary 3.4 count: the number of nonempty sets S of the 4r roots with T(S) = S or
RT(S) = S is 2·4^r - 2^r - 1. -/
theorem main : ∀ r : ℕ,
    ((Finset.univ : Finset (Finset (Fin r × Fin 4))).filter (fun S =>
      S.Nonempty ∧ (S.image tAct = S ∨ S.image rtAct = S))).card = 2 * 4 ^ r - 2 ^ r - 1 := by
  sorry

end OMA.S_arxiv_2609_32065
