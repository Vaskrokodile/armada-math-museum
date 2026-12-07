import Mathlib

/-!
# Finite generation of connected graded Noetherian algebras

Nicolás Andruskiewitsch, István Heckenberger, and Leandro Vendramin,
*On Noetherian pointed Hopf algebras*, Lemma 8.
https://arxiv.org/abs/2608.15856

For an algebra graded by the natural numbers, connectedness means
that the degree-zero component is precisely the image of the ground field.
Left Noetherianity then implies finite generation as an algebra and
finite dimension of every homogeneous component over the ground field.
-/

namespace OMA.S_arxiv_2608_15856

theorem main : ∀ (k A : Type*) [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A],
    (𝒜 0 : Set A) = Set.range (algebraMap k A) →
    Algebra.FiniteType k A ∧ ∀ n, FiniteDimensional k (𝒜 n) := by
  sorry

end OMA.S_arxiv_2608_15856
