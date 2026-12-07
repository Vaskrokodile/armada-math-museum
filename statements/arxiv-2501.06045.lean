import Mathlib

/-!
# Coinvariance of one-sided coideals under a factor coalgebra

Serge Skryabin, *On Takeuchi’s correspondence*, Lemma 1.1.
https://arxiv.org/abs/2501.06045

A right coideal is left coinvariant under a factor coalgebra precisely when the
quotient map sends each element to its counit times the image of the unit. The analogous
criterion exchanges left and right. For coideals containing the unit, these criteria
can also be expressed as containment of their augmentation subspaces in the kernel.
-/

namespace OMA.S_arxiv_2501_06045

open TensorProduct Coalgebra

theorem main : ∀ {k H C : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [AddCommGroup C] [Module k C] [Coalgebra k C]
    (_ : Function.Bijective (HopfAlgebra.antipode k : H →ₗ[k] H))
    (π : H →ₗc[k] C) (_ : Function.Surjective π) (A B : Submodule k H)
    (_ : ∀ x ∈ A, comul (R := k) x ∈ LinearMap.range (A.subtype.rTensor H))
    (_ : ∀ x ∈ B, comul (R := k) x ∈ LinearMap.range (B.subtype.lTensor H)),
    let L := ∀ x ∈ A, π.toLinearMap.rTensor H (comul x) = π 1 ⊗ₜ[k] x
    let R := ∀ x ∈ B, π.toLinearMap.lTensor H (comul x) = x ⊗ₜ[k] π 1
    (L ↔ ∀ x ∈ A, π x = counit (R := k) x • π 1) ∧
    (R ↔ ∀ x ∈ B, π x = counit (R := k) x • π 1) ∧
    (1 ∈ A → (L ↔ A ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π.toLinearMap)) ∧
    (1 ∈ B → (R ↔ B ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π.toLinearMap)) := by
  sorry

end OMA.S_arxiv_2501_06045
