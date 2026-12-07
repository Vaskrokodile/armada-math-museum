import Mathlib

/-! Source: https://mathoverflow.net/questions/234993 -/

namespace OMA.S_mo_234993

def PrimeIdeal {M : Type} [CommMonoidWithZero M] (P : Set M) : Prop :=
  0 ∈ P ∧ 1 ∉ P ∧ ∀ x y : M, x * y ∈ P ↔ x ∈ P ∨ y ∈ P

/-- In the convention where prime congruences are those with cancellative
nontrivial quotient with zero, the zero class is a prime ideal. Conversely
every prime ideal is the zero class of the kernel congruence of its
indicator homomorphism to the two-element monoid with zero. The last
conjunct exhibits failure of cancellation outside a prime ideal, which
is also failure of cancellation in its Rees quotient. -/
theorem main : ∀ (M : Type) [CommMonoidWithZero M],
    (∀ (N : Type) [MonoidWithZero N] [IsCancelMulZero N] [Nontrivial N] (f : M →*₀ N),
      PrimeIdeal {x | f x = 0}) ∧
    (∀ P : Set M, PrimeIdeal P ↔ ∃ χ : M →*₀ ZMod 2, ∀ x, χ x = 0 ↔ x ∈ P) ∧
    ∃ P : Set (ZMod 2 × ZMod 2), PrimeIdeal P ∧
      ∃ a x y, a ∉ P ∧ x ∉ P ∧ y ∉ P ∧ x ≠ y ∧ a * x = a * y := by sorry

end OMA.S_mo_234993
