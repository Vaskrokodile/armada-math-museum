import Mathlib.Order.Lattice
import Mathlib.Algebra.Order.Ring.Int

/-!
# The word modular in the notion "modular lattice"

Source: https://mathoverflow.net/questions/321551
Credit: @yhay81

The question (about the origin of the word "modular") recalls that a finite modular lattice
can be defined as a finite graded lattice whose rank function `ρ` satisfies
`ρ(x) + ρ(y) = ρ(x ∧ y) + ρ(x ∨ y)`, and states that an equivalent definition is the modular
law: `x ∨ (y ∧ z) = (x ∨ y) ∧ z` whenever `x ≤ z`.

One direction of that equivalence is formalized here, in a stronger form: in any lattice
(finite or not) with a strictly monotone integer-valued function `ρ` satisfying the rank
identity, the modular law holds. The rank function of a graded lattice is strictly monotone,
so this covers the question's definition.

Not stated here: the converse (a finite lattice satisfying the modular law is graded and its
rank function satisfies the identity), and the question itself, which is historical.
-/

namespace OMA.S_mo_321551

/-- A lattice with a strictly monotone `ρ : L → ℤ` satisfying
`ρ x + ρ y = ρ (x ⊓ y) + ρ (x ⊔ y)` satisfies the modular law. -/
theorem main :
    ∀ (L : Type) [Lattice L] (ρ : L → ℤ), StrictMono ρ →
      (∀ x y, ρ x + ρ y = ρ (x ⊓ y) + ρ (x ⊔ y)) →
        ∀ x y z : L, x ≤ z → x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ z := by
  sorry

end OMA.S_mo_321551
