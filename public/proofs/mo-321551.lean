import OMAStatements.S_mo_321551
import Mathlib.Order.Lattice
import Mathlib.Algebra.Order.Ring.Int

theorem OMA.solution : type_of% @OMA.S_mo_321551.main := by
  intro L _ ρ hmono hmod x y z hxz
  have hle : x ⊔ (y ⊓ z) ≤ (x ⊔ y) ⊓ z := by
    refine le_inf (sup_le (le_sup_left.trans le_rfl) (inf_le_left.trans le_sup_right)) ?_
    exact sup_le hxz inf_le_right
  by_contra hne
  have hlt : x ⊔ (y ⊓ z) < (x ⊔ y) ⊓ z := lt_of_le_of_ne hle hne
  have hρlt : ρ (x ⊔ (y ⊓ z)) < ρ ((x ⊔ y) ⊓ z) := hmono hlt
  have h1 : x ⊓ (y ⊓ z) = x ⊓ y := by
    rw [← inf_assoc, inf_comm x y, inf_assoc, inf_eq_left.mpr hxz]
  have h2 : (x ⊔ y) ⊔ z = y ⊔ z := by
    rw [sup_comm x y, sup_assoc, sup_eq_right.mpr hxz]
  have hm1 := hmod x (y ⊓ z)
  have hm2 := hmod (x ⊔ y) z
  have hm3 := hmod x y
  have hm4 := hmod y z
  rw [h1] at hm1
  rw [h2] at hm2
  omega
