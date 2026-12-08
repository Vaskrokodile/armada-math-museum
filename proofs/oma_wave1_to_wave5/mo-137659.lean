import OMAStatements.S_mo_137659
import Mathlib

open OMA.S_mo_137659

theorem OMA.solution : type_of% @OMA.S_mo_137659.main := by
  ext ⟨x, y⟩
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hx : (x ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hy : (y ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (y ^ 2 - 1)]
    have hx1 : x = 1 ∨ x = -1 := by
      have : (x - 1) * (x + 1) = 0 := by nlinarith [sq_eq_zero_iff.mp hx]
      rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linarith
    have hy1 : y = 1 ∨ y = -1 := by
      have : (y - 1) * (y + 1) = 0 := by nlinarith [sq_eq_zero_iff.mp hy]
      rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linarith
    rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
