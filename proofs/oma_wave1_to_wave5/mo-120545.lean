import OMAStatements.S_mo_120545
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): (a+bx)*(c+dx)*;nz=1</ACT>)(a+bx)*((a+bx);nz

open OMA.S_mo_120545

theorem OMA.solution : type_of% @OMA.S_mo_120545.main := by
  intro a b c d u v x h1 h2
  have h12 : (a + b * x) * (c + d * x) ≠ 0 := mul_ne_zero h1 h2
  rw [← mul_eq_zero_iff_left h12]
  have hclear : (a + b * x) * (c + d * x) * (u / (a + b * x) + v / (c + d * x)) =
      u * (c + d * x) + v * (a + b * x) := by
    rw [mul_add]
    have t1 : (a + b * x) * (c + d * x) * (u / (a + b * x)) = u * (c + d * x) := by
      rw [mul_comm (a + b * x) (c + d * x), mul_assoc, mul_comm (a + b * x),
        div_mul_cancel₀ u h1, mul_comm]
    have t2 : (a + b * x) * (c + d * x) * (v / (c + d * x)) = v * (a + b * x) := by
      rw [mul_assoc, mul_comm (c + d * x), div_mul_cancel₀ v h2, mul_comm]
    rw [t1, t2]
  rw [hclear]
