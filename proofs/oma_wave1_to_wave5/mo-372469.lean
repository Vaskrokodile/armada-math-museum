import OMAStatements.S_mo_372469
import Mathlib

open OMA.S_mo_372469
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_372469.main := by
  intro E _ _ v hv
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hmul : ‖v‖ * ‖v‖ ≠ 0 := mul_ne_zero hnorm hnorm
  constructor
  · rw [real_inner_self_eq_norm_mul_norm, div_self hmul, Real.arccos_one]
  · rw [inner_neg_right, real_inner_self_eq_norm_mul_norm, norm_neg, neg_div, div_self hmul, Real.arccos_neg_one]