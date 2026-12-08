import OMAStatements.S_mo_320639
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-320639
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>sq=1-y2;pigeon=2;pyth=3,4,5</ACT><OBS>=1;d
-/

open OMA.S_mo_320639

theorem OMA.solution : type_of% @OMA.S_mo_320639.main := by
  constructor
  · intro x₁ x₂ x₃ y h1 h2 h3
    have h12 : x₁ = x₂ ∨ x₁ = -x₂ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    have h13 : x₁ = x₃ ∨ x₁ = -x₃ := sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith)
    rcases h12 with h | h
    · exact Or.inl h
    · rcases h13 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (by linarith))
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
