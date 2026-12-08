import OMAStatements.S_mo_322598
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=FINITE_CHECK>f(x)={z<=x};embed=1</ACT><EOS>

open OMA.S_mo_322598

theorem OMA.solution : type_of% @OMA.S_mo_322598.main := by
  intro P _ _ _
  refine ⟨fun x => Finset.univ.filter (· ≤ x), fun x y => ?_⟩
  constructor
  · intro hsub
    have hx : x ∈ Finset.univ.filter (· ≤ x) := by simp
    exact (Finset.mem_filter.mp (hsub hx)).2
  · intro hxy z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact le_trans hz hxy
