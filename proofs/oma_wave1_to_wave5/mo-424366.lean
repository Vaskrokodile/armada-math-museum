import OMAStatements.S_mo_424366
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=FINITE_CHECK>n=4;non_edge=(a,b);third=c</ACT><EOS>

open OMA.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  intro G
  by_cases h : ∀ a b : Fin 4, a ≠ b → G.Adj a b
  · exact Or.inl h
  · right
    push_neg at h
    rcases h with ⟨a, b, hab, hnot⟩
    have hthird : ∀ x y : Fin 4, ∃ c : Fin 4, x ≠ c ∧ y ≠ c := by decide
    rcases hthird a b with ⟨c, hac, hbc⟩
    exact ⟨a, b, c, hab, hac, hbc, fun ⟨h1, _, _⟩ => hnot h1⟩
