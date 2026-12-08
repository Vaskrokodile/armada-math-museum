import OMAStatements.S_mo_446552
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=IDENTITY_CHECK>y=x;bound=y-|x-y|<=x;sup=x</ACT><EOS>

open OMA.S_mo_446552

theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmem : x ∈ Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - (n : ℝ) * |x - y|) :=
    ⟨⟨x, hx⟩, by simp⟩
  have hub : ∀ z ∈ Set.range (fun y : Set.Icc (0 : ℝ) 1 => (y : ℝ) - (n : ℝ) * |x - y|), z ≤ x := by
    rintro _ ⟨y, rfl⟩
    have h1 : (y : ℝ) - x ≤ |x - (y : ℝ)| := by
      rw [abs_sub_comm]
      exact le_abs_self ((y : ℝ) - x)
    have h2 : 0 ≤ |x - (y : ℝ)| := abs_nonneg _
    nlinarith
  exact le_antisymm (csSup_le ⟨x, hmem⟩ hub) (le_csSup ⟨x, hub⟩ hmem)
