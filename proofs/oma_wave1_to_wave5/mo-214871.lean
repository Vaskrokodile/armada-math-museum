import OMAStatements.S_mo_214871
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-214871
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>sum<=4;min<=2;sharp=1</ACT><EOS>
-/

open OMA.S_mo_214871

theorem OMA.solution : type_of% @OMA.S_mo_214871.main := by
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ y₁ y₂ hx hy
    by_cases h : (x₁ + y₁) ^ 2 + (x₂ + y₂) ^ 2 ≤ 2
    · exact Or.inl h
    · right
      nlinarith
  · intro m hm h
    rcases h with h | h <;> linarith
