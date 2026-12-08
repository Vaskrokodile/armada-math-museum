import OMAStatements.S_mo_188699
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=GROUP_SEMI>a=[1,0,2];b=[1,2,0]</ACT><EOS>

open OMA.S_mo_188699

theorem OMA.solution : type_of% @OMA.S_mo_188699.main := by
  intro G _ f hsurj
  let a : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let b : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1
  obtain ⟨g₁, hg₁⟩ := hsurj a
  obtain ⟨g₂, hg₂⟩ := hsurj b
  have hcomm : a * b = b * a := by
    rw [← hg₁, ← hg₂, ← map_mul, ← map_mul, mul_comm]
  have hne : a * b ≠ b * a := by decide
  exact hne hcomm
