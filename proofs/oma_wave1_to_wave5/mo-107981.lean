import OMAStatements.S_mo_107981
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=QUAD_SOS>quad=1-4pqs^2;roots=lo,hi</ACT><EOS>

open OMA.S_mo_107981

theorem OMA.solution : type_of% @OMA.S_mo_107981.main := by
  intro p q s hqs hdisc
  dsimp only
  have hqs0 : q * s ≠ 0 := ne_of_gt hqs
  have hq0 : q ≠ 0 := left_ne_zero_of_mul hqs0
  have hs0 : s ≠ 0 := right_ne_zero_of_mul hqs0
  have hd2 : (Real.sqrt (1 - 4 * p * q * s ^ 2)) ^ 2 = 1 - 4 * p * q * s ^ 2 :=
    Real.sq_sqrt hdisc
  have hd0 : 0 ≤ Real.sqrt (1 - 4 * p * q * s ^ 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hq0, hs0]
    linear_combination -hd2
  · field_simp [hq0, hs0]
    linear_combination -hd2
  · apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
