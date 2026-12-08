import OMAStatements.S_mse_4157573
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_comb_25m): <ACT><TOOL=MOD_OBSTRUCT>m2=1;pk=1;diff=0;mod=4;forbid=6</ACT><EOS>

open OMA.S_mse_4157573

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  have hm2 : m ^ 2 % 4 = 1 := by
    have hdiv : m = 2 * (m / 2) + 1 := by omega
    have hsq : m ^ 2 = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by
      calc
        m ^ 2 = (2 * (m / 2) + 1) ^ 2 := by rw [← hdiv]
        _ = 4 * ((m / 2) ^ 2 + m / 2) + 1 := by ring
    omega
  have hpk : p ^ k % 4 = 1 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Int.mul_emod, ih, hp]
      norm_num
  have hdiff : (m ^ 2 - p ^ k) % 4 = 0 := by omega
  refine ⟨hdiff, ?_⟩
  intro h6
  rw [h6] at hdiff
  norm_num at hdiff
