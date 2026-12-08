import OMAStatements.S_mo_200925
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=IDENTITY_CHECK>term=1/n;cnt=n^2;sum=n</ACT><EOS>

open OMA.S_mo_200925

theorem OMA.solution : type_of% @OMA.S_mo_200925.main := by
  intro n a hn ha
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hterm : ∀ i j : Fin n, (a i j / Real.sqrt n) ^ 2 = (1 : ℝ) / n := by
    intro i j
    rw [div_pow, ha i j, Real.sq_sqrt (le_of_lt hn_pos)]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hn_ne]
