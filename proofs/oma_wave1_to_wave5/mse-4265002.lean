import OMAStatements.S_mse_4265002
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=IDENTITY_CHECK>elim=s,t;ring=1,t;ring=2,4,t,t,4</ACT><EOS>

open OMA.S_mse_4265002

theorem OMA.solution : type_of% @OMA.S_mse_4265002.main := by
  intro n q s t i k hi h₁ h₂ h₃
  constructor
  · have hqk : q ^ (k + 1) = q * q ^ k := by ring
    linear_combination i * h₃ - (q - 1) * h₁ + q * h₂ + i * hqk
  · field_simp [hi]
    linear_combination -i * h₁ - 2 * h₂
