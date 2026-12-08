import OMAStatements.S_mo_381308
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_nt_25m): <ACT><TOOL=IDENTITY_CHECK>mono=sqrt;step>=1;strict=1</ACT><EOS>

open OMA.S_mo_381308

theorem OMA.solution : type_of% @OMA.S_mo_381308.main := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hnn : (0 : ℝ) ≤ (n : ℝ) + Real.sqrt (n : ℝ) := by positivity
  have hsqrt : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.le_succ n
  have hle : (n : ℝ) + Real.sqrt (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ) := by
    push_cast at hsqrt ⊢
    linarith
  have hstep : ⌊(n : ℝ) + Real.sqrt (n : ℝ)⌋₊ + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) + Real.sqrt ((n + 1 : ℕ) : ℝ)⌋₊ := by
    rw [← Nat.floor_add_one hnn]
    exact Nat.floor_mono hle
  omega
