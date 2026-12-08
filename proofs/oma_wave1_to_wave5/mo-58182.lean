import OMAStatements.S_mo_58182
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_phys_25m): <ACT><TOOL=IDENTITY_CHECK>geom=exp(c);bttobeet;ratio!=1</ACT></ACT><EOS>

open OMA.S_mo_58182

theorem OMA.solution : type_of% @OMA.S_mo_58182.main := by
  intro c N M hc
  have hterm : ∀ k : ℕ, Complex.exp ((k : ℂ) * c) = (Complex.exp c) ^ k := fun k => by
    rw [Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [eq_div_iff (sub_ne_zero.mpr hc)]
  induction M with
  | zero =>
    simp [Nat.Ico_succ_singleton]
    ring
  | succ m ih =>
    have hsplit : N + (m + 1) + 1 = (N + m + 1) + 1 := by omega
    rw [hsplit, Finset.sum_Ico_succ_top (by omega), add_mul, ih]
    ring
