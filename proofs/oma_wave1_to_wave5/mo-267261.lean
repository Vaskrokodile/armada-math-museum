import OMAStatements.S_mo_267261
import Mathlib

open OMA.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hlt : Real.exp (-t) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1 : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    have hgeom : HasSum (fun n : ℕ => (Real.exp (-t)) ^ n) (1 - Real.exp (-t))⁻¹ :=
      hasSum_geometric_of_lt_one (le_of_lt (Real.exp_pos (-t))) hlt
    rw [one_div]
    refine hgeom.congr_fun fun n => ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hne1 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hlt2 : Real.exp (-(t / 2)) < Real.exp (t / 2) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by linarith
  have h2 : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hne1 hne2]
    have hexp : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have h3 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (2 * Real.sinh (t / 2)) := by
    rw [h2, Real.sinh_eq]
    congr 1
    ring
  exact ⟨h1, h2, h3⟩
