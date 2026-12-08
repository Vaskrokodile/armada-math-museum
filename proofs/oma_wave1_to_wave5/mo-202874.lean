import OMAStatements.S_mo_202874
import Mathlib

open OMA.S_mo_202874

theorem OMA.solution : type_of% @OMA.S_mo_202874.main := by
  intro N a b U hU ha hb
  constructor
  · exact mul_mem (mul_mem ha hU) hb
  · have hnorm : ∀ (c : Fin N → ℂ), Matrix.diagonal c ∈ Matrix.unitaryGroup (Fin N) ℂ → ∀ i, ‖c i‖ = 1 := by
      intro c hc i
      have h1 : (Matrix.diagonal c * star (Matrix.diagonal c)) i i = (1 : Matrix (Fin N) (Fin N) ℂ) i i := by
        rw [Matrix.mem_unitaryGroup_iff.mp hc]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply] at h1
      have h2 : ‖c i‖ * ‖c i‖ = 1 := by
        have := congrArg (‖·‖) h1
        simpa [norm_mul, norm_star] using this
      nlinarith [norm_nonneg (c i)]
    intro i j
    simp [Matrix.mul_diagonal, Matrix.diagonal_mul, hnorm a ha i, hnorm b hb j]
