import OMAStatements.S_mo_237041
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=HANKEL_RANK1>u=t^i;v=t^j;rank=1</ACT><EOS>

open OMA.S_mo_237041

theorem OMA.solution : type_of% @OMA.S_mo_237041.main := by
  intro n m t
  let u : Matrix (Fin n) (Fin 1) ℚ := Matrix.of fun i _ => t ^ i.val
  let v : Matrix (Fin 1) (Fin m) ℚ := Matrix.of fun _ j => t ^ j.val
  have hfac : (fun (i : Fin n) (j : Fin m) => t ^ (i.val + j.val) : Matrix (Fin n) (Fin m) ℚ) = u * v := by
    ext i j
    simp [u, v, Matrix.mul_apply, pow_add]
  rw [hfac]
  exact le_trans (Matrix.rank_mul_le_left u v) (by simpa using Matrix.rank_le_width u)
