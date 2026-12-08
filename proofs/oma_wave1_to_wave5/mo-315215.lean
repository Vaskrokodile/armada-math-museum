import OMAStatements.S_mo_315215
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-315215
- discovered_by_model: spec_comb_25m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>conj=VAW;inv=WV=1;comm=1</ACT><OBS><OK=1><SOLVED=1>conj=V
-/

open OMA.S_mo_315215

theorem OMA.solution : type_of% @OMA.S_mo_315215.main := by
  intro n A B V W hVW hWV
  have hmul : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      (V * X * W) * (V * Y * W) = V * (X * Y) * W := by
    intro X Y
    calc
      (V * X * W) * (V * Y * W)
          = V * X * ((W * V) * Y) * W := by simp only [Matrix.mul_assoc]
      _ = V * X * (1 * Y) * W := by rw [hWV]
      _ = V * (X * Y) * W := by simp only [Matrix.one_mul, Matrix.mul_assoc]
  rw [hmul A B, hmul B A]
  constructor
  · intro h
    have h1 : W * (V * (A * B) * W) * V = W * (V * (B * A) * W) * V := by rw [h]
    have hsimp : ∀ Z : Matrix (Fin n) (Fin n) ℂ, W * (V * Z * W) * V = Z := by
      intro Z
      calc
        W * (V * Z * W) * V
            = (W * V) * Z * (W * V) := by simp only [Matrix.mul_assoc]
        _ = 1 * Z * 1 := by rw [hWV]
        _ = Z := by simp only [Matrix.one_mul, Matrix.mul_one]
    rwa [hsimp (A * B), hsimp (B * A)] at h1
  · intro h
    rw [h]
