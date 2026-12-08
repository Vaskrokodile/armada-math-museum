import OMAStatements.S_mo_275343
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-275343
- discovered_by_model: flagship_phys_150m
- raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>mod=2;vec1=ker;det_even=1</ACT><EOS>
-/

open OMA.S_mo_275343

theorem OMA.solution : type_of% @OMA.S_mo_275343.main := by
  intro n hn A hA
  let f : ℤ →+* ZMod 2 := Int.castRingHom (ZMod 2)
  let B : Matrix (Fin n) (Fin n) (ZMod 2) := A.map f
  let v : Fin n → ZMod 2 := fun _ => 1
  have hBv : B.transpose.mulVec v = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply, v, mul_one, B,
      Matrix.map_apply, ← map_sum]
    rcases hA j with ⟨k, hk⟩
    rw [hk, map_add]
    exact CharTwo.add_self_eq_zero (f k)
  have hdet0 : B.det = 0 := by
    have h1 : (B.transpose.adjugate * B.transpose).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hBv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    have h2 := congr_fun h1 ⟨0, hn⟩
    simpa [v, Matrix.det_transpose] using h2
  have hAdet : f A.det = 0 := by
    rw [RingHom.map_det]
    exact hdet0
  constructor
  · intro h1
    rw [h1, map_one] at hAdet
    exact one_ne_zero hAdet
  · intro h1
    rw [h1, map_neg, map_one, neg_eq_zero] at hAdet
    exact one_ne_zero hAdet
