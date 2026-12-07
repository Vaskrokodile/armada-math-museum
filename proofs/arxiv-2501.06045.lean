import OMAStatements.S_arxiv_2501_06045
import Mathlib

open TensorProduct Coalgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_06045.main := by
  intro k H C _ _ _ _ _ _ _ π _ A B hA hB
  dsimp only
  have hL : (∀ x ∈ A, π.toLinearMap.rTensor H (comul (R := k) x) = π 1 ⊗ₜ[k] x) ↔
      (∀ x ∈ A, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have hx' := congrArg (fun t => (TensorProduct.rid k C) ((LinearMap.lTensor C (counit (R := k))) t)) (h x hx)
      have hcomm : (LinearMap.lTensor C (counit (R := k))) (π.toLinearMap.rTensor H (comul (R := k) x)) =
          (π.toLinearMap.rTensor k) ((LinearMap.lTensor H (counit (R := k))) (comul (R := k) x)) := by
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : H ⊗[k] H →ₗ[k] C ⊗[k] k => f (comul (R := k) x))
            ((LinearMap.lTensor_comp_rTensor π.toLinearMap (counit (R := k))).trans
              (LinearMap.rTensor_comp_lTensor π.toLinearMap (counit (R := k))).symm)
      have hl : (LinearMap.lTensor H (counit (R := k))) (comul (R := k) x) = x ⊗ₜ[k] (1 : k) :=
        congrArg (fun f : H →ₗ[k] H ⊗[k] k => f x) (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H))
      rw [hcomm, hl, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul] at hx'
      simpa [TensorProduct.rid_tmul, smul_eq_mul, mul_one] using hx'
    · intro h x hx
      rcases hA x hx with ⟨z, hz⟩
      have hlin : π.toLinearMap.comp A.subtype =
          (LinearMap.toSpanSingleton k C (π 1)).comp ((counit (R := k)).comp A.subtype) := by
        ext ⟨y, hy⟩
        simp [LinearMap.toSpanSingleton_apply, h y hy]
      calc π.toLinearMap.rTensor H (comul (R := k) x)
          = π.toLinearMap.rTensor H (A.subtype.rTensor H z) := by rw [hz]
        _ = (π.toLinearMap.comp A.subtype).rTensor H z := by
            rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
        _ = ((LinearMap.toSpanSingleton k C (π 1)).comp ((counit (R := k)).comp A.subtype)).rTensor H z := by
            rw [hlin]
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H
              ((counit (R := k)).rTensor H (A.subtype.rTensor H z)) := by
            simp only [LinearMap.rTensor_comp, LinearMap.comp_apply]
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H ((counit (R := k)).rTensor H (comul (R := k) x)) := by
            rw [hz]
        _ = (LinearMap.toSpanSingleton k C (π 1)).rTensor H ((1 : k) ⊗ₜ[k] x) := by
            have hr : (counit (R := k)).rTensor H (comul (R := k) x) = (1 : k) ⊗ₜ[k] x :=
              congrArg (fun f : H →ₗ[k] k ⊗[k] H => f x) (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
            rw [hr]
        _ = π 1 ⊗ₜ[k] x := by simp [LinearMap.toSpanSingleton_apply]
  have hR : (∀ x ∈ B, π.toLinearMap.lTensor H (comul (R := k) x) = x ⊗ₜ[k] π 1) ↔
      (∀ x ∈ B, π x = counit (R := k) x • π 1) := by
    constructor
    · intro h x hx
      have hx' := congrArg (fun t => (TensorProduct.lid k C) ((LinearMap.rTensor C (counit (R := k))) t)) (h x hx)
      have hcomm : (LinearMap.rTensor C (counit (R := k))) (π.toLinearMap.lTensor H (comul (R := k) x)) =
          (π.toLinearMap.lTensor k) ((LinearMap.rTensor H (counit (R := k))) (comul (R := k) x)) := by
        simpa [LinearMap.comp_apply] using
          congrArg (fun f : H ⊗[k] H →ₗ[k] k ⊗[k] C => f (comul (R := k) x))
            ((LinearMap.rTensor_comp_lTensor (counit (R := k)) π.toLinearMap).trans
              (LinearMap.lTensor_comp_rTensor (counit (R := k)) π.toLinearMap).symm)
      have hr : (LinearMap.rTensor H (counit (R := k))) (comul (R := k) x) = (1 : k) ⊗ₜ[k] x :=
        congrArg (fun f : H →ₗ[k] k ⊗[k] H => f x) (Coalgebra.rTensor_counit_comp_comul (R := k) (A := H))
      rw [hcomm, hr, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at hx'
      simpa [TensorProduct.lid_tmul] using hx'
    · intro h x hx
      rcases hB x hx with ⟨z, hz⟩
      have hlin : π.toLinearMap.comp B.subtype =
          (LinearMap.toSpanSingleton k C (π 1)).comp ((counit (R := k)).comp B.subtype) := by
        ext ⟨y, hy⟩
        simp [LinearMap.toSpanSingleton_apply, h y hy]
      calc π.toLinearMap.lTensor H (comul (R := k) x)
          = π.toLinearMap.lTensor H (B.subtype.lTensor H z) := by rw [hz]
        _ = (π.toLinearMap.comp B.subtype).lTensor H z := by
            rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
        _ = ((LinearMap.toSpanSingleton k C (π 1)).comp ((counit (R := k)).comp B.subtype)).lTensor H z := by
            rw [hlin]
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H
              ((counit (R := k)).lTensor H (B.subtype.lTensor H z)) := by
            simp only [LinearMap.lTensor_comp, LinearMap.comp_apply]
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H ((counit (R := k)).lTensor H (comul (R := k) x)) := by
            rw [hz]
        _ = (LinearMap.toSpanSingleton k C (π 1)).lTensor H (x ⊗ₜ[k] (1 : k)) := by
            have hl : (counit (R := k)).lTensor H (comul (R := k) x) = x ⊗ₜ[k] (1 : k) :=
              congrArg (fun f : H →ₗ[k] H ⊗[k] k => f x) (Coalgebra.lTensor_counit_comp_comul (R := k) (A := H))
            rw [hl]
        _ = x ⊗ₜ[k] π 1 := by simp [LinearMap.toSpanSingleton_apply]
  have hker : ∀ S : Submodule k H, (1 : H) ∈ S →
      ((∀ x ∈ S, π x = counit (R := k) x • π 1) ↔
        S ⊓ LinearMap.ker (counit (R := k)) ≤ LinearMap.ker π.toLinearMap) := by
    intro S h1S
    constructor
    · intro h x hx
      rcases hx with ⟨hxS, hxker⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker] at hxker
      rw [LinearMap.mem_ker]
      change π x = 0
      rw [h x hxS, hxker, zero_smul]
    · intro h x hxS
      let y : H := x - counit (R := k) x • (1 : H)
      have hyS : y ∈ S := S.sub_mem hxS (S.smul_mem _ h1S)
      have hyker : y ∈ LinearMap.ker (counit (R := k)) := by
        rw [LinearMap.mem_ker]
        simp [y, map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]
      have hypi : y ∈ LinearMap.ker π.toLinearMap := h ⟨hyS, hyker⟩
      rw [LinearMap.mem_ker] at hypi
      change π (x - counit (R := k) x • (1 : H)) = 0 at hypi
      rw [map_sub, map_smul, sub_eq_zero] at hypi
      exact hypi
  refine ⟨hL, hR, fun h1A => hL.trans (hker A h1A), fun h1B => hR.trans (hker B h1B)⟩
