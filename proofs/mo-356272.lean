import OMAStatements.S_mo_356272
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_356272.main := by
  intro R M _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro hinj I _ g
    exact hinj.out I.subtype Subtype.val_injective g
  · intro hF r hr m
    let I : Ideal R := Ideal.span {r}
    have hwd : ∀ x : I, ∃! c : R, c * r = x.1 := by
      intro x
      rcases Ideal.mem_span_singleton.mp x.2 with ⟨c, hc⟩
      refine ⟨c, by rw [hc, mul_comm], fun c' hc' => ?_⟩
      exact mul_right_cancel₀ hr (hc'.trans (by rw [hc, mul_comm]))
    let coeff : I → R := fun x => (hwd x).choose
    have hcoeff : ∀ x : I, coeff x * r = x.1 := fun x => (hwd x).choose_spec.1
    let g : I →ₗ[R] M :=
      { toFun := fun x => coeff x • m
        map_add' := fun x y => by
          have hc : coeff (x + y) = coeff x + coeff y := by
            apply mul_right_cancel₀ hr
            rw [add_mul, hcoeff x, hcoeff y, hcoeff (x + y)]
            rfl
          rw [hc, add_smul]
        map_smul' := fun a x => by
          have hc : coeff (a • x) = a * coeff x := by
            apply mul_right_cancel₀ hr
            rw [mul_assoc, hcoeff x, hcoeff (a • x)]
            rfl
          rw [hc, RingHom.id_apply, mul_smul] }
    rcases hF I (Submodule.fg_span_singleton r) g with ⟨h, hh⟩
    refine ⟨h 1, ?_⟩
    have hrx : r • (1 : R) ∈ I := Ideal.mem_span_singleton.mpr ⟨1, by simp⟩
    have hc1 : coeff ⟨r, hrx⟩ = 1 := by
      apply mul_right_cancel₀ hr
      rw [hcoeff ⟨r, hrx⟩, one_mul]
    calc r • h 1 = h (r • 1) := (h.map_smul r 1).symm
      _ = h ⟨r, by simpa using hrx⟩ := rfl
      _ = g ⟨r, by simpa using hrx⟩ := hh ⟨r, by simpa using hrx⟩
      _ = coeff ⟨r, by simpa using hrx⟩ • m := rfl
      _ = m := by rw [hc1, one_smul]
  · intro hpir hD
    have hBaer : Module.Baer R M := by
      intro I g
      let r : R := Submodule.IsPrincipal.generator I
      have hspan : I = Ideal.span {r} := (Submodule.IsPrincipal.span_singleton_generator I).symm
      by_cases hr : r = 0
      · refine ⟨0, fun x hx => ?_⟩
        have hx0 : x = 0 := by
          rw [hspan, hr, Ideal.span_singleton_zero] at hx
          exact hx
        subst hx0
        simp only [LinearMap.zero_apply]
        exact (g.map_zero).symm
      · have hrI : r ∈ I := by rw [hspan]; exact Ideal.subset_span rfl
        rcases hD r hr (g ⟨r, hrI⟩) with ⟨m, hm⟩
        refine ⟨LinearMap.toSpanSingleton R M m, fun x hx => ?_⟩
        rw [hspan] at hx
        rcases Ideal.mem_span_singleton.mp hx with ⟨c, rfl⟩
        have hx' : r * c ∈ I := by rw [hspan]; exact Ideal.mem_span_singleton.mpr ⟨c, rfl⟩
        have hsmul : (⟨r * c, hx'⟩ : I) = c • (⟨r, hrI⟩ : I) := by
          ext; simp [mul_comm]
        simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [hsmul, g.map_smul, ← hm, mul_comm, mul_smul]
    exact hBaer.injective
