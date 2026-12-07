import Mathlib

/-!
# An extension-property hierarchy for injective modules

Source: https://mathoverflow.net/questions/356272
Credit: @marcusbuffett
-/

namespace OMA.S_mo_356272

universe u

/-- It suffices to test extension from finitely generated ideals to obtain
a weakening of injectivity. Over a domain this still implies divisibility.
Over a principal ideal domain divisibility recovers the full Baer criterion. -/

theorem main :
    ∀ (R M : Type u) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M],
      let F := ∀ (I : Ideal R), I.FG → ∀ g : I →ₗ[R] M,
        ∃ h : R →ₗ[R] M, ∀ x : I, h x = g x
      let D := ∀ r : R, r ≠ 0 → Function.Surjective (fun x : M => r • x)
      (Module.Injective R M → F) ∧ (F → D) ∧
        (IsPrincipalIdealRing R → D → Module.Injective R M) := by
  sorry

end OMA.S_mo_356272
