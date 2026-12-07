import OMAStatements.S_wp_is_every_finitely_presented_periodic_group_finite

-- Reduction wp-is-every-finitely-presented-periodic-group-finite.R1 of step wp-is-every-finitely-presented-periodic-group-finite
-- Credit: @Oceanswave

/-!
# Explicit Finite-Relator Presentation and Low-Rank Discharge for Periodic Finitely Presented Groups

Descends arbitrary universe-polymorphic finitely presented groups `G : Type u` to concrete
`PresentedGroup s` in `Type 0` via `Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup`,
converts the finite relator set `s` to a `Finset (FreeGroup (Fin n))`, discharges `n = 0` (trivial)
and `n = 1` (cyclic torsion groups are finite), and rules out empty relator sets `R = ∅` via
abelianization to `ℤ`, reducing to `2 ≤ n` and `R.Nonempty`.
-/

namespace OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1

def H1 : Prop :=
  (∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) →
    Finite (PresentedGroup (R : Set (FreeGroup (Fin n))))) →
  (∀ (n : ℕ) (s : Set (FreeGroup (Fin n))), s.Finite →
    IsMulTorsion (PresentedGroup s) → Finite (PresentedGroup s))

def H2 : Prop :=
  ∀ (n : ℕ) (R : Finset (FreeGroup (Fin n))), 2 ≤ n → R.Nonempty →
    IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin n)))) →
    Finite (PresentedGroup (R : Set (FreeGroup (Fin n))))

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_is_every_finitely_presented_periodic_group_finite.main := by
  intro h1 h2 G _ hfp htor
  obtain ⟨n, s, hs, ⟨e⟩⟩ := Group.IsFinitelyPresented.exists_mulEquiv_presentedGroup (G := G)
  have htor' : IsMulTorsion (PresentedGroup s) := by
    intro x
    obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor (e.symm x))
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
    have hmap := congrArg e hpow
    simpa [map_pow] using hmap
  have hfin : Finite (PresentedGroup s) := h1 h2 n s hs htor'
  exact Finite.of_equiv (PresentedGroup s) e.symm.toEquiv

end OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1
