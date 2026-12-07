import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1
import Mathlib

-- Step wp-is-every-finitely-presented-periodic-group-finite.R1.H1:
-- Reduces finite presentation with arbitrary finite relator set to 2 ≤ n and nonempty relators.

private lemma presentedGroup_fin0_finite (s : Set (FreeGroup (Fin 0))) :
    Finite (PresentedGroup s) := by
  have h1 : ∀ w : FreeGroup (Fin 0), w = 1 := by
    intro w
    induction w with
    | C1 => rfl
    | of i => exact i.elim0
    | inv_of i _ => exact i.elim0
    | mul _ _ hx hy => rw [hx, hy, mul_one]
  have hsub : Subsingleton (PresentedGroup s) := by
    refine ⟨fun a b => ?_⟩
    induction a using PresentedGroup.induction_on with
    | H wa =>
      induction b using PresentedGroup.induction_on with
      | H wb => rw [h1 wa, h1 wb]
  exact Finite.of_subsingleton

private lemma freeGroup_fin1_zpow (w : FreeGroup (Fin 1)) :
    ∃ z : ℤ, w = FreeGroup.of 0 ^ z := by
  induction w with
  | C1 => exact ⟨0, by simp⟩
  | of i =>
    rw [Fin.eq_zero i]
    exact ⟨1, by simp⟩
  | inv_of i _ =>
    rw [Fin.eq_zero i]
    exact ⟨-1, by simp⟩
  | mul _ _ hx hy =>
    rcases hx with ⟨z₁, rfl⟩
    rcases hy with ⟨z₂, rfl⟩
    exact ⟨z₁ + z₂, (zpow_add (FreeGroup.of 0) z₁ z₂).symm⟩

private lemma presentedGroup_fin1_finite (s : Set (FreeGroup (Fin 1)))
    (htor : IsMulTorsion (PresentedGroup s)) : Finite (PresentedGroup s) := by
  let g : PresentedGroup s := PresentedGroup.of 0
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
  refine Finite.of_surjective (fun k : Fin m => g ^ (k : ℕ)) ?_
  intro x
  induction x using PresentedGroup.induction_on with
  | H w =>
    obtain ⟨z, rfl⟩ := freeGroup_fin1_zpow w
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hnonneg : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z hm_pos.ne'
    have hlt : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z hm_pos
    have hk_lt : (z % (m : ℤ)).toNat < m := by omega
    refine ⟨⟨(z % (m : ℤ)).toNat, hk_lt⟩, ?_⟩
    have hpow : PresentedGroup.mk s (FreeGroup.of 0 ^ z) = g ^ z := map_zpow (PresentedGroup.mk s) _ z
    rw [hpow]
    have hcast : ((z % (m : ℤ)).toNat : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg hnonneg
    dsimp only
    rw [← zpow_natCast g, hcast]
    conv_rhs => rw [← Int.mul_ediv_add_emod z (m : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, hgm, one_zpow, one_mul]

private lemma presentedGroup_empty_not_torsion (n : ℕ) (hn : 2 ≤ n)
    (htor : IsMulTorsion (PresentedGroup (∅ : Set (FreeGroup (Fin n))))) : False := by
  let ψ : PresentedGroup (∅ : Set (FreeGroup (Fin n))) →* Multiplicative ℤ :=
    PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd (1 : ℤ)) (by simp)
  let g : PresentedGroup (∅ : Set (FreeGroup (Fin n))) := PresentedGroup.of ⟨0, by omega⟩
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor g)
  have h1 : (ψ g) ^ m = 1 := by
    rw [← map_pow, hgm, map_one]
  have h2 : Multiplicative.toAdd ((ψ g) ^ m) = 0 := by
    rw [h1]
    rfl
  have hψg : ψ g = Multiplicative.ofAdd (1 : ℤ) := PresentedGroup.toGroup.of _
  rw [hψg] at h2
  simp only [← ofAdd_nsmul, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h2
  omega

theorem OMA.solution : OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro h n s hs htor
  let R : Finset (FreeGroup (Fin n)) := hs.toFinset
  have hsR : s = (R : Set (FreeGroup (Fin n))) := hs.coe_toFinset.symm
  rw [hsR] at htor ⊢
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn1
  · have hn : n = 0 := by omega
    subst hn
    exact presentedGroup_fin0_finite _
  · exact presentedGroup_fin1_finite _ htor
  · have hn2 : 2 ≤ n := by omega
    rcases R.eq_empty_or_nonempty with hR_empty | hR
    · exfalso
      rw [hR_empty, Finset.coe_empty] at htor
      exact presentedGroup_empty_not_torsion n hn2 htor
    · exact h n R hn2 hR htor
