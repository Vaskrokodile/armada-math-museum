import OMAStatements.S_mo_421717
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_ana_25m): <ACT><TOOL=POLY_CHECK>b=0=>X|p;b=1=>disc<0</ACT><EOS>

open OMA.S_mo_421717

private lemma isUnit_of_natDegree_eq_zero {p : Polynomial ℚ} (hp : p ≠ 0) (hd : p.natDegree = 0) :
    IsUnit p := by
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd]
  refine Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ?_)
  intro h0
  apply hp
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd, h0, map_zero]

private lemma not_isUnit_of_natDegree_ne_zero {p : Polynomial ℚ} (hd : p.natDegree ≠ 0) :
    ¬ IsUnit p := by
  intro hu
  rw [Polynomial.isUnit_iff] at hu
  rcases hu with ⟨c, _, rfl⟩
  exact hd (Polynomial.natDegree_C c)

private lemma irreducible_of_deg2_no_root {p : Polynomial ℚ} (hdeg : p.natDegree = 2)
    (hnoroot : ∀ x : ℚ, p.eval x ≠ 0) : Irreducible p := by
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hdeg
    omega
  refine ⟨not_isUnit_of_natDegree_ne_zero (by omega), ?_⟩
  intro q r hqr
  have hq0 : q ≠ 0 := by intro h; rw [h, zero_mul] at hqr; exact hp0 hqr
  have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hqr; exact hp0 hqr
  have hsum : q.natDegree + r.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul hq0 hr0, ← hqr, hdeg]
  by_cases hqd0 : q.natDegree = 0
  · exact Or.inl (isUnit_of_natDegree_eq_zero hq0 hqd0)
  · by_cases hrd0 : r.natDegree = 0
    · exact Or.inr (isUnit_of_natDegree_eq_zero hr0 hrd0)
    · have hqd1 : q.natDegree = 1 := by omega
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
      have hqeq : q = Polynomial.C (q.coeff 1) * Polynomial.X + Polynomial.C (q.coeff 0) :=
        Polynomial.eq_X_add_C_of_degree_le_one (Polynomial.degree_le_of_natDegree_le (n := 1) (by omega))
      have hc1 : q.coeff 1 ≠ 0 := by
        rwa [← hqd1, ← Polynomial.leadingCoeff]
      let x : ℚ := -(q.coeff 0) / (q.coeff 1)
      have hqx : q.eval x = 0 := by
        rw [hqeq]
        simp [x]
        field_simp [hc1]
        ring
      have hpx : p.eval x = 0 := by
        rw [hqr, Polynomial.eval_mul, hqx, zero_mul]
      exact False.elim (hnoroot x hpx)

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · constructor
    · intro hirr
      exfalso
      have hfac : (Polynomial.X ^ 2 + Polynomial.C (0 : ℚ) * Polynomial.X + Polynomial.C 0 : Polynomial ℚ) =
          Polynomial.X * Polynomial.X := by
        simp [map_zero]
        ring
      rw [hfac] at hirr
      rcases hirr.isUnit_or_isUnit rfl with hu | hu
      · exact not_isUnit_of_natDegree_ne_zero (by simp) hu
      · exact not_isUnit_of_natDegree_ne_zero (by simp) hu
    · intro h; norm_num at h
  · constructor
    · intro _; rfl
    · intro _
      apply irreducible_of_deg2_no_root
      · compute_degree!
      · intro x hx
        simp at hx
        nlinarith [sq_nonneg x]
  · constructor
    · intro hirr
      exfalso
      have hfac : (Polynomial.X ^ 2 + Polynomial.C (1 : ℚ) * Polynomial.X + Polynomial.C 0 : Polynomial ℚ) =
          Polynomial.X * (Polynomial.X + 1) := by
        simp [map_one, map_zero]
        ring
      rw [hfac] at hirr
      rcases hirr.isUnit_or_isUnit rfl with hu | hu
      · exact not_isUnit_of_natDegree_ne_zero (by simp) hu
      · have h1 : (Polynomial.X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
        exact not_isUnit_of_natDegree_ne_zero (by omega) hu
    · intro h; norm_num at h
  · constructor
    · intro _; rfl
    · intro _
      apply irreducible_of_deg2_no_root
      · compute_degree!
      · intro x hx
        simp at hx
        nlinarith [sq_nonneg (x + 1 / 2)]
