import OMAReductions.R_OeisA5258_conjecture_R2

open Polynomial

private lemma isPrimitive_of_coeff_zero_eq_one {f : ℤ[X]} (hf0 : f.coeff 0 = 1) :
    f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  rintro r ⟨q, hq⟩
  have h1 : r * q.coeff 0 = 1 := by
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff 0) hq
    simpa [hf0] using hcoeff.symm
  exact ⟨⟨r, q.coeff 0, h1, mul_comm r (q.coeff 0) ▸ h1⟩, rfl⟩

private lemma natDegree_pos_of_mul_eq_not_isUnit {f u v : ℤ[X]} (hf0 : f.coeff 0 = 1)
    (huv : f = u * v) (hu : ¬ IsUnit u) : 0 < u.natDegree := by
  by_contra hdeg
  have hu0 : u.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
  have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu0
  have h1 : u.coeff 0 * v.coeff 0 = 1 := by
    have hcoeff := congrArg (fun p : ℤ[X] => p.coeff 0) huv
    simpa [hf0, Polynomial.mul_coeff_zero] using hcoeff.symm
  have hunit : IsUnit (u.coeff 0) := ⟨⟨u.coeff 0, v.coeff 0, h1, mul_comm (u.coeff 0) (v.coeff 0) ▸ h1⟩, rfl⟩
  exact hu (huC ▸ Polynomial.isUnit_C.mpr hunit)

private lemma factor_deg_le_of_not_dvd_leadingCoeff
    {p d : ℕ} {f u v : ℤ[X]} (hp : p.Prime) (hf0 : f.coeff 0 = 1)
    (hd : ∀ k : ℕ, d < k → (p : ℤ) ∣ f.coeff k)
    (huv : f = u * v) (hu_deg : 0 < u.natDegree)
    (hu_lead : ¬ (p : ℤ) ∣ u.leadingCoeff) :
    ∃ g : ℚ[X], g ∣ f.map (Int.castRingHom ℚ) ∧ 0 < g.natDegree ∧ g.natDegree ≤ d := by
  haveI : Fact p.Prime := ⟨hp⟩
  let φ : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hu_lead_ne : φ u.leadingCoeff ≠ 0 := by
    simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hu_lead
  have hu_map_deg : (u.map φ).natDegree = u.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hu_lead_ne)
  have hu_map_ne : u.map φ ≠ 0 := by
    intro h0
    have : (u.map φ).natDegree = 0 := by simp [h0]
    omega
  have hv_map_ne : v.map φ ≠ 0 := by
    intro h0
    have hv0 : (v.map φ).coeff 0 = 0 := by simp [h0]
    have hmul : u.coeff 0 * v.coeff 0 = 1 := by
      have hcoeff := congrArg (fun q : ℤ[X] => q.coeff 0) huv
      simpa [hf0, Polynomial.mul_coeff_zero] using hcoeff.symm
    have h1 : φ (u.coeff 0) * φ (v.coeff 0) = 1 := by
      simpa [map_mul, map_one] using congrArg φ hmul
    have hφv : φ (v.coeff 0) = 0 := by
      simpa [Polynomial.coeff_map] using hv0
    rw [hφv, mul_zero] at h1
    exact zero_ne_one h1
  have hmul_map : f.map φ = u.map φ * v.map φ := by
    rw [huv, Polynomial.map_mul]
  have hf_map_deg : (f.map φ).natDegree = (u.map φ).natDegree + (v.map φ).natDegree := by
    rw [hmul_map, Polynomial.natDegree_mul hu_map_ne hv_map_ne]
  have hf_map_le : (f.map φ).natDegree ≤ d := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.coeff_map]
    simpa [φ, ZMod.intCast_zmod_eq_zero_iff_dvd] using hd k hk
  have hu_le : u.natDegree ≤ d := by omega
  have hinj : Function.Injective (Int.castRingHom ℚ) := fun _ _ h => Int.cast_injective h
  refine ⟨u.map (Int.castRingHom ℚ), ?_, ?_, ?_⟩
  · refine ⟨v.map (Int.castRingHom ℚ), ?_⟩
    rw [huv, Polynomial.map_mul]
  · rw [Polynomial.natDegree_map_eq_of_injective hinj]
    exact hu_deg
  · rw [Polynomial.natDegree_map_eq_of_injective hinj]
    exact hu_le

theorem OMA.solution : OMA.R_OeisA5258_conjecture_R2.H1 := by
  intro p d f hp hf0 hp_lead hp2_lead hd hirrQ
  have hprim : f.IsPrimitive := isPrimitive_of_coeff_zero_eq_one hf0
  have hirr : ¬ Irreducible f := by
    rwa [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim]
  have hf_pos : 0 < f.natDegree := by
    by_contra hdeg
    have hfdeg0 : f.natDegree = 0 := Nat.eq_zero_of_not_pos hdeg
    have hlead1 : f.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff, hfdeg0, hf0]
    rw [hlead1] at hp_lead
    have hp1 : p ∣ 1 := Int.natCast_dvd_natCast.mp hp_lead
    exact hp.not_dvd_one hp1
  have hf_not_unit : ¬ IsUnit f := by
    intro hu
    have : f.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hred : ∃ a b : ℤ[X], f = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
    by_contra h
    push_neg at h
    exact hirr ⟨hf_not_unit, fun a b hab => by
      by_contra hnot
      rw [not_or] at hnot
      exact hnot.2 (h a b hab hnot.1)⟩
  rcases hred with ⟨a, b, hab, ha_nu, hb_nu⟩
  have ha_pos : 0 < a.natDegree := natDegree_pos_of_mul_eq_not_isUnit hf0 hab ha_nu
  have hb_pos : 0 < b.natDegree := natDegree_pos_of_mul_eq_not_isUnit hf0 (mul_comm a b ▸ hab) hb_nu
  have hlead_mul : f.leadingCoeff = a.leadingCoeff * b.leadingCoeff := by
    rw [hab, Polynomial.leadingCoeff_mul]
  have hnot_both : ¬ (p : ℤ) ∣ a.leadingCoeff ∨ ¬ (p : ℤ) ∣ b.leadingCoeff := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hp2_lead
    rw [hlead_mul, sq]
    exact mul_dvd_mul h.1 h.2
  rcases hnot_both with ha_ndvd | hb_ndvd
  · exact factor_deg_le_of_not_dvd_leadingCoeff hp hf0 hd hab ha_pos ha_ndvd
  · exact factor_deg_le_of_not_dvd_leadingCoeff hp hf0 hd (mul_comm a b ▸ hab) hb_pos hb_ndvd
