import OMAReductions.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1

open OMA.S_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time

theorem OMA.solution : OMA.R_wp_can_a_discrete_logarithm_be_computed_in_polynomial_time_R1.H1 := by
  rintro ⟨f, hf_tm, hf_ok⟩
  refine ⟨f, hf_tm, ?_⟩
  intro p g h hp hgp hhp hord hhnz
  haveI : Fact p.Prime := ⟨hp⟩
  have hh0 : h ≠ 0 := by
    rintro rfl
    exact hhnz (by simp)
  have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh0
  rcases eq_or_ne p 2 with rfl | hp2
  · have hg1 : g = 1 := by
      rcases show g = 0 ∨ g = 1 by omega with rfl | rfl
      · simp at hord
      · rfl
    have hh_eq : h = 1 := by omega
    rw [hg1, hh_eq]
    simp
  · have hodd : Odd p := hp.odd_of_ne_two hp2
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have hg2 : 2 ≤ g := by
      by_contra hlt
      rcases show g = 0 ∨ g = 1 by omega with rfl | rfl
      · simp at hord
        omega
      · simp at hord
        omega
    have hlucas : ∀ q : ℕ, q.Prime → q ∣ (p - 1) → ¬ g ^ ((p - 1) / q) ≡ 1 [MOD p] := by
      intro q hq hqdvd hmod
      have hz : (g : ZMod p) ^ ((p - 1) / q) = (1 : ZMod p) := by
        simpa using (ZMod.natCast_eq_natCast_iff (g ^ ((p - 1) / q)) 1 p).mpr hmod
      have hdvd : orderOf (g : ZMod p) ∣ (p - 1) / q := orderOf_dvd_iff_pow_eq_one.mpr hz
      rw [hord] at hdvd
      have hpos : 0 < p - 1 := by omega
      have hlt : (p - 1) / q < p - 1 := Nat.div_lt_self hpos hq.one_lt
      exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hq.pos) hlt hdvd
    have hres := hf_ok p g h hp hodd hg2 hgp hh1 hhp hlucas
    simpa using (ZMod.natCast_eq_natCast_iff (g ^ ofBits (f (encNat p ++ encNat g ++ encNat h))) h p).mpr hres
