import OMAStatements.S_mo_164983
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=GROUP_SEMI>ord=4;cases=C4,V4;excl=1</ACT><EOS>

open OMA.S_mo_164983

theorem OMA.solution : type_of% @OMA.S_mo_164983.main := by
  intro G _ _ h
  classical
  have := Fintype.ofFinite G
  have hcard : Fintype.card G = 4 := by rwa [← Nat.card_eq_fintype_card]
  constructor
  · by_cases hcyc : IsCyclic G
    · exact Or.inl hcyc
    · right
      refine ⟨h, ?_⟩
      have hpow2 : ∀ g : G, g ^ 2 = 1 := by
        intro g
        have hdvd : orderOf g ∣ 4 := by
          rw [← hcard]
          exact orderOf_dvd_card
        have hne4 : orderOf g ≠ 4 := by
          intro h4
          apply hcyc
          have htop : Subgroup.zpowers g = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            rw [Nat.card_zpowers, h4, h]
          refine ⟨g, fun x => ?_⟩
          have hx : x ∈ (⊤ : Subgroup G) := trivial
          rw [← htop] at hx
          exact hx
        have hpos : 0 < orderOf g := orderOf_pos g
        have hle : orderOf g ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        have hdvd2 : orderOf g ∣ 2 := by
          interval_cases ho : orderOf g
          · decide
          · decide
          · norm_num at hdvd
          · exact absurd rfl hne4
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd2
      have hexpdvd : Monoid.exponent G ∣ 2 :=
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr hpow2
      have hexpne0 : Monoid.exponent G ≠ 0 := by
        intro h0
        rw [h0] at hexpdvd
        exact absurd (zero_dvd_iff.mp hexpdvd) (by decide)
      have hexpne1 : Monoid.exponent G ≠ 1 := by
        intro h1
        have hsub : Subsingleton G := by
          refine ⟨fun a b => ?_⟩
          have ha : a = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one a
          have hb : b = 1 := by simpa [h1] using Monoid.pow_exponent_eq_one b
          rw [ha, hb]
        have hle1 : Fintype.card G ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
        omega
      have hexple : Monoid.exponent G ≤ 2 := Nat.le_of_dvd (by decide) hexpdvd
      omega
  · rintro ⟨⟨g, hg⟩, hkf⟩
    have hpow : g ^ 2 = 1 := by
      rw [← hkf.exponent_two]
      exact Monoid.pow_exponent_eq_one g
    have hdvd : orderOf g ∣ 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have htop : Subgroup.zpowers g = ⊤ := by
      ext x
      simp [Subgroup.mem_zpowers_iff, hg x]
    have hord : orderOf g = 4 := by
      rw [← Nat.card_zpowers, htop]
      simpa [h] using Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv
    omega
