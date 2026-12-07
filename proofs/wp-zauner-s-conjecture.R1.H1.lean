import OMAReductions.R_wp_zauner_s_conjecture_R1

open Complex OMA.S_wp_zauner_s_conjecture

private noncomputable def omega (d : ℕ) (x : ZMod d) : ℂ :=
  exp (2 * Real.pi * I * (x.val : ℂ) / d)

private lemma displace_eq_omega (d : ℕ) (j k : ZMod d) (φ : ZMod d → ℂ) (n : ZMod d) :
    displace d j k φ n = omega d (j * (n - k)) * φ (n - k) :=
  rfl

private lemma omega_zero (d : ℕ) : omega d 0 = 1 := by
  simp [omega, ZMod.val_zero]

private lemma omega_add (d : ℕ) [NeZero d] (x y : ZMod d) :
    omega d (x + y) = omega d x * omega d y := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  unfold omega
  rw [← Complex.exp_add]
  let q : ℕ := (x.val + y.val) / d
  have hdiv : x.val + y.val = (x + y).val + d * q := by
    dsimp [q]
    rw [ZMod.val_add, Nat.mod_add_div]
  have hdivC : (x.val : ℂ) + (y.val : ℂ) = ((x + y).val : ℂ) + (d : ℂ) * ((q : ℤ) : ℂ) := by
    exact_mod_cast hdiv
  have hexp :
      2 * Real.pi * I * (x.val : ℂ) / d + 2 * Real.pi * I * (y.val : ℂ) / d =
        2 * Real.pi * I * ((x + y).val : ℂ) / d + ((q : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have h1 : 2 * Real.pi * I * (x.val : ℂ) / d + 2 * Real.pi * I * (y.val : ℂ) / d =
        2 * Real.pi * I * ((x.val : ℂ) + (y.val : ℂ)) / d := by ring
    rw [h1, hdivC]
    field_simp [hd]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma omega_neg (d : ℕ) [NeZero d] (x : ZMod d) :
    omega d (-x) * omega d x = 1 := by
  rw [← omega_add, neg_add_cancel, omega_zero]

private lemma star_omega (d : ℕ) [NeZero d] (x : ZMod d) :
    starRingEnd ℂ (omega d x) = omega d (-x) := by
  unfold omega
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (2 * Real.pi * I * (x.val : ℂ) / d) =
      -(2 * Real.pi * I * (x.val : ℂ) / d) := by
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    ring
  rw [hconj, Complex.exp_neg]
  apply inv_eq_of_mul_eq_one_left
  exact omega_neg d x

private lemma norm_omega (d : ℕ) (x : ZMod d) : ‖omega d x‖ = 1 := by
  unfold omega
  have h : 2 * Real.pi * I * (x.val : ℂ) / d =
      ((2 * Real.pi * (x.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_herm_displace (d : ℕ) [NeZero d] (φ : ZMod d → ℂ)
    (a b : ZMod d × ZMod d) :
    ‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖ =
      ‖herm d φ (displace d (b.1 - a.1) (b.2 - a.2) φ)‖ := by
  let c₁ : ZMod d := b.1 - a.1
  let c₂ : ZMod d := b.2 - a.2
  have hsum :
      herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ) =
        omega d (-(a.1 * c₂)) * herm d φ (displace d c₁ c₂ φ) := by
    unfold herm
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight a.2) _ _ ?_
    intro n
    change
      starRingEnd ℂ (displace d a.1 a.2 φ n) * displace d b.1 b.2 φ n =
        omega d (-(a.1 * c₂)) *
          (starRingEnd ℂ (φ (n - a.2)) * displace d c₁ c₂ φ (n - a.2))
    simp only [displace_eq_omega]
    have h2 : n - b.2 = (n - a.2) - c₂ := by
      dsimp [c₂]
      ring
    rw [h2, map_mul, star_omega]
    have halg : -(a.1 * (n - a.2)) + b.1 * (n - a.2 - c₂) =
        -(a.1 * c₂) + c₁ * (n - a.2 - c₂) := by
      dsimp [c₁, c₂]
      ring
    calc
      (omega d (-(a.1 * (n - a.2))) * starRingEnd ℂ (φ (n - a.2))) *
          (omega d (b.1 * (n - a.2 - c₂)) * φ (n - a.2 - c₂))
        = (omega d (-(a.1 * (n - a.2))) * omega d (b.1 * (n - a.2 - c₂))) *
            (starRingEnd ℂ (φ (n - a.2)) * φ (n - a.2 - c₂)) := by ring
      _ = omega d (-(a.1 * (n - a.2)) + b.1 * (n - a.2 - c₂)) *
            (starRingEnd ℂ (φ (n - a.2)) * φ (n - a.2 - c₂)) := by rw [← omega_add]
      _ = omega d (-(a.1 * c₂) + c₁ * (n - a.2 - c₂)) *
            (starRingEnd ℂ (φ (n - a.2)) * φ (n - a.2 - c₂)) := by rw [halg]
      _ = (omega d (-(a.1 * c₂)) * omega d (c₁ * (n - a.2 - c₂))) *
            (starRingEnd ℂ (φ (n - a.2)) * φ (n - a.2 - c₂)) := by rw [omega_add]
      _ = omega d (-(a.1 * c₂)) *
            (starRingEnd ℂ (φ (n - a.2)) * (omega d (c₁ * (n - a.2 - c₂)) * φ (n - a.2 - c₂))) := by
          ring
  rw [hsum, norm_mul, norm_omega, one_mul]

private lemma d2_exists :
    ∃ φ : ZMod 2 → ℂ, herm 2 φ φ = 1 ∧
      ∀ c : ZMod 2 × ZMod 2, c ≠ (0, 0) →
        ‖herm 2 φ (displace 2 c.1 c.2 φ)‖ ^ 2 = 1 / ((2 : ℝ) + 1) := by
  let u : ℝ := Real.sqrt ((1 + 1 / Real.sqrt 3) / 2)
  let v : ℝ := Real.sqrt ((1 - 1 / Real.sqrt 3) / 2)
  have hs3_pos : 0 < Real.sqrt 3 := by positivity
  have hs3_ge : 1 ≤ Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu_nonneg : 0 ≤ (1 + 1 / Real.sqrt 3) / 2 := by positivity
  have hv_nonneg : 0 ≤ (1 - 1 / Real.sqrt 3) / 2 := by
    have hdiv : 1 / Real.sqrt 3 ≤ 1 := div_le_one_of_le₀ hs3_ge hs3_pos.le
    linarith
  have hu2 : u ^ 2 = (1 + 1 / Real.sqrt 3) / 2 := Real.sq_sqrt hu_nonneg
  have hv2 : v ^ 2 = (1 - 1 / Real.sqrt 3) / 2 := Real.sq_sqrt hv_nonneg
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hs2_sq
  have huv2 : 2 * (u ^ 2 * v ^ 2) = 1 / 3 := by
    rw [hu2, hv2]
    have hinv : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, hs3_sq]
    nlinarith [hinv]
  let φ : ZMod 2 → ℂ := fun n =>
    if n = 0 then (u : ℂ) else ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)
  have hφ0 : φ 0 = (u : ℂ) := by simp [φ]
  have hφ1 : φ 1 = ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I) := by
    simp [φ]
  have hom0 : omega 2 0 = 1 := omega_zero 2
  have hom1 : omega 2 1 = -1 := by
    unfold omega
    have hv : (1 : ZMod 2).val = 1 := by decide
    rw [hv]
    have hexp : 2 * Real.pi * I * ((1 : ℕ) : ℂ) / (2 : ℕ) = Real.pi * I := by
      push_cast
      ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hsum2 : ∀ f : ZMod 2 → ℂ, (∑ n : ZMod 2, f n) = f 0 + f 1 := by
    intro f
    exact Fin.sum_univ_two f
  have hZ2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h01 : (0 : ZMod 2) - 1 = 1 := by decide
  have h11 : (1 : ZMod 2) - 1 = 0 := by decide
  have hI : (1 + -I) * (1 + I) = 2 := by
    calc (1 + -I) * (1 + I) = 1 - I ^ 2 := by ring
      _ = 1 - (-1) := by rw [Complex.I_sq]
      _ = 2 := by norm_num
  refine ⟨φ, ?_, ?_⟩
  · unfold herm
    rw [hsum2, hφ0, hφ1]
    simp only [Complex.conj_ofReal, map_mul, map_add, map_one, Complex.conj_I]
    have hcalc : (u : ℂ) * (u : ℂ) +
        ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) *
          (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) =
        (((u ^ 2 + v ^ 2 : ℝ)) : ℂ) := by
      calc (u : ℂ) * (u : ℂ) +
          ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) *
            (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I))
        = (u : ℂ) ^ 2 + ((v : ℂ) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2) * ((1 + -I) * (1 + I)) := by
            push_cast
            ring
      _ = (u : ℂ) ^ 2 + ((v : ℂ) ^ 2 / 2) * 2 := by rw [hs2_C, hI]
      _ = (((u ^ 2 + v ^ 2 : ℝ)) : ℂ) := by
            push_cast
            ring
    rw [hcalc]
    have huv_sum : u ^ 2 + v ^ 2 = 1 := by
      rw [hu2, hv2]
      ring
    rw [huv_sum]
    norm_num
  · intro c hc
    rcases c with ⟨c1, c2⟩
    rcases hZ2 c1 with rfl | rfl <;> rcases hZ2 c2 with rfl | rfl
    · exact absurd rfl hc
    · unfold herm
      rw [hsum2]
      simp only [displace_eq_omega, zero_mul, hom0, one_mul]
      rw [h01, h11, hφ0, hφ1]
      simp only [Complex.conj_ofReal, map_mul, map_add, map_one, Complex.conj_I]
      have hval : (u : ℂ) * (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) +
          ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) * (u : ℂ) =
          (((u * v / Real.sqrt 2 * 2 : ℝ)) : ℂ) := by
        push_cast
        ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : (u * v / Real.sqrt 2 * 2) ^ 2 = 2 * (u ^ 2 * v ^ 2) := by
        have h : (u * v / Real.sqrt 2 * 2) ^ 2 = 4 * u ^ 2 * v ^ 2 / Real.sqrt 2 ^ 2 := by ring
        rw [h, hs2_sq]
        ring
      rw [hsq, huv2]
      norm_num
    · unfold herm
      rw [hsum2]
      simp only [displace_eq_omega, sub_zero, one_mul, hom0, hom1]
      rw [hφ0, hφ1]
      simp only [Complex.conj_ofReal, map_mul, map_add, map_one, Complex.conj_I]
      have hval : (u : ℂ) * (u : ℂ) +
          ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) *
            (-1 * (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I))) =
          (((u ^ 2 - v ^ 2 : ℝ)) : ℂ) := by
        calc (u : ℂ) * (u : ℂ) +
            ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) *
              (-1 * (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)))
          = (u : ℂ) ^ 2 - ((v : ℂ) ^ 2 / (Real.sqrt 2 : ℂ) ^ 2) * ((1 + -I) * (1 + I)) := by
              push_cast
              ring
        _ = (u : ℂ) ^ 2 - ((v : ℂ) ^ 2 / 2) * 2 := by rw [hs2_C, hI]
        _ = (((u ^ 2 - v ^ 2 : ℝ)) : ℂ) := by
              push_cast
              ring
      rw [hval, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hdiff : u ^ 2 - v ^ 2 = 1 / Real.sqrt 3 := by
        rw [hu2, hv2]
        ring
      rw [hdiff, div_pow, one_pow, hs3_sq]
      norm_num
    · unfold herm
      rw [hsum2]
      simp only [displace_eq_omega, one_mul]
      rw [h01, h11, hom1, hom0, hφ0, hφ1]
      simp only [Complex.conj_ofReal, map_mul, map_add, map_one, Complex.conj_I]
      have hval : (u : ℂ) * (-1 * (((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + I))) +
          ((v / Real.sqrt 2 : ℝ) : ℂ) * (1 + -I) * (1 * (u : ℂ)) =
          (((u * v / Real.sqrt 2 * (-2) : ℝ)) : ℂ) * I := by
        push_cast
        ring
      rw [hval, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hsq : (u * v / Real.sqrt 2 * (-2)) ^ 2 = 2 * (u ^ 2 * v ^ 2) := by
        have h : (u * v / Real.sqrt 2 * (-2)) ^ 2 = 4 * u ^ 2 * v ^ 2 / Real.sqrt 2 ^ 2 := by ring
        rw [h, hs2_sq]
        ring
      rw [hsq, huv2]
      norm_num

private lemma of_single_displace (d : ℕ) [NeZero d]
    (h : ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
      ∀ c : ZMod d × ZMod d, c ≠ (0, 0) →
        ‖herm d φ (displace d c.1 c.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1)) :
    ∃ φ : ZMod d → ℂ, herm d φ φ = 1 ∧
      ∀ a b : ZMod d × ZMod d, a ≠ b →
        ‖herm d (displace d a.1 a.2 φ) (displace d b.1 b.2 φ)‖ ^ 2 = 1 / ((d : ℝ) + 1) := by
  obtain ⟨φ, hnorm, hcov⟩ := h
  refine ⟨φ, hnorm, ?_⟩
  intro a b hab
  have hc : (b.1 - a.1, b.2 - a.2) ≠ (0, 0) := by
    intro heq
    apply hab
    ext
    · exact (sub_eq_zero.mp (congrArg Prod.fst heq)).symm
    · exact (sub_eq_zero.mp (congrArg Prod.snd heq)).symm
  rw [norm_herm_displace]
  exact hcov (b.1 - a.1, b.2 - a.2) hc

theorem OMA.solution : OMA.R_wp_zauner_s_conjecture_R1.H1 := by
  intro h d hd _
  have hd_cases : d = 2 ∨ 3 ≤ d := by omega
  rcases hd_cases with rfl | hd3
  · exact of_single_displace 2 d2_exists
  · exact of_single_displace d (h d hd3)
