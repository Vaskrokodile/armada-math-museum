import OMAReductions.R_mo_515540_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

private lemma dirichlet_kernel_mul_sin (u : ℝ) (k : ℕ) :
    (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) k, Real.cos (2 * (h : ℝ) * u)) * Real.sin u =
      Real.sin ((2 * (k : ℝ) + 1) * u) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hmul :
        (1 + 2 * ((∑ h ∈ Finset.Icc (1 : ℕ) k, Real.cos (2 * (h : ℝ) * u)) +
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u))) * Real.sin u =
          (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) k, Real.cos (2 * (h : ℝ) * u)) * Real.sin u +
            2 * Real.cos (2 * ((k + 1 : ℕ) : ℝ) * u) * Real.sin u := by
      ring
    rw [hmul, ih]
    have hadd :
        Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * u) =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * u + u) := by
      ring_nf
    have hsub :
        Real.sin ((2 * (k : ℝ) + 1) * u) =
          Real.sin (2 * ((k + 1 : ℕ) : ℝ) * u - u) := by
      push_cast
      ring_nf
    rw [hadd, hsub, Real.sin_add, Real.sin_sub]
    ring

private lemma fejer_sum_sin (u : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℝ) + 1) * u) * Real.sin u =
      Real.sin ((m : ℝ) * u) ^ 2 := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : (2 * (m : ℝ) + 1) * u = (m : ℝ) * u + ((m + 1 : ℕ) : ℝ) * u := by
      push_cast
      ring
    have h2 : u = ((m + 1 : ℕ) : ℝ) * u - (m : ℝ) * u := by
      push_cast
      ring
    rw [h1]
    have hprod :
        Real.sin ((m : ℝ) * u + ((m + 1 : ℕ) : ℝ) * u) * Real.sin u =
          Real.sin (((m + 1 : ℕ) : ℝ) * u) ^ 2 - Real.sin ((m : ℝ) * u) ^ 2 := by
      have ha := Real.sin_add ((m : ℝ) * u) (((m + 1 : ℕ) : ℝ) * u)
      have hb := Real.sin_sub (((m + 1 : ℕ) : ℝ) * u) ((m : ℝ) * u)
      rw [← h2] at hb
      rw [ha, hb]
      have hsq1 := Real.sin_sq_add_cos_sq ((m : ℝ) * u)
      have hsq2 := Real.sin_sq_add_cos_sq (((m + 1 : ℕ) : ℝ) * u)
      have htrig :
          (Real.sin ((m : ℝ) * u) * Real.cos (((m + 1 : ℕ) : ℝ) * u) +
              Real.cos ((m : ℝ) * u) * Real.sin (((m + 1 : ℕ) : ℝ) * u)) *
            (Real.sin (((m + 1 : ℕ) : ℝ) * u) * Real.cos ((m : ℝ) * u) -
              Real.cos (((m + 1 : ℕ) : ℝ) * u) * Real.sin ((m : ℝ) * u)) =
            Real.sin (((m + 1 : ℕ) : ℝ) * u) ^ 2 *
                (Real.sin ((m : ℝ) * u) ^ 2 + Real.cos ((m : ℝ) * u) ^ 2) -
              Real.sin ((m : ℝ) * u) ^ 2 *
                (Real.sin (((m + 1 : ℕ) : ℝ) * u) ^ 2 + Real.cos (((m + 1 : ℕ) : ℝ) * u) ^ 2) := by
        ring
      rw [htrig, hsq1, hsq2]
      ring
    rw [hprod]
    ring

private lemma sum_range_dirichlet_eq_fejer (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) k, f h) =
      (m : ℝ) + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) (m - 1), ((m : ℝ) - (h : ℝ)) * f h := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    cases m with
    | zero =>
      simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have hsplit :
          ∑ h ∈ Finset.Icc (1 : ℕ) (n + 1), (((n + 1 + 1 : ℕ) : ℝ) - (h : ℝ)) * f h =
            ∑ h ∈ Finset.Icc (1 : ℕ) (n + 1), ((((n + 1 : ℕ) : ℝ) - (h : ℝ)) * f h + f h) := by
        refine Finset.sum_congr rfl fun h _ => ?_
        push_cast
        ring
      rw [hsplit, Finset.sum_add_distrib]
      have htop :
          ∑ h ∈ Finset.Icc (1 : ℕ) (n + 1), (((n + 1 : ℕ) : ℝ) - (h : ℝ)) * f h =
            ∑ h ∈ Finset.Icc (1 : ℕ) n, (((n + 1 : ℕ) : ℝ) - (h : ℝ)) * f h := by
        rw [Finset.sum_Icc_succ_top (by omega)]
        simp
      rw [htop]
      push_cast
      ring

theorem OMA.solution : OMA.R_mo_515540_R1.H1 := by
  intro q hq x hx
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  let y : ℝ := Int.fract x + 1 / (2 * (q : ℝ))
  let u : ℝ := Real.pi * y
  let M : ℕ := 2 * q ^ 2 + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by
    positivity
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hcos_eq : ∀ h : ℕ,
      Real.cos (2 * Real.pi * (h : ℝ) * (x + 1 / (2 * (q : ℝ)))) =
        Real.cos (2 * (h : ℝ) * u) := by
    intro h
    have harg :
        2 * Real.pi * (h : ℝ) * (x + 1 / (2 * (q : ℝ))) =
          2 * (h : ℝ) * u + (((h : ℤ) * Int.floor x : ℤ) : ℝ) * (2 * Real.pi) := by
      have hfx : x = Int.fract x + (Int.floor x : ℝ) := (Int.fract_add_floor x).symm
      dsimp [u, y]
      conv_lhs => rw [hfx]
      push_cast
      ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  let S : ℝ :=
    1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
      (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x + 1 / (2 * (q : ℝ))))
  change S < 1 / 2
  have hMS :
      (M : ℝ) * S =
        ∑ k ∈ Finset.range M, (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) k, Real.cos (2 * (h : ℝ) * u)) := by
    rw [sum_range_dirichlet_eq_fejer (fun h => Real.cos (2 * (h : ℝ) * u)) M]
    have hM1 : M - 1 = 2 * q ^ 2 := by dsimp [M]
    rw [hM1]
    dsimp [S]
    rw [mul_add, mul_one, mul_left_comm, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hcos_eq h]
    change (M : ℝ) * ((1 - (h : ℝ) / (M : ℝ)) * Real.cos (2 * (h : ℝ) * u)) =
      ((M : ℝ) - (h : ℝ)) * Real.cos (2 * (h : ℝ) * u)
    field_simp [hM_ne]
  have hid : (M : ℝ) * S * Real.sin u ^ 2 = Real.sin ((M : ℝ) * u) ^ 2 := by
    rw [hMS, sq, ← mul_assoc, Finset.sum_mul, Finset.sum_mul]
    have h2 :
        ∑ k ∈ Finset.range M,
            (1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) k, Real.cos (2 * (h : ℝ) * u)) * Real.sin u *
              Real.sin u =
          ∑ k ∈ Finset.range M, Real.sin ((2 * (k : ℝ) + 1) * u) * Real.sin u :=
      Finset.sum_congr rfl fun k _ => by rw [dirichlet_kernel_mul_sin u k]
    rw [h2, fejer_sum_sin]
  have hid_le : (M : ℝ) * S * Real.sin u ^ 2 ≤ 1 := by
    rw [hid]
    exact Real.sin_sq_le_one _
  have hy_lb : 1 / (2 * (q : ℝ)) ≤ y := by
    have hfn := Int.fract_nonneg x
    dsimp [y]
    linarith
  have hy_ub : y ≤ 1 - 1 / (2 * (q : ℝ)) := by
    dsimp [y]
    have hhalf : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by
      field_simp
    linarith
  have hsin_lb : 1 / (q : ℝ) ≤ Real.sin u := by
    rcases le_total y (1 / 2) with hy_half | hy_half
    · have hu_nonneg : 0 ≤ u := by
        dsimp [u]
        have hy_pos : 0 ≤ y := le_trans (by positivity) hy_lb
        exact mul_nonneg Real.pi_pos.le hy_pos
      have hu_le : u ≤ Real.pi / 2 := by
        dsimp [u]
        nlinarith [Real.pi_pos]
      have hj := Real.mul_le_sin hu_nonneg hu_le
      have h2pi : 2 / Real.pi * u = 2 * y := by
        dsimp [u]
        field_simp [Real.pi_ne_zero]
      have h2y : 1 / (q : ℝ) ≤ 2 * y := by
        have hhalf : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by
          field_simp
        linarith
      linarith
    · let t : ℝ := Real.pi * (1 - y)
      have ht_lb : 1 / (2 * (q : ℝ)) ≤ 1 - y := by linarith
      have ht_ub : 1 - y ≤ 1 / 2 := by linarith
      have ht_nonneg : 0 ≤ t := by
        dsimp [t]
        exact mul_nonneg Real.pi_pos.le (le_trans (by positivity) ht_lb)
      have ht_le : t ≤ Real.pi / 2 := by
        dsimp [t]
        nlinarith [Real.pi_pos]
      have hj := Real.mul_le_sin ht_nonneg ht_le
      have hsin_eq : Real.sin u = Real.sin t := by
        have hsub : Real.pi - t = u := by
          dsimp [t, u]
          ring
        rw [← hsub, Real.sin_pi_sub]
      have h2pi : 2 / Real.pi * t = 2 * (1 - y) := by
        dsimp [t]
        field_simp [Real.pi_ne_zero]
      have h2y : 1 / (q : ℝ) ≤ 2 * (1 - y) := by
        have hhalf : 1 / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by
          field_simp
        linarith
      linarith
  have hsin_sq_lb : 1 / (q : ℝ) ^ 2 ≤ Real.sin u ^ 2 := by
    have hq_inv_nonneg : 0 ≤ 1 / (q : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ hq_inv_nonneg hsin_lb 2
    simpa [one_div, inv_pow] using hsq
  have hMsin_gt : 2 < (M : ℝ) * Real.sin u ^ 2 := by
    have h1 : (M : ℝ) * (1 / (q : ℝ) ^ 2) ≤ (M : ℝ) * Real.sin u ^ 2 :=
      mul_le_mul_of_nonneg_left hsin_sq_lb hM_pos.le
    have h2 : 2 < (M : ℝ) * (1 / (q : ℝ) ^ 2) := by
      have hM_cast : (M : ℝ) = 2 * (q : ℝ) ^ 2 + 1 := by
        dsimp [M]
        push_cast
        ring
      rw [hM_cast]
      have hq2_pos : 0 < (q : ℝ) ^ 2 := by positivity
      have hcalc : (2 * (q : ℝ) ^ 2 + 1) * (1 / (q : ℝ) ^ 2) = 2 + 1 / (q : ℝ) ^ 2 := by
        field_simp
      rw [hcalc]
      have : 0 < 1 / (q : ℝ) ^ 2 := by positivity
      linarith
    linarith
  by_contra hnot
  push Not at hnot
  have hprod : 1 < S * ((M : ℝ) * Real.sin u ^ 2) := by nlinarith
  have hprod_eq : S * ((M : ℝ) * Real.sin u ^ 2) = (M : ℝ) * S * Real.sin u ^ 2 := by ring
  linarith
