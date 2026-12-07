import OMAStatements.S_oeis_a356810

open OMA.S_oeis_a356810 Real Set

private noncomputable def q (x : ℝ) : ℝ :=
  (log x ^ (x - 1) - 1) / (log x - 1)

private lemma log_lt1 {x : ℝ} (hx : 0 < x) (hx2 : x ≤ 2) : log x < 1 := by
  linarith [log_le_log hx hx2, log_two_lt_d9]

private lemma lhs_gt {x : ℝ} (hx : 2 ≤ x) (hxe : x ≠ exp 1) : x + 1 < lhs x := by
  have hL := log_pos (by linarith : 1 < x)
  have h1 : log x ≠ 1 := fun h => hxe (by rw [← h, exp_log (by linarith)])
  have hq : 1 ≤ q x := by
    rcases lt_or_gt_of_ne h1 with h | h
    · have hP := rpow_le_rpow_of_exponent_ge hL h.le (by linarith : 1 ≤ x - 1)
      rw [rpow_one] at hP; rw [q, le_div_iff_of_neg (by linarith)]; linarith
    · have hP := rpow_le_rpow_of_exponent_le h.le (by linarith : 1 ≤ x - 1)
      rw [rpow_one] at hP; rw [q, le_div_iff₀ (by linarith)]; linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have h2 : 2 ≤ x ^ q x := hx.trans (by simpa using rpow_le_rpow_of_exponent_le hx1 hq)
  have h3 : x ^ (2 : ℝ) ≤ lhs x := rpow_le_rpow_of_exponent_le hx1 h2
  rw [show x ^ (2 : ℝ) = x ^ 2 by norm_cast] at h3
  nlinarith

private lemma q_le1 {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) : q x ≤ 1 := by
  have hL := log_pos hx
  have h1 := log_lt1 (by linarith) hx2
  have hP := rpow_le_rpow_of_exponent_ge hL h1.le (by linarith : x - 1 ≤ 1)
  rw [rpow_one] at hP
  rw [q, div_le_iff_of_neg (by linarith)]
  linarith

private lemma lhs_lt {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 7 / 4) : lhs x < x + 1 := by
  have h1 := rpow_le_rpow_of_exponent_le hx.le (q_le1 hx (by linarith))
  rw [rpow_one] at h1
  have h2 : lhs x ≤ x ^ x := rpow_le_rpow_of_exponent_le hx.le h1
  have h3 : x ^ x = x * x ^ (x - 1) := by
    rw [rpow_sub (by linarith), rpow_one]; field_simp
  have h4 : x ^ (x - 1) ≤ 1 + (x - 1) * (x - 1) := by
    simpa [add_sub_cancel] using rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) (p := x - 1) (by linarith) (by linarith)
  have : x * x ^ (x - 1) ≤ x * (1 + (x - 1) * (x - 1)) := mul_le_mul_of_nonneg_left h4 (by linarith)
  nlinarith

private noncomputable def Nf (x : ℝ) : ℝ :=
  log x * (1 - log x ^ (x - 1)) -
    log x ^ (x - 1) * (1 - log x) * (x - 1 + x * log x * log (log x))

private lemma Nf_nonneg {x : ℝ} (hx1 : 7 / 4 ≤ x) (hx2 : x ≤ 2) : 0 ≤ Nf x := by
  unfold Nf
  set u := log x
  set t := x - 1
  set P := u ^ t
  have hx0 : 0 < x := by linarith
  have hu1 : u ≤ 7 / 10 := by have := log_le_log hx0 hx2; linarith [log_two_lt_d9]
  have hu0 : 11 / 20 ≤ u := by
    have h1 : log (2 / x) = log 2 - u := log_div (by norm_num) hx0.ne'
    have h2 := log_le_sub_one_of_pos (show 0 < 2 / x by positivity)
    have h3 : 2 / x ≤ 8 / 7 := by rw [div_le_iff₀ hx0]; linarith
    linarith [log_two_gt_d9]
  have hP0 : 0 < P := rpow_pos_of_pos (by linarith) _
  have hP1 : P < 1 := rpow_lt_one (by linarith) (by linarith) (by linarith)
  by_cases hY : t + x * u * log u ≤ 0
  · have : P * (1 - u) * (t + x * u * log u) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP0.le (by linarith)) hY
    nlinarith
  · push Not at hY
    have h45 : (7 / 10 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 / 5 := by
      rw [show (3 / 4 : ℝ) = (3 : ℝ) * ((4 : ℕ) : ℝ)⁻¹ by norm_num, rpow_mul (by norm_num)]
      exact (rpow_le_rpow (by positivity) (by norm_num : (7 / 10 : ℝ) ^ (3 : ℝ) ≤ (4 / 5 : ℝ) ^ (4 : ℕ)) (by positivity)).trans_eq
        (pow_rpow_inv_natCast (by norm_num) (by norm_num))
    have hP_ub : P ≤ 4 / 5 :=
      ((rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith : 3 / 4 ≤ t)).trans
        (rpow_le_rpow (by linarith) hu1 (by norm_num))).trans h45
    have hbern : P ≤ 1 - t * (1 - u) := by
      have := geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ t) (by linarith : 0 ≤ 1 - t)
        (by linarith : 0 ≤ u) (by norm_num : (0 : ℝ) ≤ 1) (by ring : t + (1 - t) = 1)
      rw [one_rpow, mul_one, mul_one] at this; linarith
    have hlog : log u ≤ u - 1 := log_le_sub_one_of_pos (by linarith)
    have hYl1 : x * u * log u ≤ x * u * (u - 1) := mul_le_mul_of_nonneg_left hlog (by positivity)
    have hYl2 : x * (u * (u - 1)) ≤ 7 / 4 * (u * (u - 1)) := by
      have : u * (u - 1) ≤ 0 := by nlinarith
      nlinarith
    have hYl : t + x * u * log u ≤ t + 7 / 4 * u * (u - 1) := by linarith
    have h1 : u * (t * (1 - u)) ≤ u * (1 - P) := by nlinarith
    have h2a : P * ((1 - u) * (t + x * u * log u)) ≤ 4 / 5 * ((1 - u) * (t + x * u * log u)) :=
      mul_le_mul_of_nonneg_right hP_ub (mul_nonneg (by linarith) hY.le)
    have h2b : 4 / 5 * ((1 - u) * (t + x * u * log u)) ≤ 4 / 5 * ((1 - u) * (t + 7 / 4 * u * (u - 1))) := by
      nlinarith
    have h3 : (u - 4 / 5) + 7 / 5 * u * (1 - u) ≤ (u - 4 / 5) * t + 7 / 5 * u * (1 - u) := by nlinarith
    have h4 : 0 < (u - 4 / 5) + 7 / 5 * u * (1 - u) := by
      have : 0 ≤ (u - 11 / 20) * (7 / 10 - u) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have h5 : 0 ≤ (1 - u) * ((u - 4 / 5) * t + 7 / 5 * u * (1 - u)) :=
      mul_nonneg (by linarith) (by linarith)
    linarith

private lemma q_deriv {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) :
    HasDerivAt q (Nf x / (x * log x * (log x - 1) ^ 2)) x := by
  have hx0 : 0 < x := by linarith
  have hL := log_pos hx
  have hL1 : log x - 1 ≠ 0 := by linarith [log_lt1 hx0 hx2]
  have hP := (hasDerivAt_log hx0.ne').rpow ((hasDerivAt_id x).sub_const 1) hL
  have hE := (hP.sub_const 1).div ((hasDerivAt_log hx0.ne').sub_const 1) hL1
  have hfun : ((fun y => log y ^ (id y - 1) - 1) / fun y => log y - 1) = q := by funext y; simp [q]
  rw [hfun] at hE
  refine hE.congr_deriv ?_
  simp only [id]
  rw [rpow_sub_one hL.ne' (x - 1)]
  unfold Nf; field_simp; ring

private lemma q_mono : MonotoneOn q (Icc (7 / 4) 2) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun x hx => (q_deriv (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx => (q_deriv (by linarith [hx.1]) hx.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx
    rw [(q_deriv (by linarith [hx.1]) hx.2.le).deriv]
    have hL := log_pos (by linarith [hx.1])
    have hx0 : 0 < x := by linarith [hx.1]
    exact div_nonneg (Nf_nonneg hx.1.le hx.2.le) (by positivity)

private lemma sol_rng {x : ℝ} (h1 : 1 ≤ x) (he : x ≠ exp 1) (h : lhs x = x + 1) :
    7 / 4 < x ∧ x < 2 := by
  rcases eq_or_lt_of_le h1 with rfl | h1
  · simp [lhs] at h
  exact ⟨lt_of_not_ge fun hc => absurd h (lhs_lt h1 hc).ne,
    lt_of_not_ge fun hc => absurd h (lhs_gt hc he).ne'⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a356810.main := by
  have hcont : ContinuousOn (fun x => lhs x - (x + 1)) (Icc (7 / 4) 2) := by
    intro x hx
    have hq := (q_deriv (by linarith [hx.1]) hx.2).continuousAt
    have hx0 : x ≠ 0 := by linarith [hx.1]
    exact (((continuousAt_id.rpow (continuousAt_id.rpow hq (Or.inl hx0)) (Or.inl hx0))).sub
      (continuousAt_id.add continuousAt_const)).continuousWithinAt
  have ha : lhs (7 / 4) - (7 / 4 + 1) < 0 := by linarith [lhs_lt (by norm_num) le_rfl]
  have hb : lhs 2 - (2 + 1) = 1 := by
    unfold lhs
    norm_num [div_self (by linarith [log_two_lt_d9] : log 2 - 1 ≠ 0)]
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by norm_num : (7 / 4 : ℝ) ≤ 2) hcont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  have he : ∀ z : ℝ, z ≤ 2 → z ≠ exp 1 := fun z hz hze => by linarith [exp_one_gt_d9]
  have hrsol : lhs r = r + 1 := by simp only at hr0; linarith
  refine ⟨r, ⟨by linarith [hr.1], he r hr.2, hrsol⟩, ?_⟩
  rintro y ⟨hy1, hye, hy⟩
  obtain ⟨ry1, ry2⟩ := sol_rng (by linarith [hr.1]) (he r hr.2) hrsol
  obtain ⟨yy1, yy2⟩ := sol_rng hy1 hye hy
  have rid : ∀ {z : ℝ}, 1 < z → lhs z = z + 1 → z ^ q z - 1 = log (1 + 1 / z) / log z := by
    intro z hz h
    have hz0 : 0 < z := by linarith
    have hL := log_pos hz
    have h1 := congrArg log h
    change log (z ^ (z ^ q z)) = log (z + 1) at h1
    rw [log_rpow hz0] at h1
    have h2 : z + 1 = z * (1 + 1 / z) := by field_simp
    rw [h2, log_mul hz0.ne' (by positivity)] at h1
    rw [eq_div_iff hL.ne']; linarith
  have er := rid (by linarith) hrsol
  have ey := rid (by linarith) hy
  have strict : ∀ {a b : ℝ}, 7 / 4 ≤ a → a < b → b ≤ 2 →
      a ^ q a - 1 - log (1 + 1 / a) / log a < b ^ q b - 1 - log (1 + 1 / b) / log b := by
    intro a b ha hab hb
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hLa : 0 < log a := log_pos (by linarith)
    have hLb : 0 < log b := log_pos (by linarith)
    have hq_pos : 0 < q a := by
      have h1 := log_lt1 ha0 (by linarith)
      have hP := rpow_lt_one hLa.le h1 (by linarith : 0 < a - 1)
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    have h1 := rpow_lt_rpow ha0.le hab hq_pos
    have h2 := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ b)
      (q_mono ⟨ha, by linarith⟩ ⟨by linarith, hb⟩ hab.le)
    have hn : log (1 + 1 / b) ≤ log (1 + 1 / a) :=
      log_le_log (by positivity) (by have := one_div_le_one_div_of_le ha0 hab.le; linarith)
    have hn0 : 0 < log (1 + 1 / a) := log_pos (lt_add_of_pos_right 1 (by positivity))
    have h3 := div_le_div_of_nonneg_right hn hLb.le
    have h4 := div_lt_div_of_pos_left hn0 hLa (log_lt_log ha0 hab)
    linarith
  rcases lt_trichotomy y r with h | h | h
  · linarith [strict yy1.le h ry2.le]
  · exact h
  · linarith [strict ry1.le h yy2.le]
