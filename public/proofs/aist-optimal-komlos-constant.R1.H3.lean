import OMAReductions.R_aist_optimal_komlos_constant_R1

open MeasureTheory

private noncomputable def expNegSum (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-u) ^ k / (k.factorial : ℝ)

private lemma expNegSum_zero (n : ℕ) : expNegSum n 0 = 1 := by
  unfold expNegSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [zero_pow hk]
  · intro h
    simp at h

private lemma hasDerivAt_expNegSum_succ (n : ℕ) (u : ℝ) :
    HasDerivAt (expNegSum (n + 1)) (-expNegSum n u) u := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun x : ℝ => (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (-((-u) ^ k / (k.factorial : ℝ))) u := by
    intro k _
    have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1))
        ((k + 1 : ℕ) * (-u) ^ k * (-1)) u :=
      ((hasDerivAt_id u).neg).pow (k + 1)
    have h2 : HasDerivAt (fun x : ℝ => (-x) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (((k + 1 : ℕ) * (-u) ^ k * (-1)) / ((k + 1).factorial : ℝ)) u :=
      h1.div_const _
    have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne : (k + 1 : ℝ) ≠ 0 := by positivity
    convert h2 using 1
    rw [hfac, Nat.cast_add, Nat.cast_one]
    field_simp
  have hsum : HasDerivAt
      (fun x : ℝ => (∑ k ∈ Finset.range (n + 1), (-x) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
        (-x) ^ 0 / ((0 : ℕ).factorial : ℝ))
      ((∑ k ∈ Finset.range (n + 1), -((-u) ^ k / (k.factorial : ℝ))) + 0) u := by
    have hconst : HasDerivAt (fun x : ℝ => (-x) ^ 0 / ((0 : ℕ).factorial : ℝ)) 0 u := by
      simpa using hasDerivAt_const u (1 : ℝ)
    exact (HasDerivAt.fun_sum hterm).add hconst
  convert hsum using 1
  · ext x
    simp only [expNegSum]
    rw [Finset.sum_range_succ']
  · simp [expNegSum, Finset.sum_neg_distrib]

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ u, 0 ≤ u → 0 ≤ f u := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt).continuousOn
    · intro x _
      exact (hf x).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hf' x hx.le
  intro u hu
  rw [← hf0]
  exact hmono (Set.mem_Ici.mpr le_rfl) hu hu

private lemma expNegSum_bound (n : ℕ) : ∀ u : ℝ, 0 ≤ u →
    (Even n → Real.exp (-u) ≤ expNegSum n u) ∧ (Odd n → expNegSum n u ≤ Real.exp (-u)) := by
  induction n with
  | zero =>
    intro u hu
    refine ⟨fun _ => ?_, fun h => by simp at h⟩
    have h0 : expNegSum 0 u = 1 := by simp [expNegSum]
    rw [h0]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  | succ n ih =>
    intro u hu
    refine ⟨fun hEven => ?_, fun hOdd => ?_⟩
    · have hOddN : Odd n := by
        rcases hEven with ⟨k, hk⟩
        have hk0 : k ≠ 0 := by
          intro h0
          omega
        refine ⟨k - 1, by omega⟩
      let g : ℝ → ℝ := fun x => expNegSum (n + 1) x - Real.exp (-x)
      have hg0 : g 0 = 0 := by simp [g, expNegSum_zero]
      have hg : ∀ x, HasDerivAt g (Real.exp (-x) - expNegSum n x) x := by
        intro x
        have hd1 := hasDerivAt_expNegSum_succ n x
        have hd2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
          ((hasDerivAt_id x).neg).exp
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hg' : ∀ x, 0 ≤ x → 0 ≤ Real.exp (-x) - expNegSum n x := by
        intro x hx
        linarith [(ih x hx).2 hOddN]
      have hgu := nonneg_of_hasDerivAt_nonneg hg0 hg hg' u hu
      dsimp [g] at hgu
      linarith
    · have hEvenN : Even n := by
        rcases hOdd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      let h : ℝ → ℝ := fun x => Real.exp (-x) - expNegSum (n + 1) x
      have hh0 : h 0 = 0 := by simp [h, expNegSum_zero]
      have hh : ∀ x, HasDerivAt h (expNegSum n x - Real.exp (-x)) x := by
        intro x
        have hd1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
          ((hasDerivAt_id x).neg).exp
        have hd2 := hasDerivAt_expNegSum_succ n x
        exact (hd1.sub hd2).congr_deriv (by ring)
      have hh' : ∀ x, 0 ≤ x → 0 ≤ expNegSum n x - Real.exp (-x) := by
        intro x hx
        linarith [(ih x hx).1 hEvenN]
      have hhu := nonneg_of_hasDerivAt_nonneg hh0 hh hh' u hu
      dsimp [h] at hhu
      linarith

private lemma exp_neg_sq_div_two_le (s : ℝ) :
    Real.exp (-(s ^ 2) / 2) ≤
      ∑ k ∈ Finset.range 7, ((-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * s ^ (2 * k) := by
  have h1 : Real.exp (-(s ^ 2) / 2) = Real.exp (-(s ^ 2 / 2)) := by ring_nf
  rw [h1]
  have h2 := (expNegSum_bound 6 (s ^ 2 / 2) (by positivity)).1 ⟨3, by omega⟩
  refine h2.trans_eq ?_
  unfold expNegSum
  apply Finset.sum_congr rfl
  intro k _
  rw [neg_pow, div_pow, ← pow_mul]
  ring

theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H3 := by
  unfold OMA.R_aist_optimal_komlos_constant_R1.H3
  set a : ℝ := Real.pi / (2 * (690129 / 100000))
  let c : ℕ → ℝ := fun k => (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ))
  have ha_pos : 0 < a := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have h_inner_eq : ∀ t : ℝ,
      ∫ s in (0 : ℝ)..(a * t), (∑ k ∈ Finset.range 7, c k * s ^ (2 * k)) =
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) * t ^ (2 * k + 1) := by
    intro t
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_pow]
      have hpow0 : (0 : ℝ) ^ (2 * k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
      rw [hpow0, sub_zero, mul_pow]
      push_cast
      ring
    · intro k _
      exact (Continuous.intervalIntegrable (by fun_prop) 0 (a * t))
  have h_inner_le : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2) ≤
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) * t ^ (2 * k + 1) := by
    intro t ht
    have hat : 0 ≤ a * t := mul_nonneg ha_pos.le ht.1
    have hpt : Real.pi * t / (2 * (690129 / 100000)) = a * t := by
      simp only [a]
      ring
    rw [hpt, ← h_inner_eq t]
    apply intervalIntegral.integral_mono_on hat
    · exact Continuous.intervalIntegrable (by fun_prop) 0 (a * t)
    · exact Continuous.intervalIntegrable (by fun_prop) 0 (a * t)
    · intro s _
      exact exp_neg_sq_div_two_le s
  have h_outer_cont : Continuous (fun t : ℝ =>
      (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2))) := by
    have hprim : Continuous (fun b : ℝ => ∫ s in (0 : ℝ)..b, Real.exp (-(s ^ 2) / 2)) :=
      intervalIntegral.continuous_primitive
        (fun u v => Continuous.intervalIntegrable (by fun_prop) u v) 0
    have hcomp : Continuous (fun t : ℝ =>
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) :=
      hprim.comp (by fun_prop)
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul hcomp)
  have h_outer_le :
      ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) ≤
      ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) * t ^ (2 * k + 1)) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact h_outer_cont.intervalIntegrable 0 6
    · exact Continuous.intervalIntegrable (by fun_prop) 0 6
    · intro t ht
      have h6t : 0 ≤ 6 - t := sub_nonneg.mpr ht.2
      have hcoef : 0 ≤ 4 / Real.sqrt (2 * Real.pi) := by positivity
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_inner_le t ht) hcoef) h6t
  have h_outer_eq :
      ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) * t ^ (2 * k + 1)) =
      (4 / Real.sqrt (2 * Real.pi)) *
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) *
          ((6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))) := by
    have hrw : (fun t : ℝ => (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) * t ^ (2 * k + 1))) =
        (fun t : ℝ => (4 / Real.sqrt (2 * Real.pi)) *
          ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) *
            (6 * t ^ (2 * k + 1) - t ^ (2 * k + 2))) := by
      ext t
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hrw, intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum]
    · congr 1
      apply Finset.sum_congr rfl
      intro k _
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hsub : ∫ t in (0 : ℝ)..6, (6 * t ^ (2 * k + 1) - t ^ (2 * k + 2)) =
          (∫ t in (0 : ℝ)..6, 6 * t ^ (2 * k + 1)) - ∫ t in (0 : ℝ)..6, t ^ (2 * k + 2) :=
        intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) 0 6)
          (Continuous.intervalIntegrable (by fun_prop) 0 6)
      rw [hsub, intervalIntegral.integral_const_mul, integral_pow, integral_pow]
      have hz1 : (0 : ℝ) ^ (2 * k + 2) = 0 := zero_pow (Nat.succ_ne_zero _)
      have hz2 : (0 : ℝ) ^ (2 * k + 3) = 0 := zero_pow (Nat.succ_ne_zero _)
      have hk1 : (2 * k + 1 : ℕ) + 1 = 2 * k + 2 := by omega
      have hk2 : (2 * k + 2 : ℕ) + 1 = 2 * k + 3 := by omega
      rw [hk1, hk2, hz1, hz2, sub_zero, sub_zero]
      have hne1 : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      have h6pow : (6 : ℝ) * (6 : ℝ) ^ (2 * k + 2) = (6 : ℝ) ^ (2 * k + 3) := by
        rw [← pow_succ']
      rw [mul_div_assoc', h6pow]
      field_simp
      push_cast
      ring
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) 0 6
  set pi_lo : ℝ := 3141592 / 1000000
  set pi_hi : ℝ := 3141593 / 1000000
  set s_lo : ℝ := 2506628 / 1000000
  set a_lo : ℝ := pi_lo / (2 * (690129 / 100000))
  set a_hi : ℝ := pi_hi / (2 * (690129 / 100000))
  have hpi_lo : pi_lo < Real.pi := by
    have h : pi_lo = (3.141592 : ℝ) := by norm_num [pi_lo]
    rw [h]
    exact Real.pi_gt_d6
  have hpi_hi : Real.pi < pi_hi := by
    have h : pi_hi = (3.141593 : ℝ) := by norm_num [pi_hi]
    rw [h]
    exact Real.pi_lt_d6
  have ha_lo : a_lo ≤ a := by
    simp only [a_lo, a]
    gcongr
  have ha_hi : a ≤ a_hi := by
    simp only [a_hi, a]
    gcongr
  have ha_lo_pos : 0 ≤ a_lo := by norm_num [a_lo, pi_lo]
  have hs_lo : s_lo < Real.sqrt (2 * Real.pi) := by
    apply Real.lt_sqrt_of_sq_lt
    have h1 : s_lo ^ 2 < 2 * pi_lo := by norm_num [s_lo, pi_lo]
    linarith
  have hs_lo_pos : 0 < s_lo := by norm_num [s_lo]
  have hsqrt_le : 4 / Real.sqrt (2 * Real.pi) ≤ 4 / s_lo := by
    exact div_le_div_of_nonneg_left (by norm_num) hs_lo_pos hs_lo.le
  let term_ub : ℕ → ℝ := fun k =>
    (c k / (2 * k + 1 : ℝ) * (if Even k then a_hi else a_lo) ^ (2 * k + 1)) *
      ((6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)))
  have h_sum_le :
      ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) *
        ((6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))) ≤
      ∑ k ∈ Finset.range 7, term_ub k := by
    apply Finset.sum_le_sum
    intro k _
    have h6nonneg : 0 ≤ (6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)) := by
      positivity
    refine mul_le_mul_of_nonneg_right ?_ h6nonneg
    by_cases hk : Even k
    · simp only [term_ub, if_pos hk]
      have hc_nonneg : 0 ≤ c k / (2 * k + 1 : ℝ) := by
        simp only [c, hk.neg_one_pow]
        positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha_pos.le ha_hi _) hc_nonneg
    · simp only [term_ub, if_neg hk]
      have hOdd : Odd k := Nat.not_even_iff_odd.mp hk
      have hc_nonpos : c k / (2 * k + 1 : ℝ) ≤ 0 := by
        simp only [c, hOdd.neg_one_pow]
        have hden : 0 < ((2 : ℝ) ^ k * (k.factorial : ℝ)) * (2 * k + 1 : ℝ) := by positivity
        rw [div_div]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
      have hpow : a_lo ^ (2 * k + 1) ≤ a ^ (2 * k + 1) :=
        pow_le_pow_left₀ ha_lo_pos ha_lo _
      exact mul_le_mul_of_nonpos_left hpow hc_nonpos
  have h_num_bound : (1 / 12 : ℝ) * ((4 / s_lo) * ∑ k ∈ Finset.range 7, term_ub k) ≤ 1 := by
    simp only [term_ub, c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [a_lo, a_hi, pi_lo, pi_hi, s_lo]
  have h_sum_ub_nonneg : 0 ≤ ∑ k ∈ Finset.range 7, term_ub k := by
    simp only [term_ub, c, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [a_lo, a_hi, pi_lo, pi_hi]
  have h_prod_le :
      (4 / Real.sqrt (2 * Real.pi)) *
        ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) *
          ((6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ))) ≤
      (4 / s_lo) * ∑ k ∈ Finset.range 7, term_ub k := by
    calc (4 / Real.sqrt (2 * Real.pi)) * _
        ≤ (4 / Real.sqrt (2 * Real.pi)) * ∑ k ∈ Finset.range 7, term_ub k :=
          mul_le_mul_of_nonneg_left h_sum_le (by positivity)
      _ ≤ (4 / s_lo) * ∑ k ∈ Finset.range 7, term_ub k :=
          mul_le_mul_of_nonneg_right hsqrt_le h_sum_ub_nonneg
  calc (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2))
      ≤ (1 / 12 : ℝ) * ((4 / Real.sqrt (2 * Real.pi)) *
          ∑ k ∈ Finset.range 7, (c k / (2 * k + 1 : ℝ) * a ^ (2 * k + 1)) *
            ((6 : ℝ) ^ (2 * k + 3) / (((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 3 : ℕ) : ℝ)))) := by
        gcongr
        exact h_outer_le.trans_eq h_outer_eq
    _ ≤ (1 / 12 : ℝ) * ((4 / s_lo) * ∑ k ∈ Finset.range 7, term_ub k) := by
        gcongr
    _ ≤ 1 := h_num_bound
