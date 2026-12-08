import OMAStatements.S_mo_257494
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-257494
- discovered_by_model: spec_comb_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>neg=0;jump=9/32=0;quad=(3/4-x)^2/2
-/

open OMA.S_mo_257494

theorem OMA.solution : type_of% @OMA.S_mo_257494.main := by
  have hneg : ∀ x : ℝ, x < 0 → F x = 0 := by
    intro x hx
    unfold F
    have hx' : ¬ (0 ≤ x) := by linarith
    simp [hx']
  have hquad : ∀ x : ℝ, 0 ≤ x → x ≤ 3 / 4 → F x = (3 / 4 - x) ^ 2 / 2 := by
    intro x hx0 hx1
    unfold F
    have hcond : ∀ v : ℝ, 0 ≤ v + x - v := by
      intro v
      linarith
    simp_rw [if_pos (hcond _)]
    have hcont : Continuous (fun v : ℝ => max (v - 1 / 4 - x) (0 : ℝ)) :=
      ((continuous_id.sub continuous_const).sub continuous_const).max continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := 1 / 4 + x)
      (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)]
    have h1 : (∫ v in (0 : ℝ)..(1 / 4 + x), max (v - 1 / 4 - x) 0) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro v hv
        rw [Set.uIcc_of_le (by linarith)] at hv
        exact max_eq_right (by linarith [hv.2])
    have h2 : (∫ v in (1 / 4 + x)..(1 : ℝ), max (v - 1 / 4 - x) 0) =
        ∫ v in (1 / 4 + x)..(1 : ℝ), (v - (1 / 4 + x)) := by
      apply intervalIntegral.integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      have hmax : max (v - 1 / 4 - x) 0 = v - 1 / 4 - x := max_eq_left (by linarith [hv.1])
      linarith
    have hint1 : IntervalIntegrable (fun v : ℝ => v) MeasureTheory.volume (1 / 4 + x) 1 :=
      continuous_id.intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun _ : ℝ => (1 / 4 + x)) MeasureTheory.volume (1 / 4 + x) 1 :=
      continuous_const.intervalIntegrable _ _
    rw [h1, zero_add, h2, intervalIntegral.integral_sub hint1 hint2]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    ring
  refine ⟨hneg, hquad, ?_⟩
  intro hcont
  have hF0 : F 0 = 9 / 32 := by
    rw [hquad 0 (by norm_num) (by norm_num)]
    norm_num
  have hu_tend : Filter.Tendsto (fun n : ℕ => -(1 / ((n : ℝ) + 1))) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  have hFu_tend : Filter.Tendsto (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) Filter.atTop (nhds (F 0)) :=
    hcont.tendsto.comp hu_tend
  have hFu_zero : (fun n : ℕ => F (-(1 / ((n : ℝ) + 1)))) = fun _ => (0 : ℝ) := by
    funext n
    apply hneg
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos zero_lt_one hpos]
  rw [hFu_zero, hF0] at hFu_tend
  have heq : (0 : ℝ) = 9 / 32 := tendsto_nhds_unique tendsto_const_nhds hFu_tend
  norm_num at heq
