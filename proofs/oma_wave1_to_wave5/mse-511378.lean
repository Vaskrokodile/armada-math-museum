import OMAStatements.S_mse_511378
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mse-511378
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>lo=6/5;hi=11/9;b<=10_empty</OBS><EOS>
-/

open OMA.S_mse_511378

theorem OMA.solution : type_of% @OMA.S_mse_511378.main := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 3
  have hf_sum : Summable f := by
    have h0 : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 3) := by
      simpa [one_div] using (Real.summable_nat_pow_inv (p := 3)).2 (by norm_num)
    simpa [f, Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 3) 1).2 h0
  have hf_nonneg : ∀ n : ℕ, 0 ≤ f n := fun n => by
    dsimp [f]
    positivity
  have hlo : (6 : ℝ) / 5 < zetaThree := by
    have hpart : (6 : ℝ) / 5 < ∑ i ∈ Finset.range 16, f i := by
      simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    have hle : ∑ i ∈ Finset.range 16, f i ≤ zetaThree := by
      change ∑ i ∈ Finset.range 16, f i ≤ ∑' n : ℕ, f n
      exact hf_sum.sum_le_tsum (Finset.range 16) (fun n _ => hf_nonneg n)
    exact lt_of_lt_of_le hpart hle
  have hhi : zetaThree < (11 : ℝ) / 9 := by
    let h : ℕ → ℝ := fun m => (1 / 2 : ℝ) * (1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)))
    let g : ℕ → ℝ := fun m => h m - h (m + 1)
    have hh_tend : Filter.Tendsto h Filter.atTop (nhds (0 : ℝ)) := by
      have hbase : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h1 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) := by
        have hcomp := hbase.comp (Filter.tendsto_add_atTop_nat 1)
        have heq : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) =
            (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun m : ℕ => m + 1) := by
          funext m; simp only [Function.comp_apply]; push_cast; ring_nf
        rw [heq]; exact hcomp
      have h2 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 3)) Filter.atTop (nhds (0 : ℝ)) := by
        have hcomp := hbase.comp (Filter.tendsto_add_atTop_nat 2)
        have heq : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 3)) =
            (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) ∘ (fun m : ℕ => m + 2) := by
          funext m; simp only [Function.comp_apply]; push_cast; ring_nf
        rw [heq]; exact hcomp
      have hprod : Filter.Tendsto (fun m : ℕ => (1 / 2 : ℝ) * ((1 / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 3))))
          Filter.atTop (nhds ((1 / 2 : ℝ) * (0 * 0))) :=
        tendsto_const_nhds.mul (h1.mul h2)
      have heq : h = fun m : ℕ => (1 / 2 : ℝ) * ((1 / ((m : ℝ) + 2)) * (1 / ((m : ℝ) + 3))) := by
        funext m; dsimp [h]; field_simp
      rw [heq]
      simpa using hprod
    have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := by
      intro m
      dsimp [g, h]
      push_cast
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hle : ((m : ℝ) + 2) * ((m : ℝ) + 3) ≤ ((m : ℝ) + 1 + 2) * ((m : ℝ) + 1 + 3) := by nlinarith
      have hdiv : 1 / (((m : ℝ) + 1 + 2) * ((m : ℝ) + 1 + 3)) ≤ 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3)) :=
        one_div_le_one_div_of_le (mul_pos hm2 hm3) hle
      linarith
    have hg_hasSum : HasSum g (1 / 12 : ℝ) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
      have hsum : ∀ N : ℕ, ∑ i ∈ Finset.range N, g i = h 0 - h N := by
        intro N
        induction N with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          dsimp [g]
          ring
      simp_rw [hsum]
      have h0 : h 0 = 1 / 12 := by
        dsimp [h]
        norm_num
      rw [h0]
      simpa using tendsto_const_nhds.sub hh_tend
    have hf_le_g : ∀ m : ℕ, f (m + 2) ≤ g m := by
      intro m
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have hm4 : (0 : ℝ) < (m : ℝ) + 4 := by positivity
      have hg_eq : g m = 1 / (((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4)) := by
        dsimp [g, h]
        push_cast
        field_simp
        ring
      rw [hg_eq]
      dsimp [f]
      push_cast
      have hle : ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) ≤ ((m : ℝ) + 2 + 1) ^ 3 := by
        nlinarith
      exact one_div_le_one_div_of_le (by positivity) hle
    have hsplit : zetaThree = (∑ i ∈ Finset.range 2, f i) + ∑' m : ℕ, f (m + 2) := by
      change ∑' n : ℕ, f n = _
      exact (hf_sum.sum_add_tsum_nat_add 2).symm
    have htail : ∑' m : ℕ, f (m + 2) ≤ 1 / 12 := by
      rw [← hg_hasSum.tsum_eq]
      exact Summable.tsum_le_tsum hf_le_g ((summable_nat_add_iff 2).2 hf_sum) hg_hasSum.summable
    have hhead : ∑ i ∈ Finset.range 2, f i = 9 / 8 := by
      simp only [f, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    rw [hsplit, hhead]
    linarith [htail]
  refine ⟨hlo, hhi, ?_⟩
  intro a b hb0 hb10 hEq
  rw [hEq] at hlo hhi
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb0
  have h1 : (54 : ℝ) * (b : ℝ) < 45 * (a : ℝ) := by
    have := (lt_div_iff₀ hb_pos).mp hlo
    linarith
  have h2 : (45 : ℝ) * (a : ℝ) < 55 * (b : ℝ) := by
    have := (div_lt_iff₀ hb_pos).mp hhi
    linarith
  have h1z : (54 : ℤ) * (b : ℤ) < 45 * a := by exact_mod_cast h1
  have h2z : 45 * a < (55 : ℤ) * (b : ℤ) := by exact_mod_cast h2
  interval_cases b <;> omega
