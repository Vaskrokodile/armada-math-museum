import OMAStatements.S_mo_251368
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-251368
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>Hn=ln(n)+g;pseries=ln(z)<-1</ACT><OBS><OK=1><SOLVED=1>Hn=
-/

open OMA.S_mo_251368

theorem OMA.solution : type_of% @OMA.S_mo_251368.main := by
  intro z hz
  have h_lb : ∀ n : ℕ, Real.log ((n : ℝ) + 2) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      have h1 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hh : ((harmonic 1 : ℚ) : ℝ) = 1 := by norm_num [harmonic_succ]
      simpa [hh] using h1
    | succ k ih =>
      have hk1 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
      have hlog : Real.log (((k : ℝ) + 3) / ((k : ℝ) + 2)) ≤
          ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      rw [Real.log_div (ne_of_gt hk2) (ne_of_gt hk1)] at hlog
      have hdiff : ((k : ℝ) + 3) / ((k : ℝ) + 2) - 1 = ((k : ℝ) + 2)⁻¹ := by
        field_simp
        ring
      rw [hdiff] at hlog
      have hsucc : ((harmonic (k + 1 + 1) : ℚ) : ℝ) =
          ((harmonic (k + 1) : ℚ) : ℝ) + ((k : ℝ) + 2)⁻¹ := by
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, harmonic_succ]
        push_cast
        ring
      have hcast : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rw [hcast, hsucc]
      linarith
  have h_ub : ∀ n : ℕ, ((harmonic (n + 1) : ℚ) : ℝ) ≤ 1 + Real.log ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      have hh : ((harmonic 1 : ℚ) : ℝ) = 1 := by norm_num [harmonic_succ]
      simp
    | succ k ih =>
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlog : Real.log (((k : ℝ) + 1) / ((k : ℝ) + 2)) ≤
          ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
      rw [Real.log_div (ne_of_gt hk1) (ne_of_gt hk2)] at hlog
      have hdiff : ((k : ℝ) + 1) / ((k : ℝ) + 2) - 1 = -(((k : ℝ) + 2)⁻¹) := by
        field_simp
        ring
      rw [hdiff] at hlog
      have hsucc : ((harmonic (k + 1 + 1) : ℚ) : ℝ) =
          ((harmonic (k + 1) : ℚ) : ℝ) + ((k : ℝ) + 2)⁻¹ := by
        rw [show k + 1 + 1 = (k + 1) + 1 from rfl, harmonic_succ]
        push_cast
        ring
      have hcast : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      rw [hcast, hsucc]
      linarith
  constructor
  · intro hsum
    by_contra hnot
    have hge : Real.exp (-1) ≤ z := le_of_not_gt hnot
    have hlogz : (-1 : ℝ) ≤ Real.log z := by
      have := Real.log_le_log (Real.exp_pos (-1)) hge
      rwa [Real.log_exp] at this
    have hcomp : ∀ n : ℕ, Real.exp (-1) * ((n : ℝ) + 1)⁻¹ ≤
        z ^ ((harmonic (n + 1) : ℚ) : ℝ) := by
      intro n
      have hHn_pos : (0 : ℝ) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
        have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h0 : (0 : ℝ) ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg h2
        linarith [h_lb n]
      have h_exp_le : -1 - Real.log ((n : ℝ) + 1) ≤
          ((harmonic (n + 1) : ℚ) : ℝ) * Real.log z := by
        have h1 : -(((harmonic (n + 1) : ℚ) : ℝ)) ≤
            ((harmonic (n + 1) : ℚ) : ℝ) * Real.log z := by
          nlinarith
        linarith [h_ub n]
      have hinv : ((n : ℝ) + 1)⁻¹ = Real.exp (-Real.log ((n : ℝ) + 1)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      rw [Real.rpow_def_of_pos hz, mul_comm (Real.log z)]
      calc
        Real.exp (-1) * ((n : ℝ) + 1)⁻¹
            = Real.exp (-1) * Real.exp (-Real.log ((n : ℝ) + 1)) := by rw [hinv]
        _ = Real.exp (-1 - Real.log ((n : ℝ) + 1)) := by
              rw [← Real.exp_add]; ring_nf
        _ ≤ Real.exp (((harmonic (n + 1) : ℚ) : ℝ) * Real.log z) :=
              Real.exp_le_exp.mpr h_exp_le
    have hsum_scaled : Summable (fun n : ℕ => Real.exp (-1) * ((n : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun n => by positivity) hcomp hsum
    have hsum_inv : Summable (fun n : ℕ => ((n : ℝ) + 1)⁻¹) := by
      refine (hsum_scaled.mul_left (Real.exp 1)).congr fun n => ?_
      rw [← mul_assoc, ← Real.exp_add]
      norm_num
    have hsum_nat : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      refine hsum_inv.congr fun n => ?_
      push_cast
      rw [one_div]
    exact Real.not_summable_one_div_natCast hsum_nat
  · intro hzlt
    have hlogz : Real.log z < -1 := by
      have := Real.log_lt_log hz hzlt
      rwa [Real.log_exp] at this
    have hp : (1 : ℝ) < -Real.log z := by linarith
    have hsum_p : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (Real.log z)) := by
      have h1 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ (-Real.log z))) :=
        Real.summable_one_div_nat_rpow.mpr hp
      rw [← summable_nat_add_iff 1] at h1
      refine h1.congr fun n => ?_
      push_cast
      rw [one_div, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1), inv_inv]
    apply Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (le_of_lt hz) _) _ hsum_p
    intro n
    have h_log_mono : Real.log ((n : ℝ) + 1) ≤ ((harmonic (n + 1) : ℚ) : ℝ) := by
      have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      linarith [h_lb n]
    have h_mul : ((harmonic (n + 1) : ℚ) : ℝ) * Real.log z ≤
        Real.log ((n : ℝ) + 1) * Real.log z := by
      nlinarith
    rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    rw [mul_comm (Real.log z)]
    exact Real.exp_le_exp.mpr h_mul
