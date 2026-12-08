import OMAStatements.S_mo_337793
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_ana_25m
raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>binet=F3n_even;psi3n->0;cos->1</ACT><OBS><OK=1><SOLVED=1>
-/

open OMA.S_mo_337793

private lemma binet_pair (m : ℕ) :
    (Nat.fib m : ℝ) * Real.sqrt 5 = Real.goldenRatio ^ m - Real.goldenConj ^ m ∧
    (Nat.fib (m + 1) : ℝ) * Real.sqrt 5 =
      Real.goldenRatio ^ (m + 1) - Real.goldenConj ^ (m + 1) := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hphi : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    unfold Real.goldenRatio
    nlinarith
  have hpsi : Real.goldenConj ^ 2 = Real.goldenConj + 1 := by
    unfold Real.goldenConj
    nlinarith
  induction m with
  | zero =>
    constructor
    · simp
    · unfold Real.goldenRatio Real.goldenConj
      simp
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have hfib : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    rw [hfib, Nat.cast_add, add_mul, ih.1, ih.2]
    have h1 : Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
      calc Real.goldenRatio ^ (m + 2) = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [hphi]
        _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by ring
    have h2 : Real.goldenConj ^ (m + 2) = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by
      calc Real.goldenConj ^ (m + 2) = Real.goldenConj ^ m * Real.goldenConj ^ 2 := by ring
        _ = Real.goldenConj ^ m * (Real.goldenConj + 1) := by rw [hpsi]
        _ = Real.goldenConj ^ (m + 1) + Real.goldenConj ^ m := by ring
    linarith

private lemma fib_three_mul_even (n : ℕ) : 2 ∣ Nat.fib (3 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 3 * (n + 1) = 3 * n + 3 := by omega
    rw [h1]
    have h2 : Nat.fib (3 * n + 3) = Nat.fib (3 * n + 1) + Nat.fib (3 * n + 2) := Nat.fib_add_two
    have h3 : Nat.fib (3 * n + 2) = Nat.fib (3 * n) + Nat.fib (3 * n + 1) := Nat.fib_add_two
    rcases ih with ⟨k, hk⟩
    refine ⟨Nat.fib (3 * n + 1) + k, ?_⟩
    omega

theorem OMA.solution : type_of% @OMA.S_mo_337793.main := by
  have hsqrt_ne : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcos_eq : ∀ n : ℕ,
      Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)) =
      Real.cos (Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n) := by
    intro n
    rcases fib_three_mul_even n with ⟨k, hk⟩
    have hbin := (binet_pair (3 * n)).1
    rw [hk] at hbin
    have harg : Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n) =
        Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n + (k : ℤ) * (2 * Real.pi) := by
      rw [← pow_mul]
      have hdiv : Real.goldenRatio ^ (3 * n) / Real.sqrt 5 =
          Real.goldenConj ^ (3 * n) / Real.sqrt 5 + (2 * k : ℕ) := by
        field_simp [hsqrt_ne]
        linarith
      have hcast : ((2 * k : ℕ) : ℝ) = 2 * ((k : ℤ) : ℝ) := by push_cast; ring
      rw [hcast] at hdiv
      calc Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)
          = Real.pi * (Real.goldenRatio ^ (3 * n) / Real.sqrt 5) := by ring
        _ = Real.pi * (Real.goldenConj ^ (3 * n) / Real.sqrt 5 + 2 * ((k : ℤ) : ℝ)) := by rw [hdiv]
        _ = Real.pi / Real.sqrt 5 * Real.goldenConj ^ (3 * n) + (k : ℤ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  simp_rw [hcos_eq]
  have habs_psi : |Real.goldenConj| < 1 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hgt2 : 2 < Real.sqrt 5 := by nlinarith
    have hlt3 : Real.sqrt 5 < 3 := by nlinarith
    rw [abs_lt]
    unfold Real.goldenConj
    constructor <;> linarith
  have habs3 : |Real.goldenConj ^ 3| < 1 := by
    rw [abs_pow]
    have h0 : 0 ≤ |Real.goldenConj| := abs_nonneg _
    nlinarith [sq_nonneg |Real.goldenConj|]
  have ht0 : Filter.Tendsto (fun n : ℕ => (Real.goldenConj ^ 3) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs3
  have ht1 : Filter.Tendsto (fun n : ℕ => Real.pi / Real.sqrt 5 * (Real.goldenConj ^ 3) ^ n)
      Filter.atTop (nhds 0) := by
    simpa using ht0.const_mul (Real.pi / Real.sqrt 5)
  have ht2 := (Real.continuous_cos.tendsto 0).comp ht1
  simpa [Function.comp_def, Real.cos_zero] using ht2
