import OMAStatements.S_mo_369735
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-369735
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>oddsum=k^2;scale=10^d</ACT><OBS><OK=1><SOLVED=1>oddsum=k^
-/

open OMA.S_mo_369735

theorem OMA.solution : type_of% @OMA.S_mo_369735.main := by
  have hodd : ∀ k : ℕ, oddSum k = k ^ 2 := by
    intro k
    induction k with
    | zero => simp [oddSum]
    | succ k ih =>
      simp only [oddSum, Finset.sum_range_succ] at ih ⊢
      rw [ih]
      ring
  constructor
  · intro n
    unfold alg
    simp_rw [hodd]
    apply le_antisymm
    · have hspec : (Nat.findGreatest (fun k => k ^ 2 ≤ n) n) ^ 2 ≤ n :=
        Nat.findGreatest_spec (P := fun k => k ^ 2 ≤ n) (Nat.zero_le n) (by norm_num)
      exact Nat.le_sqrt.mpr (by simpa [sq] using hspec)
    · exact Nat.le_findGreatest (Nat.sqrt_le_self n) (by simpa [sq] using Nat.sqrt_le n)
  · intro n d
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    set s := Nat.sqrt (n * 100 ^ d)
    have hs_le : s * s ≤ n * 100 ^ d := Nat.sqrt_le (n * 100 ^ d)
    have hs_lt : n * 100 ^ d < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (n * 100 ^ d)
    have hsq_eq : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 = ((n * 100 ^ d : ℕ) : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      push_cast
      rw [← pow_mul, mul_comm d 2, pow_mul]
      norm_num
    have hle_r : (s : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 := by
      rw [hsq_eq]
      exact_mod_cast (by simpa [sq] using hs_le : s ^ 2 ≤ n * 100 ^ d)
    have hlt_r : (Real.sqrt (n : ℝ) * (10 : ℝ) ^ d) ^ 2 < ((s : ℝ) + 1) ^ 2 := by
      rw [hsq_eq]
      have hcast : ((n * 100 ^ d : ℕ) : ℝ) < (((s + 1) * (s + 1) : ℕ) : ℝ) := by
        exact_mod_cast hs_lt
      push_cast at hcast ⊢
      nlinarith
    have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * (10 : ℝ) ^ d := by positivity
    constructor
    · nlinarith
    · nlinarith
