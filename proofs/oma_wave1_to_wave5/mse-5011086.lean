import OMAStatements.S_mse_5011086
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mse-5011086
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=MOD_OBSTRUCT>mod=3;k=2j;4^j=1</ACT><EOS>
-/

open OMA.S_mse_5011086

theorem OMA.solution : type_of% @OMA.S_mse_5011086.main := by
  intro n hn
  have h4mod : ∀ m : ℕ, 4 ^ m % 3 = 1 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ]; omega
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h2 : 2 ^ (j + j) = 4 ^ j := by
        rw [← two_mul, pow_mul]
        norm_num
      rw [h2] at hk
      refine ⟨j, ?_, ?_⟩
      · by_contra hj
        have hj1 : j ≤ 1 := by omega
        interval_cases j <;> norm_num at hk <;> omega
      · omega
    · have h2 : 2 ^ (2 * j + 1) = 4 ^ j * 2 := by
        rw [pow_succ, pow_mul]
        norm_num
      rw [h2] at hk
      have := h4mod j
      omega
  · rintro ⟨j, hj, rfl⟩
    refine ⟨2 * j, ?_⟩
    have h2 : 2 ^ (2 * j) = 4 ^ j := by
      rw [pow_mul]
      norm_num
    rw [h2]
    have hmod := h4mod j
    have hpos : 1 ≤ 4 ^ j := Nat.one_le_pow j 4 (by decide)
    omega
