import OMAStatements.S_mse_1726236
import Mathlib

/-!
Translated from Mega-Armada V6+ discovery (Shard 3, idx 39):
- problem_id: mse-1726236
- discovered_by_model: spec_nt_25m
- raw_decoded_dsl: <ACT><TOOL=MOD_OBSTRUCT>pos=1;prime_step=1/(p-1)</ACT><EOS>
- verified_math_object: {"euler_step": true}
-/

open OMA.S_mse_1726236

private lemma product_succ (m : ℕ) :
    product (m + 1) = product m * (if (m + 1).Prime then (1 - 1 / ((m + 1 : ℕ) : ℚ))⁻¹ else 1) := by
  unfold product
  rw [Finset.prod_range_succ]

theorem OMA.solution : type_of% @OMA.S_mse_1726236.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold product
    apply Finset.prod_pos
    intro p _
    split_ifs with hp
    · have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      have hp0 : (0 : ℚ) < p := by linarith
      rw [inv_pos, sub_pos, div_lt_one hp0]
      linarith
    · norm_num
  · intro p hp
    have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
    have hstep : product p = product (p - 1) * (1 - 1 / (p : ℚ))⁻¹ := by
      have h := product_succ (p - 1)
      rw [hsub, if_pos hp] at h
      exact h
    rw [hstep]
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hp0 : (p : ℚ) ≠ 0 := by linarith
    have hp1 : (p : ℚ) - 1 ≠ 0 := by linarith
    have hden : 1 - 1 / (p : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      intro heq
      have : (1 : ℚ) = p := by
        have := (div_eq_iff hp0).mp heq.symm
        linarith
      linarith
    field_simp
    ring
  · intro n hn hnp
    have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
    have h := product_succ (n - 1)
    rw [hsub, if_neg hnp, mul_one] at h
    exact h
