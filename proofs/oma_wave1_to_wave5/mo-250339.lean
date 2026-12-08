import OMAStatements.S_mo_250339
import Mathlib

/-!
Mega-Armada V6+ Pure-Math Discovery Translation (Shard 0)
- Problem: mo-250339
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=IDENTITY_CHECK>cmp=geom;2^i>>i</ACT><EOS>
-/

open OMA.S_mo_250339

theorem OMA.solution : type_of% @OMA.S_mo_250339.main := by
  intro a b ha hb
  have hpow : ∀ n : ℕ, 4 ≤ n → n * n ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm : 4 ≤ m
      · have h1 := ih hm
        have h2 : (m + 1) * (m + 1) ≤ 2 * (m * m) := by nlinarith
        calc (m + 1) * (m + 1) ≤ 2 * (m * m) := h2
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 h1
          _ = 2 ^ (m + 1) := by ring
      · have : m = 3 := by omega
        subst this
        norm_num
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hb).eventually_ge_atTop (2 * a)).exists
  let N := max k 4
  rw [← summable_nat_add_iff N]
  have hgeom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ (i + N)) :=
    (summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) hgeom
  have hN4 : 4 ≤ i + N := le_trans (le_max_right k 4) (Nat.le_add_left N i)
  have hNk : k ≤ i + N := le_trans (le_max_left k 4) (Nat.le_add_left N i)
  have hki : k * (i + N) ≤ 2 ^ (i + N) :=
    le_trans (Nat.mul_le_mul_right (i + N) hNk) (hpow (i + N) hN4)
  have hb0 : 0 < b := by linarith
  have h1b : 1 / b ≤ 1 := by
    rw [div_le_one hb0]
    linarith
  have h1 : (1 / b) ^ (2 ^ (i + N)) ≤ (1 / b) ^ (k * (i + N)) :=
    pow_le_pow_of_le_one (by positivity) h1b hki
  have h2 : a ^ (i + N) * (1 / b) ^ (2 ^ (i + N)) ≤ (a * (1 / b) ^ k) ^ (i + N) := by
    calc a ^ (i + N) * (1 / b) ^ (2 ^ (i + N))
        ≤ a ^ (i + N) * (1 / b) ^ (k * (i + N)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (a * (1 / b) ^ k) ^ (i + N) := by rw [pow_mul, ← mul_pow]
  have h3 : a * (1 / b) ^ k ≤ 1 / 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  exact le_trans h2 (pow_le_pow_left₀ (by positivity) h3 (i + N))
