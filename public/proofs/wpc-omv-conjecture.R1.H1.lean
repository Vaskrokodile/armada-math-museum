import OMAReductions.R_wpc_omv_conjecture_R1

-- Step wpc-omv-conjecture.R1.H1: eliminating constant C and discretizing ε to 1 / (k + 1)

theorem OMA.solution : OMA.R_wpc_omv_conjecture_R1.H1 := by
  intro h ε hε hex
  rcases hex with ⟨alg, T, C, _, hbound, hsol⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h1k : 1 / ((k : ℝ) + 1) < ε :=
    (div_lt_iff₀ hk1).2 (by rw [mul_comm]; exact (div_lt_iff₀ hε).1 (hk.trans (lt_add_one _)))
  let δ : ℝ := ε - 1 / ((k : ℝ) + 1)
  have hδ : 0 < δ := sub_pos.mpr h1k
  have htend : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop C)
  refine h k ⟨alg, T, max N₁ 1, ?_, hsol⟩
  intro n hn
  have hn1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hC_le : C ≤ (n : ℝ) ^ δ := hN₁ n (le_trans (le_max_left N₁ 1) hn)
  calc
    (T n : ℝ) ≤ C * (n : ℝ) ^ (3 - ε) := hbound n (by omega)
    _ ≤ (n : ℝ) ^ δ * (n : ℝ) ^ (3 - ε) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_pos_of_pos hn_pos _).le
    _ = (n : ℝ) ^ (δ + (3 - ε)) := (Real.rpow_add hn_pos _ _).symm
    _ = (n : ℝ) ^ (3 - 1 / ((k : ℝ) + 1)) := by congr 1; dsimp only [δ]; ring
