import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

-- Step Erdos1109.erdos_1109.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1109.erdos_1109.R1.H2.R1

/-!
Lifts the pure-`ℕ` integer-power bound `∀ m ≥ 2, ∃ C N₀, 1 ≤ C ∧ ∀ N ≥ N₀, (f N) ^ m ≤ C * N`
back to `(fun N : ℕ => (f N : ℝ)) ≪ fun N : ℕ => (N : ℝ) ^ ε` for `0 < ε ≤ 3 / 4` by choosing
`m = max 2 ⌈1 / ε⌉₊` and taking `m`-th roots.
-/

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro h ε hε _
  let m : ℕ := max 2 (Nat.ceil (1 / ε))
  have hm2 : 2 ≤ m := le_max_left 2 (Nat.ceil (1 / ε))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_ge_ceil : 1 / ε ≤ (m : ℝ) :=
    (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (1 / ε)))
  have h1_le : 1 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge_ceil
  have h_inv_le : 1 / (m : ℝ) ≤ ε :=
    (div_le_iff₀ hm_pos).mpr (by rw [mul_comm]; exact h1_le)
  obtain ⟨C, N₀, _, hbound⟩ := h m hm2
  refine Asymptotics.isBigO_iff.mpr
    ⟨(C : ℝ) ^ (1 / (m : ℝ)), Filter.eventually_atTop.mpr ⟨max N₀ 1, fun N hN => ?_⟩⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_trans (le_max_right N₀ 1) hN
  have hb : ((Erdos1109.f N : ℝ) ^ m) ≤ (C : ℝ) * (N : ℝ) := by exact_mod_cast hbound N hN0
  have hfn_nonneg : (0 : ℝ) ≤ (Erdos1109.f N : ℝ) := Nat.cast_nonneg _
  have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg _
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg hfn_nonneg, Real.norm_of_nonneg (Real.rpow_nonneg hN_nonneg ε)]
  have h1 : (Erdos1109.f N : ℝ) = ((Erdos1109.f N : ℝ) ^ m) ^ (1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hfn_nonneg,
      mul_one_div_cancel hm_pos.ne', Real.rpow_one]
  have h2 : ((Erdos1109.f N : ℝ) ^ m) ^ (1 / (m : ℝ)) ≤ ((C : ℝ) * (N : ℝ)) ^ (1 / (m : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hfn_nonneg m) hb (by positivity)
  have h3 : ((C : ℝ) * (N : ℝ)) ^ (1 / (m : ℝ)) =
      (C : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (1 / (m : ℝ)) :=
    Real.mul_rpow hC_nonneg hN_nonneg
  have h4 : (N : ℝ) ^ (1 / (m : ℝ)) ≤ (N : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hN1 h_inv_le
  calc
    (Erdos1109.f N : ℝ) = ((Erdos1109.f N : ℝ) ^ m) ^ (1 / (m : ℝ)) := h1
    _ ≤ ((C : ℝ) * (N : ℝ)) ^ (1 / (m : ℝ)) := h2
    _ = (C : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ (1 / (m : ℝ)) := h3
    _ ≤ (C : ℝ) ^ (1 / (m : ℝ)) * (N : ℝ) ^ ε :=
      mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hC_nonneg _)
