import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H1:
-- Nonabelian dimension lower bound and discrete spectral mass-gap reduction of Yang-Mills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1.H1 := by
  intro h g hg
  have hgn : 1 ≤ g.n := by
    by_contra hn
    have h0 : g.n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hn)
    rcases g with ⟨n, image, imageClosed, lieAlgebra, generates⟩
    dsimp only at h0
    subst h0
    obtain ⟨X, -, Y, -, hne⟩ := hg.1
    apply hne
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  obtain ⟨C, hC, order, hmono, T, hprop, hcurv, hstress, k, m, hzero, hnz⟩ := h g hgn hg
  refine ⟨C, hC, order, hmono, T, hprop, hcurv, hstress,
    (1 : ℝ) / ((k : ℝ) + 1), (m : ℝ) + 1, ?_, ?_, hzero, hnz⟩
  · positivity
  · positivity
