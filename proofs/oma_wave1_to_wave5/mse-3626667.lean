import OMAStatements.S_mse_3626667
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_ana_25m
raw_decoded_dsl: <ACT><TOOL=MAT_SEARCH>q=2_odd;q>=3_(q+1)^2<2q^2</ACT><OBS><OK=1><SOLVED=1>q=2_o
-/

open OMA.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hsig : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [pow_one, ArithmeticFunction.sigma_apply, hq.divisors, Finset.sum_pair hq.ne_one.symm]
    ring
  rw [hsig] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  have hq2 : 2 ≤ q := hq.two_le
  have hqn1 : q + 1 ≤ n := hqn
  have hle : i * (q + 1) ≤ n * n := Nat.mul_le_mul (le_trans hi hqn1) hqn1
  nlinarith
