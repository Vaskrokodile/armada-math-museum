import OMAStatements.S_mse_3626667

theorem OMA.solution : type_of% @OMA.S_mse_3626667.main := by
  intro q k n i hq hqn hprod hdiv hk
  subst hk
  have hsig : ArithmeticFunction.sigma 1 (q ^ 1) = q + 1 := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]
    simp [Finset.sum_range_succ]
    omega
  rw [hsig] at hprod hdiv
  have hi : i ≤ q + 1 := Nat.le_of_dvd (Nat.succ_pos q) hdiv
  have hqn1 : q + 1 ≤ n := hqn
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le q) hqn
  have h1 : i * (q + 1) ≤ n * n := Nat.mul_le_mul (hi.trans hqn1) hqn1
  have h2 : n * n = n ^ 2 := (sq n).symm
  nlinarith
