import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro h a ha M
  obtain ⟨K, hK⟩ := h a ha (2 * M)
  refine Filter.eventually_atTop.mpr ⟨2 ^ K, fun n hn => ?_⟩
  set k := Nat.log 2 n
  have hn_pos : n ≠ 0 := by
    have : 0 < 2 ^ K := Nat.two_pow_pos K
    omega
  have hk : K ≤ k := Nat.le_log_of_pow_le (by decide) hn
  have h_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos
  have h_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have h_le2 : n ≤ 2 * 2 ^ k := by
    rw [pow_succ'] at h_lt
    omega
  have ha_mono : Monotone a :=
    (OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha).monotone
  calc
    M * n ≤ M * (2 * 2 ^ k) := Nat.mul_le_mul_left M h_le2
    _ = (2 * M) * 2 ^ k := by ring
    _ ≤ a (2 ^ k) := hK k hk
    _ ≤ a n := ha_mono h_le
