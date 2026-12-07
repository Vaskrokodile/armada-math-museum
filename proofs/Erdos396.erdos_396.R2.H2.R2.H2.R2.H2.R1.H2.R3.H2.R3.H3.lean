import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R3.H3 := by
  intro p m r hp hdig
  have hp_pos : 0 < p := hp.pos
  have hpr_pos : 0 < p ^ r := pow_pos hp_pos r
  have hpr1 : p ^ (r + 1) = p ^ r * p := Nat.pow_succ p r
  have hmod_lt : m % p ^ r < p ^ r := Nat.mod_lt m hpr_pos
  have hdig_lt : (m / p ^ r) % p < p := Nat.mod_lt _ hp_pos
  have hsum_lt : p ^ r * ((m / p ^ r) % p) + m % p ^ r < p ^ (r + 1) := by
    rw [hpr1]
    nlinarith
  have hdecomp : m = p ^ (r + 1) * (m / p ^ (r + 1)) + (p ^ r * ((m / p ^ r) % p) + m % p ^ r) := by
    have h1 : m = p ^ r * (m / p ^ r) + m % p ^ r := (Nat.div_add_mod m (p ^ r)).symm
    have h2 : m / p ^ r = p * ((m / p ^ r) / p) + (m / p ^ r) % p := (Nat.div_add_mod (m / p ^ r) p).symm
    have h3 : (m / p ^ r) / p = m / p ^ (r + 1) := by
      rw [Nat.div_div_eq_div_mul, ← hpr1]
    rw [h3] at h2
    calc m = p ^ r * (m / p ^ r) + m % p ^ r := h1
      _ = p ^ r * (p * (m / p ^ (r + 1)) + (m / p ^ r) % p) + m % p ^ r := by
          conv_lhs => rw [h2]
      _ = p ^ (r + 1) * (m / p ^ (r + 1)) + (p ^ r * ((m / p ^ r) % p) + m % p ^ r) := by
          rw [hpr1]; ring
  have hmod_eq : m % p ^ (r + 1) = p ^ r * ((m / p ^ r) % p) + m % p ^ r := by
    conv_lhs => rw [hdecomp]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsum_lt]
  have hle_mod : p ^ r * ((m / p ^ r) % p) ≤ m % p ^ (r + 1) := by
    rw [hmod_eq]
    exact Nat.le_add_right _ _
  calc p ^ (r + 1) = p ^ r * p := hpr1
    _ ≤ p ^ r * (2 * ((m / p ^ r) % p)) := Nat.mul_le_mul_left (p ^ r) hdig
    _ = 2 * (p ^ r * ((m / p ^ r) % p)) := by ring
    _ ≤ 2 * (m % p ^ (r + 1)) := Nat.mul_le_mul_left 2 hle_mod
