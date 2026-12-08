import OMAStatements.S_mse_4499061
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=MOD_OBSTRUCT>ab=2^(p-1)-1;diff=2;odd_gcd=1</ACT><EOS>

open OMA.S_mse_4499061

theorem OMA.solution : type_of% @OMA.S_mse_4499061.main := by
  intro p hp h2
  dsimp only
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set k : ℕ := (p - 1) / 2
  have hk1 : 1 ≤ k := by omega
  have h2k : 2 * k = p - 1 := by omega
  set m : ℕ := 2 ^ k
  have hm2 : 2 ≤ m := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk1
    simpa [m] using this
  have hpow1 : 2 ^ (p - 1) = m * m := by
    rw [← h2k, two_mul, pow_add]
  have hpowp : 2 ^ p = 2 * (m * m) := by
    have hp1 : p = (p - 1) + 1 := by omega
    conv_lhs => rw [hp1, pow_succ, hpow1]
    ring
  have h1 : (2 ^ p - 1) - 2 ^ (p - 1) = (m + 1) * (m - 1) := by
    rw [hpowp, hpow1]
    have hmm : 1 ≤ m * m := by nlinarith
    have hle1 : 1 ≤ 2 * (m * m) := by omega
    have hle2 : m * m ≤ 2 * (m * m) - 1 := by omega
    have hm1 : 1 ≤ m := by omega
    zify [hle1, hle2, hm1]
    ring
  have hdiff : (m + 1) - (m - 1) = 2 := by omega
  have hcop : (m + 1).Coprime (m - 1) := by
    rw [Nat.Coprime]
    set d := Nat.gcd (m + 1) (m - 1)
    have hd1 : d ∣ m + 1 := Nat.gcd_dvd_left _ _
    have hd2 : d ∣ m - 1 := Nat.gcd_dvd_right _ _
    have hdsub : d ∣ 2 := by
      rw [← hdiff]
      exact Nat.dvd_sub hd1 hd2
    have hmeven : 2 ∣ m := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [show m = 2 ^ k from rfl, hk', pow_succ]
      exact dvd_mul_left 2 _
    have hnot2 : ¬ 2 ∣ m + 1 := by
      rcases hmeven with ⟨t, ht⟩
      omega
    have hdne2 : d ≠ 2 := by
      intro hdeq
      rw [hdeq] at hd1
      exact hnot2 hd1
    have hdle : d ≤ 2 := Nat.le_of_dvd (by decide) hdsub
    have hdne0 : d ≠ 0 := by
      intro h0
      rw [h0] at hdsub
      exact absurd (zero_dvd_iff.mp hdsub) (by decide)
    omega
  exact ⟨h1, hdiff, hcop⟩
