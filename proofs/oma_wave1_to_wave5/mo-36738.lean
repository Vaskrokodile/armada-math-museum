import OMAStatements.S_mo_36738
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT><TOOL=MOD_OBSTRUCT>q=n/minFac;cases=1,prime</ACT><EOS>

open OMA.S_mo_36738

theorem OMA.solution : type_of% @OMA.S_mo_36738.main := by
  intro n hn
  have hne1 : n ≠ 1 := by omega
  have hp : n.minFac.Prime := Nat.minFac_prime hne1
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmul : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' hdvd
  constructor
  · rintro (hprime | ⟨a, b, ha, hb, hab⟩)
    · left
      rw [hprime.minFac_eq]
      exact Nat.div_self (by omega)
    · right
      have hdiv : n.minFac ∣ a * b := by
        rw [← hab]
        exact hdvd
      rcases hp.dvd_mul.mp hdiv with hpa | hpb
      · have heq : n.minFac = a := (Nat.prime_dvd_prime_iff_eq hp ha).mp hpa
        have hqb : n / n.minFac = b := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [hmul, heq, hab]
        rw [hqb]
        exact hb
      · have heq : n.minFac = b := (Nat.prime_dvd_prime_iff_eq hp hb).mp hpb
        have hqa : n / n.minFac = a := by
          apply Nat.eq_of_mul_eq_mul_left hp.pos
          rw [hmul, heq, hab, mul_comm]
        rw [hqa]
        exact ha
  · rintro (hq1 | hqp)
    · left
      have hpeq : n.minFac = n := by
        have := hmul
        rw [hq1, mul_one] at this
        exact this
      rw [← hpeq]
      exact hp
    · right
      exact ⟨n.minFac, n / n.minFac, hp, hqp, hmul.symm⟩
