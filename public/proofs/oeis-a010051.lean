import OMAStatements.S_oeis_a010051
import Mathlib

open OMA.S_oeis_a010051

private lemma H_mod (n : ℕ) (hn : 1 ≤ n) : H n % n = (n - 1).factorial % n := by
  unfold H
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have hfact : n.factorial = n * (n - 1).factorial := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp [Nat.factorial_succ]
  have hfirst : n.factorial / n = (n - 1).factorial := by
    rw [hfact, Nat.mul_div_right _ (by omega)]
  have hdvd_sum : n ∣ ∑ k ∈ Finset.Icc 1 (n - 1), n.factorial / k := by
    refine Finset.dvd_sum fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkd : k ∣ (n - 1).factorial := Nat.dvd_factorial hk.1 hk.2
    rw [hfact, Nat.mul_div_assoc _ hkd]
    exact dvd_mul_right n _
  obtain ⟨q, hq⟩ := hdvd_sum
  rw [hfirst, hq, Nat.add_mul_mod_self_left]

private lemma H_succ_eq (n : ℕ) : H (n + 1) = (n + 1) * H n + n.factorial := by
  unfold H
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have hfirst : (n + 1).factorial / (n + 1) = n.factorial := by
    rw [Nat.factorial_succ, Nat.mul_div_right _ (Nat.succ_pos n)]
  have hrest : ∑ k ∈ Finset.Icc 1 n, (n + 1).factorial / k =
      (n + 1) * ∑ k ∈ Finset.Icc 1 n, n.factorial / k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hkd : k ∣ n.factorial := Nat.dvd_factorial hk.1 hk.2
    rw [Nat.factorial_succ, Nat.mul_div_assoc _ hkd]
  rw [hfirst, hrest, add_comm]

theorem OMA.solution : type_of% @OMA.S_oeis_a010051.main := by
  intro n hn
  have hmod1 : H n % n = (n - 1).factorial % n := H_mod n hn
  have hmod2 : H (n + 1) % n = (n - 1).factorial % n := by
    rw [H_succ_eq]
    have hdvd : n ∣ n.factorial := Nat.dvd_factorial hn le_rfl
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, add_mul, one_mul, add_assoc, add_comm (H n), ← add_assoc, ← mul_add,
        Nat.mul_add_mod, hmod1]
  have hprod : (H n * H (n + 1)) % n = ((n - 1).factorial * (n - 1).factorial) % n := by
    rw [Nat.mul_mod, hmod1, hmod2, ← Nat.mul_mod]
  rw [hprod]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [a, Nat.not_prime_one]
  · by_cases hp : n.Prime
    · simp only [a, hp, ↓reduceIte]
      haveI : Fact n.Prime := ⟨hp⟩
      have hw : ((n - 1).factorial : ZMod n) = -1 := ZMod.wilsons_lemma n
      have hsq : (((n - 1).factorial * (n - 1).factorial : ℕ) : ZMod n) = (1 : ℕ) := by
        push_cast
        rw [hw]
        ring
      have hmod_eq : (n - 1).factorial * (n - 1).factorial ≡ 1 [MOD n] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hsq
      rw [Nat.ModEq] at hmod_eq
      rw [hmod_eq, Nat.mod_eq_of_lt hn2]
    · simp only [a, hp, ↓reduceIte]
      symm
      rw [Nat.mod_eq_zero_of_dvd]
      have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hmin_lt : n.minFac < n := by
        refine lt_of_le_of_ne (Nat.minFac_le (by omega)) ?_
        intro heq
        exact hp (heq ▸ Nat.minFac_prime (by omega))
      have hq_ge : 2 ≤ n / n.minFac := by
        by_contra hlt
        have hle1 : n / n.minFac ≤ 1 := by omega
        have hmul : n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hmin_dvd).symm
        nlinarith
      have hq_lt : n / n.minFac < n := Nat.div_lt_self (by omega) (by omega)
      have hd1 : n.minFac ∣ (n - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      have hd2 : n / n.minFac ∣ (n - 1).factorial := Nat.dvd_factorial (by omega) (by omega)
      calc n = n.minFac * (n / n.minFac) := (Nat.mul_div_cancel' hmin_dvd).symm
        _ ∣ (n - 1).factorial * (n - 1).factorial := Nat.mul_dvd_mul hd1 hd2
