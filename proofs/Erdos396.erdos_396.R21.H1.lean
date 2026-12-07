import OMAReductions.R_Erdos396_erdos_396_R21
import Mathlib

private lemma centralBinom_succ_mul (k : ℕ) :
    (k + 1) * (k + 1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
  have hpos : 0 < k.factorial * k.factorial * (k + 1) := by positivity
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  have h1 : (k + 1).centralBinom * (k + 1).factorial * (k + 1).factorial = (2 * (k + 1)).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * (k + 1)) (k := k + 1) (by omega)
    have hsub : 2 * (k + 1) - (k + 1) = k + 1 := by omega
    rwa [hsub] at h
  have h2 : k.centralBinom * k.factorial * k.factorial = (2 * k).factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    have hsub : 2 * k - k = k := by omega
    rwa [hsub] at h
  have hfac : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
    have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [heq, Nat.factorial_succ, Nat.factorial_succ]
    ring
  calc
    (k + 1) * (k + 1).centralBinom * (k.factorial * k.factorial * (k + 1))
        = (k + 1).centralBinom * ((k + 1) * k.factorial) * ((k + 1) * k.factorial) := by ring
    _ = (k + 1).centralBinom * (k + 1).factorial * (k + 1).factorial := by
        rw [Nat.factorial_succ]
    _ = (2 * (k + 1)).factorial := h1
    _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hfac
    _ = (2 * k + 2) * (2 * k + 1) * (k.centralBinom * k.factorial * k.factorial) := by rw [h2]
    _ = 2 * (2 * k + 1) * k.centralBinom * (k.factorial * k.factorial * (k + 1)) := by ring

private lemma succ_descFactorial_succ (a b : ℕ) :
    (a + 1).descFactorial (b + 1) = (a + 1) * a.descFactorial b := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
  simp [Nat.mul_comm]

private lemma h1_part1 (m n : ℕ) :
    ((n + m).descFactorial m) * (n + m).centralBinom =
      2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hadd : n + (m + 1) = (n + m) + 1 := by omega
    rw [hadd, succ_descFactorial_succ, Finset.prod_range_succ, pow_succ]
    have hc := centralBinom_succ_mul (n + m)
    calc
      ((n + m + 1) * (n + m).descFactorial m) * (n + m + 1).centralBinom
          = (n + m).descFactorial m * ((n + m + 1) * (n + m + 1).centralBinom) := by ring
      _ = (n + m).descFactorial m * (2 * (2 * (n + m) + 1) * (n + m).centralBinom) := by rw [hc]
      _ = 2 * (2 * (n + m) + 1) * ((n + m).descFactorial m * (n + m).centralBinom) := by ring
      _ = 2 * (2 * (n + m) + 1) *
            (2 ^ m * (∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * n.centralBinom) := by rw [ih]
      _ = 2 ^ m * 2 * ((∏ j ∈ Finset.range m, (2 * (n + j) + 1)) * (2 * (n + m) + 1)) *
            n.centralBinom := by ring

private lemma h1_part2 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (h2k : 2 * k + 1 < p)
    (hdvd : p ∣ n.descFactorial (k + 1)) :
    Nat.Coprime p ((n + (k + 1)).descFactorial (k + 1)) := by
  rw [hp.coprime_iff_not_dvd]
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hdvd
  obtain ⟨i₀, hi₀_mem, hpi₀⟩ := hdvd
  have hi₀ : i₀ ≤ k := by
    have := Finset.mem_range.mp hi₀_mem
    omega
  intro hbad
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hbad
  obtain ⟨j, hj_mem, hpj⟩ := hbad
  have hj : j ≤ k := by
    have := Finset.mem_range.mp hj_mem
    omega
  have hdecomp : n + (k + 1) - j = (n - i₀) + (i₀ + (k + 1) - j) := by omega
  rw [hdecomp] at hpj
  have hpdvd_diff : p ∣ i₀ + (k + 1) - j := (Nat.dvd_add_right hpi₀).mp hpj
  have hle : p ≤ i₀ + (k + 1) - j := Nat.le_of_dvd (by omega) hpdvd_diff
  omega

private lemma h1_part3 (k n p : ℕ) (hkn : k < n) (hp : p.Prime) (h4k : 4 * k + 2 < p)
    (hdvd : p ∣ n.descFactorial (k + 1)) :
    Nat.Coprime p (2 ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (2 * (n + j) + 1)) := by
  rw [hp.coprime_iff_not_dvd]
  rw [Nat.descFactorial_eq_prod_range, hp.prime.dvd_finset_prod_iff] at hdvd
  obtain ⟨i₀, hi₀_mem, hpi₀⟩ := hdvd
  have hi₀ : i₀ ≤ k := by
    have := Finset.mem_range.mp hi₀_mem
    omega
  intro hbad
  rcases hp.dvd_mul.mp hbad with hpow | hprod
  · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
    omega
  · rw [hp.prime.dvd_finset_prod_iff] at hprod
    obtain ⟨j, hj_mem, hpj⟩ := hprod
    have hj : j ≤ k := by
      have := Finset.mem_range.mp hj_mem
      omega
    have hdecomp : 2 * (n + j) + 1 = 2 * (n - i₀) + (2 * i₀ + 2 * j + 1) := by omega
    rw [hdecomp] at hpj
    have h2pi₀ : p ∣ 2 * (n - i₀) := dvd_mul_of_dvd_right hpi₀ 2
    have hpdvd_rem : p ∣ 2 * i₀ + 2 * j + 1 := (Nat.dvd_add_right h2pi₀).mp hpj
    have hle : p ≤ 2 * i₀ + 2 * j + 1 := Nat.le_of_dvd (by omega) hpdvd_rem
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R21.H1 :=
  ⟨h1_part1, h1_part2, h1_part3⟩
