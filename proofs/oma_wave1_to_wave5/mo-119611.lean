import OMAStatements.S_mo_119611
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-119611
- discovered_by_model: spec_alg_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>bd=300;sols=4,8,32,128</ACT><OBS><OK=1><SOLVED=1>bd=300;s
-/

open OMA.S_mo_119611
open scoped ArithmeticFunction.sigma

private def sigmaAux (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 =>
    let k := d + 1
    sigmaAux n d +
      if n % k = 0 then
        if k * k < n then k + n / k
        else if k * k = n then k
        else 0
      else 0

private def sigma25 (n : ℕ) : ℕ := sigmaAux n 25

private lemma sigmaAux_eq_sum (n m : ℕ) :
    sigmaAux n m = ∑ k ∈ Finset.Icc 1 m,
      if n % k = 0 then
        if k * k < n then k + n / k
        else if k * k = n then k
        else 0
      else 0 := by
  induction m with
  | zero => simp [sigmaAux]
  | succ d ih =>
    rw [sigmaAux, ih]
    have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

private lemma sigma_one_eq_sigma25 (n : ℕ) (hn625 : n ≤ 625) : σ 1 n = sigma25 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · decide
  · rw [ArithmeticFunction.sigma_apply]
    simp only [pow_one]
    rw [sigma25, sigmaAux_eq_sum]
    let A := n.divisors.filter (fun d => d * d < n)
    let B := n.divisors.filter (fun d => d * d = n)
    let C := n.divisors.filter (fun d => n < d * d)
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ A, d) + (∑ d ∈ B, d) + (∑ d ∈ C, d) := by
      have h1 : ∑ d ∈ n.divisors, d =
          (∑ d ∈ n.divisors.filter (fun d => d * d ≤ n), d) +
          (∑ d ∈ n.divisors.filter (fun d => ¬ d * d ≤ n), d) :=
        (Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d ≤ n) id).symm
      have hC : n.divisors.filter (fun d => ¬ d * d ≤ n) = C := by
        ext d; simp [C, not_le]
      rw [hC] at h1
      have h2 : ∑ d ∈ n.divisors.filter (fun d => d * d ≤ n), d =
          (∑ d ∈ (n.divisors.filter (fun d => d * d ≤ n)).filter (fun d => d * d < n), d) +
          (∑ d ∈ (n.divisors.filter (fun d => d * d ≤ n)).filter (fun d => ¬ d * d < n), d) :=
        (Finset.sum_filter_add_sum_filter_not _ (fun d => d * d < n) id).symm
      have hA : (n.divisors.filter (fun d => d * d ≤ n)).filter (fun d => d * d < n) = A := by
        ext d; simp [A]; omega
      have hB : (n.divisors.filter (fun d => d * d ≤ n)).filter (fun d => ¬ d * d < n) = B := by
        ext d; simp [B]; omega
      rw [hA, hB] at h2
      omega
    have hCA : ∑ d ∈ C, d = ∑ d ∈ A, (n / d) := by
      symm
      refine Finset.sum_nbij (fun d => n / d) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro d hd
        simp only [A, C, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
        rcases hd with ⟨⟨hdvd, _⟩, hlt⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
        have hd_lt : d < n / d := by nlinarith
        refine ⟨⟨Nat.div_dvd_of_dvd hdvd, hn0⟩, ?_⟩
        nlinarith
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [A, Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
        dsimp only at heq
        have h1 : d₁ * (n / d₁) = n := Nat.mul_div_cancel' hd₁.1.1
        have h2 : d₂ * (n / d₂) = n := Nat.mul_div_cancel' hd₂.1.1
        have hq_pos : 0 < n / d₁ := by
          have : 0 < d₁ * (n / d₁) := by rw [h1]; exact Nat.pos_of_ne_zero hn0
          exact Nat.pos_of_mul_pos_left this
        rw [heq] at h1 hq_pos
        exact Nat.eq_of_mul_eq_mul_right hq_pos (h1.trans h2.symm)
      · intro c hc
        simp only [A, C, Finset.mem_filter, Nat.mem_divisors, Set.mem_image, Finset.mem_coe] at hc ⊢
        rcases hc with ⟨⟨hcdvd, _⟩, hgt⟩
        have hc_pos : 0 < c := Nat.pos_of_dvd_of_pos hcdvd (Nat.pos_of_ne_zero hn0)
        have hmul : c * (n / c) = n := Nat.mul_div_cancel' hcdvd
        have hq_pos : 0 < n / c := by
          have : 0 < c * (n / c) := by rw [hmul]; exact Nat.pos_of_ne_zero hn0
          exact Nat.pos_of_mul_pos_left this
        have hq_lt : n / c < c := by nlinarith
        refine ⟨n / c, ⟨⟨Nat.div_dvd_of_dvd hcdvd, hn0⟩, ?_⟩, ?_⟩
        · nlinarith
        · exact Nat.div_div_self hcdvd hn0
    rw [hsplit, hCA]
    have hAB_rhs :
        (∑ k ∈ Finset.Icc 1 25,
          if n % k = 0 then
            if k * k < n then k + n / k
            else if k * k = n then k
            else 0
          else 0) =
        (∑ k ∈ Finset.Icc 1 25,
          if n % k = 0 ∧ k * k < n then k + n / k else 0) +
        (∑ k ∈ Finset.Icc 1 25,
          if n % k = 0 ∧ k * k = n then k else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : n % k = 0
      · by_cases h2 : k * k < n
        · have h3 : ¬ k * k = n := ne_of_lt h2
          simp [h1, h2, h3]
        · by_cases h3 : k * k = n
          · simp [h1, h2, h3]
          · simp [h1, h2, h3]
      · simp [h1]
    rw [hAB_rhs]
    have hA_eq : (Finset.Icc 1 25).filter (fun k => n % k = 0 ∧ k * k < n) = A := by
      ext k
      simp only [A, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨⟨hk1, _⟩, hmod, hlt⟩
        exact ⟨⟨hmod, hn0⟩, hlt⟩
      · rintro ⟨⟨hmod, _⟩, hlt⟩
        have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos (Nat.dvd_iff_mod_eq_zero.mpr hmod) (Nat.pos_of_ne_zero hn0)
        have hksq : k ≤ 25 := by nlinarith
        exact ⟨⟨hkpos, hksq⟩, hmod, hlt⟩
    have hB_eq : (Finset.Icc 1 25).filter (fun k => n % k = 0 ∧ k * k = n) = B := by
      ext k
      simp only [B, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_iff_mod_eq_zero]
      constructor
      · rintro ⟨⟨hk1, _⟩, hmod, heq⟩
        exact ⟨⟨hmod, hn0⟩, heq⟩
      · rintro ⟨⟨hmod, _⟩, heq⟩
        have hkpos : 1 ≤ k := Nat.pos_of_dvd_of_pos (Nat.dvd_iff_mod_eq_zero.mpr hmod) (Nat.pos_of_ne_zero hn0)
        have hksq : k ≤ 25 := by nlinarith
        exact ⟨⟨hkpos, hksq⟩, hmod, heq⟩
    rw [← Finset.sum_filter, hA_eq, ← Finset.sum_filter, hB_eq, Finset.sum_add_distrib]
    ring

private lemma check_le_300 : ∀ a : Fin 10, ∀ b : Fin 31,
    let n := 31 * a.val + b.val
    0 < n → n ≤ 300 →
    sigma25 n - n ≤ 625 ∧
    (sigma25 (sigma25 n - n) = n ↔
      (n = 4 ∨ n = 8 ∨ n = 32 ∨ n = 128)) := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_119611.main := by
  intro n hn0 hn300
  have h := check_le_300 ⟨n / 31, by omega⟩ ⟨n % 31, by omega⟩
  dsimp only at h
  have hdiv : 31 * (n / 31) + n % 31 = n := by omega
  rw [hdiv] at h
  rcases h hn0 hn300 with ⟨hle625, hiff⟩
  rw [sigma_one_eq_sigma25 n (by omega), sigma_one_eq_sigma25 (sigma25 n - n) hle625]
  exact hiff
