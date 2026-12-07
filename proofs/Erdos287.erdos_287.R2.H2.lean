import OMAReductions.R_Erdos287_erdos_287_R2

/-! Proof of `OMA.R_Erdos287_erdos_287_R2.H2`: transferring the prime-input hypothesis to
`3 ≤ max_gap k s` for all sufficiently large `k`. -/

open Erdos287

private lemma step_lower_bound {k : ℕ} (hk : 2 ≤ k) {s : Fin k → ℕ}
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩) :
    ∀ i : Fin k, i.val + 2 ≤ s i := by
  intro ⟨n, hn⟩
  induction n with
  | zero => exact Nat.succ_le_of_lt h0
  | succ n ih =>
    have hn' : n < k := by omega
    have hs_lt : s ⟨n, hn'⟩ < s ⟨n + 1, hn⟩ := hs (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
    have hih : n + 2 ≤ s ⟨n, hn'⟩ := ih hn'
    change n + 1 + 2 ≤ s ⟨n + 1, hn⟩
    omega

private lemma min_mul_add_one_lt_max {k : ℕ} (hk : 2 ≤ k) {s : Fin k → ℕ}
    (hs : StrictMono s) (h0 : 1 < s ⟨0, by omega⟩)
    (hsum : ∑ i : Fin k, 1 / (s i : ℝ) = 1)
    (hM_ge : 221 ≤ s ⟨k - 1, by omega⟩) :
    2 * s ⟨0, by omega⟩ + 1 < s ⟨k - 1, by omega⟩ := by
  by_contra hle
  push Not at hle
  set a := s ⟨0, by omega⟩
  set M := s ⟨k - 1, by omega⟩
  by_cases ha20 : a < 20
  · omega
  have ha_ge : 20 ≤ a := by omega
  set m := a + a / 2
  have himg : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) =
      ∑ n ∈ Finset.univ.image s, (1 : ℝ) / (n : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ hxy => hs.injective hxy)]
  have hsub : Finset.univ.image s ⊆ Finset.Ico a (2 * a + 2) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨i, _, rfl⟩
    have hi0 : a ≤ s i := hs.monotone (Fin.le_def.mpr (Nat.zero_le i.val))
    have hiM : s i ≤ M := hs.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
    exact Finset.mem_Ico.mpr ⟨hi0, by omega⟩
  have hle_ico : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) ≤
      ∑ n ∈ Finset.Ico a (2 * a + 2), (1 : ℝ) / (n : ℝ) := by
    rw [himg]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsplit : ∑ n ∈ Finset.Ico a (2 * a + 2), (1 : ℝ) / (n : ℝ) =
      (∑ n ∈ Finset.Ico a (m + 1), (1 : ℝ) / (n : ℝ)) +
        ∑ n ∈ Finset.Ico (m + 1) (2 * a + 2), (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_Ico_consecutive (fun n : ℕ => (1 : ℝ) / (n : ℝ)) (by omega) (by omega)).symm
  have hsum1 : ∑ n ∈ Finset.Ico a (m + 1), (1 : ℝ) / (n : ℝ) ≤
      ((m + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
    calc ∑ n ∈ Finset.Ico a (m + 1), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ico a (m + 1), (1 : ℝ) / (a : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hna : a ≤ n := (Finset.mem_Ico.mp hn).1
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hna)
      _ = ((m + 1 - a : ℕ) : ℝ) / (a : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
  have hsum2 : ∑ n ∈ Finset.Ico (m + 1) (2 * a + 2), (1 : ℝ) / (n : ℝ) ≤
      ((2 * a + 2 - (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    calc ∑ n ∈ Finset.Ico (m + 1) (2 * a + 2), (1 : ℝ) / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ico (m + 1) (2 * a + 2), (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnm : m + 1 ≤ n := (Finset.mem_Ico.mp hn).1
          exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hnm)
      _ = ((2 * a + 2 - (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
  have hreal_bound : (1 : ℝ) ≤ ((m + 1 - a : ℕ) : ℝ) / (a : ℝ) +
      ((2 * a + 2 - (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    linarith [hsum, hle_ico, hsplit, hsum1, hsum2]
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hclear : (a : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
      ((m + 1 - a : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) +
        ((2 * a + 2 - (m + 1) : ℕ) : ℝ) * (a : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hreal_bound (mul_pos ha_pos hm_pos).le
    have ha0 : (a : ℝ) ≠ 0 := ha_pos.ne'
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := hm_pos.ne'
    calc (a : ℝ) * ((m + 1 : ℕ) : ℝ)
        = (a : ℝ) * ((m + 1 : ℕ) : ℝ) * 1 := by ring
      _ ≤ (a : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 - a : ℕ) : ℝ) / (a : ℝ) +
          ((2 * a + 2 - (m + 1) : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := hmul
      _ = ((m + 1 - a : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) +
          ((2 * a + 2 - (m + 1) : ℕ) : ℝ) * (a : ℝ) := by
          field_simp [ha0, hm0]
  have hnat_clear : a * (m + 1) ≤ (m + 1 - a) * (m + 1) + (2 * a + 2 - (m + 1)) * a := by
    exact_mod_cast hclear
  set q := a / 2
  set r := a % 2
  have hqr : a = 2 * q + r := (Nat.div_add_mod a 2).symm
  have hr1 : r ≤ 1 := by omega
  have hq10 : 10 ≤ q := by omega
  have hm_eq : m = 3 * q + r := by omega
  have hd1 : m + 1 - a = q + 1 := by omega
  have hd2 : 2 * a + 2 - (m + 1) = q + r + 1 := by omega
  rw [hd1, hd2, hm_eq, hqr] at hnat_clear
  have hqsq : 10 * q ≤ q * q := Nat.mul_le_mul_right q hq10
  nlinarith

private lemma prime_not_dvd_of_bound {k : ℕ} {s : Fin k → ℕ}
    (hs : StrictMono s) (hpos : ∀ i : Fin k, 0 < s i)
    (hsum : ∑ i : Fin k, (1 : ℝ) / (s i : ℝ) = 1)
    {r L : ℕ} (hr : Nat.Prime r)
    (hbound : ∀ i : Fin k, r ∣ s i → s i ≤ L * r)
    (hsmall : ∑ m ∈ Finset.Icc 1 L, Nat.factorial L / m < r) :
    ∀ i : Fin k, ¬ r ∣ s i := by
  have hsumQ : ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) = 1 := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hsum
  intro i₀ hi₀
  set A : Finset (Fin k) := Finset.univ.filter (fun i => r ∣ s i)
  set B : Finset (Fin k) := Finset.univ.filter (fun i => ¬ r ∣ s i)
  set P : ℕ := ∏ j ∈ B, s j
  have hr_not_dvd_P : ¬ r ∣ P := by
    intro hP
    rcases (hr.prime.dvd_finsetProd_iff s).mp hP with ⟨j, hj, hjdvd⟩
    exact (Finset.mem_filter.mp hj).2 hjdvd
  set S : ℕ := ∑ i ∈ A, Nat.factorial L / (s i / r)
  set T : ℕ := ∑ j ∈ B, (P / s j) * Nat.factorial L
  have hD_eq : (P * Nat.factorial L * r : ℚ) =
      (∑ i ∈ A, (P * Nat.factorial L * r : ℚ) / (s i : ℚ)) +
        ∑ j ∈ B, (P * Nat.factorial L * r : ℚ) / (s j : ℚ) := by
    have hmul : (P * Nat.factorial L * r : ℚ) =
        ∑ i : Fin k, (P * Nat.factorial L * r : ℚ) / (s i : ℚ) := by
      calc (P * Nat.factorial L * r : ℚ)
          = (P * Nat.factorial L * r : ℚ) * ∑ i : Fin k, (1 : ℚ) / (s i : ℚ) := by
            rw [hsumQ, mul_one]
        _ = ∑ i : Fin k, (P * Nat.factorial L * r : ℚ) / (s i : ℚ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [mul_one_div]
    nth_rw 1 [hmul]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => r ∣ s i)
      (fun i => (P * Nat.factorial L * r : ℚ) / (s i : ℚ))).symm
  have hA_eq : ∑ i ∈ A, (P * Nat.factorial L * r : ℚ) / (s i : ℚ) = (P * S : ℚ) := by
    have hterm : ∀ i ∈ A, (P * Nat.factorial L * r : ℚ) / (s i : ℚ) =
        (P : ℚ) * ((Nat.factorial L / (s i / r) : ℕ) : ℚ) := by
      intro i hi
      have hidvd : r ∣ s i := (Finset.mem_filter.mp hi).2
      have hipos : 0 < s i := hpos i
      have hile : s i ≤ L * r := hbound i hidvd
      have hm_mul : s i / r * r = s i := Nat.div_mul_cancel hidvd
      have hm_pos : 1 ≤ s i / r := Nat.div_pos (Nat.le_of_dvd hipos hidvd) hr.pos
      have hm_le : s i / r ≤ L := by nlinarith [hr.pos]
      have hm_dvd : s i / r ∣ Nat.factorial L := Nat.dvd_factorial hm_pos hm_le
      have hfac_eq : s i / r * (Nat.factorial L / (s i / r)) = Nat.factorial L :=
        Nat.mul_div_cancel' hm_dvd
      have hsi_ne : (s i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hipos.ne'
      have hsi_q : (s i : ℚ) = ((s i / r : ℕ) : ℚ) * (r : ℚ) := by exact_mod_cast hm_mul.symm
      have hfac_q : (Nat.factorial L : ℚ) =
          ((s i / r : ℕ) : ℚ) * ((Nat.factorial L / (s i / r) : ℕ) : ℚ) := by
        exact_mod_cast hfac_eq.symm
      rw [div_eq_iff hsi_ne]
      calc (P * Nat.factorial L * r : ℚ)
          = (P : ℚ) * (Nat.factorial L : ℚ) * (r : ℚ) := by ring
        _ = (P : ℚ) * (((s i / r : ℕ) : ℚ) * ((Nat.factorial L / (s i / r) : ℕ) : ℚ)) *
              (r : ℚ) := by rw [hfac_q]
        _ = (P : ℚ) * ((Nat.factorial L / (s i / r) : ℕ) : ℚ) *
              (((s i / r : ℕ) : ℚ) * (r : ℚ)) := by ring
        _ = (P : ℚ) * ((Nat.factorial L / (s i / r) : ℕ) : ℚ) * (s i : ℚ) := by rw [← hsi_q]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    push_cast [S]
    rfl
  have hB_eq : ∑ j ∈ B, (P * Nat.factorial L * r : ℚ) / (s j : ℚ) = (r * T : ℚ) := by
    have hterm : ∀ j ∈ B, (P * Nat.factorial L * r : ℚ) / (s j : ℚ) =
        (r : ℚ) * (((P / s j) * Nat.factorial L : ℕ) : ℚ) := by
      intro j hj
      have hjdvd : s j ∣ P := Finset.dvd_prod_of_mem s hj
      have hj_mul : s j * (P / s j) = P := Nat.mul_div_cancel' hjdvd
      have hsj_ne : (s j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos j).ne'
      have hP_q : (P : ℚ) = (s j : ℚ) * ((P / s j : ℕ) : ℚ) := by exact_mod_cast hj_mul.symm
      rw [div_eq_iff hsj_ne]
      calc (P * Nat.factorial L * r : ℚ)
          = ((s j : ℚ) * ((P / s j : ℕ) : ℚ)) * (Nat.factorial L : ℚ) * (r : ℚ) := by rw [hP_q]
        _ = (r : ℚ) * (((P / s j) * Nat.factorial L : ℕ) : ℚ) * (s j : ℚ) := by
          push_cast; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    push_cast [T]
    rfl
  have hnat : P * Nat.factorial L * r = P * S + r * T := by
    have hq : ((P * Nat.factorial L * r : ℕ) : ℚ) = ((P * S + r * T : ℕ) : ℚ) := by
      push_cast
      linarith [hD_eq, hA_eq, hB_eq]
    exact Nat.cast_injective hq
  have hr_dvd_PS : r ∣ P * S := by
    have h1 : r ∣ P * S + r * T := by
      rw [← hnat]
      exact dvd_mul_left r (P * Nat.factorial L)
    exact (Nat.dvd_add_left (dvd_mul_right r T)).mp h1
  have hr_dvd_S : r ∣ S := by
    rcases hr.dvd_mul.mp hr_dvd_PS with hP | hS
    · exact (hr_not_dvd_P hP).elim
    · exact hS
  have hS_pos : 0 < S := by
    have hi₀_mem : i₀ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    have hm_pos : 1 ≤ s i₀ / r := Nat.div_pos (Nat.le_of_dvd (hpos i₀) hi₀) hr.pos
    have hm_mul : s i₀ / r * r = s i₀ := Nat.div_mul_cancel hi₀
    have hm_le : s i₀ / r ≤ L := by
      have := hbound i₀ hi₀
      nlinarith [hr.pos]
    have hm_dvd : s i₀ / r ∣ Nat.factorial L := Nat.dvd_factorial hm_pos hm_le
    have hterm_pos : 0 < Nat.factorial L / (s i₀ / r) :=
      Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos L) hm_dvd) hm_pos
    have hle : Nat.factorial L / (s i₀ / r) ≤ S :=
      Finset.single_le_sum (f := fun i => Nat.factorial L / (s i / r))
        (fun _ _ => Nat.zero_le _) hi₀_mem
    omega
  have hS_lt : S < r := by
    have hinj : ∀ i₁ ∈ A, ∀ i₂ ∈ A, s i₁ / r = s i₂ / r → i₁ = i₂ := by
      intro i₁ hi₁ i₂ hi₂ hdiv
      have h1 : s i₁ / r * r = s i₁ := Nat.div_mul_cancel (Finset.mem_filter.mp hi₁).2
      have h2 : s i₂ / r * r = s i₂ := Nat.div_mul_cancel (Finset.mem_filter.mp hi₂).2
      apply hs.injective
      rw [← h1, hdiv, h2]
    have himg : S = ∑ m ∈ A.image (fun i => s i / r), Nat.factorial L / m :=
      (Finset.sum_image hinj).symm
    have hsub : A.image (fun i => s i / r) ⊆ Finset.Icc 1 L := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
      have hidvd : r ∣ s i := (Finset.mem_filter.mp hi).2
      have hm_pos : 1 ≤ s i / r := Nat.div_pos (Nat.le_of_dvd (hpos i) hidvd) hr.pos
      have hm_mul : s i / r * r = s i := Nat.div_mul_cancel hidvd
      have hm_le : s i / r ≤ L := by
        have := hbound i hidvd
        nlinarith [hr.pos]
      exact Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩
    have hle : ∑ m ∈ A.image (fun i => s i / r), Nat.factorial L / m ≤
        ∑ m ∈ Finset.Icc 1 L, Nat.factorial L / m :=
      Finset.sum_le_sum_of_subset hsub
    rw [← himg] at hle
    omega
  have := Nat.le_of_dvd hS_pos hr_dvd_S
  omega

theorem OMA.solution : OMA.R_Erdos287_erdos_287_R2.H2 := by
  rintro ⟨N₀, hprime⟩
  refine ⟨2 * N₀ + 220, ?_⟩
  intro k hk₀ hk s hs h0 hsum
  have hlow := step_lower_bound hk hs h0
  set M := s ⟨k - 1, by omega⟩
  have hM_ge_k : k + 1 ≤ M := by
    have := hlow ⟨k - 1, by omega⟩
    dsimp at this
    omega
  have hM_ge_221 : 221 ≤ M := by omega
  have hM_ge_N0 : 2 * N₀ + 221 ≤ M := by omega
  have h_gap_min : 2 * s ⟨0, by omega⟩ + 1 < M :=
    min_mul_add_one_lt_max hk hs h0 hsum hM_ge_221
  set N := (M - 1) / 2
  have hN_ge_N0 : N₀ ≤ N := by omega
  have hN_ge_110 : 110 ≤ N := by omega
  rcases hprime N hN_ge_N0 with ⟨p, hp, hNp, hpN, hq⟩
  set q := (p + 1) / 2
  have hp_ge_110 : 110 ≤ p := by omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hp_add_one : p + 1 = 2 * q := by omega
  have hq_ge_56 : 56 ≤ q := by omega
  have hp_add_one_le_M : p + 1 ≤ M := by omega
  have hM_le_2p2 : M ≤ 2 * p + 2 := by omega
  have hM_le_4q : M ≤ 4 * q := by omega
  have hpos : ∀ i : Fin k, 0 < s i := fun i => by have := hlow i; omega
  have h_not_dvd_p : ∀ i : Fin k, ¬ p ∣ s i := by
    refine prime_not_dvd_of_bound hs hpos hsum hp (L := 2) ?_ ?_
    · intro i hidvd
      have hiM : s i ≤ M := hs.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
      rcases hidvd with ⟨m, hm⟩
      have hm_lt3 : m < 3 := by nlinarith
      have : m ≤ 2 := by omega
      nlinarith
    · have hsum2 : ∑ m ∈ Finset.Icc 1 2, Nat.factorial 2 / m = 3 := by decide
      omega
  have h_not_dvd_q : ∀ i : Fin k, ¬ q ∣ s i := by
    refine prime_not_dvd_of_bound hs hpos hsum hq (L := 4) ?_ ?_
    · intro i _
      have hiM : s i ≤ M := hs.monotone (Fin.le_def.mpr (Nat.le_sub_one_of_lt i.isLt))
      omega
    · have hsum4 : ∑ m ∈ Finset.Icc 1 4, Nat.factorial 4 / m = 50 := by decide
      omega
  have h_ne_p : ∀ i : Fin k, s i ≠ p := fun i h => h_not_dvd_p i (h ▸ dvd_refl p)
  have h_ne_p1 : ∀ i : Fin k, s i ≠ p + 1 := fun i h =>
    h_not_dvd_q i ⟨2, by rw [h, hp_add_one, mul_comm]⟩
  have hs0_lt_p : s ⟨0, by omega⟩ < p := by
    have h1 : s ⟨0, by omega⟩ ≤ N := by omega
    have h2 : s ⟨0, by omega⟩ ≤ p := by omega
    have h3 : s ⟨0, by omega⟩ ≠ p := h_ne_p ⟨0, by omega⟩
    omega
  set F : Finset (Fin k) := Finset.univ.filter (fun i => s i < p)
  have hF_ne : F.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0_lt_p⟩⟩
  set i₀ := F.max' hF_ne
  have hi₀_lt : s i₀ < p := (Finset.mem_filter.mp (F.max'_mem hF_ne)).2
  have hi₀_val_lt : i₀.val + 1 < k := by
    by_contra hge
    have hi₀_eq : i₀ = ⟨k - 1, by omega⟩ :=
      Fin.ext (show i₀.val = k - 1 by have := i₀.isLt; omega)
    rw [hi₀_eq] at hi₀_lt
    change M < p at hi₀_lt
    omega
  set i₁ : Fin k := ⟨i₀.val + 1, hi₀_val_lt⟩
  have hi₁_not_mem : i₁ ∉ F := by
    intro hmem
    have hle := F.le_max' i₁ hmem
    have hi₁_val : i₁.val = i₀.val + 1 := rfl
    change i₁.val ≤ i₀.val at hle
    omega
  have hi₁_ge_p : p ≤ s i₁ := by
    by_contra hlt
    exact hi₁_not_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hi₁_ge_p2 : p + 2 ≤ s i₁ := by
    have hne1 := h_ne_p i₁
    have hne2 := h_ne_p1 i₁
    omega
  have hgap_ge : 3 ≤ s i₁ - s i₀ := by omega
  have hgap_le : s i₁ - s i₀ ≤ max_gap k s := by
    set idx : Fin (k - 1) := ⟨i₀.val, by omega⟩
    have hsup := Finset.le_sup (f := fun j : Fin (k - 1) =>
      s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) (Finset.mem_univ idx)
    have heq1 : (⟨idx.val + 1, by omega⟩ : Fin k) = i₁ := rfl
    have heq0 : (⟨idx.val, by omega⟩ : Fin k) = i₀ := Fin.ext rfl
    change s ⟨idx.val + 1, by omega⟩ - s ⟨idx.val, by omega⟩ ≤ max_gap k s at hsup
    rw [heq1, heq0] at hsup
    exact hsup
  omega
