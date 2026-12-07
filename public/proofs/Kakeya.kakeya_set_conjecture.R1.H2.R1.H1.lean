import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1

/-!
Proof of `OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1`.
-/

namespace OMAProof.KakeyaH1

open MeasureTheory AffineMap Metric
open scoped ENNReal

private noncomputable def rho (s ε : ℝ) (k : ℕ) : ℝ :=
  min 1 ((ε / 8) ^ (1 / s)) * ((1 / 2 : ℝ) ^ (1 / s)) ^ k

private lemma exists_seq_subset_range_of_countable {α : Type*} (x0 : α)
    {Z : Set α} (hZc : Z.Countable) : ∃ z : ℕ → α, Z ⊆ Set.range z := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨z, hz⟩ := hZc.exists_eq_range hZ
    exact ⟨z, hz.le⟩
  · refine ⟨fun _ => x0, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hZ]
    exact Set.empty_subset _

private lemma rho_props {s ε : ℝ} (hs0 : 0 < s) (hε : 0 < ε) :
    (∀ k, 0 < rho s ε k ∧ rho s ε k ≤ 1) ∧
      ∑' k : ℕ, ENNReal.ofReal (rho s ε k) ^ s ≤ ENNReal.ofReal (ε / 4) := by
  let t : ℝ := (1 / 2 : ℝ) ^ (1 / s)
  let c0 : ℝ := min 1 ((ε / 8) ^ (1 / s))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) (1 / s)
  have ht_le : t ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (one_div_pos.mpr hs0).le
  have hc0_pos : 0 < c0 := lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) (1 / s))
  have hc0_le : c0 ≤ 1 := min_le_left _ _
  refine ⟨fun k => ⟨mul_pos hc0_pos (pow_pos ht_pos k),
    mul_le_one₀ hc0_le (pow_nonneg ht_pos.le k) (pow_le_one₀ ht_pos.le ht_le)⟩, ?_⟩
  have hc0_s : c0 ^ s ≤ ε / 8 := by
    calc c0 ^ s ≤ ((ε / 8) ^ (1 / s)) ^ s :=
          Real.rpow_le_rpow hc0_pos.le (min_le_right _ _) hs0.le
      _ = (ε / 8) ^ ((1 / s) * s) := by rw [← Real.rpow_mul (by linarith)]
      _ = (ε / 8) ^ (1 : ℝ) := by rw [one_div_mul_cancel hs0.ne']
      _ = ε / 8 := Real.rpow_one _
  have ht_s : t ^ s = 1 / 2 := by
    calc t ^ s = (1 / 2 : ℝ) ^ ((1 / s) * s) := by rw [← Real.rpow_mul (by norm_num)]
      _ = (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hs0.ne']
      _ = 1 / 2 := Real.rpow_one _
  have hterm : ∀ k : ℕ, ENNReal.ofReal (rho s ε k) ^ s ≤
      ENNReal.ofReal (ε / 8) * (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hρk : 0 ≤ rho s ε k := (mul_pos hc0_pos (pow_pos ht_pos k)).le
    rw [ENNReal.ofReal_rpow_of_nonneg hρk hs0.le]
    have hpow : (rho s ε k) ^ s ≤ (ε / 8) * (1 / 2 : ℝ) ^ k := by
      dsimp [rho]
      change (c0 * t ^ k) ^ s ≤ (ε / 8) * (1 / 2 : ℝ) ^ k
      rw [Real.mul_rpow hc0_pos.le (pow_nonneg ht_pos.le k)]
      have htk : (t ^ k) ^ s = (1 / 2 : ℝ) ^ k := by
        rw [← Real.rpow_natCast t k, ← Real.rpow_mul ht_pos.le, mul_comm (k : ℝ) s,
          Real.rpow_mul ht_pos.le, ht_s, Real.rpow_natCast]
      rw [htk]
      exact mul_le_mul_of_nonneg_right hc0_s (by positivity)
    calc ENNReal.ofReal ((rho s ε k) ^ s)
        ≤ ENNReal.ofReal ((ε / 8) * (1 / 2 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal hpow
      _ = ENNReal.ofReal (ε / 8) * ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          ENNReal.ofReal_mul (by linarith)
      _ = ENNReal.ofReal (ε / 8) * (1 / 2 : ℝ≥0∞) ^ k := by
          rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
  calc ∑' k : ℕ, ENNReal.ofReal (rho s ε k) ^ s
      ≤ ∑' k : ℕ, ENNReal.ofReal (ε / 8) * (1 / 2 : ℝ≥0∞) ^ k := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (ε / 8) * ∑' k : ℕ, (1 / 2 : ℝ≥0∞) ^ k := ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (ε / 8) * 2 := by
        rw [ENNReal.tsum_geometric]
        congr 1
        norm_num
    _ = ENNReal.ofReal (ε / 8) * ENNReal.ofReal 2 := by norm_num
    _ = ENNReal.ofReal ((ε / 8) * 2) := (ENNReal.ofReal_mul (by linarith)).symm
    _ = ENNReal.ofReal (ε / 4) := by ring_nf

end OMAProof.KakeyaH1

open MeasureTheory AffineMap Metric in
open scoped ENNReal in
theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  intro h n hn F hF s hs0 hsn
  obtain ⟨ε, hε, hcov⟩ := h hn F hF s hs0 hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith), ?_⟩
  intro x r Z hZc hsub hr
  obtain ⟨z, hz⟩ := OMAProof.KakeyaH1.exists_seq_subset_range_of_countable (x 0) hZc
  obtain ⟨hρ_bnd, hρ_sum⟩ := OMAProof.KakeyaH1.rho_props hs0 hε
  let x' : ℕ → EuclideanSpace ℝ (Fin n) := fun m =>
    if m % 2 = 0 then x (m / 2) else z (m / 2)
  let r' : ℕ → ℝ := fun m =>
    if m % 2 = 0 then (if 0 < r (m / 2) then r (m / 2) else OMAProof.KakeyaH1.rho s ε (m / 2))
    else OMAProof.KakeyaH1.rho s ε (m / 2)
  have hsub' : F ⊆ ⋃ m, Metric.ball (x' m) (r' m) := by
    intro w hw
    rcases hsub hw with hwZ | hwU
    · obtain ⟨k, rfl⟩ := hz hwZ
      refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [x', r', if_neg h1, h2, Metric.mem_ball, dist_self]
      exact (hρ_bnd k).1
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hwU
      have hrj : 0 < r j := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.mp hj)
      refine Set.mem_iUnion.mpr ⟨2 * j, ?_⟩
      have h1 : (2 * j) % 2 = 0 := by omega
      have h2 : (2 * j) / 2 = j := by omega
      simpa [x', r', h1, h2, hrj] using hj
  have hr' : ∀ m, 0 < r' m ∧ r' m ≤ 1 := by
    intro m
    by_cases hm : m % 2 = 0
    · simp only [r', hm, ↓reduceIte]
      split_ifs with hpos
      · exact ⟨hpos, (hr (m / 2)).2⟩
      · exact hρ_bnd (m / 2)
    · simp only [r', hm, ↓reduceIte]
      exact hρ_bnd (m / 2)
  have hbound := hcov x' r' hsub' hr'
  have hsplit : ∑' m : ℕ, ENNReal.ofReal (r' m) ^ s =
      (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) +
        ∑' k : ℕ, ENNReal.ofReal (r' (2 * k + 1)) ^ s :=
    (tsum_even_add_odd ENNReal.summable ENNReal.summable).symm
  have heven : ∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s ≤
      (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4) := by
    have hpt : ∀ j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s ≤
        ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (OMAProof.KakeyaH1.rho s ε j) ^ s := by
      intro j
      have h1 : (2 * j) % 2 = 0 := by omega
      have h2 : (2 * j) / 2 = j := by omega
      simp only [r', h1, ↓reduceIte, h2]
      split_ifs
      · exact le_self_add
      · exact le_add_self
    calc ∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s
        ≤ ∑' j : ℕ, (ENNReal.ofReal (r j) ^ s + ENNReal.ofReal (OMAProof.KakeyaH1.rho s ε j) ^ s) :=
          ENNReal.tsum_le_tsum hpt
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
            ∑' j : ℕ, ENNReal.ofReal (OMAProof.KakeyaH1.rho s ε j) ^ s :=
          ENNReal.tsum_add
      _ ≤ (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4) :=
          add_le_add le_rfl hρ_sum
  have hodd : ∑' k : ℕ, ENNReal.ofReal (r' (2 * k + 1)) ^ s ≤ ENNReal.ofReal (ε / 4) := by
    have hpt : ∀ k : ℕ, r' (2 * k + 1) = OMAProof.KakeyaH1.rho s ε k := by
      intro k
      have h1 : (2 * k + 1) % 2 ≠ 0 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [r', if_neg h1, h2]
    simp_rw [hpt]
    exact hρ_sum
  have htotal : ENNReal.ofReal ε ≤ (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal ε
        ≤ ∑' m : ℕ, ENNReal.ofReal (r' m) ^ s := hbound
      _ = (∑' j : ℕ, ENNReal.ofReal (r' (2 * j)) ^ s) +
            ∑' k : ℕ, ENNReal.ofReal (r' (2 * k + 1)) ^ s := hsplit
      _ ≤ ((∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 4)) +
            ENNReal.ofReal (ε / 4) := add_le_add heven hodd
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) +
            (ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4)) := add_assoc _ _ _
      _ = (∑' j : ℕ, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
            ring_nf
  have hhalf : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    ring_nf
  rw [hhalf] at htotal
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp htotal
