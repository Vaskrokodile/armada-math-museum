import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1_H2_R1
import Mathlib

-- Step InscribedSquare.inscribed_square_problem.R1.H2.R1.H1: hypothesis H1 of reduction InscribedSquare.inscribed_square_problem.R1.H2.R1
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
# Proof of H1 of InscribedSquare.inscribed_square_problem.R1.H2.R1

Normalizes any null-area Jordan embedding `γ : Circle → ℝ²` via `γ' t = d₀⁻¹ • (γ t - γ 1)`
where `d₀ = dist (γ 1) (γ (-1)) > 0`, applies the normalized hypothesis to `γ'`, and transports
the resulting grid square back to `γ` using nearest-integer rounding on a finer grid.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal EuclideanGeometry Pointwise

private lemma circle_one_ne_neg_one : (1 : Circle) ≠ (-1 : Circle) := by
  intro h
  have h1 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg Subtype.val h
  norm_num at h1

private lemma round_mul_sub_abs_le (x h : ℝ) (hh : 0 < h) :
    |(round (x / h) : ℝ) * h - x| ≤ h / 2 := by
  have hh0 : h ≠ 0 := hh.ne'
  calc
    |(round (x / h) : ℝ) * h - x|
        = |((round (x / h) : ℝ) - x / h) * h| := by
          rw [sub_mul, div_mul_cancel₀ _ hh0]
    _ = |x / h - (round (x / h) : ℝ)| * |h| := by
          rw [abs_mul, abs_sub_comm]
    _ ≤ (1 / 2) * h := by
          rw [abs_of_pos hh]
          exact mul_le_mul_of_nonneg_right (abs_sub_round (x / h)) hh.le
    _ = h / 2 := by ring

private lemma dist_le_of_coord_abs_le {p q : ℝ²} {c B : ℝ} (hc : 0 ≤ c) (hB : 0 ≤ B)
    (h0 : |p 0 - q 0| ≤ c) (h1 : |p 1 - q 1| ≤ c) (hsq : 2 * c ^ 2 ≤ B ^ 2) :
    dist p q ≤ B := by
  have hdist_sq : dist p q ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
    have s0 : |p 0 - q 0| ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [abs_nonneg (p 0 - q 0)]) h0
    have s1 : |p 1 - q 1| ^ 2 ≤ c ^ 2 := sq_le_sq' (by linarith [abs_nonneg (p 1 - q 1)]) h1
    linarith
  exact (sq_le_sq₀ dist_nonneg hB).mp hdist_sq

private lemma square_coord_diff_le {a b d a₀ b₀ d₀v : ℝ²} {h : ℝ} (hh : 0 ≤ h)
    (ha : ∀ c : Fin 2, |a c - a₀ c| ≤ h / 2)
    (hb : ∀ c : Fin 2, |b c - b₀ c| ≤ h / 2)
    (hd : ∀ c : Fin 2, |d c - d₀v c| ≤ h / 2)
    (k : Fin 4) (c : Fin 2) :
    |(![a, a + b, a + b + d, a + d] k) c - (![a₀, a₀ + b₀, a₀ + b₀ + d₀v, a₀ + d₀v] k) c| ≤
      3 / 2 * h := by
  fin_cases k
  · exact (ha c).trans (by linarith)
  · dsimp only
    calc
      |(a + b) c - (a₀ + b₀) c| = |(a c - a₀ c) + (b c - b₀ c)| := by
        simp only [PiLp.add_apply]; ring_nf
      _ ≤ |a c - a₀ c| + |b c - b₀ c| := abs_add_le _ _
      _ ≤ h / 2 + h / 2 := add_le_add (ha c) (hb c)
      _ ≤ 3 / 2 * h := by linarith
  · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.add_apply]
    calc
      |(a c + b c + d c) - (a₀ c + b₀ c + d₀v c)|
          = |(a c - a₀ c) + (b c - b₀ c) + (d c - d₀v c)| := by ring_nf
      _ ≤ |a c - a₀ c| + |b c - b₀ c| + |d c - d₀v c| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ h / 2 + h / 2 + h / 2 := add_le_add (add_le_add (ha c) (hb c)) (hd c)
      _ = 3 / 2 * h := by ring
  · simp only [Fin.reduceFinMk, Matrix.cons_val, PiLp.add_apply]
    calc
      |(a c + d c) - (a₀ c + d₀v c)| = |(a c - a₀ c) + (d c - d₀v c)| := by ring_nf
      _ ≤ |a c - a₀ c| + |d c - d₀v c| := abs_add_le _ _
      _ ≤ h / 2 + h / 2 := add_le_add (ha c) (hd c)
      _ ≤ 3 / 2 * h := by linarith

theorem OMA.solution : OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R1.H1 := by
  intro h γ hEmb hvol
  let d₀ : ℝ := dist (γ 1) (γ (-1))
  have hd0 : 0 < d₀ := dist_pos.mpr (hEmb.injective.ne circle_one_ne_neg_one)
  let γ' : Circle → ℝ² := fun t => d₀⁻¹ • (γ t - γ 1)
  let φ : ℝ² ≃ₜ ℝ² :=
    (Homeomorph.subRight (γ 1)).trans (Homeomorph.smulOfNeZero d₀⁻¹ (inv_ne_zero hd0.ne'))
  have hEmb' : IsEmbedding γ' := φ.isEmbedding.comp hEmb
  have hrange : Set.range γ' = d₀⁻¹ • ((-(γ 1)) +ᵥ Set.range γ) := by
    ext y
    simp only [Set.mem_range, Set.mem_smul_set, Set.mem_vadd_set, vadd_eq_add, γ']
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨-(γ 1) + γ t, ⟨γ t, ⟨t, rfl⟩, rfl⟩, ?_⟩
      rw [neg_add_eq_sub]
    · rintro ⟨x, ⟨z, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨t, by rw [neg_add_eq_sub]⟩
  have hvol' : volume (Set.range γ') = 0 := by
    rw [hrange, MeasureTheory.Measure.addHaar_smul, measure_vadd, hvol, mul_zero]
  have h1' : γ' 1 = 0 := by simp [γ']
  have hdist' : dist (γ' 1) (γ' (-1)) = 1 := by
    rw [h1', dist_zero_left]
    simp only [γ', norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd0.le)]
    rw [← dist_eq_norm']
    exact inv_mul_cancel₀ hd0.ne'
  obtain ⟨K, hK⟩ := h γ' hEmb' hvol' h1' hdist'
  let ρ : ℝ := d₀ / (2 * ((K : ℝ) + 1))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun ε hε => ?_⟩
  let m : ℕ := Nat.ceil (max (4 / ε) (1 / ρ))
  let h : ℝ := 1 / ((m : ℝ) + 1)
  have hh_pos : 0 < h := by positivity
  have hm_ge : max (4 / ε) (1 / ρ) ≤ (m : ℝ) + 1 :=
    (Nat.le_ceil _).trans (by linarith)
  have h4h_le_eps : 4 * h ≤ ε := by
    have h1 : 4 / ε ≤ (m : ℝ) + 1 := (le_max_left _ _).trans hm_ge
    dsimp only [h]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    have h1' : 4 ≤ ((m : ℝ) + 1) * ε := (div_le_iff₀ hε).mp h1
    linarith
  have hh_le_ρ : h ≤ ρ := by
    have h1 : 1 / ρ ≤ (m : ℝ) + 1 := (le_max_right _ _).trans hm_ge
    dsimp only [h]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    linarith [(div_le_iff₀ hρ).mp h1]
  let N : ℕ := Nat.ceil ((2 * d₀) / (3 * h))
  have hN_ge : (2 * d₀) / (3 * h) ≤ (N : ℝ) + 1 :=
    (Nat.le_ceil _).trans (by linarith)
  have hd0N : d₀ / ((N : ℝ) + 1) ≤ (3 / 2) * h := by
    have h1 : 2 * d₀ ≤ 3 * h * ((N : ℝ) + 1) := by
      have := (div_le_iff₀ (by positivity : 0 < 3 * h)).mp hN_ge
      linarith
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
    linarith
  obtain ⟨m', i', j', u', v', hm', hdist_z', hnear'⟩ := hK N
  let h' : ℝ := 1 / ((m' : ℝ) + 1)
  let grid' (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h', (t : ℝ) * h']
  let a' := grid' i' j'
  let b' := grid' u' v'
  let d' := grid' (-v') u'
  let z' : Fin 4 → ℝ² := ![a', a' + b', a' + b' + d', a' + d']
  let a₀ : ℝ² := γ 1 + d₀ • a'
  let b₀ : ℝ² := d₀ • b'
  let d₀v : ℝ² := d₀ • d'
  let z₀ : Fin 4 → ℝ² := ![a₀, a₀ + b₀, a₀ + b₀ + d₀v, a₀ + d₀v]
  let i : ℤ := round (a₀ 0 / h)
  let j : ℤ := round (a₀ 1 / h)
  let u : ℤ := round (b₀ 0 / h)
  let v : ℤ := round (b₀ 1 / h)
  let grid (s t : ℤ) : ℝ² := !₂[(s : ℝ) * h, (t : ℝ) * h]
  let a := grid i j
  let b := grid u v
  let d := grid (-v) u
  have ha_coord : ∀ c : Fin 2, |a c - a₀ c| ≤ h / 2 := fun c => by
    fin_cases c
    · simpa [a, grid, i] using round_mul_sub_abs_le (a₀ 0) h hh_pos
    · simpa [a, grid, j] using round_mul_sub_abs_le (a₀ 1) h hh_pos
  have hb_coord : ∀ c : Fin 2, |b c - b₀ c| ≤ h / 2 := fun c => by
    fin_cases c
    · simpa [b, grid, u] using round_mul_sub_abs_le (b₀ 0) h hh_pos
    · simpa [b, grid, v] using round_mul_sub_abs_le (b₀ 1) h hh_pos
  have hd_coord : ∀ c : Fin 2, |d c - d₀v c| ≤ h / 2 := fun c => by
    fin_cases c
    · change |d 0 - d₀v 0| ≤ h / 2
      have eq0 : d 0 - d₀v 0 = -(b 1 - b₀ 1) := by
        simp [d, b, grid, d₀v, d', b₀, b', grid', PiLp.smul_apply]
        ring
      rw [eq0, abs_neg]
      exact hb_coord 1
    · change |d 1 - d₀v 1| ≤ h / 2
      have eq1 : d 1 - d₀v 1 = b 0 - b₀ 0 := by
        simp [d, b, grid, d₀v, d', b₀, b', grid', PiLp.smul_apply]
      rw [eq1]
      exact hb_coord 0
  refine ⟨m, i, j, u, v, h4h_le_eps, ?_, ?_⟩
  · dsimp only
    have hbb0 : dist b b₀ ≤ h :=
      dist_le_of_coord_abs_le (by positivity) hh_pos.le (hb_coord 0) (hb_coord 1) (by nlinarith)
    have hdist_z0 : 2 * ρ ≤ dist (0 : ℝ²) b₀ := by
      have hz01 : dist (z' 0) (z' 1) = dist (0 : ℝ²) b' := by
        simp [z', dist_eq_norm', sub_eq_add_neg]
      have h0b0 : dist (0 : ℝ²) b₀ = d₀ * dist (0 : ℝ²) b' := by
        simp [b₀, dist_eq_norm', norm_smul, Real.norm_of_nonneg hd0.le]
      rw [h0b0, ← hz01]
      calc
        2 * ρ = d₀ * (1 / ((K : ℝ) + 1)) := by dsimp [ρ]; field_simp
        _ ≤ d₀ * dist (z' 0) (z' 1) := mul_le_mul_of_nonneg_left hdist_z' hd0.le
    have hdist_z01 : dist a (a + b) = dist (0 : ℝ²) b := by
      simp [dist_eq_norm']
    change ρ ≤ dist a (a + b)
    rw [hdist_z01]
    have htri : dist (0 : ℝ²) b₀ ≤ dist (0 : ℝ²) b + dist b b₀ := dist_triangle 0 b b₀
    linarith
  · intro k
    obtain ⟨t, ht⟩ := hnear' k
    refine ⟨t, ?_⟩
    dsimp only
    let z : Fin 4 → ℝ² := ![a, a + b, a + b + d, a + d]
    have hzk0 : |z k 0 - z₀ k 0| ≤ 3 / 2 * h :=
      square_coord_diff_le hh_pos.le ha_coord hb_coord hd_coord k 0
    have hzk1 : |z k 1 - z₀ k 1| ≤ 3 / 2 * h :=
      square_coord_diff_le hh_pos.le ha_coord hb_coord hd_coord k 1
    have hround_k : dist (z k) (z₀ k) ≤ 5 / 2 * h :=
      dist_le_of_coord_abs_le (by positivity) (by positivity) hzk0 hzk1 (by nlinarith)
    have hzk_eq : z₀ k = γ 1 + d₀ • z' k := by
      fin_cases k <;> simp [z₀, z', a₀, b₀, d₀v, smul_add, add_assoc]
    have hγ_eq : γ t = γ 1 + d₀ • γ' t := by
      simp only [γ', smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
      abel
    have hexact_k : dist (z₀ k) (γ t) ≤ 3 / 2 * h := by
      rw [hzk_eq, hγ_eq, dist_add_left, dist_smul₀, Real.norm_of_nonneg hd0.le]
      calc
        d₀ * dist (z' k) (γ' t) ≤ d₀ * (4 * h') := mul_le_mul_of_nonneg_left ht hd0.le
        _ ≤ d₀ * (1 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hm' hd0.le
        _ = d₀ / ((N : ℝ) + 1) := by ring
        _ ≤ 3 / 2 * h := hd0N
    exact (dist_triangle (z k) (z₀ k) (γ t)).trans (by linarith)
