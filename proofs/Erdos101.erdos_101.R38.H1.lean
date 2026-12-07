import OMAReductions.R_Erdos101_erdos_101_R38

/-!
# Solution to `Erdos101.erdos_101.R38.H1`

Proof of the exact quadratic Veronese syzygy characterization of planar 4-point collinearity
and construction of canonical alternating Euler-Lagrange weights on 4-point lines.
-/

open EuclideanGeometry
open scoped Classical Finset BigOperators

private lemma r2_ext {a b : ℝ²} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma lagrange_quad_eqs {t₀ t₁ t₂ t₃ : ℝ}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ t₂) (h03 : t₀ ≠ t₃)
    (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) :
    let w₀ := ((t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃))⁻¹
    let w₁ := ((t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃))⁻¹
    let w₂ := ((t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃))⁻¹
    let w₃ := ((t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂))⁻¹
    w₀ ≠ 0 ∧ w₁ ≠ 0 ∧ w₂ ≠ 0 ∧ w₃ ≠ 0 ∧
    w₀ + w₁ + w₂ + w₃ = 0 ∧
    w₀ * t₀ + w₁ * t₁ + w₂ * t₂ + w₃ * t₃ = 0 ∧
    w₀ * t₀ ^ 2 + w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2 = 0 := by
  intro w₀ w₁ w₂ w₃
  have d01 : t₀ - t₁ ≠ 0 := sub_ne_zero.mpr h01
  have d02 : t₀ - t₂ ≠ 0 := sub_ne_zero.mpr h02
  have d03 : t₀ - t₃ ≠ 0 := sub_ne_zero.mpr h03
  have d10 : t₁ - t₀ ≠ 0 := sub_ne_zero.mpr h01.symm
  have d12 : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr h12
  have d13 : t₁ - t₃ ≠ 0 := sub_ne_zero.mpr h13
  have d20 : t₂ - t₀ ≠ 0 := sub_ne_zero.mpr h02.symm
  have d21 : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have d23 : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr h23
  have d30 : t₃ - t₀ ≠ 0 := sub_ne_zero.mpr h03.symm
  have d31 : t₃ - t₁ ≠ 0 := sub_ne_zero.mpr h13.symm
  have d32 : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  have hd0 : (t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃) ≠ 0 := mul_ne_zero (mul_ne_zero d01 d02) d03
  have hd1 : (t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃) ≠ 0 := mul_ne_zero (mul_ne_zero d10 d12) d13
  have hd2 : (t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃) ≠ 0 := mul_ne_zero (mul_ne_zero d20 d21) d23
  have hd3 : (t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂) ≠ 0 := mul_ne_zero (mul_ne_zero d30 d31) d32
  refine ⟨inv_ne_zero hd0, inv_ne_zero hd1, inv_ne_zero hd2, inv_ne_zero hd3, ?_, ?_, ?_⟩
  · dsimp [w₀, w₁, w₂, w₃]
    field_simp
    ring
  · dsimp [w₀, w₁, w₂, w₃]
    field_simp
    ring
  · dsimp [w₀, w₁, w₂, w₃]
    field_simp
    ring

private lemma lagrange_quad_signs {t₀ t₁ t₂ t₃ : ℝ}
    (h01 : t₀ < t₁) (h12 : t₁ < t₂) (h23 : t₂ < t₃) :
    ((t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃))⁻¹ < 0 ∧
    0 < ((t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃))⁻¹ ∧
    ((t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃))⁻¹ < 0 ∧
    0 < ((t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂))⁻¹ := by
  refine ⟨inv_lt_zero.mpr ?_, inv_pos.mpr ?_, inv_lt_zero.mpr ?_, inv_pos.mpr ?_⟩
  · exact mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
  · exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith)) (by linarith)
  · exact mul_neg_of_pos_of_neg (mul_pos (by linarith) (by linarith)) (by linarith)
  · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)

private lemma veronese_of_line (p₀ v : ℝ²) {t₀ t₁ t₂ t₃ w₀ w₁ w₂ w₃ : ℝ}
    {q₀ q₁ q₂ q₃ : ℝ²}
    (hq0 : q₀ = t₀ • v +ᵥ p₀) (hq1 : q₁ = t₁ • v +ᵥ p₀)
    (hq2 : q₂ = t₂ • v +ᵥ p₀) (hq3 : q₃ = t₃ • v +ᵥ p₀)
    (h0 : w₀ + w₁ + w₂ + w₃ = 0)
    (h1 : w₀ * t₀ + w₁ * t₁ + w₂ * t₂ + w₃ * t₃ = 0)
    (h2 : w₀ * t₀ ^ 2 + w₁ * t₁ ^ 2 + w₂ * t₂ ^ 2 + w₃ * t₃ ^ 2 = 0) :
    w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
    w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
    w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
    w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
    w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0 := by
  subst hq0 hq1 hq2 hq3
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination p₀ 0 * h0 + v 0 * h1
  · linear_combination p₀ 1 * h0 + v 1 * h1
  · linear_combination p₀ 0 ^ 2 * h0 + 2 * p₀ 0 * v 0 * h1 + v 0 ^ 2 * h2
  · linear_combination p₀ 0 * p₀ 1 * h0 + (p₀ 0 * v 1 + p₀ 1 * v 0) * h1 + v 0 * v 1 * h2
  · linear_combination p₀ 1 ^ 2 * h0 + 2 * p₀ 1 * v 1 * h1 + v 1 ^ 2 * h2

private lemma annihilate_mul_affine {q₀ q₁ q₂ q₃ : ℝ²} {w₀ w₁ w₂ w₃ : ℝ}
    (h0 : w₀ + w₁ + w₂ + w₃ = 0)
    (hx : w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0)
    (hy : w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0)
    (hx2 : w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0)
    (hxy : w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0)
    (hy2 : w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    let P : ℝ² → ℝ := fun q => (a₀ + a₁ * q 0 + a₂ * q 1) * (b₀ + b₁ * q 0 + b₂ * q 1)
    w₀ * P q₀ + w₁ * P q₁ + w₂ * P q₂ + w₃ * P q₃ = 0 := by
  dsimp
  linear_combination
    (a₀ * b₀) * h0 +
    (a₀ * b₁ + a₁ * b₀) * hx +
    (a₀ * b₂ + a₂ * b₀) * hy +
    (a₁ * b₁) * hx2 +
    (a₁ * b₂ + a₂ * b₁) * hxy +
    (a₂ * b₂) * hy2

private lemma line_eq_zero_imp_exists_smul_vadd {a b q : ℝ²} (hab : a ≠ b)
    (hl : (b 1 - a 1) * (q 0 - a 0) - (b 0 - a 0) * (q 1 - a 1) = 0) :
    ∃ t : ℝ, q = t • (b - a) +ᵥ a := by
  by_cases hx : b 0 - a 0 = 0
  · have hy : b 1 - a 1 ≠ 0 := by
      intro hy0
      exact hab (r2_ext (by linarith) (by linarith))
    refine ⟨(q 1 - a 1) / (b 1 - a 1), ?_⟩
    have hq0 : q 0 - a 0 = 0 := by
      have hmul : (b 1 - a 1) * (q 0 - a 0) = 0 := by
        linear_combination hl + (q 1 - a 1) * hx
      exact (mul_eq_zero.mp hmul).resolve_left hy
    refine r2_ext ?_ ?_
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      linear_combination hq0 - (q 1 - a 1) / (b 1 - a 1) * hx
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hy]
      ring
  · refine ⟨(q 0 - a 0) / (b 0 - a 0), ?_⟩
    refine r2_ext ?_ ?_
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hx]
      ring
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hx]
      linear_combination -hl

private lemma line_mem_imp_exists_smul_vadd {a b p : ℝ²}
    (hp : p ∈ line[ℝ, a, b]) : ∃ t : ℝ, p = t • (b - a) +ᵥ a := by
  have hp' : p -ᵥ a ∈ (affineSpan ℝ ({a, b} : Set ℝ²)).direction :=
    AffineSubspace.vsub_mem_direction hp (left_mem_affineSpan_pair ℝ a b)
  rw [direction_affineSpan, vectorSpan_pair] at hp'
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hp'
  refine ⟨-r, ?_⟩
  have h1 : p - a = r • (a - b) := hr.symm
  refine r2_ext ?_ ?_
  · have h2 := congrArg (fun x : ℝ² => x 0) h1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vadd_eq_add, PiLp.add_apply] at h2 ⊢
    linarith
  · have h2 := congrArg (fun x : ℝ² => x 1) h1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, vadd_eq_add, PiLp.add_apply] at h2 ⊢
    linarith

private lemma line_quad_spec (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :
    ∃ (q₀ q₁ q₂ q₃ : ℝ²) (w₀ w₁ w₂ w₃ : ℝ),
      L ∈ linesWithPointsFor 4 (S : Set ℝ²) →
        S.filter (fun p => p ∈ L) = {q₀, q₁, q₂, q₃} ∧
        w₀ < 0 ∧ 0 < w₁ ∧ w₂ < 0 ∧ 0 < w₃ ∧
        w₀ + w₁ + w₂ + w₃ = 0 ∧
        w₀ * q₀ 0 + w₁ * q₁ 0 + w₂ * q₂ 0 + w₃ * q₃ 0 = 0 ∧
        w₀ * q₀ 1 + w₁ * q₁ 1 + w₂ * q₂ 1 + w₃ * q₃ 1 = 0 ∧
        w₀ * q₀ 0 ^ 2 + w₁ * q₁ 0 ^ 2 + w₂ * q₂ 0 ^ 2 + w₃ * q₃ 0 ^ 2 = 0 ∧
        w₀ * (q₀ 0 * q₀ 1) + w₁ * (q₁ 0 * q₁ 1) + w₂ * (q₂ 0 * q₂ 1) + w₃ * (q₃ 0 * q₃ 1) = 0 ∧
        w₀ * q₀ 1 ^ 2 + w₁ * q₁ 1 ^ 2 + w₂ * q₂ 1 ^ 2 + w₃ * q₃ 1 ^ 2 = 0 := by
  by_cases hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)
  · have hcard : (S.filter (fun p => p ∈ L)).card = 4 :=
      OMA.R_Erdos101_erdos_101_R38.four_points hL
    obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
    let v : ℝ² := b - a
    have hv_norm : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
      intro h0
      apply hab
      have hv0 : v 0 = 0 := by nlinarith
      have hv1 : v 1 = 0 := by nlinarith
      refine r2_ext ?_ ?_
      · dsimp [v] at hv0; linarith
      · dsimp [v] at hv1; linarith
    let coord : ℝ² → ℝ := fun p =>
      ((p 0 - a 0) * v 0 + (p 1 - a 1) * v 1) / (v 0 ^ 2 + v 1 ^ 2)
    have hcoord : ∀ p ∈ line[ℝ, a, b], coord p • v +ᵥ a = p := by
      intro p hp
      obtain ⟨r, rfl⟩ := line_mem_imp_exists_smul_vadd hp
      have hcr : coord (r • v +ᵥ a) = r := by
        dsimp [coord]
        field_simp [hv_norm]
        ring
      rw [hcr]
    let F : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, a, b])
    let T : Finset ℝ := F.image coord
    have hinj : Set.InjOn coord (F : Set ℝ²) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁L : p₁ ∈ line[ℝ, a, b] := (Finset.mem_filter.mp hp₁).2
      have hp₂L : p₂ ∈ line[ℝ, a, b] := (Finset.mem_filter.mp hp₂).2
      calc
        p₁ = coord p₁ • v +ᵥ a := (hcoord p₁ hp₁L).symm
        _ = coord p₂ • v +ᵥ a := by rw [heq]
        _ = p₂ := hcoord p₂ hp₂L
    have hTcard : T.card = 4 := by
      rw [Finset.card_image_of_injOn hinj]
      exact hcard
    let s : Fin 4 ↪o ℝ := T.orderEmbOfFin hTcard
    let t₀ : ℝ := s 0
    let t₁ : ℝ := s 1
    let t₂ : ℝ := s 2
    let t₃ : ℝ := s 3
    have h01 : t₀ < t₁ := s.strictMono (by decide)
    have h12 : t₁ < t₂ := s.strictMono (by decide)
    have h23 : t₂ < t₃ := s.strictMono (by decide)
    let q₀ : ℝ² := t₀ • v +ᵥ a
    let q₁ : ℝ² := t₁ • v +ᵥ a
    let q₂ : ℝ² := t₂ • v +ᵥ a
    let q₃ : ℝ² := t₃ • v +ᵥ a
    let w₀ : ℝ := ((t₀ - t₁) * (t₀ - t₂) * (t₀ - t₃))⁻¹
    let w₁ : ℝ := ((t₁ - t₀) * (t₁ - t₂) * (t₁ - t₃))⁻¹
    let w₂ : ℝ := ((t₂ - t₀) * (t₂ - t₁) * (t₂ - t₃))⁻¹
    let w₃ : ℝ := ((t₃ - t₀) * (t₃ - t₁) * (t₃ - t₂))⁻¹
    refine ⟨q₀, q₁, q₂, q₃, w₀, w₁, w₂, w₃, fun _ => ?_⟩
    have hF_eq : F = {q₀, q₁, q₂, q₃} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        have hpT : coord p ∈ T := Finset.mem_image_of_mem coord hp
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin T hTcard).ge hpT
        have hp_eq : coord p • v +ᵥ a = p := hcoord p (Finset.mem_filter.mp hp).2
        have hp_si : p = s i • v +ᵥ a := by rw [hi]; exact hp_eq.symm
        fin_cases i
        · left; exact hp_si
        · right; left; exact hp_si
        · right; right; left; exact hp_si
        · right; right; right; exact hp_si
      · intro hp
        have hmemT : ∀ i : Fin 4, s i ∈ T := fun i =>
          Finset.orderEmbOfFin_mem T hTcard i
        have hqF : ∀ i : Fin 4, (s i • v +ᵥ a) ∈ F := by
          intro i
          obtain ⟨p', hp'F, hp'c⟩ := Finset.mem_image.mp (hmemT i)
          have hp'_eq : coord p' • v +ᵥ a = p' := hcoord p' (Finset.mem_filter.mp hp'F).2
          rw [← hp'c, hp'_eq]
          exact hp'F
        rcases hp with rfl | rfl | rfl | rfl
        · exact hqF 0
        · exact hqF 1
        · exact hqF 2
        · exact hqF 3
    have hsigns := lagrange_quad_signs h01 h12 h23
    have heqs := lagrange_quad_eqs h01.ne (h01.trans h12).ne (h01.trans (h12.trans h23)).ne
      h12.ne (h12.trans h23).ne h23.ne
    have hver := veronese_of_line a v (rfl : q₀ = t₀ • v +ᵥ a) (rfl : q₁ = t₁ • v +ᵥ a)
      (rfl : q₂ = t₂ • v +ᵥ a) (rfl : q₃ = t₃ • v +ᵥ a) heqs.2.2.2.2.1 heqs.2.2.2.2.2.1 heqs.2.2.2.2.2.2
    exact ⟨hF_eq, hsigns.1, hsigns.2.1, hsigns.2.2.1, hsigns.2.2.2,
      heqs.2.2.2.2.1, hver.1, hver.2.1, hver.2.2.1, hver.2.2.2.1, hver.2.2.2.2⟩
  · exact ⟨0, 0, 0, 0, 0, 0, 0, 0, fun h => absurd h hL⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  constructor
  · intro q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23
    constructor
    · intro hcol
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨p₀, v, hp⟩ := hcol
      obtain ⟨t₀, ht₀⟩ := hp q₀ (by simp)
      obtain ⟨t₁, ht₁⟩ := hp q₁ (by simp)
      obtain ⟨t₂, ht₂⟩ := hp q₂ (by simp)
      obtain ⟨t₃, ht₃⟩ := hp q₃ (by simp)
      have ht01 : t₀ ≠ t₁ := fun h => h01 (ht₀.trans (by rw [h]; exact ht₁.symm))
      have ht02 : t₀ ≠ t₂ := fun h => h02 (ht₀.trans (by rw [h]; exact ht₂.symm))
      have ht03 : t₀ ≠ t₃ := fun h => h03 (ht₀.trans (by rw [h]; exact ht₃.symm))
      have ht12 : t₁ ≠ t₂ := fun h => h12 (ht₁.trans (by rw [h]; exact ht₂.symm))
      have ht13 : t₁ ≠ t₃ := fun h => h13 (ht₁.trans (by rw [h]; exact ht₃.symm))
      have ht23 : t₂ ≠ t₃ := fun h => h23 (ht₂.trans (by rw [h]; exact ht₃.symm))
      have heqs := lagrange_quad_eqs ht01 ht02 ht03 ht12 ht13 ht23
      have hver := veronese_of_line p₀ v ht₀ ht₁ ht₂ ht₃
        heqs.2.2.2.2.1 heqs.2.2.2.2.2.1 heqs.2.2.2.2.2.2
      exact ⟨_, _, _, _, heqs.1, heqs.2.1, heqs.2.2.1, heqs.2.2.2.1, heqs.2.2.2.2.1,
        hver.1, hver.2.1, hver.2.2.1, hver.2.2.2.1, hver.2.2.2.2⟩
    · rintro ⟨w₀, w₁, w₂, w₃, hw0, hw1, hw2, hw3, e0, ex, ey, ex2, exy, ey2⟩
      by_contra hnc
      let L : ℝ² → ℝ := fun q => (q₁ 1 - q₀ 1) * (q 0 - q₀ 0) - (q₁ 0 - q₀ 0) * (q 1 - q₀ 1)
      have hL0 : L q₀ = 0 := by dsimp [L]; ring
      have hL1 : L q₁ = 0 := by dsimp [L]; ring
      have hL_sum : w₀ * L q₀ + w₁ * L q₁ + w₂ * L q₂ + w₃ * L q₃ = 0 := by
        have h := annihilate_mul_affine e0 ex ey ex2 exy ey2
          (-(q₁ 1 - q₀ 1) * q₀ 0 + (q₁ 0 - q₀ 0) * q₀ 1) (q₁ 1 - q₀ 1) (-(q₁ 0 - q₀ 0))
          1 0 0
        convert h using 1
        dsimp [L]
        ring
      by_cases hL2 : L q₂ = 0
      · by_cases hL3 : L q₃ = 0
        · obtain ⟨t₂, ht₂⟩ := line_eq_zero_imp_exists_smul_vadd h01 hL2
          obtain ⟨t₃, ht₃⟩ := line_eq_zero_imp_exists_smul_vadd h01 hL3
          apply hnc
          rw [collinear_iff_exists_forall_eq_smul_vadd]
          refine ⟨q₀, q₁ - q₀, ?_⟩
          intro p hp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
          rcases hp with rfl | rfl | rfl | rfl
          · exact ⟨0, by simp⟩
          · exact ⟨1, by simp⟩
          · exact ⟨t₂, ht₂⟩
          · exact ⟨t₃, ht₃⟩
        · have hzero : w₃ * L q₃ = 0 := by
            rw [hL0, hL1, hL2] at hL_sum
            linarith
          rcases mul_eq_zero.mp hzero with h | h
          · exact hw3 h
          · exact hL3 h
      · by_cases hL3 : L q₃ = 0
        · have hzero : w₂ * L q₂ = 0 := by
            rw [hL0, hL1, hL3] at hL_sum
            linarith
          rcases mul_eq_zero.mp hzero with h | h
          · exact hw2 h
          · exact hL2 h
        · let M : ℝ² → ℝ := fun q => (q 0 - q₃ 0) * (q₂ 0 - q₃ 0) + (q 1 - q₃ 1) * (q₂ 1 - q₃ 1)
          have hM3 : M q₃ = 0 := by dsimp [M]; ring
          have hM2_ne : M q₂ ≠ 0 := by
            intro hM2
            apply h23
            have hsq : (q₂ 0 - q₃ 0) ^ 2 + (q₂ 1 - q₃ 1) ^ 2 = 0 := by
              dsimp [M] at hM2; linarith
            have hx0 : q₂ 0 - q₃ 0 = 0 := by nlinarith
            have hy0 : q₂ 1 - q₃ 1 = 0 := by nlinarith
            exact r2_ext (by linarith) (by linarith)
          have hP_sum : w₀ * (L q₀ * M q₀) + w₁ * (L q₁ * M q₁) +
              w₂ * (L q₂ * M q₂) + w₃ * (L q₃ * M q₃) = 0 := by
            have h := annihilate_mul_affine e0 ex ey ex2 exy ey2
              (-(q₁ 1 - q₀ 1) * q₀ 0 + (q₁ 0 - q₀ 0) * q₀ 1) (q₁ 1 - q₀ 1) (-(q₁ 0 - q₀ 0))
              (-q₃ 0 * (q₂ 0 - q₃ 0) - q₃ 1 * (q₂ 1 - q₃ 1)) (q₂ 0 - q₃ 0) (q₂ 1 - q₃ 1)
            convert h using 1
            dsimp [L, M]
            ring
          rw [hL0, hL1, hM3] at hP_sum
          simp only [zero_mul, mul_zero, add_zero, zero_add] at hP_sum
          rcases mul_eq_zero.mp hP_sum with h | h
          · exact hw2 h
          · rcases mul_eq_zero.mp h with h | h
            · exact hL2 h
            · exact hM2_ne h
  · intro S B hB
    choose q₀ q₁ q₂ q₃ w₀ w₁ w₂ w₃ hspec using line_quad_spec S
    exact ⟨q₀, q₁, q₂, q₃, w₀, w₁, w₂, w₃, fun L hL => hspec L (hB L hL)⟩
