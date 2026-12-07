import OMAReductions.R_Erdos101_erdos_101_R34

/-! Proof of Pappus's Hexagon Theorem (`Erdos101.erdos_101.R34.H1`). -/

open EuclideanGeometry
open scoped Classical

private abbrev Vec3 := ℝ × ℝ × ℝ

private def H (x : ℝ²) : Vec3 := (x 0, x 1, 1)

private def dot3 (u v : Vec3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def cross3 (u v : Vec3) : Vec3 :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1, u.2.2 * v.1 - u.1 * v.2.2, u.1 * v.2.1 - u.2.1 * v.1)

private def det3 (u v w : Vec3) : ℝ :=
  dot3 u (cross3 v w)

private def smul3 (r : ℝ) (u : Vec3) : Vec3 :=
  (r * u.1, r * u.2.1, r * u.2.2)

private def add3 (u v : Vec3) : Vec3 :=
  (u.1 + v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)

private def sub3 (u v : Vec3) : Vec3 :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

private lemma H_lineMap (u v : ℝ²) (t : ℝ) :
    H (AffineMap.lineMap u v t) = add3 (smul3 (1 - t) (H u)) (smul3 t (H v)) := by
  simp only [H, add3, smul3, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

private lemma det3_H_eq_zero_of_mem_line {p u v : ℝ²} (hp : p ∈ line[ℝ, u, v]) :
    det3 (H p) (H u) (H v) = 0 := by
  obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
  rw [H_lineMap]
  simp only [det3, dot3, cross3, add3, smul3]
  ring

private lemma collinear_of_det3_H_eq_zero {p q r : ℝ²}
    (h : det3 (H p) (H q) (H r) = 0) : Collinear ℝ ({p, q, r} : Set ℝ²) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases hqp : q = p
  · refine ⟨p, r -ᵥ p, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp [hqp]⟩
    · exact ⟨1, by simp⟩
  · refine ⟨p, q -ᵥ p, ?_⟩
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · have hdet : (q 0 - p 0) * (x 1 - p 1) = (q 1 - p 1) * (x 0 - p 0) := by
        simp only [det3, dot3, cross3, H] at h
        linarith
      by_cases h0 : q 0 = p 0
      · have h1 : q 1 ≠ p 1 := by
          intro h1
          apply hqp
          ext i
          fin_cases i <;> assumption
        refine ⟨(x 1 - p 1) / (q 1 - p 1), ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          change x 0 = (x 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0
          have hmul : (x 0 - p 0) * (q 1 - p 1) = 0 := by
            rw [mul_comm, ← hdet, h0]
            ring
          have hx0 : x 0 - p 0 = 0 := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h1)
          rw [h0]
          linarith
        · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          change x 1 = (x 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h1)]
          ring
      · refine ⟨(x 0 - p 0) / (q 0 - p 0), ?_⟩
        ext i
        fin_cases i
        · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          change x 0 = (x 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0
          rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h0)]
          ring
        · simp only [vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
            smul_eq_mul]
          change x 1 = (x 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1
          have hne0 : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h0
          field_simp
          linarith

private lemma det3_H_ne_zero_of_not_mem_line {p q r : ℝ²}
    (hpq : p ≠ q) (hr : r ∉ line[ℝ, p, q]) : det3 (H p) (H q) (H r) ≠ 0 := by
  intro h
  have hcol := collinear_of_det3_H_eq_zero h
  exact hr (hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq)

private lemma det3_cross_cross (u₁ u₂ v₁ v₂ : Vec3) :
    det3 u₁ u₂ (cross3 (cross3 u₁ v₂) (cross3 u₂ v₁)) =
      det3 u₁ u₂ v₂ * det3 u₁ u₂ v₁ := by
  simp only [det3, dot3, cross3]
  ring

private lemma cross3_cross3_eq_zero_of_det3 (u₁ v₂ u₂ v₁ x : Vec3)
    (h₁ : det3 x u₁ v₂ = 0) (h₂ : det3 x u₂ v₁ = 0) :
    cross3 (cross3 (cross3 u₁ v₂) (cross3 u₂ v₁)) x = (0, 0, 0) := by
  have hid : cross3 (cross3 (cross3 u₁ v₂) (cross3 u₂ v₁)) x =
      sub3 (smul3 (det3 x u₁ v₂) (cross3 u₂ v₁)) (smul3 (det3 x u₂ v₁) (cross3 u₁ v₂)) := by
    simp only [cross3, det3, dot3, sub3, smul3]
    refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
  rw [hid, h₁, h₂]
  simp [sub3, smul3]

private lemma eq_smul3_H_of_cross3_eq_zero (c : Vec3) (p : ℝ²)
    (hc : c ≠ (0, 0, 0)) (hcross : cross3 c (H p) = (0, 0, 0)) :
    c.2.2 ≠ 0 ∧ c = smul3 c.2.2 (H p) := by
  have hfst : c.2.1 * 1 - c.2.2 * p 1 = 0 := congrArg Prod.fst hcross
  have hsnd : c.2.2 * p 0 - c.1 * 1 = 0 := congrArg (fun z => z.2.1) hcross
  have h1 : c.1 = c.2.2 * p 0 := by linarith
  have h2 : c.2.1 = c.2.2 * p 1 := by linarith
  have hc22 : c.2.2 ≠ 0 := by
    intro hz
    apply hc
    rw [hz] at h1 h2
    ext <;> simp_all
  refine ⟨hc22, ?_⟩
  refine Prod.ext h1 (Prod.ext h2 ?_)
  simp [smul3, H]

private lemma cross_join_eq_smul3_H {u₁ u₂ v₁ v₂ p : ℝ²}
    (hu : u₁ ≠ u₂) (hv₁ : v₁ ∉ line[ℝ, u₁, u₂]) (hv₂ : v₂ ∉ line[ℝ, u₁, u₂])
    (hp₁ : p ∈ line[ℝ, u₁, v₂]) (hp₂ : p ∈ line[ℝ, u₂, v₁]) :
    let c := cross3 (cross3 (H u₁) (H v₂)) (cross3 (H u₂) (H v₁))
    c.2.2 ≠ 0 ∧ c = smul3 c.2.2 (H p) := by
  intro c
  have hc_ne : c ≠ (0, 0, 0) := by
    intro h0
    have hd := det3_cross_cross (H u₁) (H u₂) (H v₁) (H v₂)
    change det3 (H u₁) (H u₂) c = det3 (H u₁) (H u₂) (H v₂) * det3 (H u₁) (H u₂) (H v₁) at hd
    rw [h0] at hd
    have hz : det3 (H u₁) (H u₂) (0, 0, 0) = 0 := by simp [det3, dot3, cross3]
    rw [hz] at hd
    rcases mul_eq_zero.mp hd.symm with h | h
    · exact det3_H_ne_zero_of_not_mem_line hu hv₂ h
    · exact det3_H_ne_zero_of_not_mem_line hu hv₁ h
  exact eq_smul3_H_of_cross3_eq_zero c p hc_ne
    (cross3_cross3_eq_zero_of_det3 _ _ _ _ _
      (det3_H_eq_zero_of_mem_line hp₁) (det3_H_eq_zero_of_mem_line hp₂))

private lemma det3_smul3_three (r₁ r₂ r₃ : ℝ) (u₁ u₂ u₃ : Vec3) :
    det3 (smul3 r₁ u₁) (smul3 r₂ u₂) (smul3 r₃ u₃) = r₁ * r₂ * r₃ * det3 u₁ u₂ u₃ := by
  simp only [det3, dot3, cross3, smul3]
  ring

private lemma cross3_cross3 (u v w z : Vec3) :
    cross3 (cross3 u v) (cross3 w z) = sub3 (smul3 (det3 u v z) w) (smul3 (det3 u v w) z) := by
  simp only [cross3, det3, dot3, sub3, smul3]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

private lemma det3_sub3_left (u₁ u₂ v w : Vec3) :
    det3 (sub3 u₁ u₂) v w = det3 u₁ v w - det3 u₂ v w := by
  simp only [det3, dot3, cross3, sub3]; ring

private lemma det3_smul3_left (r : ℝ) (u v w : Vec3) :
    det3 (smul3 r u) v w = r * det3 u v w := by
  simp only [det3, dot3, cross3, smul3]; ring

private lemma det3_add3_mid (u v₁ v₂ w : Vec3) :
    det3 u (add3 v₁ v₂) w = det3 u v₁ w + det3 u v₂ w := by
  simp only [det3, dot3, cross3, add3]; ring

private lemma det3_sub3_mid (u v₁ v₂ w : Vec3) :
    det3 u (sub3 v₁ v₂) w = det3 u v₁ w - det3 u v₂ w := by
  simp only [det3, dot3, cross3, sub3]; ring

private lemma det3_smul3_mid (r : ℝ) (u v w : Vec3) :
    det3 u (smul3 r v) w = r * det3 u v w := by
  simp only [det3, dot3, cross3, smul3]; ring

private lemma det3_add3_right (u v w₁ w₂ : Vec3) :
    det3 u v (add3 w₁ w₂) = det3 u v w₁ + det3 u v w₂ := by
  simp only [det3, dot3, cross3, add3]; ring

private lemma det3_sub3_right (u v w₁ w₂ : Vec3) :
    det3 u v (sub3 w₁ w₂) = det3 u v w₁ - det3 u v w₂ := by
  simp only [det3, dot3, cross3, sub3]; ring

private lemma det3_smul3_right (r : ℝ) (u v w : Vec3) :
    det3 u v (smul3 r w) = r * det3 u v w := by
  simp only [det3, dot3, cross3, smul3]; ring

private lemma det3_self_12 (u w : Vec3) : det3 u u w = 0 := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_self_13 (u v : Vec3) : det3 u v u = 0 := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_self_23 (u v : Vec3) : det3 u v v = 0 := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_swap12 (u v w : Vec3) : det3 u v w = - det3 v u w := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_swap23 (u v w : Vec3) : det3 u v w = - det3 u w v := by
  simp only [det3, dot3, cross3]; ring

private lemma det3_swap13 (u v w : Vec3) : det3 u v w = - det3 w v u := by
  simp only [det3, dot3, cross3]; ring

private lemma pappus_det3_eq_zero (a₁ a₂ b₁ b₂ : Vec3) (s₁ s₂ t₁ t₂ : ℝ) :
    let a₃ := add3 (smul3 s₁ a₁) (smul3 s₂ a₂)
    let b₃ := add3 (smul3 t₁ b₁) (smul3 t₂ b₂)
    let c₁₂ := cross3 (cross3 a₁ b₂) (cross3 a₂ b₁)
    let c₁₃ := cross3 (cross3 a₁ b₃) (cross3 a₃ b₁)
    let c₂₃ := cross3 (cross3 a₂ b₃) (cross3 a₃ b₂)
    det3 c₁₂ c₁₃ c₂₃ = 0 := by
  dsimp only
  rw [cross3_cross3 a₁ b₂ a₂ b₁, cross3_cross3 a₁ _ _ b₁, cross3_cross3 a₂ _ _ b₂]
  simp only [det3_sub3_left, det3_sub3_mid, det3_sub3_right,
    det3_add3_mid, det3_add3_right,
    det3_smul3_left, det3_smul3_mid, det3_smul3_right,
    det3_self_12, det3_self_13, det3_self_23]
  rw [det3_swap23 a₁ b₂ b₁]
  rw [det3_swap23 a₁ b₂ a₂]
  rw [det3_swap23 a₁ b₁ a₂]
  rw [det3_swap13 a₂ b₁ a₁, det3_swap23 a₁ b₁ a₂]
  rw [det3_swap13 a₂ b₂ a₁, det3_swap23 a₁ b₂ a₂]
  rw [det3_swap13 b₁ a₂ a₁]
  rw [det3_swap12 b₁ a₁ a₂, det3_swap23 a₁ b₁ a₂]
  rw [det3_swap12 a₂ a₁ b₂]
  rw [det3_swap12 b₁ a₁ b₂]
  rw [det3_swap12 b₁ a₂ b₂]
  ring

private lemma pappus_basic :
    ∀ (a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃ : ℝ²),
      a₁ ≠ a₂ → a₁ ≠ a₃ → a₂ ≠ a₃ →
      b₁ ≠ b₂ → b₁ ≠ b₃ → b₂ ≠ b₃ →
      a₃ ∈ line[ℝ, a₁, a₂] → b₃ ∈ line[ℝ, b₁, b₂] →
      a₁ ∉ line[ℝ, b₁, b₂] → a₂ ∉ line[ℝ, b₁, b₂] → a₃ ∉ line[ℝ, b₁, b₂] →
      b₁ ∉ line[ℝ, a₁, a₂] → b₂ ∉ line[ℝ, a₁, a₂] → b₃ ∉ line[ℝ, a₁, a₂] →
      p₁₂ ∈ line[ℝ, a₁, b₂] → p₁₂ ∈ line[ℝ, a₂, b₁] →
      p₁₃ ∈ line[ℝ, a₁, b₃] → p₁₃ ∈ line[ℝ, a₃, b₁] →
      p₂₃ ∈ line[ℝ, a₂, b₃] → p₂₃ ∈ line[ℝ, a₃, b₂] →
      Collinear ℝ ({p₁₂, p₁₃, p₂₃} : Set ℝ²) := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
    ha₁₂ ha₁₃ ha₂₃ hb₁₂ _hb₁₃ _hb₂₃ ha₃_mem hb₃_mem
    _ha₁_not _ha₂_not _ha₃_not hb₁_not hb₂_not hb₃_not
    hp₁₂_1 hp₁₂_2 hp₁₃_1 hp₁₃_2 hp₂₃_1 hp₂₃_2
  obtain ⟨α, hα⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp ha₃_mem
  obtain ⟨β, hβ⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hb₃_mem
  have hHa₃ : H a₃ = add3 (smul3 (1 - α) (H a₁)) (smul3 α (H a₂)) := by
    rw [← hα, H_lineMap]
  have hHb₃ : H b₃ = add3 (smul3 (1 - β) (H b₁)) (smul3 β (H b₂)) := by
    rw [← hβ, H_lineMap]
  have hdet0 :
      det3 (cross3 (cross3 (H a₁) (H b₂)) (cross3 (H a₂) (H b₁)))
        (cross3 (cross3 (H a₁) (H b₃)) (cross3 (H a₃) (H b₁)))
        (cross3 (cross3 (H a₂) (H b₃)) (cross3 (H a₃) (H b₂))) = 0 := by
    rw [hHa₃, hHb₃]
    exact pappus_det3_eq_zero (H a₁) (H a₂) (H b₁) (H b₂) (1 - α) α (1 - β) β
  have hline13 : line[ℝ, a₁, a₃] = line[ℝ, a₁, a₂] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ a₁ a₂) ha₃_mem ha₁₃
  have hline23 : line[ℝ, a₂, a₃] = line[ℝ, a₁, a₂] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ a₁ a₂) ha₃_mem ha₂₃
  obtain ⟨hl₁₂_ne, hl₁₂_eq⟩ :=
    cross_join_eq_smul3_H ha₁₂ hb₁_not hb₂_not hp₁₂_1 hp₁₂_2
  obtain ⟨hl₁₃_ne, hl₁₃_eq⟩ :=
    cross_join_eq_smul3_H ha₁₃ (hline13 ▸ hb₁_not) (hline13 ▸ hb₃_not) hp₁₃_1 hp₁₃_2
  obtain ⟨hl₂₃_ne, hl₂₃_eq⟩ :=
    cross_join_eq_smul3_H ha₂₃ (hline23 ▸ hb₂_not) (hline23 ▸ hb₃_not) hp₂₃_1 hp₂₃_2
  rw [hl₁₂_eq, hl₁₃_eq, hl₂₃_eq, det3_smul3_three] at hdet0
  have hp_det0 : det3 (H p₁₂) (H p₁₃) (H p₂₃) = 0 :=
    (mul_eq_zero.mp hdet0).resolve_left (mul_ne_zero (mul_ne_zero hl₁₂_ne hl₁₃_ne) hl₂₃_ne)
  exact collinear_of_det3_H_eq_zero hp_det0

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R34.H1 := by
  refine ⟨pappus_basic, ?_⟩
  intro S L₁ L₂ hL₁ hL₂ _hne hdisj
    a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
    ha₁S ha₁L₁ ha₂S ha₂L₁ ha₃S ha₃L₁
    hb₁S hb₁L₂ hb₂S hb₂L₂ hb₃S hb₃L₂
    ha₁₂ ha₁₃ ha₂₃ hb₁₂ hb₁₃ hb₂₃
    hp₁₂_1 hp₁₂_2 hp₁₃_1 hp₁₃_2 hp₂₃_1 hp₂₃_2
  have eL₁ : line[ℝ, a₁, a₂] = L₁ :=
    OMA.R_Erdos101_erdos_101_R34.line_through hL₁ ha₁L₁ ha₂L₁ ha₁₂
  have eL₂ : line[ℝ, b₁, b₂] = L₂ :=
    OMA.R_Erdos101_erdos_101_R34.line_through hL₂ hb₁L₂ hb₂L₂ hb₁₂
  have not_in_L₂ : ∀ x ∈ S, x ∈ L₁ → x ∉ L₂ := fun x hxS hxL₁ hxL₂ =>
    Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨hxS, hxL₁⟩) (Finset.mem_filter.mpr ⟨hxS, hxL₂⟩)
  have not_in_L₁ : ∀ x ∈ S, x ∈ L₂ → x ∉ L₁ := fun x hxS hxL₂ hxL₁ =>
    Finset.disjoint_left.mp hdisj
      (Finset.mem_filter.mpr ⟨hxS, hxL₁⟩) (Finset.mem_filter.mpr ⟨hxS, hxL₂⟩)
  exact pappus_basic a₁ a₂ a₃ b₁ b₂ b₃ p₁₂ p₁₃ p₂₃
    ha₁₂ ha₁₃ ha₂₃ hb₁₂ hb₁₃ hb₂₃
    (eL₁ ▸ ha₃L₁) (eL₂ ▸ hb₃L₂)
    (eL₂ ▸ not_in_L₂ a₁ ha₁S ha₁L₁)
    (eL₂ ▸ not_in_L₂ a₂ ha₂S ha₂L₁)
    (eL₂ ▸ not_in_L₂ a₃ ha₃S ha₃L₁)
    (eL₁ ▸ not_in_L₁ b₁ hb₁S hb₁L₂)
    (eL₁ ▸ not_in_L₁ b₂ hb₂S hb₂L₂)
    (eL₁ ▸ not_in_L₁ b₃ hb₃S hb₃L₂)
    hp₁₂_1 hp₁₂_2 hp₁₃_1 hp₁₃_2 hp₂₃_1 hp₂₃_2
