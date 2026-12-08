import OMAStatements.S_mo_425498
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-425498
- discovered_by_model: spec_nt_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>diag=u=v,u+v=1;ivt=1;sq=8<16</ACT><OBS><OK=1><SOLVED=1>di
-/

open OMA.S_mo_425498

theorem OMA.solution : type_of% @OMA.S_mo_425498.main := by
  constructor
  · intro a b x y hx0 hx1 hy0 hy1
    by_cases hab_zero : a = 0 ∧ b = 0
    · rcases hab_zero with ⟨rfl, rfl⟩
      exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, Or.inl rfl, by ring⟩
    · by_cases hsame : (0 ≤ a ∧ 0 ≤ b) ∨ (a ≤ 0 ∧ b ≤ 0)
      · rcases hsame with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hab_pos : 0 < a + b := by
            rcases ha.eq_or_lt with rfl | ha'
            · rcases hb.eq_or_lt with rfl | hb'
              · exact absurd ⟨rfl, rfl⟩ hab_zero
              · linarith
            · linarith
          refine ⟨(a * x + b * y) / (a + b), (a * x + b * y) / (a + b), ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
          · exact div_nonneg (by nlinarith) hab_pos.le
          · rw [div_le_one hab_pos]; nlinarith
          · exact div_nonneg (by nlinarith) hab_pos.le
          · rw [div_le_one hab_pos]; nlinarith
          · field_simp [ne_of_gt hab_pos]
        · have hab_neg : a + b < 0 := by
            rcases ha.eq_or_lt with rfl | ha'
            · rcases hb.eq_or_lt with rfl | hb'
              · exact absurd ⟨rfl, rfl⟩ hab_zero
              · linarith
            · linarith
          have hpos : 0 < -(a + b) := by linarith
          refine ⟨(a * x + b * y) / (a + b), (a * x + b * y) / (a + b), ?_, ?_, ?_, ?_, Or.inl rfl, ?_⟩
          · rw [show (a * x + b * y) / (a + b) = (-(a * x + b * y)) / (-(a + b)) by field_simp [ne_of_lt hab_neg]]
            exact div_nonneg (by nlinarith) hpos.le
          · rw [show (a * x + b * y) / (a + b) = (-(a * x + b * y)) / (-(a + b)) by field_simp [ne_of_lt hab_neg]]
            rw [div_le_one hpos]; nlinarith
          · rw [show (a * x + b * y) / (a + b) = (-(a * x + b * y)) / (-(a + b)) by field_simp [ne_of_lt hab_neg]]
            exact div_nonneg (by nlinarith) hpos.le
          · rw [show (a * x + b * y) / (a + b) = (-(a * x + b * y)) / (-(a + b)) by field_simp [ne_of_lt hab_neg]]
            rw [div_le_one hpos]; nlinarith
          · field_simp [ne_of_lt hab_neg]
      · have hopp : (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
          by_cases ha : 0 ≤ a
          · have hb : b < 0 := by
              by_contra h
              exact hsame (Or.inl ⟨ha, le_of_not_gt h⟩)
            have ha' : 0 < a := by
              rcases ha.eq_or_lt with rfl | ha'
              · exact absurd (Or.inr ⟨le_rfl, hb.le⟩) hsame
              · exact ha'
            exact Or.inl ⟨ha', hb⟩
          · have ha' : a < 0 := lt_of_not_ge ha
            have hb : 0 < b := by
              by_contra h
              exact hsame (Or.inr ⟨ha'.le, le_of_not_gt h⟩)
            exact Or.inr ⟨ha', hb⟩
        rcases hopp with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · have hdiff : 0 < a - b := by linarith
          let u := (a * x + b * y - b) / (a - b)
          have hu0 : 0 ≤ u := div_nonneg (by nlinarith) hdiff.le
          have hu1 : u ≤ 1 := by
            dsimp [u]
            rw [div_le_one hdiff]
            nlinarith
          refine ⟨u, 1 - u, hu0, hu1, by linarith, by linarith, Or.inr (by ring), ?_⟩
          dsimp [u]
          field_simp [ne_of_gt hdiff]
          ring
        · have hdiff : 0 < b - a := by linarith
          let u := (b - a * x - b * y) / (b - a)
          have hu0 : 0 ≤ u := div_nonneg (by nlinarith) hdiff.le
          have hu1 : u ≤ 1 := by
            dsimp [u]
            rw [div_le_one hdiff]
            nlinarith
          refine ⟨u, 1 - u, hu0, hu1, by linarith, by linarith, Or.inr (by ring), ?_⟩
          dsimp [u]
          field_simp [ne_of_gt hdiff]
          ring
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
