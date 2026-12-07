import OMAStatements.S_mse_2076778
import Mathlib

private lemma solve_cell (x y cx cy i' j' : ℤ)
    (hx : cx + 2 * i' - j' = x) (hy : cy + i' + 2 * j' = y) :
    i' = (2 * (x - cx) + (y - cy)) / 5 ∧ j' = (2 * (y - cy) - (x - cx)) / 5 := by
  constructor <;> omega

private lemma place_eq (x y cx cy : ℤ)
    (hmod : (3 * (x - cx) + 4 * (y - cy)) % 5 = 0) :
    cx + 2 * ((2 * (x - cx) + (y - cy)) / 5) - (2 * (y - cy) - (x - cx)) / 5 = x ∧
    cy + (2 * (x - cx) + (y - cy)) / 5 + 2 * ((2 * (y - cy) - (x - cx)) / 5) = y := by
  constructor <;> omega

private lemma cell0 : OMA.S_mse_2076778.cell 0 = (0, 0) := by decide
private lemma cell1 : OMA.S_mse_2076778.cell 1 = (1, 0) := by decide
private lemma cell2 : OMA.S_mse_2076778.cell 2 = (2, 0) := by decide
private lemma cell3 : OMA.S_mse_2076778.cell 3 = (0, 1) := by decide
private lemma cell4 : OMA.S_mse_2076778.cell 4 = (1, 1) := by decide

private lemma fin5_cases (r : Fin 5) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  fin_cases r <;> simp

theorem OMA.solution : type_of% @OMA.S_mse_2076778.main := by
  intro x y
  have hcases : (3 * x + 4 * y) % 5 = 0 ∨ (3 * x + 4 * y) % 5 = 1 ∨
      (3 * x + 4 * y) % 5 = 2 ∨ (3 * x + 4 * y) % 5 = 3 ∨ (3 * x + 4 * y) % 5 = 4 := by
    omega
  rcases hcases with hk | hk | hk | hk | hk
  · refine ⟨(0, (2 * (x - 0) + (y - 0)) / 5, (2 * (y - 0) - (x - 0)) / 5), ?_, ?_⟩
    · simp only [OMA.S_mse_2076778.place, cell0, Prod.mk.injEq]
      exact place_eq x y 0 0 (by omega)
    · rintro ⟨r', i', j'⟩ hplace
      simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at hplace
      rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl
      · rw [cell0] at hplace; obtain ⟨hi, hj⟩ := solve_cell x y 0 0 i' j' hplace.1 hplace.2
        exact Prod.ext rfl (Prod.ext hi hj)
      · rw [cell1] at hplace; exfalso; omega
      · rw [cell2] at hplace; exfalso; omega
      · rw [cell3] at hplace; exfalso; omega
      · rw [cell4] at hplace; exfalso; omega
  · refine ⟨(2, (2 * (x - 2) + (y - 0)) / 5, (2 * (y - 0) - (x - 2)) / 5), ?_, ?_⟩
    · simp only [OMA.S_mse_2076778.place, cell2, Prod.mk.injEq]
      exact place_eq x y 2 0 (by omega)
    · rintro ⟨r', i', j'⟩ hplace
      simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at hplace
      rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl
      · rw [cell0] at hplace; exfalso; omega
      · rw [cell1] at hplace; exfalso; omega
      · rw [cell2] at hplace; obtain ⟨hi, hj⟩ := solve_cell x y 2 0 i' j' hplace.1 hplace.2
        exact Prod.ext rfl (Prod.ext hi hj)
      · rw [cell3] at hplace; exfalso; omega
      · rw [cell4] at hplace; exfalso; omega
  · refine ⟨(4, (2 * (x - 1) + (y - 1)) / 5, (2 * (y - 1) - (x - 1)) / 5), ?_, ?_⟩
    · simp only [OMA.S_mse_2076778.place, cell4, Prod.mk.injEq]
      exact place_eq x y 1 1 (by omega)
    · rintro ⟨r', i', j'⟩ hplace
      simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at hplace
      rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl
      · rw [cell0] at hplace; exfalso; omega
      · rw [cell1] at hplace; exfalso; omega
      · rw [cell2] at hplace; exfalso; omega
      · rw [cell3] at hplace; exfalso; omega
      · rw [cell4] at hplace; obtain ⟨hi, hj⟩ := solve_cell x y 1 1 i' j' hplace.1 hplace.2
        exact Prod.ext rfl (Prod.ext hi hj)
  · refine ⟨(1, (2 * (x - 1) + (y - 0)) / 5, (2 * (y - 0) - (x - 1)) / 5), ?_, ?_⟩
    · simp only [OMA.S_mse_2076778.place, cell1, Prod.mk.injEq]
      exact place_eq x y 1 0 (by omega)
    · rintro ⟨r', i', j'⟩ hplace
      simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at hplace
      rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl
      · rw [cell0] at hplace; exfalso; omega
      · rw [cell1] at hplace; obtain ⟨hi, hj⟩ := solve_cell x y 1 0 i' j' hplace.1 hplace.2
        exact Prod.ext rfl (Prod.ext hi hj)
      · rw [cell2] at hplace; exfalso; omega
      · rw [cell3] at hplace; exfalso; omega
      · rw [cell4] at hplace; exfalso; omega
  · refine ⟨(3, (2 * (x - 0) + (y - 1)) / 5, (2 * (y - 1) - (x - 0)) / 5), ?_, ?_⟩
    · simp only [OMA.S_mse_2076778.place, cell3, Prod.mk.injEq]
      exact place_eq x y 0 1 (by omega)
    · rintro ⟨r', i', j'⟩ hplace
      simp only [OMA.S_mse_2076778.place, Prod.mk.injEq] at hplace
      rcases fin5_cases r' with rfl | rfl | rfl | rfl | rfl
      · rw [cell0] at hplace; exfalso; omega
      · rw [cell1] at hplace; exfalso; omega
      · rw [cell2] at hplace; exfalso; omega
      · rw [cell3] at hplace; obtain ⟨hi, hj⟩ := solve_cell x y 0 1 i' j' hplace.1 hplace.2
        exact Prod.ext rfl (Prod.ext hi hj)
      · rw [cell4] at hplace; exfalso; omega
