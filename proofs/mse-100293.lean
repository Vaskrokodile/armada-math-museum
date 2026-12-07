import OMAStatements.S_mse_100293
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_100293.main := by
  intro n hn
  refine ⟨?_, ?_⟩
  · intro x y
    dsimp only [OMA.S_mse_100293.inRectangle, OMA.S_mse_100293.inL]
    omega
  · intro x y
    refine ⟨(x / (3 * n), y / (2 * n)), ?_, ?_⟩
    · dsimp only [OMA.S_mse_100293.inRectangle]
      have h1 : 0 ≤ x - 3 * n * (x / (3 * n)) := by
        have := Int.emod_nonneg x (by omega : 3 * n ≠ 0)
        rw [Int.emod_def] at this
        exact this
      have h2 : x - 3 * n * (x / (3 * n)) < 3 * n := by
        have := Int.emod_lt_of_pos x (by omega : 0 < 3 * n)
        rw [Int.emod_def] at this
        exact this
      have h3 : 0 ≤ y - 2 * n * (y / (2 * n)) := by
        have := Int.emod_nonneg y (by omega : 2 * n ≠ 0)
        rw [Int.emod_def] at this
        exact this
      have h4 : y - 2 * n * (y / (2 * n)) < 2 * n := by
        have := Int.emod_lt_of_pos y (by omega : 0 < 2 * n)
        rw [Int.emod_def] at this
        exact this
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨q1, q2⟩ hq
      dsimp only [OMA.S_mse_100293.inRectangle] at hq
      rcases hq with ⟨h1, h2, h3, h4⟩
      have hq1 : q1 = x / (3 * n) := by
        have hx : x = (x - 3 * n * q1) + q1 * (3 * n) := by ring
        conv_rhs => rw [hx]
        rw [Int.add_mul_ediv_right _ _ (by omega : 3 * n ≠ 0), Int.ediv_eq_zero_of_lt h1 h2, zero_add]
      have hq2 : q2 = y / (2 * n) := by
        have hy : y = (y - 2 * n * q2) + q2 * (2 * n) := by ring
        conv_rhs => rw [hy]
        rw [Int.add_mul_ediv_right _ _ (by omega : 2 * n ≠ 0), Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      exact Prod.ext hq1 hq2
