import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1
import Mathlib

private lemma sum_range_pair (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2), f k =
      ∑ j ∈ Finset.range (m + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ m ih =>
    have h1 : 2 * (m + 1) + 2 = (2 * m + 2 + 1) + 1 := by omega
    have h2 : 2 * m + 2 = 2 * (m + 1) := by omega
    have h3 : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih, h2, h3,
      Finset.sum_range_succ (n := m + 1)]
    ring

theorem OMA.solution : OMA.R_LebesgueNagell_lebesgue_nagell_R1_H1_R1_H1_R1.H1 := by
  intro h p hp hodd a b hsum
  rcases hodd with ⟨m, rfl⟩
  have hm : 1 ≤ m := by
    have hp2 : 2 ≤ 2 * m + 1 := hp.two_le
    omega
  have hp1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
  rw [hp1,
    sum_range_pair
      (fun k => ((2 * m + 1).choose k : ℤ) * a ^ (2 * m + 1 - k) * b ^ k * 2 ^ (k / 2)) m]
    at hsum
  have hcongr :
      ∑ j ∈ Finset.range (m + 1),
        (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) *
            2 ^ ((2 * j) / 2) +
          ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m + 1 - (2 * j + 1)) *
            b ^ (2 * j + 1) * 2 ^ ((2 * j + 1) / 2)) =
      ∑ j ∈ Finset.range (m + 1),
        (((2 * m + 1).choose (2 * j) : ℤ) * a ^ (2 * m + 1 - 2 * j) * b ^ (2 * j) +
          ((2 * m + 1).choose (2 * j + 1) : ℤ) * a ^ (2 * m - 2 * j) * b ^ (2 * j + 1)) *
          2 ^ j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : (2 * j) / 2 = j := by omega
    have hj2 : (2 * j + 1) / 2 = j := by omega
    have hj3 : 2 * m + 1 - (2 * j + 1) = 2 * m - 2 * j := by omega
    rw [hj1, hj2, hj3, add_mul]
  rw [hcongr] at hsum
  exact h m hm hp a b hsum
