import OMAStatements.S_mse_4782732
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_grp_25m): <ACT><TOOL=SEARCH_SLICE>lo=7;hi=799</ACT></ACT></ACT>9</ACT><EOS>

open OMA.S_mse_4782732

theorem OMA.solution : type_of% @OMA.S_mse_4782732.main := by
  intro n hlo hhi hn
  have hp2 : Nat.Prime 2 := by norm_num
  have hp3 : Nat.Prime 3 := by norm_num
  have hp5 : Nat.Prime 5 := by norm_num
  have hp7 : Nat.Prime 7 := by norm_num
  have hp11 : Nat.Prime 11 := by norm_num
  have hp13 : Nat.Prime 13 := by norm_num
  have hp17 : Nat.Prime 17 := by norm_num
  have hp19 : Nat.Prime 19 := by norm_num
  have hp23 : Nat.Prime 23 := by norm_num
  have hp29 : Nat.Prime 29 := by norm_num
  have hp31 : Nat.Prime 31 := by norm_num
  have hp37 : Nat.Prime 37 := by norm_num
  have hp41 : Nat.Prime 41 := by norm_num
  have hp43 : Nat.Prime 43 := by norm_num
  have hp47 : Nat.Prime 47 := by norm_num
  have hp53 : Nat.Prime 53 := by norm_num
  have hp59 : Nat.Prime 59 := by norm_num
  have hp61 : Nat.Prime 61 := by norm_num
  have hp67 : Nat.Prime 67 := by norm_num
  have hp71 : Nat.Prime 71 := by norm_num
  have hp73 : Nat.Prime 73 := by norm_num
  have hp79 : Nat.Prime 79 := by norm_num
  have hp83 : Nat.Prime 83 := by norm_num
  have hp89 : Nat.Prime 89 := by norm_num
  have hcases :
      n = 7 ∨ n = 9 ∨ n = 11 ∨ n = 13 ∨ n = 15 ∨ n = 17 ∨ n = 19 ∨ n = 21 ∨
      n = 23 ∨ n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨ n = 33 ∨ n = 35 ∨ n = 37 ∨
      n = 39 ∨ n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨ n = 49 ∨ n = 51 ∨ n = 53 ∨
      n = 55 ∨ n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 ∨ n = 65 ∨ n = 67 ∨ n = 69 ∨
      n = 71 ∨ n = 73 ∨ n = 75 ∨ n = 77 ∨ n = 79 ∨ n = 81 ∨ n = 83 ∨ n = 85 ∨
      n = 87 ∨ n = 89 ∨ n = 91 ∨ n = 93 ∨ n = 95 ∨ n = 97 ∨ n = 99 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 2, hp2, hp2, rfl⟩
  · exact ⟨3, 3, hp3, hp3, rfl⟩
  · exact ⟨3, 5, hp3, hp5, rfl⟩
  · exact ⟨3, 7, hp3, hp7, rfl⟩
  · exact ⟨5, 7, hp5, hp7, rfl⟩
  · exact ⟨3, 11, hp3, hp11, rfl⟩
  · exact ⟨3, 13, hp3, hp13, rfl⟩
  · exact ⟨5, 13, hp5, hp13, rfl⟩
  · exact ⟨3, 17, hp3, hp17, rfl⟩
  · exact ⟨3, 19, hp3, hp19, rfl⟩
  · exact ⟨5, 19, hp5, hp19, rfl⟩
  · exact ⟨3, 23, hp3, hp23, rfl⟩
  · exact ⟨5, 23, hp5, hp23, rfl⟩
  · exact ⟨7, 23, hp7, hp23, rfl⟩
  · exact ⟨3, 29, hp3, hp29, rfl⟩
  · exact ⟨3, 31, hp3, hp31, rfl⟩
  · exact ⟨5, 31, hp5, hp31, rfl⟩
  · exact ⟨7, 31, hp7, hp31, rfl⟩
  · exact ⟨3, 37, hp3, hp37, rfl⟩
  · exact ⟨5, 37, hp5, hp37, rfl⟩
  · exact ⟨3, 41, hp3, hp41, rfl⟩
  · exact ⟨3, 43, hp3, hp43, rfl⟩
  · exact ⟨5, 43, hp5, hp43, rfl⟩
  · exact ⟨3, 47, hp3, hp47, rfl⟩
  · exact ⟨5, 47, hp5, hp47, rfl⟩
  · exact ⟨7, 47, hp7, hp47, rfl⟩
  · exact ⟨3, 53, hp3, hp53, rfl⟩
  · exact ⟨5, 53, hp5, hp53, rfl⟩
  · exact ⟨7, 53, hp7, hp53, rfl⟩
  · exact ⟨3, 59, hp3, hp59, rfl⟩
  · exact ⟨3, 61, hp3, hp61, rfl⟩
  · exact ⟨5, 61, hp5, hp61, rfl⟩
  · exact ⟨7, 61, hp7, hp61, rfl⟩
  · exact ⟨3, 67, hp3, hp67, rfl⟩
  · exact ⟨5, 67, hp5, hp67, rfl⟩
  · exact ⟨3, 71, hp3, hp71, rfl⟩
  · exact ⟨3, 73, hp3, hp73, rfl⟩
  · exact ⟨5, 73, hp5, hp73, rfl⟩
  · exact ⟨7, 73, hp7, hp73, rfl⟩
  · exact ⟨3, 79, hp3, hp79, rfl⟩
  · exact ⟨5, 79, hp5, hp79, rfl⟩
  · exact ⟨3, 83, hp3, hp83, rfl⟩
  · exact ⟨5, 83, hp5, hp83, rfl⟩
  · exact ⟨7, 83, hp7, hp83, rfl⟩
  · exact ⟨3, 89, hp3, hp89, rfl⟩
  · exact ⟨5, 89, hp5, hp89, rfl⟩
  · exact ⟨7, 89, hp7, hp89, rfl⟩
