import OMAReductions.R_oeis_a351221_R1
import Mathlib

-- Step oeis-a351221.R1.H1: explicit witnesses (m, x, y, z) for every 0 <= n <= 300.

private theorem chunk_0_24 :
    ∀ n : ℕ, 0 ≤ n → n ≤ 24 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 0, 0, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 2, by norm_num, by norm_num⟩
  · exact ⟨38, 42, 1935, 91337, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 0, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 2, by norm_num, by norm_num⟩
  · exact ⟨18, 25, 335, 13944, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 11, 98, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 4, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 12, by norm_num, by norm_num⟩
  · exact ⟨8, 8, 15, 2231, by norm_num, by norm_num⟩
  · exact ⟨30, 26, 2399, 34545, by norm_num, by norm_num⟩
  · exact ⟨14, 0, 447, 8737, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 38, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 4, by norm_num, by norm_num⟩

private theorem chunk_25_49 :
    ∀ n : ℕ, 25 ≤ n → n ≤ 49 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 0, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 0, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 1, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 31, 305, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 5, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 31, 337, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 6, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 6, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 13, 103, by norm_num, by norm_num⟩
  · exact ⟨8, 0, 39, 3229, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 8, 159, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 17, 147, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 6, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 6, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 7, 51, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 7, 51, by norm_num, by norm_num⟩
  · exact ⟨13, 22, 487, 1675, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 7, by norm_num, by norm_num⟩

private theorem chunk_50_74 :
    ∀ n : ℕ, 50 ≤ n → n ≤ 74 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 1, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 15, 9, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15, 12, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 55, 251, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 7, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15, 20, by norm_num, by norm_num⟩
  · exact ⟨9, 8, 310, 1354, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 15, 23, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 15, 23, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 6, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 8, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 1, 221, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 5, 224, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 31, 148, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 3, by norm_num, by norm_num⟩

private theorem chunk_75_99 :
    ∀ n : ℕ, 75 ≤ n → n ≤ 99 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨2, 4, 7, 19, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 7, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 61, 988, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 15, 41, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 9, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 9, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 9, by norm_num, by norm_num⟩
  · exact ⟨11, 21, 83, 7904, by norm_num, by norm_num⟩
  · exact ⟨9, 1, 320, 3522, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 74, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 37, 113, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 9, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 1, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 13, 256, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 25, 230, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 2, by norm_num, by norm_num⟩
  · exact ⟨26, 21, 2711, 98212, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 5, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 7, 77, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 7, 77, by norm_num, by norm_num⟩

private theorem chunk_100_124 :
    ∀ n : ℕ, 100 ≤ n → n ≤ 124 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 2, 3, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 10, by norm_num, by norm_num⟩
  · exact ⟨18, 31, 931, 42530, by norm_num, by norm_num⟩
  · exact ⟨8, 16, 39, 3229, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 40, 112, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 17, 269, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 10, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 10, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 7, 51, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 11, 282, by norm_num, by norm_num⟩
  · exact ⟨11, 11, 215, 13664, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 7, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 35, 192, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 5, by norm_num, by norm_num⟩
  · exact ⟨5, 11, 35, 117, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 15, 9, by norm_num, by norm_num⟩
  · exact ⟨8, 11, 171, 4942, by norm_num, by norm_num⟩
  · exact ⟨4, 8, 55, 251, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 11, by norm_num, by norm_num⟩
  · exact ⟨10, 18, 63, 9473, by norm_num, by norm_num⟩

private theorem chunk_125_149 :
    ∀ n : ℕ, 125 ≤ n → n ≤ 149 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 5, 0, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 1, 105, 943, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 2, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 5, 224, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 3, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 3, by norm_num, by norm_num⟩
  · exact ⟨7, 11, 76, 3745, by norm_num, by norm_num⟩
  · exact ⟨9, 12, 71, 8398, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 4, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15, 76, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 12, by norm_num, by norm_num⟩
  · exact ⟨11, 19, 313, 13517, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 11, by norm_num, by norm_num⟩

private theorem chunk_150_174 :
    ∀ n : ℕ, 150 ≤ n → n ≤ 174 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 5, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 12, by norm_num, by norm_num⟩
  · exact ⟨7, 13, 222, 1533, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 8, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 38, 234, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 29, 300, by norm_num, by norm_num⟩
  · exact ⟨5, 4, 117, 929, by norm_num, by norm_num⟩
  · exact ⟨9, 12, 371, 5518, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 191, 705, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 6, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 6, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 102, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 10, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 10, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 49, 58, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 5, 63, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 38, 260, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 13, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 13, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 12, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 100, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 7, by norm_num, by norm_num⟩

private theorem chunk_175_199 :
    ∀ n : ℕ, 175 ≤ n → n ≤ 199 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 1, 5, 7, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 3, 106, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 13, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 35, 296, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 35, 296, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 43, 229, by norm_num, by norm_num⟩
  · exact ⟨13, 14, 621, 25129, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 47, 172, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 47, 172, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 11, by norm_num, by norm_num⟩
  · exact ⟨6, 14, 71, 915, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 19, 112, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 10, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 11, by norm_num, by norm_num⟩
  · exact ⟨5, 7, 30, 1699, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 67, 2966, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 14, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, 108, by norm_num, by norm_num⟩

private theorem chunk_200_224 :
    ∀ n : ℕ, 200 ≤ n → n ≤ 224 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨2, 4, 15, 73, by norm_num, by norm_num⟩
  · exact ⟨11, 14, 46, 18667, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 20, 147, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 47, 210, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 9, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 9, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 12, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 83, 3018, by norm_num, by norm_num⟩
  · exact ⟨8, 8, 311, 4997, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 11, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 7, 115, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 5, 5, by norm_num, by norm_num⟩
  · exact ⟨4, 0, 71, 723, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 0, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 1, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, 1, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 23, 43, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 2, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, 2, by norm_num, by norm_num⟩
  · exact ⟨5, 0, 149, 401, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 14, by norm_num, by norm_num⟩

private theorem chunk_225_249 :
    ∀ n : ℕ, 225 ≤ n → n ≤ 249 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨1, 0, 0, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 10, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 2, 222, by norm_num, by norm_num⟩
  · exact ⟨17, 1, 1089, 65270, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 5, 225, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 12, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 199, 4446, by norm_num, by norm_num⟩
  · exact ⟨6, 14, 143, 777, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 5, 7, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 37, 77, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 19, 410, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 5, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, 5, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 35, 296, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 79, 3145, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 38, 78, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 11, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 11, by norm_num, by norm_num⟩
  · exact ⟨3, 0, 26, 404, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 11, by norm_num, by norm_num⟩

private theorem chunk_250_274 :
    ∀ n : ℕ, 250 ≤ n → n ≤ 274 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨9, 7, 508, 1283, by norm_num, by norm_num⟩
  · exact ⟨12, 5, 107, 27354, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 15, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 15, by norm_num, by norm_num⟩
  · exact ⟨13, 29, 561, 21322, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 7, 109, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 16, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 16, by norm_num, by norm_num⟩
  · exact ⟨15, 1, 257, 54159, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 4, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, 14, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 53, 195, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15, 116, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 16, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 7, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, 7, by norm_num, by norm_num⟩
  · exact ⟨4, 2, 103, 29, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, 14, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 12, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 12, by norm_num, by norm_num⟩
  · exact ⟨22, 25, 819, 173010, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 4, 12, by norm_num, by norm_num⟩
  · exact ⟨7, 7, 208, 4796, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 15, 119, by norm_num, by norm_num⟩

private theorem chunk_275_300 :
    ∀ n : ℕ, 275 ≤ n → n ≤ 300 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  intro n hlo hhi
  interval_cases n
  · exact ⟨2, 2, 15, 119, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 7, 115, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 44, 318, by norm_num, by norm_num⟩
  · exact ⟨2, 0, 23, 75, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 23, 75, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 6, 8, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, 8, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 46, 329, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 3, 16, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, 16, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 43, 103, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 29, 429, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, 14, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 59, 62, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 0, 17, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 1, 17, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 1, 17, by norm_num, by norm_num⟩
  · exact ⟨9, 17, 203, 11076, by norm_num, by norm_num⟩
  · exact ⟨2, 1, 15, 124, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 5, 13, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, 13, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 6, 4, by norm_num, by norm_num⟩
  · exact ⟨1, 0, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, 17, by norm_num, by norm_num⟩
  · exact ⟨7, 14, 199, 4446, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 43, 373, by norm_num, by norm_num⟩

theorem OMA.solution : OMA.R_oeis_a351221_R1.H1 := by
  intro n hn
  by_cases h0 : n ≤ 24
  · exact chunk_0_24 n (by omega) h0
  by_cases h1 : n ≤ 49
  · exact chunk_25_49 n (by omega) h1
  by_cases h2 : n ≤ 74
  · exact chunk_50_74 n (by omega) h2
  by_cases h3 : n ≤ 99
  · exact chunk_75_99 n (by omega) h3
  by_cases h4 : n ≤ 124
  · exact chunk_100_124 n (by omega) h4
  by_cases h5 : n ≤ 149
  · exact chunk_125_149 n (by omega) h5
  by_cases h6 : n ≤ 174
  · exact chunk_150_174 n (by omega) h6
  by_cases h7 : n ≤ 199
  · exact chunk_175_199 n (by omega) h7
  by_cases h8 : n ≤ 224
  · exact chunk_200_224 n (by omega) h8
  by_cases h9 : n ≤ 249
  · exact chunk_225_249 n (by omega) h9
  by_cases h10 : n ≤ 274
  · exact chunk_250_274 n (by omega) h10
  · exact chunk_275_300 n (by omega) hn
