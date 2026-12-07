import OMAStatements.S_oeis_a081278
import Mathlib

private lemma four_dvd_term (k : ℕ) : 4 ∣ 2 ^ k * (k + 1) * (k + 4) := by
  rcases k with _ | _ | k
  · decide
  · decide
  · refine ⟨2 ^ k * (k + 3) * (k + 6), ?_⟩
    rw [pow_succ, pow_succ]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a081278.main := by
  intro n
  have ha : 4 * OMA.S_oeis_a081278.a n =
      ∑ k ∈ Finset.range (n + 1), n.choose k * (2 ^ k * (k + 1) * (k + 4)) := by
    dsimp only [OMA.S_oeis_a081278.a]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, mul_comm 4 (n.choose k), mul_assoc, Nat.mul_div_cancel' (four_dvd_term k)]
  have hcast : (4 * OMA.S_oeis_a081278.a n : ℤ) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (2 : ℤ) ^ k * ((k : ℤ) + 1) * ((k : ℤ) + 4) := by
    have h := congrArg (Nat.cast (R := ℤ)) ha
    push_cast at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Evaluate sum_{k} C(n,k) 2^k * ((k+1)(k+4)) using k(k-1) + 6k + 4
  have h0 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (2 : ℤ) ^ k = (3 : ℤ) ^ n := by
    have h := add_pow (2 : ℤ) 1 n
    norm_num at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h1 : ∑ k ∈ Finset.range (n + 1), (k : ℤ) * (n.choose k : ℤ) * (2 : ℤ) ^ k =
      2 * (n : ℤ) * (3 : ℤ) ^ (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hs : ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℕ) : ℤ) * ((m + 1).choose (k + 1) : ℤ) * (2 : ℤ) ^ (k + 1) =
          2 * ((m + 1 : ℕ) : ℤ) * ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (2 : ℤ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hch := Nat.succ_mul_choose_eq m k
        have hchz := congrArg (Nat.cast (R := ℤ)) hch
        push_cast at hchz
        rw [pow_succ]
        nlinarith
      have h0m : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (2 : ℤ) ^ k = (3 : ℤ) ^ m := by
        have h := add_pow (2 : ℤ) 1 m
        norm_num at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hs, h0m]
      push_cast
      simp only [Nat.succ_sub_one]
      ring
  have h2 : ∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((k : ℤ) - 1) * (n.choose k : ℤ) * (2 : ℤ) ^ k =
      4 * (n : ℤ) * ((n : ℤ) - 1) * (3 : ℤ) ^ (n - 2) := by
    rcases n with _ | _ | m
    · simp
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Nat.cast_one, sub_self, mul_zero, add_zero]
      have hs : ∑ k ∈ Finset.range (m + 1),
          ((k + 2 : ℕ) : ℤ) * (((k + 2 : ℕ) : ℤ) - 1) * ((m + 2).choose (k + 2) : ℤ) * (2 : ℤ) ^ (k + 2) =
          4 * ((m + 2 : ℕ) : ℤ) * (((m + 2 : ℕ) : ℤ) - 1) *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (2 : ℤ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have c1 := Nat.succ_mul_choose_eq (m + 1) (k + 1)
        have c2 := Nat.succ_mul_choose_eq m k
        have c1z := congrArg (Nat.cast (R := ℤ)) c1
        have c2z := congrArg (Nat.cast (R := ℤ)) c2
        push_cast at c1z c2z
        rw [pow_succ, pow_succ]
        nlinarith
      have h0m : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (2 : ℤ) ^ k = (3 : ℤ) ^ m := by
        have h := add_pow (2 : ℤ) 1 m
        norm_num at h
        rw [← h]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hs, h0m, show m + 1 + 1 - 2 = m by omega]
      push_cast
      ring
  have hpoly : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (2 : ℤ) ^ k * ((k : ℤ) + 1) * ((k : ℤ) + 4) =
      (∑ k ∈ Finset.range (n + 1), (k : ℤ) * ((k : ℤ) - 1) * (n.choose k : ℤ) * (2 : ℤ) ^ k) +
      6 * (∑ k ∈ Finset.range (n + 1), (k : ℤ) * (n.choose k : ℤ) * (2 : ℤ) ^ k) +
      4 * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (2 : ℤ) ^ k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h4z : 4 * (9 * (OMA.S_oeis_a081278.a n : ℤ)) = 4 * ((((n : ℤ) ^ 2 + 8 * n + 9)) * (3 : ℤ) ^ n) := by
    rw [show 4 * (9 * (OMA.S_oeis_a081278.a n : ℤ)) = 9 * (4 * (OMA.S_oeis_a081278.a n : ℤ)) by ring]
    rw [hcast, hpoly, h0, h1, h2]
    rcases n with _ | _ | m
    · norm_num
    · norm_num
    · have hp1 : (3 : ℤ) ^ (m + 2) = 9 * (3 : ℤ) ^ m := by rw [pow_add]; ring
      have hp2 : (3 : ℤ) ^ (m + 2 - 1) = 3 * (3 : ℤ) ^ m := by
        rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
      have hp3 : (3 : ℤ) ^ (m + 2 - 2) = (3 : ℤ) ^ m := by simp
      rw [hp1, hp2, hp3]
      push_cast
      ring
  have h9z : 9 * (OMA.S_oeis_a081278.a n : ℤ) = ((n : ℤ) ^ 2 + 8 * n + 9) * (3 : ℤ) ^ n := by linarith
  exact Nat.cast_injective (R := ℤ) (by push_cast; exact h9z)
