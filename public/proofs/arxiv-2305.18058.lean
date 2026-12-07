import OMAStatements.S_arxiv_2305_18058
import Mathlib

namespace OMA.Arxiv230518058Proof

open OMA.S_arxiv_2305_18058

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases m with _ | m
    · rfl
    · rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_mul_choose (n : ℕ) :
    ∑ t ∈ Finset.range (n + 2), t * (n + 1).choose t = (n + 1) * 2 ^ n := by
  rw [Finset.sum_range_succ', zero_mul, add_zero]
  calc
    ∑ t ∈ Finset.range (n + 1), (t + 1) * (n + 1).choose (t + 1)
      = ∑ t ∈ Finset.range (n + 1), (n + 1) * n.choose t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [mul_comm, ← Nat.add_one_mul_choose_eq]
    _ = (n + 1) * ∑ t ∈ Finset.range (n + 1), n.choose t := by rw [Finset.mul_sum]
    _ = (n + 1) * 2 ^ n := by rw [Nat.sum_range_choose]

private lemma sum_mul_pred_mul_choose (n : ℕ) :
    ∑ t ∈ Finset.range (n + 3), t * (t - 1) * (n + 2).choose t =
      (n + 2) * (n + 1) * 2 ^ n := by
  rw [Finset.sum_range_succ', zero_mul, zero_mul, add_zero]
  rw [Finset.sum_range_succ', Nat.sub_self, mul_zero, zero_mul, add_zero]
  calc
    ∑ j ∈ Finset.range (n + 1), (j + 2) * (j + 2 - 1) * (n + 2).choose (j + 2)
      = ∑ j ∈ Finset.range (n + 1), (n + 2) * (n + 1) * n.choose j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show j + 2 - 1 = j + 1 by omega]
        have h1 : (n + 2).choose (j + 2) * (j + 2) = (n + 2) * (n + 1).choose (j + 1) :=
          (Nat.add_one_mul_choose_eq (n + 1) (j + 1)).symm
        have h2 : (n + 1).choose (j + 1) * (j + 1) = (n + 1) * n.choose j :=
          (Nat.add_one_mul_choose_eq n j).symm
        nlinarith
    _ = (n + 2) * (n + 1) * ∑ j ∈ Finset.range (n + 1), n.choose j := by rw [Finset.mul_sum]
    _ = (n + 2) * (n + 1) * 2 ^ n := by rw [Nat.sum_range_choose]

end OMA.Arxiv230518058Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2305_18058.main := by
  intro g hg
  have hg1 : 1 ≤ g := hg
  let f : ℕ → ℤ := fun t => ((g : ℤ) + 1 - t) * ((g : ℤ) - t) * ((2 * g + 1).choose t : ℤ)
  have hf_symm : ∀ j < g, f (2 * g + 1 - j) = f j := by
    intro j hj
    dsimp [f]
    have hjle : j ≤ 2 * g + 1 := by omega
    rw [Nat.choose_symm hjle]
    push_cast [Nat.cast_sub hjle]
    ring
  have hf_g : f g = 0 := by dsimp [f]; ring
  have hf_g1 : f (g + 1) = 0 := by dsimp [f]; push_cast; ring
  have hfull : ∑ t ∈ Finset.range (2 * g + 2), f t = 2 * ∑ t ∈ Finset.range g, f t := by
    have hsplit : 2 * g + 2 = g + (2 + g) := by omega
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
    have hmid : ∑ u ∈ Finset.range 2, f (g + u) = 0 := by
      simp [Finset.sum_range_succ, hf_g, hf_g1]
    have htail : ∑ v ∈ Finset.range g, f (g + (2 + v)) = ∑ j ∈ Finset.range g, f j := by
      rw [← Finset.sum_range_reflect (fun v => f (g + (2 + v))) g]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjg : j < g := Finset.mem_range.mp hj
      have hidx : g + (2 + (g - 1 - j)) = 2 * g + 1 - j := by omega
      rw [hidx, hf_symm j hjg]
    rw [hmid, zero_add, htail, two_mul]
  have hS_eq : 2 * (∑ t ∈ Finset.range g, ((g + 1 - t).choose 2 * (2 * g + 1).choose t : ℤ)) =
      ∑ t ∈ Finset.range g, f t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htg : t < g := Finset.mem_range.mp ht
    have h2 : (2 * (g + 1 - t).choose 2 : ℤ) = ((g : ℤ) + 1 - t) * ((g : ℤ) - t) := by
      have hm := OMA.Arxiv230518058Proof.two_mul_choose_two (g + 1 - t)
      have hmZ : (2 * (g + 1 - t).choose 2 : ℤ) = ((g + 1 - t : ℕ) : ℤ) * ((g + 1 - t - 1 : ℕ) : ℤ) := by
        exact_mod_cast hm
      rw [hmZ, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    dsimp [f]
    linear_combination ((2 * g + 1).choose t : ℤ) * h2
  have hpoly : ∑ t ∈ Finset.range (2 * g + 2), f t =
      (g : ℤ) * (g + 1) * (∑ t ∈ Finset.range (2 * g + 2), ((2 * g + 1).choose t : ℤ)) -
      2 * (g : ℤ) * (∑ t ∈ Finset.range (2 * g + 2), (t : ℤ) * ((2 * g + 1).choose t : ℤ)) +
      (∑ t ∈ Finset.range (2 * g + 2), (t : ℤ) * ((t : ℤ) - 1) * ((2 * g + 1).choose t : ℤ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp [f]
    ring
  have h0 : ∑ t ∈ Finset.range (2 * g + 2), ((2 * g + 1).choose t : ℤ) = (2 : ℤ) ^ (2 * g + 1) := by
    exact_mod_cast Nat.sum_range_choose (2 * g + 1)
  have h1 : ∑ t ∈ Finset.range (2 * g + 2), (t : ℤ) * ((2 * g + 1).choose t : ℤ) =
      (2 * (g : ℤ) + 1) * (2 : ℤ) ^ (2 * g) := by
    exact_mod_cast OMA.Arxiv230518058Proof.sum_mul_choose (2 * g)
  have h2 : ∑ t ∈ Finset.range (2 * g + 2), (t : ℤ) * ((t : ℤ) - 1) * ((2 * g + 1).choose t : ℤ) =
      (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 : ℤ) ^ (2 * g - 1) := by
    have hsum := OMA.Arxiv230518058Proof.sum_mul_pred_mul_choose (2 * g - 1)
    have heq1 : 2 * g - 1 + 3 = 2 * g + 2 := by omega
    have heq2 : 2 * g - 1 + 2 = 2 * g + 1 := by omega
    have heq3 : 2 * g - 1 + 1 = 2 * g := by omega
    rw [heq1, heq2, heq3] at hsum
    have hsumZ : ∑ t ∈ Finset.range (2 * g + 2), ((t * (t - 1) * (2 * g + 1).choose t : ℕ) : ℤ) =
        (((2 * g + 1) * (2 * g) * 2 ^ (2 * g - 1) : ℕ) : ℤ) := by exact_mod_cast hsum
    convert hsumZ using 1
    · refine Finset.sum_congr rfl fun t _ => ?_
      rcases t with _ | t
      · simp
      · rw [Nat.add_sub_cancel]; push_cast; ring
    · push_cast; ring
  rw [h0, h1, h2] at hpoly
  have hp1 : (2 : ℤ) ^ (2 * g + 1) = 4 * (2 : ℤ) ^ (2 * g - 1) := by
    conv_lhs => rw [show 2 * g + 1 = (2 * g - 1) + 2 by omega, pow_add]
    ring
  have hp2 : (2 : ℤ) ^ (2 * g) = 2 * (2 : ℤ) ^ (2 * g - 1) := by
    conv_lhs => rw [show 2 * g = (2 * g - 1) + 1 by omega, pow_succ]
    ring
  have hcalc : ∑ t ∈ Finset.range (2 * g + 2), f t = 4 * ((g : ℤ) * (4 : ℤ) ^ (g - 1)) := by
    rw [hpoly, hp1, hp2]
    have h4g : (4 : ℤ) ^ g = 4 * (4 : ℤ) ^ (g - 1) := by
      conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ]
      ring
    have heval : (g : ℤ) * (g + 1) * (4 * (2 : ℤ) ^ (2 * g - 1)) -
        2 * (g : ℤ) * ((2 * (g : ℤ) + 1) * (2 * (2 : ℤ) ^ (2 * g - 1))) +
        (2 * (g : ℤ) + 1) * (2 * (g : ℤ)) * (2 : ℤ) ^ (2 * g - 1) =
        (g : ℤ) * (2 * (2 : ℤ) ^ (2 * g - 1)) := by ring
    rw [heval]
    have : 2 * (2 : ℤ) ^ (2 * g - 1) = (2 : ℤ) ^ (2 * g) := by rw [hp2]
    rw [this]
    have : (2 : ℤ) ^ (2 * g) = (4 : ℤ) ^ g := by
      rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [this, h4g]
    ring
  have hZ : (∑ t ∈ Finset.range g, ((g + 1 - t).choose 2 * (2 * g + 1).choose t : ℤ)) =
      (g : ℤ) * (4 : ℤ) ^ (g - 1) := by
    linarith
  exact_mod_cast hZ
