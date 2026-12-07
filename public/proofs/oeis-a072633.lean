import OMAStatements.S_oeis_a072633

open Finset

namespace ProofA072633

lemma exp_quadratic_cubic (x : ℝ) (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + |x| ^ 3 := by
  by_cases h : x ≤ 0
  · let y : ℝ := -x
    have hy : 0 ≤ y := by dsimp [y]; linarith
    have he := Real.quadratic_le_exp_of_nonneg hy
    have hp : 0 < Real.exp y := Real.exp_pos y
    have hb : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    have hmul : 0 ≤ (Real.exp y - (1 + y + y ^ 2 / 2)) * (1 - y + y ^ 2 / 2) :=
      mul_nonneg (sub_nonneg.mpr he) hb
    have hinv : (Real.exp y)⁻¹ ≤ 1 - y + y ^ 2 / 2 := by
      rw [← one_div, div_le_iff₀ hp]
      nlinarith [sq_nonneg (y ^ 2)]
    have habs : 0 ≤ |x| ^ 3 := by positivity
    have hexp : Real.exp x = (Real.exp y)⁻¹ := by
      rw [show x = -y by dsimp [y]; ring, Real.exp_neg]
    rw [hexp]
    dsimp [y] at hinv
    nlinarith
  · have hx0 : 0 ≤ x := by linarith
    have hx1 : x ≤ 1 := by linarith
    have hbound := Real.exp_bound' hx0 hx1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ] at hbound
    rw [abs_of_nonneg hx0]
    nlinarith [mul_nonneg (sq_nonneg x) hx0]

lemma log_one_sub_cubic (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.log (1 - x) ≤ -x - x ^ 2 / 2 - x ^ 3 / 3 := by
  have habs : |x| < 1 := by simpa [abs_of_nonneg hx0] using hx1
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one habs
  have hl := hs.summable.sum_le_tsum (Finset.range 3) (fun _ _ => by positivity)
  rw [hs.tsum_eq] at hl
  norm_num [Finset.sum_range_succ] at hl
  linarith

lemma inf_ne_of_not_mem {S : Set ℕ} {m : ℕ} (hm : 0 < m) (hfail : m ∉ S) :
    sInf S ≠ m := by
  intro h
  have hs : S.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at h
    omega
  have hmem : sInf S ∈ S := Nat.sInf_mem hs
  rw [h] at hmem
  exact hfail hmem

lemma exp_quadratic_remainder {x v U V E R : ℝ} (hx : x ≤ 1 / 2)
    (hU : |x| ≤ U) (hV : |v| ≤ V) (hE : |x - v| ≤ E)
    (hR : U ^ 3 + V * E + E ^ 2 / 2 ≤ R) :
    Real.exp x ≤ 1 + x + v ^ 2 / 2 + R := by
  have hU0 : 0 ≤ U := (abs_nonneg x).trans hU
  have hV0 : 0 ≤ V := (abs_nonneg v).trans hV
  have hcub : |x| ^ 3 ≤ U ^ 3 := pow_le_pow_left₀ (abs_nonneg x) hU 3
  have hcross : v * (x - v) ≤ V * E := by
    calc v * (x - v) ≤ |v * (x - v)| := le_abs_self _
      _ = |v| * |x - v| := abs_mul _ _
      _ ≤ V * E := mul_le_mul hV hE (abs_nonneg _) hV0
  have hsq : (x - v) ^ 2 ≤ E ^ 2 := by
    rw [← sq_abs (x - v)]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hexp := exp_quadratic_cubic x hx
  nlinarith

lemma remainder_polynomial {t j : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hj : 1 ≤ j) :
    (3 * t * j ^ 3) ^ 3 + (2 * t * j ^ 2) * ((7 / 3) * t ^ 2 * j ^ 3) +
      ((7 / 3) * t ^ 2 * j ^ 3) ^ 2 / 2 ≤ 35 * t ^ 3 * j ^ 9 := by
  have hj0 : 0 ≤ j := by linarith
  have ht3 : 0 ≤ t ^ 3 := by positivity
  have hj59 : j ^ 5 ≤ j ^ 9 := pow_le_pow_right₀ hj (by norm_num)
  have hj69 : j ^ 6 ≤ j ^ 9 := pow_le_pow_right₀ hj (by norm_num)
  have ht4 : t ^ 4 ≤ t ^ 3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) ht3]
  have hp5 : t ^ 3 * j ^ 5 ≤ t ^ 3 * j ^ 9 := mul_le_mul_of_nonneg_left hj59 ht3
  have hp6 : t ^ 4 * j ^ 6 ≤ t ^ 3 * j ^ 9 :=
    (mul_le_mul_of_nonneg_right ht4 (by positivity)).trans (mul_le_mul_of_nonneg_left hj69 ht3)
  nlinarith

lemma exp_polynomial_majorant {t a b d j : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (hj : 1 ≤ j)
    (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t ^ 2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2 * t) (hclose : |d - 3 * a| ≤ 2 * t ^ 2)
    (hd2 : d ^ 2 ≤ 2 * a) :
    Real.exp (j * d - a * j ^ 2 - b * j ^ 3) ≤
      1 + (j * d - a * j ^ 2 - b * j ^ 3) + (a * (3 * j - j ^ 2)) ^ 2 / 2 + 35 * t ^ 3 * j ^ 9 := by
  let x := j * d - a * j ^ 2 - b * j ^ 3
  let v := a * (3 * j - j ^ 2)
  have hj0 : 0 ≤ j := by linarith
  have hj13 : j ≤ j ^ 3 := by simpa using (pow_le_pow_right₀ hj (by norm_num : 1 ≤ 3))
  have hj23 : j ^ 2 ≤ j ^ 3 := pow_le_pow_right₀ hj (by norm_num)
  have hj2 : 0 ≤ j ^ 2 := by positivity
  have hj3 : 0 ≤ j ^ 3 := by positivity
  have hb12 : b ≤ t / 12 := by
    have hh := mul_nonneg ht0 (sub_nonneg.mpr ht1)
    nlinarith
  have hx : x ≤ 1 / 2 := by
    have hs := sq_nonneg (2 * a * j - d)
    have hp : 0 ≤ 4 * a * (b * j ^ 3) := by positivity
    have hm : 4 * a * x ≤ 2 * a := by dsimp [x]; nlinarith
    nlinarith
  have hv : |v| ≤ 2 * t * j ^ 2 := by
    have htri : |3 * j - j ^ 2| ≤ 4 * j ^ 2 := by
      apply abs_le.mpr; constructor <;> nlinarith
    calc |v| = a * |3 * j - j ^ 2| := by simp [v, abs_mul, abs_of_pos ha0]
      _ ≤ a * (4 * j ^ 2) := mul_le_mul_of_nonneg_left htri ha0.le
      _ ≤ (t / 2) * (4 * j ^ 2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 2 * t * j ^ 2 := by ring
  have he : |x - v| ≤ (7 / 3) * t ^ 2 * j ^ 3 := by
    have hlo : -(2 * t ^ 2) ≤ d - 3 * a := (abs_le.mp hclose).1
    have hhi : d - 3 * a ≤ 2 * t ^ 2 := (abs_le.mp hclose).2
    have hlo' := mul_le_mul_of_nonneg_left hlo hj0
    have hhi' := mul_le_mul_of_nonneg_left hhi hj0
    have hbj : 0 ≤ b * j ^ 3 := by positivity
    have htri : |x - v| ≤ 2 * t ^ 2 * j + b * j ^ 3 := by
      apply abs_le.mpr; dsimp [x, v]; constructor <;> nlinarith
    have h1 : 2 * t ^ 2 * j ≤ 2 * t ^ 2 * j ^ 3 := by gcongr
    have h2 : b * j ^ 3 ≤ (t ^ 2 / 3) * j ^ 3 := mul_le_mul_of_nonneg_right hb hj3
    nlinarith
  have hxb : |x| ≤ 3 * t * j ^ 3 := by
    have h1 : 0 ≤ j * d := by positivity
    have h2 : 0 ≤ a * j ^ 2 := by positivity
    have h3 : 0 ≤ b * j ^ 3 := by positivity
    have htri : |x| ≤ j * d + a * j ^ 2 + b * j ^ 3 := by
      apply abs_le.mpr; dsimp [x]; constructor <;> nlinarith
    have h4 : j * d ≤ 2 * t * j ^ 3 := by
      calc j * d ≤ j * (2 * t) := mul_le_mul_of_nonneg_left hd hj0
        _ ≤ j ^ 3 * (2 * t) := mul_le_mul_of_nonneg_right hj13 (by positivity)
        _ = 2 * t * j ^ 3 := by ring
    have h5 : a * j ^ 2 ≤ (t / 2) * j ^ 3 := by
      calc a * j ^ 2 ≤ (t / 2) * j ^ 2 := mul_le_mul_of_nonneg_right ha hj2
        _ ≤ (t / 2) * j ^ 3 := mul_le_mul_of_nonneg_left hj23 (by positivity)
    have h6 : b * j ^ 3 ≤ (t / 12) * j ^ 3 := mul_le_mul_of_nonneg_right hb12 hj3
    nlinarith
  exact exp_quadratic_remainder hx hxb hv he (remainder_polynomial ht0 (by linarith) hj)

noncomputable def moment (k : ℕ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j

lemma summable_moment (k : ℕ) :
    Summable (fun j : ℕ => (j : ℝ) ^ k * (1 / 2 : ℝ) ^ j) :=
  summable_pow_mul_geometric_of_norm_lt_one k (by norm_num)

lemma moment_zero : moment 0 = 2 := by
  unfold moment; simp only [pow_zero, one_mul]
  rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num

lemma moment_one : moment 1 = 2 := by
  unfold moment; simp only [pow_one]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)]; norm_num

lemma moment_two : moment 2 = 6 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((h2.mul_left 2).sub (h1.mul_left 3)).sub (h0.mul_left 2)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) 6 := by
    have hval : 2 * (1 / (1 - (1 / 2 : ℝ)) ^ (2 + 1)) -
        3 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 2 * (1 - (1 / 2 : ℝ))⁻¹ = 6 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 2 * (((j + 2).choose 2 : ℝ) * (1 / 2 : ℝ) ^ j) -
          3 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 2 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * (j + 2) : ℕ) : ℝ) = 2 * ((j + 2).choose 2 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 2) 2
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_three : moment 3 = 26 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := hasSum_choose_mul_geometric_of_norm_lt_one 3 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := (((h3.mul_left 6).sub (h2.mul_left 6)).sub (h1.mul_left 11)).sub (h0.mul_left 6)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) 26 := by
    have hval : 6 * (1 / (1 - (1 / 2 : ℝ)) ^ (3 + 1)) - 6 * 6 -
        11 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 6 * (1 - (1 / 2 : ℝ))⁻¹ = 26 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 6 * (((j + 3).choose 3 : ℝ) * (1 / 2 : ℝ) ^ j) -
          6 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          11 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 6 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * ((j + 2) * (j + 3)) : ℕ) : ℝ) = 6 * ((j + 3).choose 3 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 3) 3
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_four : moment 4 = 150 := by
  have h0 := hasSum_geometric_of_norm_lt_one (show ‖(1 / 2 : ℝ)‖ < 1 from by norm_num)
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum; change HasSum _ (moment 3) at h3; rw [moment_three] at h3
  have h4 := hasSum_choose_mul_geometric_of_norm_lt_one 4 (r := (1 / 2 : ℝ)) (by norm_num)
  have h := ((((h4.mul_left 24).sub (h3.mul_left 10)).sub (h2.mul_left 35)).sub
    (h1.mul_left 50)).sub (h0.mul_left 24)
  have hsum : HasSum (fun j : ℕ => (j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j) 150 := by
    have hval : 24 * (1 / (1 - (1 / 2 : ℝ)) ^ (4 + 1)) - 10 * 26 - 35 * 6 -
        50 * (1 / 2 / (1 - (1 / 2 : ℝ)) ^ 2) - 24 * (1 - (1 / 2 : ℝ))⁻¹ = 150 := by norm_num
    rw [hval] at h
    have hfun : (fun j : ℕ => (j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j) =
        (fun j : ℕ => 24 * (((j + 4).choose 4 : ℝ) * (1 / 2 : ℝ) ^ j) -
          10 * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) - 35 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          50 * ((j : ℝ) * (1 / 2 : ℝ) ^ j) - 24 * (1 / 2 : ℝ) ^ j) := by
      funext j
      have hc : (((j + 1) * ((j + 2) * ((j + 3) * (j + 4))) : ℕ) : ℝ) = 24 * ((j + 4).choose 4 : ℝ) := by
        exact_mod_cast by
          simpa [Nat.descFactorial, Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose (j + 4) 4
      push_cast at hc
      linarith [congrArg (fun t : ℝ => t * (1 / 2 : ℝ) ^ j) hc]
    rw [hfun]; exact h
  exact hsum.tsum_eq

lemma moment_nine_le : moment 9 ≤ 371589120 := by
  have hp (j : ℕ) : (j : ℝ) ^ 9 ≤ (Nat.factorial 9 : ℝ) * ((j + 9).choose 9 : ℝ) := by
    have hchoose := Nat.pow_le_choose (α := ℝ) 9 (j + 9)
    have heq : j + 9 + 1 - 9 = j + 1 := by omega
    rw [heq] at hchoose
    have hpow : (j : ℝ) ^ 9 ≤ ((j + 1 : ℕ) : ℝ) ^ 9 := by gcongr; exact_mod_cast Nat.le_succ j
    have hfac : (0 : ℝ) < (Nat.factorial 9 : ℝ) := by norm_num
    have h := (div_le_iff₀ hfac).mp hchoose
    nlinarith
  have hg := summable_choose_mul_geometric_of_norm_lt_one 9 (r := (1 / 2 : ℝ)) (by norm_num)
  have hle := (summable_moment 9).tsum_le_tsum
    (fun j => by simpa [mul_assoc] using mul_le_mul_of_nonneg_right (hp j) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j))
    (hg.mul_left (Nat.factorial 9 : ℝ))
  have hsum : (∑' j : ℕ, ((j + 9).choose 9 : ℝ) * (1 / 2 : ℝ) ^ j) = 2 ^ 10 := by
    rw [tsum_choose_mul_geometric_of_norm_lt_one 9 (r := (1 / 2 : ℝ)) (by norm_num)]
    norm_num
  change (∑' j : ℕ, (j : ℝ) ^ 9 * (1 / 2 : ℝ) ^ j) ≤ _ at hle
  rw [tsum_mul_left, hsum] at hle
  norm_num at hle
  exact hle

noncomputable def major (t a b d : ℝ) (j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ j * (1 + ((j : ℝ) * d - a * (j : ℝ) ^ 2 - b * (j : ℝ) ^ 3) +
    (a * (3 * (j : ℝ) - (j : ℝ) ^ 2)) ^ 2 / 2 + 35 * t ^ 3 * (j : ℝ) ^ 9)

lemma major_has_sum (t a b d : ℝ) :
    HasSum (major t a b d) (2 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 35 * t ^ 3 * moment 9) := by
  have h0 := (summable_moment 0).hasSum; change HasSum _ (moment 0) at h0; rw [moment_zero] at h0
  have h1 := (summable_moment 1).hasSum; change HasSum _ (moment 1) at h1; rw [moment_one] at h1
  have h2 := (summable_moment 2).hasSum; change HasSum _ (moment 2) at h2; rw [moment_two] at h2
  have h3 := (summable_moment 3).hasSum; change HasSum _ (moment 3) at h3; rw [moment_three] at h3
  have h4 := (summable_moment 4).hasSum; change HasSum _ (moment 4) at h4; rw [moment_four] at h4
  have h9 := (summable_moment 9).hasSum; change HasSum _ (moment 9) at h9
  have h := ((((h0.add (h1.mul_left d)).sub (h2.mul_left a)).sub (h3.mul_left b)).add
    (((h2.mul_left 9).sub (h3.mul_left 6)).add h4 |>.mul_left (a ^ 2 / 2))).add (h9.mul_left (35 * t ^ 3))
  have hval : 2 + d * 2 - a * 6 - b * 26 + (a ^ 2 / 2) * (9 * 6 - 6 * 26 + 150) +
      (35 * t ^ 3) * moment 9 = 2 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 35 * t ^ 3 * moment 9 := by ring
  rw [hval] at h
  have hfun : major t a b d = fun j : ℕ =>
      ((j : ℝ) ^ 0 * (1 / 2 : ℝ) ^ j + d * ((j : ℝ) ^ 1 * (1 / 2 : ℝ) ^ j) -
        a * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) - b * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j)) +
        (a ^ 2 / 2) * (9 * ((j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) -
          6 * ((j : ℝ) ^ 3 * (1 / 2 : ℝ) ^ j) + ((j : ℝ) ^ 4 * (1 / 2 : ℝ) ^ j)) +
        (35 * t ^ 3) * ((j : ℝ) ^ 9 * (1 / 2 : ℝ) ^ j) := by
    funext j; simp only [major, pow_zero, pow_one]; ring
  rwa [hfun]

lemma major_sum_lt_one (N : ℕ) {t a b d : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 4) (ha0 : 0 < a) (ha : a ≤ t / 2) (hb0 : 0 ≤ b) (hb : b ≤ t ^ 2 / 3)
    (hd0 : 0 ≤ d) (hd : d ≤ 2 * t) (hclose : |d - 3 * a| ≤ 2 * t ^ 2) (hd2 : d ^ 2 ≤ 2 * a)
    (hmargin : 1 + 2 * d - 6 * a - 26 * b + 24 * a ^ 2 + 14000000000 * t ^ 3 < 1) :
    (∑ j ∈ Ico 1 N, major t a b d j) < 1 := by
  have hnonneg (j : ℕ) : 0 ≤ major t a b d j := by
    by_cases hj : j = 0
    · simp [major, hj]
    · have hj' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
      have h := exp_polynomial_majorant ht0 ht1 hj' ha0 ha hb0 hb hd0 hd hclose hd2
      have hp : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
      have he : 0 ≤ Real.exp ((j : ℝ) * d - a * (j : ℝ) ^ 2 - b * (j : ℝ) ^ 3) := (Real.exp_pos _).le
      unfold major
      exact mul_nonneg hp (le_trans he h)
  have hsum := (major_has_sum t a b d).summable.sum_le_tsum (insert 0 (Ico 1 N)) (fun j _ => hnonneg j)
  rw [sum_insert (by simp), show major t a b d 0 = 1 by simp [major], (major_has_sum t a b d).tsum_eq] at hsum
  have h9 := mul_le_mul_of_nonneg_left moment_nine_le (show 0 ≤ 35 * t ^ 3 by positivity)
  nlinarith

noncomputable def invN (N : ℕ) : ℝ := (N : ℝ)⁻¹
noncomputable def coefA (N n : ℕ) : ℝ := (n : ℝ) / (2 * (N : ℝ) ^ 2)
noncomputable def coefB (N n : ℕ) : ℝ := (n : ℝ) / (3 * (N : ℝ) ^ 3)
noncomputable def delta (N n : ℕ) : ℝ := Real.log 2 - (n : ℝ) / (N : ℝ)

lemma normalized_term_le {N n j : ℕ} (hN : 4 ≤ N) (hj1 : 1 ≤ j) (hjN : j < N)
    (ht1 : invN N ≤ 1 / 4) (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N) ^ 2 / 3) (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2 * invN N)
    (hclose : |delta N n - 3 * coefA N n| ≤ 2 * (invN N) ^ 2) (hd2 : (delta N n) ^ 2 ≤ 2 * coefA N n) :
    (1 - (j : ℝ) / (N : ℝ)) ^ n ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hjr : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  have hjlt : (j : ℝ) < (N : ℝ) := by exact_mod_cast hjN
  have hjone : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
  have hratio0 : 0 ≤ (j : ℝ) / (N : ℝ) := div_nonneg hjr hNr.le
  have hratio1 : (j : ℝ) / (N : ℝ) < 1 := (div_lt_one hNr).2 hjlt
  have hpos : 0 < 1 - (j : ℝ) / (N : ℝ) := by linarith
  have hlog := log_one_sub_cubic ((j : ℝ) / (N : ℝ)) hratio0 hratio1
  have hlog' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
  have heq : (n : ℝ) * (-((j : ℝ) / (N : ℝ)) - ((j : ℝ) / (N : ℝ)) ^ 2 / 2 -
      ((j : ℝ) / (N : ℝ)) ^ 3 / 3) =
      -(j : ℝ) * Real.log 2 + ((j : ℝ) * delta N n - coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3) := by
    simp only [delta, coefA, coefB, div_eq_mul_inv, mul_inv_rev]; ring
  have hexp := Real.exp_le_exp.mpr (hlog'.trans_eq heq)
  have hbase : Real.exp (-(j : ℝ) * Real.log 2) = (1 / 2 : ℝ) ^ j := by
    rw [show -(j : ℝ) * Real.log 2 = -((j : ℝ) * Real.log 2) by ring,
      Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [one_div, inv_pow]
  have hnorm : (1 - (j : ℝ) / (N : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (1 - (j : ℝ) / (N : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log hpos]
  have hmajor := exp_polynomial_majorant (by unfold invN; positivity) ht1 hjone ha0 ha
    (by unfold coefB; positivity) hb hd0 hd hclose hd2
  calc _ = Real.exp ((n : ℝ) * Real.log (1 - (j : ℝ) / (N : ℝ))) := hnorm
    _ ≤ Real.exp (-(j : ℝ) * Real.log 2 + ((j : ℝ) * delta N n -
          coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3)) := hexp
    _ = (1 / 2 : ℝ) ^ j * Real.exp ((j : ℝ) * delta N n -
          coefA N n * (j : ℝ) ^ 2 - coefB N n * (j : ℝ) ^ 3) := by rw [Real.exp_add, hbase]
    _ ≤ major (invN N) (coefA N n) (coefB N n) (delta N n) j := by
      unfold major; exact mul_le_mul_of_nonneg_left hmajor (by positivity)

lemma normalized_sum_lt_one {N n : ℕ} (hN : 4 ≤ N)
    (ht1 : invN N ≤ 1 / 4) (ha0 : 0 < coefA N n) (ha : coefA N n ≤ invN N / 2)
    (hb : coefB N n ≤ (invN N) ^ 2 / 3) (hd0 : 0 ≤ delta N n) (hd : delta N n ≤ 2 * invN N)
    (hclose : |delta N n - 3 * coefA N n| ≤ 2 * (invN N) ^ 2) (hd2 : (delta N n) ^ 2 ≤ 2 * coefA N n)
    (hmargin : 1 + 2 * delta N n - 6 * coefA N n - 26 * coefB N n + 24 * (coefA N n) ^ 2 +
      14000000000 * (invN N) ^ 3 < 1) :
    (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) < 1 := by
  refine lt_of_le_of_lt ?_ (major_sum_lt_one N (by unfold invN; positivity) ht1 ha0 ha
    (by unfold coefB; positivity) hb hd0 hd hclose hd2 hmargin)
  apply sum_le_sum
  intro j hj
  obtain ⟨hj1, hjN⟩ := Finset.mem_Ico.mp hj
  exact normalized_term_le hN hj1 hjN ht1 ha0 ha hb hd0 hd hclose hd2

lemma sum_fails_of_normalized {N n : ℕ} (hN : 4 ≤ N)
    (hsum : (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) < 1) :
    ¬ N ^ n ≤ ∑ k ∈ Icc 1 (N - 1), k ^ n := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hpow : 0 < (N : ℝ) ^ n := pow_pos hNr n
  have hset : Icc 1 (N - 1) = Ico 1 N := by ext k; simp only [mem_Icc, mem_Ico]; omega
  have hreflect' : (∑ j ∈ Ico 1 N, ((N - j : ℕ) : ℝ) ^ n) = ∑ j ∈ Ico 1 N, (j : ℝ) ^ n := by
    simpa using Finset.sum_Ico_reflect (fun k : ℕ => (k : ℝ) ^ n) 1 (m := N) (n := N) (by omega)
  have hid : (N : ℝ) ^ n * (∑ j ∈ Ico 1 N, (1 - (j : ℝ) / (N : ℝ)) ^ n) =
      ∑ j ∈ Ico 1 N, (j : ℝ) ^ n := by
    rw [Finset.mul_sum, ← hreflect']
    apply sum_congr rfl
    intro j hj
    have hjN : j ≤ N := (mem_Ico.mp hj).2.le
    rw [← mul_pow, Nat.cast_sub hjN]
    congr 1; field_simp [ne_of_gt hNr]
  have hlt := mul_lt_mul_of_pos_left hsum hpow
  rw [mul_one, hid] at hlt
  intro hbad
  have hcast : (N : ℝ) ^ n ≤ ∑ k ∈ Icc 1 (N - 1), (k : ℝ) ^ n := by exact_mod_cast hbad
  rw [hset] at hcast
  linarith

def horner (q2 : ℕ) : ℕ → ℕ → ℕ × ℕ
  | _, 0 => (0, 1)
  | i, k + 1 =>
    let p := horner q2 (i + 1) k
    (2 * p.2 * q2 + (2 * i + 1) * p.1, (2 * i + 1) * q2 * p.2)

lemma horner_pos (q2 i k : ℕ) (hq : 0 < q2) : 0 < (horner q2 i k).2 := by
  induction k generalizing i with
  | zero => simp [horner]
  | succ k ih =>
    simp only [horner]
    exact Nat.mul_pos (Nat.mul_pos (by omega) hq) (ih (i + 1))

lemma horner_val (q i k : ℕ) (hq : 0 < q) :
    ((horner (q * q) i k).1 : ℝ) / ((q : ℝ) * (horner (q * q) i k).2) =
      2 * ∑ j ∈ range k, (1 / (q : ℝ)) ^ (2 * j + 1) / (2 * ((i + j : ℕ) : ℝ) + 1) := by
  induction k generalizing i with
  | zero => simp [horner]
  | succ k ih =>
    have hq2 : 0 < q * q := Nat.mul_pos hq hq
    have hdp : 0 < (horner (q * q) (i + 1) k).2 := horner_pos (q * q) (i + 1) k hq2
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have hdpr : (0 : ℝ) < (horner (q * q) (i + 1) k).2 := by exact_mod_cast hdp
    have hstep :
        ((horner (q * q) i (k + 1)).1 : ℝ) / ((q : ℝ) * (horner (q * q) i (k + 1)).2) =
        2 * ((1 / (q : ℝ)) / (2 * (i : ℝ) + 1)) +
          (((horner (q * q) (i + 1) k).1 : ℝ) / ((q : ℝ) * (horner (q * q) (i + 1) k).2)) / (q : ℝ) ^ 2 := by
      simp only [horner, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      field_simp
    rw [hstep, ih (i + 1), Finset.sum_range_succ']
    have hlhs : 2 * (1 / (q : ℝ) / (2 * (i : ℝ) + 1)) +
        (2 * ∑ j ∈ range k, (1 / (q : ℝ)) ^ (2 * j + 1) / (2 * ((i + 1 + j : ℕ) : ℝ) + 1)) / (q : ℝ) ^ 2 =
        2 * ((∑ j ∈ range k, (1 / (q : ℝ)) ^ (2 * j + 1) / (2 * ((i + 1 + j : ℕ) : ℝ) + 1) * ((q : ℝ) ^ 2)⁻¹) +
          (1 / (q : ℝ)) / (2 * (i : ℝ) + 1)) := by
      rw [mul_div_assoc, div_eq_mul_inv (∑ _ ∈ _, _), Finset.sum_mul]; ring
    rw [hlhs]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hcast : ((i + 1 + j : ℕ) : ℝ) = ((i + (j + 1) : ℕ) : ℝ) := by congr 1; omega
      rw [hcast, pow_add, pow_add]
      ring
    · simp

def bnd (q N : ℕ) : ℕ × ℕ × ℕ :=
  let q2 := q * q
  let p := horner q2 0 N
  let d := q * p.2
  let ed := q * q2 ^ (N - 1) * (q2 - 1)
  (p.1 * ed, p.1 * ed + 2 * d, d * ed)

lemma bnd_pos {q N : ℕ} (hq : 2 ≤ q) : 0 < (bnd q N).2.2 := by
  have hq0 : 0 < q := by omega
  have hq2 : 1 < q * q := by nlinarith
  have hdp : 0 < (horner (q * q) 0 N).2 := horner_pos (q * q) 0 N (Nat.mul_pos hq0 hq0)
  dsimp [bnd]
  exact Nat.mul_pos (Nat.mul_pos hq0 hdp)
    (Nat.mul_pos (Nat.mul_pos hq0 (by positivity)) (Nat.sub_pos_of_lt hq2))

lemma log_bnd {q N : ℕ} (hq : 2 ≤ q) (hN : 1 ≤ N) :
    ((bnd q N).1 : ℝ) / ((bnd q N).2.2 : ℝ) ≤ Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ∧
    Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤ ((bnd q N).2.1 : ℝ) / ((bnd q N).2.2 : ℝ) := by
  have hq0 : 0 < q := by omega
  have hqr : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hx0 : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
  have hx1 : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hlo := Real.sum_range_le_log_div hx0 hx1 N
  have hhi := Real.log_div_le_sum_range_add hx0 hx1 N
  have hratio : (1 + 1 / (q : ℝ)) / (1 - 1 / (q : ℝ)) = ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
    have : (q : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hratio] at hlo hhi
  have hval := horner_val q 0 N hq0
  simp only [Nat.zero_add] at hval
  have hdp : (0 : ℝ) < (horner (q * q) 0 N).2 := by
    exact_mod_cast horner_pos (q * q) 0 N (Nat.mul_pos hq0 hq0)
  have hsum_eq : (∑ i ∈ range N, (1 / (q : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) =
      ((horner (q * q) 0 N).1 : ℝ) / (2 * ((q : ℝ) * (horner (q * q) 0 N).2)) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    rw [← hval]; ring
  have hq2 : 1 ≤ q * q := by nlinarith
  have hed : (q : ℝ) * ((q : ℝ) * (q : ℝ)) ^ (N - 1) * ((q : ℝ) * (q : ℝ) - 1) =
      (q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1) := by
    have hexp : 1 + 2 * (N - 1) = 2 * N - 1 := by omega
    calc (q : ℝ) * ((q : ℝ) * (q : ℝ)) ^ (N - 1) * ((q : ℝ) * (q : ℝ) - 1)
        = (q : ℝ) ^ 1 * ((q : ℝ) ^ 2) ^ (N - 1) * ((q : ℝ) ^ 2 - 1) := by ring
      _ = (q : ℝ) ^ (1 + 2 * (N - 1)) * ((q : ℝ) ^ 2 - 1) := by rw [← pow_mul, ← pow_add]
      _ = (q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1) := by rw [hexp]
  have htail : 2 * ((1 / (q : ℝ)) ^ (2 * N + 1) / (1 - (1 / (q : ℝ)) ^ 2)) =
      2 / (((q : ℝ) ^ (2 * N - 1)) * ((q : ℝ) ^ 2 - 1)) := by
    have hne1 : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hne2 : (q : ℝ) ≠ 0 := by linarith
    have hexp : 2 * N + 1 = (2 * N - 1) + 2 := by omega
    rw [hexp, pow_add]
    field_simp
    rw [← mul_pow, one_div_mul_cancel hne2, one_pow]
  have hed_pos : (0 : ℝ) < (q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1) :=
    mul_pos (pow_pos (by linarith) _) (by nlinarith)
  have hd_pos : (0 : ℝ) < (q : ℝ) * (horner (q * q) 0 N).2 := mul_pos (by linarith) hdp
  dsimp [bnd]
  push_cast
  rw [Nat.cast_sub hq2]
  push_cast
  rw [hed]
  have hq2_ne : (q : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  constructor
  · have h1 : ((horner (q * q) 0 N).1 : ℝ) / ((q : ℝ) * (horner (q * q) 0 N).2) ≤
        Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) := by rw [hsum_eq] at hlo; linarith
    calc ((horner (q * q) 0 N).1 : ℝ) * ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1)) /
          (((q : ℝ) * (horner (q * q) 0 N).2) * ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1)))
        = ((horner (q * q) 0 N).1 : ℝ) / ((q : ℝ) * (horner (q * q) 0 N).2) := by field_simp
      _ ≤ Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) := h1
  · have h2 : Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1)) ≤
        ((horner (q * q) 0 N).1 : ℝ) / ((q : ℝ) * (horner (q * q) 0 N).2) +
          2 / ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1)) := by
      rw [hsum_eq] at hhi; linarith [htail]
    calc Real.log (((q : ℝ) + 1) / ((q : ℝ) - 1))
        ≤ ((horner (q * q) 0 N).1 : ℝ) / ((q : ℝ) * (horner (q * q) 0 N).2) +
            2 / ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1)) := h2
      _ = (((horner (q * q) 0 N).1 : ℝ) * ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1)) +
            2 * ((q : ℝ) * (horner (q * q) 0 N).2)) /
            (((q : ℝ) * (horner (q * q) 0 N).2) * ((q : ℝ) ^ (2 * N - 1) * ((q : ℝ) ^ 2 - 1))) := by
          field_simp

lemma log_identity : Real.log 2 =
    72 * Real.log (((161 : ℝ) + 1) / ((161 : ℝ) - 1)) -
    45 * Real.log (((449 : ℝ) + 1) / ((449 : ℝ) - 1)) -
    19 * Real.log (((4801 : ℝ) + 1) / ((4801 : ℝ) - 1)) +
    31 * Real.log (((8749 : ℝ) + 1) / ((8749 : ℝ) - 1)) := by
  have hr : ((((161 : ℝ) + 1) / ((161 : ℝ) - 1)) ^ 72 * (((8749 : ℝ) + 1) / ((8749 : ℝ) - 1)) ^ 31) /
      ((((449 : ℝ) + 1) / ((449 : ℝ) - 1)) ^ 45 * (((4801 : ℝ) + 1) / ((4801 : ℝ) - 1)) ^ 19) = 2 := by
    norm_num
  have hl := congrArg Real.log hr
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)] at hl
  simp only [Real.log_pow] at hl
  linarith

lemma log_comb_bounds {b1 b2 b3 b4 : ℕ × ℕ × ℕ}
    (hb1 : (0 : ℝ) < b1.2.2) (hb2 : (0 : ℝ) < b2.2.2) (hb3 : (0 : ℝ) < b3.2.2) (hb4 : (0 : ℝ) < b4.2.2)
    (h1 : (b1.1 : ℝ) / b1.2.2 ≤ Real.log (((161 : ℝ) + 1) / ((161 : ℝ) - 1)) ∧
          Real.log (((161 : ℝ) + 1) / ((161 : ℝ) - 1)) ≤ (b1.2.1 : ℝ) / b1.2.2)
    (h2 : (b2.1 : ℝ) / b2.2.2 ≤ Real.log (((449 : ℝ) + 1) / ((449 : ℝ) - 1)) ∧
          Real.log (((449 : ℝ) + 1) / ((449 : ℝ) - 1)) ≤ (b2.2.1 : ℝ) / b2.2.2)
    (h3 : (b3.1 : ℝ) / b3.2.2 ≤ Real.log (((4801 : ℝ) + 1) / ((4801 : ℝ) - 1)) ∧
          Real.log (((4801 : ℝ) + 1) / ((4801 : ℝ) - 1)) ≤ (b3.2.1 : ℝ) / b3.2.2)
    (h4 : (b4.1 : ℝ) / b4.2.2 ≤ Real.log (((8749 : ℝ) + 1) / ((8749 : ℝ) - 1)) ∧
          Real.log (((8749 : ℝ) + 1) / ((8749 : ℝ) - 1)) ≤ (b4.2.1 : ℝ) / b4.2.2) :
    ((72 * (b1.1 : ℤ) * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.1 * b1.2.2 * b2.2.2 * b3.2.2 -
      45 * b2.2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.2.1 * b1.2.2 * b2.2.2 * b4.2.2 : ℤ) : ℝ) /
      ((b1.2.2 * b2.2.2 * b3.2.2 * b4.2.2 : ℕ) : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤
    ((72 * (b1.2.1 : ℤ) * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.2.1 * b1.2.2 * b2.2.2 * b3.2.2 -
      45 * b2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.1 * b1.2.2 * b2.2.2 * b4.2.2 : ℤ) : ℝ) /
      ((b1.2.2 * b2.2.2 * b3.2.2 * b4.2.2 : ℕ) : ℝ) := by
  have hlo_eq : ((72 * (b1.1 : ℤ) * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.1 * b1.2.2 * b2.2.2 * b3.2.2 -
      45 * b2.2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.2.1 * b1.2.2 * b2.2.2 * b4.2.2 : ℤ) : ℝ) /
      ((b1.2.2 * b2.2.2 * b3.2.2 * b4.2.2 : ℕ) : ℝ) =
      72 * ((b1.1 : ℝ) / b1.2.2) - 45 * ((b2.2.1 : ℝ) / b2.2.2) -
      19 * ((b3.2.1 : ℝ) / b3.2.2) + 31 * ((b4.1 : ℝ) / b4.2.2) := by
    push_cast; field_simp; ring
  have hhi_eq : ((72 * (b1.2.1 : ℤ) * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.2.1 * b1.2.2 * b2.2.2 * b3.2.2 -
      45 * b2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.1 * b1.2.2 * b2.2.2 * b4.2.2 : ℤ) : ℝ) /
      ((b1.2.2 * b2.2.2 * b3.2.2 * b4.2.2 : ℕ) : ℝ) =
      72 * ((b1.2.1 : ℝ) / b1.2.2) - 45 * ((b2.1 : ℝ) / b2.2.2) -
      19 * ((b3.1 : ℝ) / b3.2.2) + 31 * ((b4.2.1 : ℝ) / b4.2.2) := by
    push_cast; field_simp; ring
  rw [log_identity, hlo_eq, hhi_eq]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

lemma disproof_of_facts (a : ℕ → ℕ)
    (ha_def : ∀ n, a n = sInf { m : ℕ | 1 ≤ m ∧ (m + 1) ^ n ≤ ∑ k ∈ Finset.Icc 1 m, k ^ n })
    (tn tN : ℕ) (numLo numHi denL : ℤ)
    (hlog_lo : (numLo : ℝ) / denL ≤ Real.log 2) (hlog_hi : Real.log 2 ≤ (numHi : ℝ) / denL)
    (hfacts : (0 : ℤ) < tn ∧ (4 : ℤ) ≤ tN ∧ (tn : ℤ) ≤ tN ∧ (0 : ℤ) < numLo ∧ (0 : ℤ) < denL ∧
      (tn : ℤ) * denL ≤ numLo * tN ∧
      numHi * tN ≤ (tn + 2 : ℤ) * denL ∧
      (2 * (tn : ℤ) * tN + 3 * tn - 4) * denL ≤ 2 * (tN : ℤ) ^ 2 * numLo ∧
      2 * (tN : ℤ) ^ 2 * numHi ≤ (2 * (tn : ℤ) * tN + 3 * tn + 4) * denL ∧
      (numHi * tN - tn * denL) ^ 2 ≤ tn * denL ^ 2 ∧
      6 * (tN : ℤ) ^ 3 * (numHi * tN - tn * denL) - 9 * tn * tN ^ 2 * denL - 26 * tn * tN * denL +
        18 * (tn : ℤ) ^ 2 * denL + 42000000000 * tN * denL < 0 ∧
      (2 * ((tN : ℤ) - 2) - 1) * numHi ≤ 2 * tn * denL ∧
      2 * (tn : ℤ) * denL < (2 * ((tN : ℤ) - 2) + 1) * numLo) :
    ¬ (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = 1 + round ((n : ℝ) / Real.log 2)) := by
  intro hmain
  obtain ⟨htn, htN4, htnN, hlo_pos, hden_pos, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hfacts
  have hdenR : (0 : ℝ) < denL := by exact_mod_cast hden_pos
  have hloposR : (0 : ℝ) < (numLo : ℝ) / denL := div_pos (by exact_mod_cast hlo_pos) hdenR
  have htNR : (0 : ℝ) < tN := by exact_mod_cast (show (0 : ℤ) < tN by omega)
  have htnR : (0 : ℝ) < tn := by exact_mod_cast htn
  have hN4 : 4 ≤ tN := by omega
  have ht1 : invN tN ≤ 1 / 4 := by
    unfold invN; rw [inv_eq_one_div, div_le_div_iff₀ htNR (by norm_num)]
    linarith [show (4 : ℝ) ≤ tN by exact_mod_cast htN4]
  have ha0 : 0 < coefA tN tn := by unfold coefA; positivity
  have ha : coefA tN tn ≤ invN tN / 2 := by
    unfold coefA invN; rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (tn : ℝ) ≤ tN := by exact_mod_cast htnN
    nlinarith
  have hb : coefB tN tn ≤ (invN tN) ^ 2 / 3 := by
    unfold coefB invN
    rw [inv_eq_one_div, div_pow, one_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (tn : ℝ) ≤ tN := by exact_mod_cast htnN
    nlinarith [sq_nonneg (tN : ℝ)]
  have hlo_div : (tn : ℝ) / tN ≤ (numLo : ℝ) / denL := by
    rw [div_le_div_iff₀ htNR hdenR]; exact_mod_cast h1
  have hhi_div : (numHi : ℝ) / denL ≤ ((tn : ℝ) + 2) / tN := by
    rw [div_le_div_iff₀ hdenR htNR]; exact_mod_cast h2
  have hd0 : 0 ≤ delta tN tn := by unfold delta; linarith
  have hd : delta tN tn ≤ 2 * invN tN := by
    unfold delta invN
    have : 2 * (tN : ℝ)⁻¹ = ((tn : ℝ) + 2) / tN - tn / tN := by field_simp; ring
    linarith
  have hclose : |delta tN tn - 3 * coefA tN tn| ≤ 2 * (invN tN) ^ 2 := by
    unfold delta coefA invN
    have hc1 : (2 * (tn : ℝ) * tN + 3 * tn - 4) * denL ≤ numLo * (2 * (tN : ℝ) ^ 2) := by
      have : (2 * (tn : ℝ) * tN + 3 * tn - 4) * denL ≤ 2 * (tN : ℝ) ^ 2 * numLo := by exact_mod_cast h3
      linarith
    have hc2 : (numHi : ℝ) * (2 * (tN : ℝ) ^ 2) ≤ (2 * (tn : ℝ) * tN + 3 * tn + 4) * denL := by
      have : 2 * (tN : ℝ) ^ 2 * numHi ≤ (2 * (tn : ℝ) * tN + 3 * tn + 4) * denL := by exact_mod_cast h4
      linarith
    have hc1' : (2 * (tn : ℝ) * tN + 3 * tn - 4) / (2 * (tN : ℝ) ^ 2) ≤ (numLo : ℝ) / denL :=
      (div_le_div_iff₀ (by positivity) hdenR).mpr hc1
    have hc2' : (numHi : ℝ) / denL ≤ (2 * (tn : ℝ) * tN + 3 * tn + 4) / (2 * (tN : ℝ) ^ 2) :=
      (div_le_div_iff₀ hdenR (by positivity)).mpr hc2
    have hinv2 : 2 * ((tN : ℝ)⁻¹) ^ 2 = 4 / (2 * (tN : ℝ) ^ 2) := by field_simp; norm_num
    have heq1 : (tn : ℝ) / tN + 3 * (tn / (2 * (tN : ℝ) ^ 2)) - 4 / (2 * (tN : ℝ) ^ 2) =
        (2 * (tn : ℝ) * tN + 3 * tn - 4) / (2 * (tN : ℝ) ^ 2) := by field_simp
    have heq2 : (tn : ℝ) / tN + 3 * (tn / (2 * (tN : ℝ) ^ 2)) + 4 / (2 * (tN : ℝ) ^ 2) =
        (2 * (tn : ℝ) * tN + 3 * tn + 4) / (2 * (tN : ℝ) ^ 2) := by field_simp
    apply abs_le.mpr; constructor <;> linarith
  have hd2 : (delta tN tn) ^ 2 ≤ 2 * coefA tN tn := by
    have hdhi : delta tN tn ≤ (numHi : ℝ) / denL - tn / tN := by unfold delta; linarith
    have hsq1 : (delta tN tn) ^ 2 ≤ ((numHi : ℝ) / denL - tn / tN) ^ 2 :=
      (sq_le_sq₀ hd0 (by linarith)).2 hdhi
    have hsq2 : ((numHi : ℝ) / denL - tn / tN) ^ 2 ≤ 2 * coefA tN tn := by
      unfold coefA
      have h5R : ((numHi : ℝ) * tN - tn * denL) ^ 2 ≤ tn * denL ^ 2 := by exact_mod_cast h5
      have hlhs : ((numHi : ℝ) / denL - tn / tN) ^ 2 =
          ((numHi : ℝ) * tN - tn * denL) ^ 2 / ((tN : ℝ) ^ 2 * denL ^ 2) := by field_simp
      have hrhs : 2 * ((tn : ℝ) / (2 * (tN : ℝ) ^ 2)) = (tn * denL ^ 2) / ((tN : ℝ) ^ 2 * denL ^ 2) := by
        field_simp
      rw [hlhs, hrhs]
      exact div_le_div_of_nonneg_right h5R (by positivity)
    exact hsq1.trans hsq2
  have hmargin : 1 + 2 * delta tN tn - 6 * coefA tN tn - 26 * coefB tN tn +
      24 * (coefA tN tn) ^ 2 + 14000000000 * (invN tN) ^ 3 < 1 := by
    unfold delta coefA coefB invN
    have h6R : 6 * (tN : ℝ) ^ 3 * ((numHi : ℝ) * tN - tn * denL) - 9 * tn * tN ^ 2 * denL -
        26 * tn * tN * denL + 18 * (tn : ℝ) ^ 2 * denL + 42000000000 * tN * denL < 0 := by
      exact_mod_cast h6
    have hexpr : 2 * ((numHi : ℝ) / denL - tn / tN) - 6 * (tn / (2 * (tN : ℝ) ^ 2)) -
        26 * (tn / (3 * (tN : ℝ) ^ 3)) + 24 * (tn / (2 * (tN : ℝ) ^ 2)) ^ 2 +
        14000000000 * ((tN : ℝ)⁻¹) ^ 3 =
        (6 * (tN : ℝ) ^ 3 * ((numHi : ℝ) * tN - tn * denL) - 9 * tn * tN ^ 2 * denL -
          26 * tn * tN * denL + 18 * (tn : ℝ) ^ 2 * denL + 42000000000 * tN * denL) /
          (3 * (tN : ℝ) ^ 4 * denL) := by field_simp; ring
    have hlt0 : 2 * ((numHi : ℝ) / denL - tn / tN) - 6 * (tn / (2 * (tN : ℝ) ^ 2)) -
        26 * (tn / (3 * (tN : ℝ) ^ 3)) + 24 * (tn / (2 * (tN : ℝ) ^ 2)) ^ 2 +
        14000000000 * ((tN : ℝ)⁻¹) ^ 3 < 0 := by
      rw [hexpr]; exact div_neg_of_neg_of_pos h6R (by positivity)
    linarith
  have hsum := normalized_sum_lt_one hN4 ht1 ha0 ha hb hd0 hd hclose hd2 hmargin
  have hfail := sum_fails_of_normalized hN4 hsum
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hroundlo : ((tN - 2 : ℤ) : ℝ) - 1 / 2 ≤ (tn : ℝ) / Real.log 2 := by
    have h7R : (2 * ((tN : ℝ) - 2) - 1) * numHi ≤ 2 * tn * denL := by exact_mod_cast h7
    have hhi_pos : (0 : ℝ) < (numHi : ℝ) / denL := lt_of_lt_of_le hloposR (hlog_lo.trans hlog_hi)
    have h1' : ((tN - 2 : ℤ) : ℝ) - 1 / 2 ≤ (tn : ℝ) / ((numHi : ℝ) / denL) := by
      rw [le_div_iff₀ hhi_pos]
      have : (((tN - 2 : ℤ) : ℝ) - 1 / 2) * ((numHi : ℝ) / denL) =
          (2 * ((tN : ℝ) - 2) - 1) * numHi / (2 * denL) := by push_cast; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith
    exact h1'.trans (div_le_div_of_nonneg_left htnR.le hlogpos hlog_hi)
  have hroundhi : (tn : ℝ) / Real.log 2 < ((tN - 2 : ℤ) : ℝ) + 1 / 2 := by
    have h8R : 2 * (tn : ℝ) * denL < (2 * ((tN : ℝ) - 2) + 1) * numLo := by exact_mod_cast h8
    have h2' : (tn : ℝ) / ((numLo : ℝ) / denL) < ((tN - 2 : ℤ) : ℝ) + 1 / 2 := by
      rw [div_lt_iff₀ hloposR]
      have : (((tN - 2 : ℤ) : ℝ) + 1 / 2) * ((numLo : ℝ) / denL) =
          (2 * ((tN : ℝ) - 2) + 1) * numLo / (2 * denL) := by push_cast; ring
      rw [this, lt_div_iff₀ (by positivity)]
      linarith
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left htnR.le hloposR hlog_lo) h2'
  have hround : round ((tn : ℝ) / Real.log 2) = (tN : ℤ) - 2 :=
    round_eq_iff.mpr ⟨hroundlo, hroundhi⟩
  have hcast : (a tn : ℤ) = ((tN - 1 : ℕ) : ℤ) := by
    have heq := hmain tn (by exact_mod_cast htn)
    rw [hround] at heq
    have hk : 1 + ((tN : ℤ) - 2) = ((tN - 1 : ℕ) : ℤ) := by omega
    linarith
  have hnat : a tn = tN - 1 := by exact_mod_cast hcast
  rw [ha_def] at hnat
  have hnot : tN - 1 ∉ { m : ℕ | 1 ≤ m ∧ (m + 1) ^ tn ≤ ∑ k ∈ Finset.Icc 1 m, k ^ tn } := by
    intro hm
    apply hfail
    have hsucc : tN - 1 + 1 = tN := by omega
    simpa [hsucc] using hm.2
  exact (inf_ne_of_not_mem (by omega) hnot) hnat

def tn : ℕ := 825938178725862470668731143853500055770827366427774395569242416121947420931438276432101429051717195553612323601798832846355583992322952343538822134069965039223614070919286865817634667434475142051826747655585028110155598130153493113423366879864589933523243147286414596703368678554144766303539160428257852463856280045877280683594018
def tN : ℕ := 1191576914528664123784717060775273647852688449892112206924116188751831644154968091644105541878983504848545393296472853196562675470764337425401251579941463303658693921795482359739680582494394366592674438878489002372667200075104530144638322769295400338204017807902419934810556189845880825836086804741254485133524842556911686853669587

def b1 := bnd 161 160
def b2 := bnd 449 128
def b3 := bnd 4801 96
def b4 := bnd 8749 96

def denL : ℤ := (b1.2.2 * b2.2.2 * b3.2.2 * b4.2.2 : ℕ)
def numLo : ℤ :=
  72 * b1.1 * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.1 * b1.2.2 * b2.2.2 * b3.2.2 -
  45 * b2.2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.2.1 * b1.2.2 * b2.2.2 * b4.2.2
def numHi : ℤ :=
  72 * b1.2.1 * b2.2.2 * b3.2.2 * b4.2.2 + 31 * b4.2.1 * b1.2.2 * b2.2.2 * b3.2.2 -
  45 * b2.1 * b1.2.2 * b3.2.2 * b4.2.2 - 19 * b3.1 * b1.2.2 * b2.2.2 * b4.2.2

set_option maxRecDepth 100000 in
lemma factsZ :
    (0 : ℤ) < tn ∧ (4 : ℤ) ≤ tN ∧ (tn : ℤ) ≤ tN ∧ (0 : ℤ) < numLo ∧ (0 : ℤ) < denL ∧
    (tn : ℤ) * denL ≤ numLo * tN ∧
    numHi * tN ≤ (tn + 2 : ℤ) * denL ∧
    (2 * (tn : ℤ) * tN + 3 * tn - 4) * denL ≤ 2 * (tN : ℤ) ^ 2 * numLo ∧
    2 * (tN : ℤ) ^ 2 * numHi ≤ (2 * (tn : ℤ) * tN + 3 * tn + 4) * denL ∧
    (numHi * tN - tn * denL) ^ 2 ≤ tn * denL ^ 2 ∧
    6 * (tN : ℤ) ^ 3 * (numHi * tN - tn * denL) - 9 * tn * tN ^ 2 * denL - 26 * tn * tN * denL +
      18 * (tn : ℤ) ^ 2 * denL + 42000000000 * tN * denL < 0 ∧
    (2 * ((tN : ℤ) - 2) - 1) * numHi ≤ 2 * tn * denL ∧
    2 * (tn : ℤ) * denL < (2 * ((tN : ℤ) - 2) + 1) * numLo := by decide

lemma disproof_main (a : ℕ → ℕ)
    (ha_def : ∀ n, a n = sInf { m : ℕ | 1 ≤ m ∧ (m + 1) ^ n ≤ ∑ k ∈ Finset.Icc 1 m, k ^ n }) :
    ¬ (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = 1 + round ((n : ℝ) / Real.log 2)) := by
  have hb := log_comb_bounds (b1 := b1) (b2 := b2) (b3 := b3) (b4 := b4)
    (by exact_mod_cast bnd_pos (q := 161) (N := 160) (by omega))
    (by exact_mod_cast bnd_pos (q := 449) (N := 128) (by omega))
    (by exact_mod_cast bnd_pos (q := 4801) (N := 96) (by omega))
    (by exact_mod_cast bnd_pos (q := 8749) (N := 96) (by omega))
    (log_bnd (q := 161) (N := 160) (by omega) (by omega))
    (log_bnd (q := 449) (N := 128) (by omega) (by omega))
    (log_bnd (q := 4801) (N := 96) (by omega) (by omega))
    (log_bnd (q := 8749) (N := 96) (by omega) (by omega))
  exact disproof_of_facts a ha_def tn tN numLo numHi denL hb.1 hb.2 factsZ

end ProofA072633

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072633.main) := by
  intro h
  exact ProofA072633.disproof_main OMA.S_oeis_a072633.a (fun _ => rfl) h
