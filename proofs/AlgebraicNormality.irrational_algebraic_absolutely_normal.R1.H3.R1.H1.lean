import OMAReductions.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1
import Mathlib

/-!
# Proof of `AlgebraicNormality.irrational_algebraic_absolutely_normal.R1.H3.R1.H1`

Reduces normality in base `b` of an irrational algebraic integer `x` to `(0, 1 / 2)` by taking the
fractional part `y = Int.fract x` and, when `1 / 2 < y < 1`, reflecting via `y ↦ 1 - y`.
-/

open AlgebraicNormality NormalNumber

private lemma digitSeq_fract (b : ℕ) (x : ℝ) (n : ℕ) :
    digitSeq b (Int.fract x) n = digitSeq b x n := by
  simp [digitSeq, Int.fract_fract]

private lemma isNormalInBase_fract_iff (b : ℕ) (x : ℝ) :
    IsNormalInBase b (Int.fract x) ↔ IsNormalInBase b x := by
  simp [IsNormalInBase, digitSeq_fract]

private lemma digitSeq_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hyIrr : Irrational y) (n : ℕ) :
    digitSeq b (1 - y) n = b - 1 - digitSeq b y n := by
  have hb0 : 0 < b := by omega
  have hfract_y : Int.fract y = y := Int.fract_eq_self.mpr ⟨hy0.le, hy1⟩
  have hfract_sub : Int.fract (1 - y) = 1 - y := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  simp only [digitSeq, hfract_y, hfract_sub]
  set B : ℕ := b ^ (n + 1)
  have hB_pos : 0 < B := pow_pos hb0 (n + 1)
  have hBR : (B : ℝ) = (b : ℝ) ^ (n + 1) := by simp [B]
  set u : ℝ := (b : ℝ) ^ (n + 1) * y
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < (B : ℝ) := by
    rw [hBR]
    exact mul_lt_of_lt_one_right (pow_pos (by positivity) _) hy1
  set k : ℕ := ⌊u⌋₊
  have hk_le : (k : ℝ) ≤ u := Nat.floor_le hu_pos.le
  have hlt_k1 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
  have hk_ne : (k : ℝ) ≠ u := by
    intro hku
    apply hyIrr
    refine ⟨(k : ℚ) / (b : ℚ) ^ (n + 1), ?_⟩
    have hbR : (b : ℝ) ≠ 0 := by positivity
    push_cast
    rw [div_eq_iff (pow_ne_zero (n + 1) hbR)]
    linarith [hku]
  have hk_lt_u : (k : ℝ) < u := lt_of_le_of_ne hk_le hk_ne
  have hk_lt_B : k < B := by exact_mod_cast hk_lt_u.trans hu_lt
  have hfloor_sub : ⌊(b : ℝ) ^ (n + 1) * (1 - y)⌋₊ = B - 1 - k := by
    have hmul : (b : ℝ) ^ (n + 1) * (1 - y) = (B : ℝ) - u := by
      rw [hBR]; ring
    rw [hmul, Nat.floor_eq_iff (by linarith)]
    have hcast : ((B - 1 - k : ℕ) : ℝ) = (B : ℝ) - 1 - (k : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; rfl
    rw [hcast]
    constructor <;> linarith
  rw [hfloor_sub]
  set q : ℕ := b ^ n
  have hBq : B = b * q := by simp [B, q, pow_succ']
  set d : ℕ := k / b
  set r : ℕ := k % b
  have hdiv : b * d + r = k := Nat.div_add_mod k b
  have hr : r < b := Nat.mod_lt k hb0
  have hd_lt_q : d < q := by
    by_contra hqd
    have hqd' : q ≤ d := Nat.le_of_not_lt hqd
    have h1 : b * q ≤ b * d := Nat.mul_le_mul_left b hqd'
    omega
  have hmul_q : B = b * (q - 1 - d) + b * d + b := by
    conv_lhs => rw [hBq, show q = (q - 1 - d) + d + 1 by omega]
    ring
  have hsub_nat : B - 1 - k = b * (q - 1 - d) + (b - 1 - r) := by
    omega
  rw [hsub_nat, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private lemma isNormalInBase_of_one_sub {b : ℕ} (hb : 2 ≤ b) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1)
    (hyIrr : Irrational y) (hnorm : IsNormalInBase b (1 - y)) : IsNormalInBase b y := by
  intro k w hw
  let w' : Fin k → ℕ := fun j => b - 1 - w j
  have hw' : ∀ j, w' j < b := fun j => by
    have := hw j
    dsimp [w']
    omega
  have hfilter : ∀ n : ℕ,
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b y (i + j) = w j) =
      (Finset.range n).filter (fun i => ∀ j : Fin k, digitSeq b (1 - y) (i + j) = w' j) := by
    intro n
    refine Finset.filter_congr fun i _ => ?_
    refine forall_congr' fun j => ?_
    have hdig : digitSeq b y (i + j) < b := Nat.mod_lt _ (by omega)
    have hcomp := digitSeq_one_sub hb hy0 hy1 hyIrr (i + j)
    have hwj := hw j
    dsimp [w']
    rw [hcomp]
    omega
  simpa only [hfilter] using hnorm k w' hw'

theorem OMA.solution : OMA.R_AlgebraicNormality_irrational_algebraic_absolutely_normal_R1_H3_R1.H1 := by
  intro h x hxInt hxIrr b hb hnp
  set y : ℝ := Int.fract x
  have hy_nonneg : 0 ≤ y := Int.fract_nonneg x
  have hy_lt_one : y < 1 := Int.fract_lt_one x
  have hyInt : IsIntegral ℤ y := by
    change IsIntegral ℤ (x - ((⌊x⌋ : ℤ) : ℝ))
    exact hxInt.sub isIntegral_algebraMap
  have hyIrr : Irrational y := by
    rintro ⟨q, hq⟩
    apply hxIrr
    refine ⟨q + (⌊x⌋ : ℚ), ?_⟩
    have hy_def : y = x - (⌊x⌋ : ℝ) := rfl
    push_cast
    linarith [hq, hy_def]
  have hy_ne_zero : y ≠ 0 := by
    intro h0
    exact hyIrr ⟨0, by simp [h0]⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy_ne_zero)
  have hy_ne_half : y ≠ 1 / 2 := by
    intro hhalf
    apply hyIrr
    refine ⟨1 / 2, ?_⟩
    push_cast
    linarith [hhalf]
  rw [← isNormalInBase_fract_iff b x]
  rcases lt_or_gt_of_ne hy_ne_half with hy_lt_half | hy_gt_half
  · exact h y hy_pos hy_lt_half hyInt hyIrr b hb hnp
  · have hz_pos : 0 < 1 - y := by linarith
    have hz_lt_half : 1 - y < 1 / 2 := by linarith
    have hzInt : IsIntegral ℤ (1 - y) := isIntegral_one.sub hyInt
    have hzIrr : Irrational (1 - y) := by
      rintro ⟨q, hq⟩
      apply hyIrr
      refine ⟨1 - q, ?_⟩
      push_cast
      linarith [hq]
    exact isNormalInBase_of_one_sub hb hy_pos hy_lt_one hyIrr
      (h (1 - y) hz_pos hz_lt_half hzInt hzIrr b hb hnp)
