import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS

-- Reduction Arxiv.2501.03234.conjecture_4_3.R2
-- Credit: @perturbedmuffin

/-!
# A fixed initial sum and the remaining odd rows

The first 96 odd rows supply more than 31p/10 for p at least 100000.
The infinite hypothesis concerns the sum of the remaining signed rows.
The finite hypothesis has a checked proof in PR #18042.

The floor-sign, row, and harmonic estimates are adapted from merged
reductions of conjectures 1.1 and 4.3 in this file's problem family.
-/

namespace OMA.R_Arxiv_2501_03234_conjecture_4_3_R2

open Finset

/-- Exact checked finite range from the first reduction. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3119 < p → p < 100000 →
    3 * (p : ℤ) < Arxiv.«2501.03234».S p

/-- The signed rows after the first 96 odd rows have small total negative part. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 100000 ≤ p →
    -(p : ℤ) ≤ 10 * ∑ i ∈ Ico 96 (p / 2),
      ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ ((2 * i + 1) * j / p)

lemma floor_eq (h j k : ℕ) : ⌊((h * j : ℚ)) / k⌋₊ = h * j / k := by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]

lemma refl_aux (p h j : ℕ) (hp : p.Prime) (h0 : 0 < h) (hh : h < p) (j0 : 0 < j) (hj : j < p) :
    (p - h) * j / p + h * j / p + 1 = j := by
  have hnd : ¬ p ∣ h * j := by
    intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · exact absurd (Nat.le_of_dvd h0 hd) (by omega)
    · exact absurd (Nat.le_of_dvd j0 hd) (by omega)
  have hr : 0 < h * j % p := Nat.pos_of_ne_zero (fun h' => hnd (Nat.dvd_of_mod_eq_zero h'))
  have e1 := Nat.div_add_mod (h * j) p
  have e2 := Nat.div_add_mod ((p - h) * j) p
  have hr1 := Nat.mod_lt (h * j) hp.pos
  have hr2 := Nat.mod_lt ((p - h) * j) hp.pos
  have hsum : (p - h) * j + h * j = p * j := by rw [← add_mul, Nat.sub_add_cancel hh.le]
  set q1 := h * j / p
  set q2 := (p - h) * j / p
  set r1 := h * j % p
  set r2 := (p - h) * j % p
  have key : p * (q1 + q2) + (r1 + r2) = p * j := by rw [← hsum, ← e1, ← e2]; ring
  have hlt : q1 + q2 < j := by
    by_contra hc; rw [not_lt] at hc
    have : p * j ≤ p * (q1 + q2) := Nat.mul_le_mul_left p hc
    omega
  have hgt : j < q1 + q2 + 2 := by
    by_contra hc; rw [not_lt] at hc
    have : p * (q1 + q2 + 2) ≤ p * j := Nat.mul_le_mul_left p hc
    nlinarith
  omega

lemma S_eq (p : ℕ) (hp : p.Prime) :
    Arxiv.«2501.03234».S p = ∑ a ∈ Ico 1 p, ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) := by
  unfold Arxiv.«2501.03234».S Arxiv.«2501.03234».S'
  have hr : ∀ g : ℕ → ℤ, ∑ h ∈ Ico 1 p, g h = ∑ h ∈ Ico 1 p, g (p - h) := by
    intro g
    rw [Finset.sum_Ico_reflect g 1 (by omega)]
    congr 1
    ext x; simp only [mem_Ico]; omega
  rw [hr]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro j hj
  simp only [mem_Ico] at hh hj
  rw [floor_eq]
  have := refl_aux p h j hp (by omega) (by omega) (by omega) (by omega)
  have e : j + 1 + (p - h) * j / p = h * j / p + 2 * ((p - h) * j / p + 1) := by omega
  rw [e, pow_add, pow_mul]
  simp


lemma neg_one_pow_eq (n : ℕ) : (-1 : ℤ) ^ n = 1 + 2 * ∑ m ∈ Ico 1 (n + 1), (-1 : ℤ) ^ m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), pow_succ]
    linear_combination ih

lemma card_filter_eq (p a m : ℕ) (hp : 0 < p) (ha : 0 < a) (hm1 : 1 ≤ m) (hma : m < a) :
    (((Ico 1 p).filter (fun j => m * p ≤ a * j)).card : ℤ) = ((p : ℤ) - 1) - ((m * p - 1) / a : ℕ) := by
  have hmp : 1 ≤ m * p := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hlt : (m * p - 1) / a < p := by
    rw [Nat.div_lt_iff_lt_mul ha]
    have : m * p ≤ (a - 1) * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (a - 1) * p + p = p * a := by
      cases a with
      | zero => omega
      | succ a => simp only [Nat.add_sub_cancel]; ring
    omega
  have hf : (Ico 1 p).filter (fun j => m * p ≤ a * j) = Ico ((m * p - 1) / a + 1) p := by
    ext j
    simp only [mem_filter, mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, h2⟩
      have : (m * p - 1) / a < j := by
        rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a]; omega
      omega
    · rintro ⟨h1, h2⟩
      have : (m * p - 1) / a < j := by omega
      rw [Nat.div_lt_iff_lt_mul ha, mul_comm j a] at this
      exact ⟨⟨le_trans (Nat.le_add_left 1 _) h1, h2⟩, by omega⟩
  rw [hf, Nat.card_Ico]
  push_cast [Nat.cast_sub (show (m * p - 1) / a + 1 ≤ p by omega)]
  ring

lemma inner_eq (p a : ℕ) (hp : 0 < p) (ha : 0 < a) (_hap : a < p) :
    ∑ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      ((p : ℤ) - 1) * (-1) ^ (a - 1) - 2 * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
  have step : ∀ j ∈ Ico 1 p, (-1 : ℤ) ^ (a * j / p) =
      1 + 2 * ∑ m ∈ Ico 1 a, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) := by
    intro j hj
    simp only [mem_Ico] at hj
    have hlt : a * j / p < a := by
      rw [Nat.div_lt_iff_lt_mul hp]; exact Nat.mul_lt_mul_of_pos_left hj.2 ha
    have hs : (Ico 1 a).filter (fun m => m * p ≤ a * j) = Ico 1 (a * j / p + 1) := by
      ext m
      simp only [mem_filter, mem_Ico]
      have hle : m ≤ a * j / p ↔ m * p ≤ a * j := Nat.le_div_iff_mul_le hp
      omega
    rw [neg_one_pow_eq, ← Finset.sum_filter, hs]
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  have step2 : ∀ m ∈ Ico 1 a, ∑ j ∈ Ico 1 p, (if m * p ≤ a * j then (-1 : ℤ) ^ m else 0) =
      (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) := by
    intro m hm
    simp only [mem_Ico] at hm
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_eq p a m hp ha hm.1 hm.2]
    ring
  rw [Finset.sum_congr rfl step2]
  have h1 := neg_one_pow_eq (a - 1)
  rw [Nat.sub_add_cancel ha] at h1
  rw [h1]
  have e3 : ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * (((p : ℤ) - 1) - ((m * p - 1) / a : ℕ)) =
      ((p : ℤ) - 1) * ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m -
        ∑ m ∈ Ico 1 a, (-1 : ℤ) ^ m * ((m * p - 1) / a : ℕ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [e3, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring


lemma row_even (p a : ℕ) (hp : p.Prime) (ha : 0 < a) (hap : a < p)
    (he : Even a) : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = 0 := by
  have aux (j : ℕ) (hj : j ∈ Ico 1 p) :
      (-1 : ℤ)^(a*(p-j)/p) = -((-1 : ℤ)^(a*j/p)) := by
    rcases mem_Ico.mp hj with ⟨hj1,hjp⟩
    have h := refl_aux p j a hp hj1 hjp ha hap
    rw [mul_comm (p-j) a, mul_comm j a] at h
    obtain ⟨b,hb⟩ := he
    have hpow : (-1 : ℤ)^(a*(p-j)/p) * (-1 : ℤ)^(a*j/p) = -1 := by
      rw [← pow_add, show a*(p-j)/p+a*j/p=2*(b-1)+1 by omega, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℤ (a*j/p) with hh | hh <;> simp [hh] at hpow ⊢ <;> omega
  have href : (∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) = ∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*(p-j)/p) := by
    rw [Finset.sum_Ico_reflect (fun j => (-1 : ℤ)^(a*j/p)) 1 (by omega)]
    congr 1
    ext j
    simp only [mem_Ico]
    omega
  have hneg := Finset.sum_congr (s₁:=Ico 1 p) (s₂:=Ico 1 p) rfl aux
  rw [Finset.sum_neg_distrib] at hneg
  change _ = -(∑ j ∈ Ico 1 p, (-1 : ℤ)^(a*j/p)) at hneg
  omega

lemma floor_gap (p a t : ℕ) (hp : 0 < p) (ha : 0 < a) :
    (((((t+2)*p-1)/a : ℕ) : ℚ) - ((((t+1)*p-1)/a : ℕ) : ℚ)) ≤ (p : ℚ)/a+1 := by
  let x := (t+1)*p-1
  have hnext : (t+2)*p-1=x+p := by
    dsimp [x]
    have h : (t+2)*p=(t+1)*p+p := by ring
    have hh : 0 < (t+1)*p := by positivity
    omega
  rw [hnext]
  have hfirst : a*((x+p)/a) ≤ x+p := by simpa [Nat.mul_comm] using Nat.div_mul_le_self (x+p) a
  have hlast : x < a*(x/a)+a := by
    have h := Nat.div_add_mod x a
    have h' := Nat.mod_lt x ha
    omega
  have hF : (a:ℚ)*(((x+p)/a : ℕ):ℚ) ≤ (x:ℚ)+p := by exact_mod_cast hfirst
  have hL : (x:ℚ) < (a:ℚ)*((x/a : ℕ):ℚ)+a := by exact_mod_cast hlast
  have ha' : (0:ℚ)<a := by exact_mod_cast ha
  rw [div_add_one (by positivity : (a:ℚ) ≠ 0), le_div_iff₀ ha']
  nlinarith

lemma pair_bound (p a k : ℕ) (hp : 0<p) (ha : 0<a) :
    ((∑ m ∈ Ico 1 (2*k+1), (-1:ℤ)^m * ((m*p-1)/a : ℕ) : ℤ) : ℚ)
      ≤ (k:ℚ)*((p:ℚ)/a+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1=(2*k+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega)]
    rw [show 2*k+1+1=2*(k+1) by omega,
      show (-1:ℤ)^(2*k+1) = -1 by rw [pow_succ,pow_mul]; norm_num,
      show (-1:ℤ)^(2*(k+1)) = 1 by rw [pow_mul]; norm_num]
    simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, neg_one_mul, one_mul, Nat.cast_succ]
    have h := floor_gap p a (2*k) hp ha
    rw [show 2*k+2=2*(k+1) by omega] at h
    linarith only [ih,h]

lemma row_lower (p k : ℕ) (hp : 0<p) (ha : 2*k+1 < p) :
    (p:ℚ)/(2*k+1) - (2*k+1) ≤ ((∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p) : ℤ) : ℚ) := by
  have h := inner_eq p (2*k+1) hp (by omega) ha
  change (∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*k+1)*j/p)) = _ at h
  rw [show 2*k+1-1=2*k by omega, pow_mul] at h
  norm_num at h
  rw [h]
  push_cast
  have hb := pair_bound p (2*k+1) k hp (by omega)
  push_cast at hb
  have hdiv : ((p:ℚ)/(2*k+1))*(2*k+1)=p := div_mul_cancel₀ _ (by positivity)
  nlinarith

lemma split_rows {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    ∑ a ∈ Ico 1 (2*n+1), f a =
      (∑ k ∈ range n, f (2*k+1)) + ∑ k ∈ range n, f (2*k+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+1+1 by ring, sum_Ico_succ_top (by omega),
      sum_Ico_succ_top (by omega), ih, sum_range_succ, sum_range_succ]
    ac_rfl

lemma odd_squares (L : ℕ) : ∑ k ∈ range L, ((2:ℚ)*k+1) = (L:ℚ)^2 := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih]; push_cast; ring

lemma tangent (x c : ℚ) (hx : 0 < x) (hc : 0 < c) : 2 / c - x / c ^ 2 ≤ 1 / x := by
  have h : 2 / c - x / c ^ 2 = (2 * c - x) / c ^ 2 := by
    field_simp
  rw [h, div_le_div_iff₀ (by positivity) hx]
  nlinarith [sq_nonneg (x - c)]

lemma lin_sum (c : ℚ) (n : ℕ) :
    ∑ k ∈ range n, (2 * (c + k) + 1) = 2 * c * n + (n : ℚ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- The odd harmonic sum over the block `m ≤ k < 2 * m` is at least `1 / 3`. -/
lemma block (m : ℕ) (hm : 0 < m) :
    (1 : ℚ) / 3 ≤ ∑ k ∈ range m, (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  have h1 : ∀ k ∈ range m,
      2 / (3 * (m : ℚ)) - (2 * ((m : ℚ) + k) + 1) / (3 * (m : ℚ)) ^ 2 ≤
        (1 : ℚ) / (2 * ((m + k : ℕ) : ℚ) + 1) := by
    intro k _
    have h := tangent (2 * ((m : ℚ) + k) + 1) (3 * m) (by positivity) (by positivity)
    push_cast
    exact h
  have h2 := sum_le_sum h1
  rw [sum_sub_distrib, ← sum_div, ← sum_div, lin_sum, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : (m : ℚ) * 2 / (3 * (m : ℚ)) - (2 * (m : ℚ) * m + (m : ℚ) ^ 2) / (3 * (m : ℚ)) ^ 2 =
      1 / 3 := by
    field_simp
    ring
  linarith

lemma harm_pow (j : ℕ) :
    (23 : ℚ) / 15 + (j : ℚ) / 3 ≤ ∑ k ∈ range (3 * 2 ^ j), (1 : ℚ) / (2 * (k : ℚ) + 1) := by
  induction j with
  | zero => norm_num [sum_range_succ]
  | succ j ih =>
    rw [show 3 * 2 ^ (j + 1) = 3 * 2 ^ j + 3 * 2 ^ j by ring, sum_range_add]
    have hb := block (3 * 2 ^ j) (by positivity)
    have hc : ((j + 1 : ℕ) : ℚ) = (j : ℚ) + 1 := by push_cast; ring
    rw [hc]
    linarith


private def floorRow (p i : ℕ) : ℤ := ∑ j ∈ Ico 1 p, (-1 : ℤ)^((2*i+1) * j / p)

theorem S_eq_odd_rows (p : ℕ) (hp : p.Prime) (ho : Odd p) :
    Arxiv.«2501.03234».S p = ∑ i ∈ range (p / 2), floorRow p i := by
  obtain ⟨n, hn⟩ := ho
  have he : p = 2*n+1 := by omega
  subst p
  rw [S_eq (2*n+1) hp, split_rows, show (2*n+1)/2 = n by omega]
  have hz : (∑ k ∈ range n, ∑ j ∈ Ico 1 (2*n+1),
      (-1 : ℤ)^((2*k+2)*j/(2*n+1))) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' := mem_range.mp hi
    exact row_even _ _ hp (by omega) (by omega) ⟨i+1, by omega⟩
  rw [hz, add_zero]
  rfl

theorem first_rows_lower (p : ℕ) (hp : 100000 ≤ p) :
    (31 / 10 : ℚ) * p < ((∑ i ∈ range 96, floorRow p i : ℤ) : ℚ) := by
  have hrow (i : ℕ) (hi : i ∈ range 96) :
      (p : ℚ) * (1 / (2 * (i : ℚ) + 1)) - (2 * (i : ℚ) + 1) ≤ (floorRow p i : ℚ) := by
    have hi' := mem_range.mp hi
    simpa [floorRow, div_eq_mul_inv] using row_lower p i (by omega) (by omega)
  have hh := sum_le_sum hrow
  rw [sum_sub_distrib, ← mul_sum, odd_squares, ← Int.cast_sum] at hh
  have hharm : (16 / 5 : ℚ) ≤ ∑ i ∈ range 96, (1 : ℚ) / (2 * (i : ℚ) + 1) := by
    have h := harm_pow 5
    rw [show (3 * 2 ^ 5 : ℕ) = 96 by decide,
      show (23 : ℚ) / 15 + ((5 : ℕ) : ℚ) / 3 = 16 / 5 by norm_num] at h
    exact h
  have hmul := mul_le_mul_of_nonneg_left hharm (show 0 ≤ (p : ℚ) by positivity)
  have hpQ : (100000 : ℚ) ≤ p := by exact_mod_cast hp
  rw [show (((96 : ℕ) : ℚ)^2) = 9216 by norm_num] at hh
  linarith only [hh, hmul, hpQ]

theorem main : H1 → H2 → type_of% @Arxiv.«2501.03234».conjecture_4_3 := by
  intro h1 h2 p hp ho hgt
  by_cases hsmall : p < 100000
  · exact h1 p hp hgt hsmall
  have hpbig : 100000 ≤ p := by omega
  have hlen : 96 ≤ p/2 := by omega
  have hhead := first_rows_lower p hpbig
  have htail : -(p : ℚ) ≤ 10 * ((∑ i ∈ Ico 96 (p/2), floorRow p i : ℤ) : ℚ) := by
    exact_mod_cast h2 p hp hpbig
  have hs : Arxiv.«2501.03234».S p =
      (∑ i ∈ range 96, floorRow p i) + (∑ i ∈ Ico 96 (p/2), floorRow p i) := by
    rw [S_eq_odd_rows p hp ho, sum_range_add_sum_Ico _ hlen]
  rw [hs]
  have hQ : (3 : ℚ) * p <
      ((∑ i ∈ range 96, floorRow p i : ℤ) : ℚ) +
      ((∑ i ∈ Ico 96 (p/2), floorRow p i : ℤ) : ℚ) := by linarith
  exact_mod_cast hQ

end OMA.R_Arxiv_2501_03234_conjecture_4_3_R2
