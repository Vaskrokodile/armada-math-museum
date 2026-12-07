import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1

-- Reduction aist-latin-square-imbalance-1-mod-3.R1.H2.R1 of step aist-latin-square-imbalance-1-mod-3.R1.H2
-- Credit: @jan23456789

/-!
# Existence of Latin squares of minimum imbalance: reduction to cyclic arrangements

The step asks, for every `n ≡ 1 (mod 3)`, for a Latin square of order `n` with imbalance exactly
`4n(n-1)/9`. The source (arXiv:2603.08322) obtains such squares from *near-perfect permutations*:
bijections `σ` of `Z_n` onto `{0, …, n-1}` for which
`D(t) = ∑_x |σ(x) - σ(x+t)|` takes only the two values `k` and `k + 2`, `k = (n-1)(n+2)/3`,
for every shift `t ≠ 0`. This file proves that reduction in Lean and splits the step:

* `H1`: the finitely many orders `n ≤ 58`;
* `H2`: for `n > 58`, a near-perfect permutation exists (the open question of the source,
  now a statement about one permutation instead of a whole square).

Proof of `main`. For a near-perfect `σ`, put symbol `s` of row `r` in column `σ(s + r)`, that is
`L r c = σ⁻¹(c) - r`. Rows and columns are bijections, and the distance between rows `r₁, r₂` is
`D(r₂ - r₁)`. Hence `x = 3 d - n(n+1)` is `-2` or `4` for every pair of rows, so `3|x| = 8 + x`.
The sum of `x` over all pairs of rows is `0`, because the distances add up to `n²(n²-1)/6`.
Summing gives `3 ∑|x| = 4n(n-1)` and `I(L) = 4n(n-1)/9`.

The lemmas `row_sum`, `double_sum` and `symm_split` are taken from the merged proof of the lower
bound, `proofs/aist-latin-square-imbalance-1-mod-3.R1.H1.lean` (@amp2600).
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

/-- The small orders: for every `n ≡ 1 (mod 3)` with `n ≤ 58` there is a Latin square of order `n`
with imbalance `4n(n-1)/9`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → n ≤ 58 → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

/-- Near-perfect permutations exist for every larger order: for `n ≡ 1 (mod 3)`, `n > 58`, there is
a bijection `σ` of `Fin n` (addition is modulo `n`) such that for every nonzero shift `t` the sum
`∑_x |σ(x) - σ(x+t)|` equals `(n-1)(n+2)/3` or `(n-1)(n+2)/3 + 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 58 < n → ∃ σ : Fin n → Fin n, Function.Bijective σ ∧
    ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)

theorem row_sum (k : ℕ) : 2 * ∑ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) * (k + 1) := by
  have h1 : ∀ i ∈ range k, |(i : ℤ) - k| = (k : ℤ) - i := by
    intro i hi
    have : (i : ℤ) < k := by exact_mod_cast mem_range.mp hi
    rw [abs_of_neg (by linarith)]; ring
  rw [sum_congr rfl h1, sum_sub_distrib, sum_const, card_range]
  have h2 := sum_range_id_mul_two k
  have h3 : (∑ i ∈ range k, (i : ℤ)) * 2 = (k : ℤ) * (k - 1) := by
    have : ((∑ i ∈ range k, i : ℕ) : ℤ) * 2 = ((k * (k - 1) : ℕ) : ℤ) := by exact_mod_cast h2
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · push_cast [Nat.cast_sub hk] at this; linarith
  simp only [nsmul_eq_mul]
  nlinarith [h3]

/-- `3 ∑_{i,j<n} |i - j| = n^3 - n`. -/
theorem double_sum (n : ℕ) :
    3 * ∑ i ∈ range n, ∑ j ∈ range n, |(i : ℤ) - j| = (n : ℤ) ^ 3 - n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    simp only [sum_range_succ (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)]
    rw [sum_add_distrib]
    have hr := row_sum k
    have hr' : 2 * ∑ j ∈ range k, |(k : ℤ) - j| = (k : ℤ) * (k + 1) := by
      rw [← hr]; congr 1; apply sum_congr rfl; intro j _; rw [abs_sub_comm]
    push_cast
    simp only [sub_self, abs_zero, add_zero]
    nlinarith [ih, hr, hr']

theorem symm_split {n : ℕ} (f : Fin n → Fin n → ℤ) (hf : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, f a b = 2 * (∑ a, ∑ b, if a < b then f a b else 0) + ∑ a, f a a := by
  have hpt : ∀ a b, f a b = (if a < b then f a b else 0) + (if b < a then f b a else 0) +
      (if a = b then f a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hf a b]
  have hsw : (∑ a, ∑ b, if b < a then f b a else 0) = ∑ a, ∑ b, if a < b then f a b else 0 :=
    Finset.sum_comm
  have hd : (∑ a : Fin n, ∑ b : Fin n, if a = b then f a b else 0) = ∑ a, f a a := by
    apply sum_congr rfl; intro a _; simp
  calc ∑ a, ∑ b, f a b
      = ∑ a, ∑ b, ((if a < b then f a b else 0) + (if b < a then f b a else 0) +
          (if a = b then f a b else 0)) := by
        apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _; exact hpt a b
    _ = _ := by simp only [sum_add_distrib]; rw [hsw, hd]; ring

/-- The row distance is symmetric (for any array). -/
theorem rowDist_symm {n : ℕ} (L : Fin n → Fin n → Fin n) (a b : Fin n) :
    rowDist L a b = rowDist L b a := by
  unfold rowDist
  rw [Finset.sum_comm]
  apply sum_congr rfl; intro u _; apply sum_congr rfl; intro v _
  by_cases h : L a v = L b u
  · rw [if_pos h, if_pos h.symm, abs_sub_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- A row of a Latin square is at distance `0` from itself. -/
theorem rowDist_self {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L) (a : Fin n) :
    rowDist L a a = 0 := by
  unfold rowDist
  apply sum_eq_zero; intro c₁ _; apply sum_eq_zero; intro c₂ _
  split_ifs with hc
  · have : c₁ = c₂ := (h.1 a).1 hc
    subst this; simp
  · rfl

/-- If every pair of rows has `3 d - n(n+1) ∈ {-2, 4}` and the distances have the right total,
the imbalance is exactly `4n(n-1)/9`. -/
theorem imbalance_eq_of_two_values {n : ℕ} {L : Fin n → Fin n → Fin n} (h : IsLatin L)
    (hT : 3 * ∑ r₁, ∑ r₂, rowDist L r₁ r₂ = n * ((n : ℤ) ^ 3 - n))
    (hx : ∀ r₁ r₂ : Fin n, r₁ < r₂ →
      3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = -2 ∨ 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) = 4) :
    imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  set x : Fin n → Fin n → ℤ := fun r₁ r₂ => 3 * rowDist L r₁ r₂ - (n : ℤ) * (n + 1) with hxdef
  set P : (Fin n → Fin n → ℤ) → ℤ := fun f => ∑ a, ∑ b, if a < b then f a b else 0 with hP
  have hD := symm_split (fun a b => rowDist L a b) (rowDist_symm L)
  simp only [rowDist_self h, sum_const_zero, add_zero] at hD
  have hM := symm_split (n := n) (fun (_ : Fin n) (_ : Fin n) => (1 : ℤ)) (fun _ _ => rfl)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hM
  have hsumx : P x = 3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1) := by
    simp only [hP, hxdef, mul_sum]
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro a _
    rw [← sum_sub_distrib]; apply sum_congr rfl; intro b _
    split_ifs <;> ring
  have hM2 : (2 : ℤ) * P (fun _ _ => 1) = n * n - n := by
    simp only [hP]; linarith
  have hx0 : P x = 0 := by
    rw [hsumx]
    have e1 : (2 : ℤ) * P (fun a b => rowDist L a b) = ∑ a, ∑ b, rowDist L a b := hD.symm
    have : (2 : ℤ) * (3 * P (fun a b => rowDist L a b) - (n : ℤ) * (n + 1) * P (fun _ _ => 1)) = 0 := by
      nlinarith [e1, hM2, hT]
    linarith
  have heq : 3 * P (fun a b => |x a b|) = 8 * P (fun _ _ => 1) + P x := by
    simp only [hP, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro a _; apply sum_congr rfl; intro b _
    split_ifs with hab
    · rcases hx a b hab with h1 | h1
      · have h2 : x a b = -2 := h1
        rw [h2]; norm_num
      · have h2 : x a b = 4 := h1
        rw [h2]; norm_num
    · simp
  have himb : imbalance L = (1 / 3 : ℚ) * (P (fun a b => |x a b|) : ℚ) := by
    simp only [imbalance, hP, hxdef]
    push_cast
    rfl
  rw [himb]
  have hfin : (3 : ℤ) * P (fun a b => |x a b|) = 4 * (n * n - n) := by rw [heq, hx0]; linarith
  have hq : (3 : ℚ) * (P (fun a b => |x a b|) : ℚ) = 4 * (n * n - n) := by exact_mod_cast hfin
  linarith

/-- Row distances of the cyclic square `L r c = e⁻¹(c) - r`. -/
theorem rowDist_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) (r₁ r₂ : Fin n) :
    rowDist (fun r c => e.symm c - r) r₁ r₂ =
      ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)| := by
  unfold rowDist
  have hin : ∀ c₁ : Fin n,
      (∑ c₂ : Fin n, if e.symm c₁ - r₁ = e.symm c₂ - r₂ then |(c₁ : ℤ) - (c₂ : ℤ)| else 0)
        = |(c₁ : ℤ) - ((e (e.symm c₁ + (r₂ - r₁)) : ℕ) : ℤ)| := by
    intro c₁
    have hc : ∀ c₂ : Fin n,
        (e.symm c₁ - r₁ = e.symm c₂ - r₂) ↔ (e (e.symm c₁ + (r₂ - r₁)) = c₂) := by
      intro c₂
      constructor
      · intro hh
        have h2 : e.symm c₂ = e.symm c₁ + (r₂ - r₁) := by
          have h3 : e.symm c₂ = (e.symm c₂ - r₂) + r₂ := by abel
          rw [h3, ← hh]; abel
        rw [← h2]; simp
      · intro hh
        rw [← hh, Equiv.symm_apply_apply]; abel
    simp_rw [hc]
    simp
  simp_rw [hin]
  rw [← Equiv.sum_comp e]
  apply sum_congr rfl; intro x _
  simp

/-- The distances of the cyclic square add up as for every Latin square. -/
theorem total_cyclic {n : ℕ} [NeZero n] (e : Fin n ≃ Fin n) :
    3 * ∑ r₁ : Fin n, ∑ r₂ : Fin n,
        ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
      = n * ((n : ℤ) ^ 3 - n) := by
  have h1 : ∀ r₁ : Fin n,
      ∑ r₂ : Fin n, ∑ x : Fin n, |((e x : ℕ) : ℤ) - ((e (x + (r₂ - r₁)) : ℕ) : ℤ)|
        = ∑ i : Fin n, ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := by
    intro r₁
    rw [Finset.sum_comm]
    rw [← Equiv.sum_comp e (fun i => ∑ j : Fin n, |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)]
    apply sum_congr rfl; intro x _
    exact Equiv.sum_comp (((Equiv.subRight r₁).trans (Equiv.addLeft x)).trans e)
      (fun j => |((e x : ℕ) : ℤ) - ((j : ℕ) : ℤ)|)
  simp_rw [h1]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := double_sum n
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, |(i : ℤ) - j|)] at hd
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j => |((_ : ℕ) : ℤ) - (j : ℤ)|)] at hd
  rw [← hd]; ring

/-- A near-perfect permutation gives a Latin square of minimum imbalance. -/
theorem cyclic {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n, ∀ x, e x = σ x := ⟨Equiv.ofBijective σ hσ, fun _ => rfl⟩
  have hL : IsLatin (fun r c : Fin n => e.symm c - r) := by
    refine ⟨fun r => ?_, fun c => ?_⟩
    · exact (Equiv.subRight r).bijective.comp e.symm.bijective
    · exact (Equiv.subLeft (e.symm c)).bijective
  refine ⟨fun r c => e.symm c - r, hL, ?_⟩
  apply imbalance_eq_of_two_values hL
  · simp_rw [rowDist_cyclic e]
    exact total_cyclic e
  · intro r₁ r₂ hlt
    rw [rowDist_cyclic e]
    have ht : ((r₂ - r₁ : Fin n) : ℕ) ≠ 0 := by
      intro h0
      have h1 : r₂ - r₁ = 0 := Fin.ext (by simpa using h0)
      exact (ne_of_gt hlt) (sub_eq_zero.mp h1)
    have hdvd : (3 : ℤ) ∣ ((n : ℤ) - 1) * (n + 2) := Dvd.dvd.mul_right (by omega) _
    have h3 : ((n : ℤ) - 1) * (n + 2) / 3 * 3 = ((n : ℤ) - 1) * (n + 2) := Int.ediv_mul_cancel hdvd
    have hk : ((n : ℤ) - 1) * (n + 2) = (n : ℤ) * (n + 1) - 2 := by ring
    simp_rw [he]
    rcases hD (r₂ - r₁) ht with h | h
    · left; rw [h]; linarith
    · right; rw [h]; linarith

/-- The shift sums for `t` and `-t` agree. -/
theorem shift_symm {n : ℕ} [NeZero n] (σ : Fin n → Fin n) (t : Fin n) :
    ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| =
      ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)| := by
  rw [← Equiv.sum_comp (Equiv.addRight t)
    (fun x => |((σ x : ℕ) : ℤ) - ((σ (x + (-t)) : ℕ) : ℤ)|)]
  apply sum_congr rfl; intro x _
  simp only [Equiv.coe_addRight, add_neg_cancel_right]
  rw [abs_sub_comm]

/-- Variant of `cyclic`: by symmetry it suffices to check the shifts `t` with `2t ≤ n`. -/
theorem cyclic_half {n : ℕ} (hn : n % 3 = 1) (σ : Fin n → Fin n) (hσ : Function.Bijective σ)
    (hD : ∀ t : Fin n, (t : ℕ) ≠ 0 → 2 * (t : ℕ) ≤ n →
      (∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 ∨
        ∑ x : Fin n, |((σ x : ℕ) : ℤ) - ((σ (x + t) : ℕ) : ℤ)| = ((n : ℤ) - 1) * (n + 2) / 3 + 2)) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  apply cyclic hn σ hσ
  intro t ht
  by_cases h2 : 2 * (t : ℕ) ≤ n
  · exact hD t ht h2
  · have hlt : (t : ℕ) < n := t.isLt
    have hneg : ((-t : Fin n) : ℕ) = n - (t : ℕ) := by
      rw [Fin.val_neg']
      exact Nat.mod_eq_of_lt (by omega)
    have h3 := hD (-t) (by rw [hneg]; omega) (by rw [hneg]; omega)
    rw [shift_symm σ t]
    exact h3

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1.H2 := by
  intro h1 h2 n hn
  by_cases hs : n ≤ 58
  · exact h1 n hn hs
  · obtain ⟨σ, hσ, hD⟩ := h2 n hn (by omega)
    exact cyclic hn σ hσ hD

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1
