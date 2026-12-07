import FormalConjectures.Wikipedia.WeighingMatrix
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.FieldTheory.Finite.GaloisField

/-! A reduction using conference matrices and skew block doubling.

The finite seed weights propagate by direct sum. Above that range, it is enough to
construct conference matrices at the remaining odd cores and to settle the interior
weights in H3 and the small odd-core families of H4. The proof includes Paley's finite-field construction and the conference
normalization of Delsarte, Goethals and Seidel.

Credit: @neiam00. Direct-sum and ordinary doubling helpers adapt the first
reduction of this problem (upstream PR 1256). -/

/- Row-sign normalization for conference matrices in orders divisible by four. -/

open Matrix

namespace ConferenceParity

private theorem signedCounts {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) :
    ∃ a b : ℕ, a + b = s.card ∧ (∑ i ∈ s, f i) = (a : ℤ) - b ∧
      (∏ i ∈ s, f i) = (-1 : ℤ) ^ b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, b, hcard, hsum, hprod⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    rcases hf i (Finset.mem_insert_self i s) with h | h
    · exact ⟨a+1, b, by simp [hi]; omega, by simp [hi, h, hsum]; omega, by simp [hi, h, hprod]⟩
    · exact ⟨a, b+1, by simp [hi]; omega, by simp [hi, h, hsum]; omega,
        by simp [hi, h, hprod, pow_succ]⟩

/-- Row signs making a zero-diagonal conference matrix of order divisible by four skew. -/
theorem rowSigns {m w : ℕ} (A : Matrix (Fin (4*m)) (Fin (4*m)) ℤ)
    (hdiag : ∀ i, A i i = 0)
    (hentry : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (hgram : A * A.transpose = (w : ℤ) • 1) :
    ∃ d : Fin (4*m) → ℤ, (∀ i, d i = 1 ∨ d i = -1) ∧
      ∀ i j, d i * A i j = -(d j * A j i) := by
  classical
  let B := A + 1
  have hb i j : B i j = 1 ∨ B i j = -1 := by
    by_cases h : i = j
    · subst j; simp [B, hdiag]
    · simpa [B, Matrix.one_apply, h] using hentry i j h
  let d i := ∏ j, B i j
  have hd i : d i = 1 ∨ d i = -1 := by
    obtain ⟨a,b,_,_,hp⟩ := signedCounts Finset.univ (B i) (fun j _ => hb i j)
    change (∏ j, B i j) = 1 ∨ (∏ j, B i j) = -1
    rw [hp]
    exact neg_one_pow_eq_or ℤ b
  refine ⟨d, hd, ?_⟩
  intro i j
  by_cases hij : i = j
  · subst j; simp [hdiag]
  let f k := B i k * B j k
  have hf k : f k = 1 ∨ f k = -1 := by
    rcases hb i k with hi | hi <;> rcases hb j k with hj | hj <;> simp [f,hi,hj]
  have hB : B * B.transpose = (w : ℤ) • 1 + A + (A.transpose + 1) := by
    simp [B, Matrix.transpose_add, add_mul, mul_add, hgram, add_assoc, add_comm, add_left_comm]
  have hsum : (∑ k, f k) = A i j + A j i := by
    simpa [f, Matrix.mul_apply, Matrix.one_apply, Matrix.natCast_apply, Matrix.intCast_apply, hij] using congrArg (fun M => M i j) hB
  obtain ⟨a,b,hcard,htotal,hprod⟩ := signedCounts Finset.univ f (fun k _ => hf k)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  rw [hsum] at htotal
  have hrow : d i * d j = (-1 : ℤ)^b := by
    simpa only [d, f, Finset.prod_mul_distrib] using hprod
  rcases hentry i j hij with hx | hx <;> rcases hentry j i (Ne.symm hij) with hy | hy
  all_goals rw [hx,hy] at htotal ⊢
  all_goals first
    | have he : Even b := (Nat.even_iff.mpr (by omega)); rw [he.neg_one_pow] at hrow
    | have ho : Odd b := (Nat.odd_iff.mpr (by omega)); rw [ho.neg_one_pow] at hrow
  all_goals rcases hd i with hi | hi <;> rcases hd j with hj | hj <;> simp_all

end ConferenceParity

/- Align the unique zero in each row of a conference matrix with the diagonal. -/

open WeighingMatrix Matrix
namespace ConferenceCompletion

private theorem uniqueZero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : IsWeighingMatrix (n-1) A) (i : Fin n) :
    ∃! j, A i j = 0 := by
  classical
  have hnorm := congrFun (congrFun hA.2 i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hnorm
  have hsq (j : Fin n) : A i j * A i j = if A i j = 0 then 0 else 1 := by
    rcases hA.1 i j with h | h | h <;> simp [h]
  simp_rw [hsq] at hnorm
  have hnz : (Finset.univ.filter (fun j => A i j ≠ 0)).card = n - 1 := by
    have hsum : (∑ j, if A i j = 0 then (0 : ℤ) else 1) =
        ((Finset.univ.filter (fun j => A i j ≠ 0)).card : ℤ) := by
      simp only [← Finset.sum_boole, ite_not]
    rw [hsum] at hnorm
    exact_mod_cast hnorm
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun j => A i j = 0)
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  change _ + (Finset.univ.filter (fun j => A i j ≠ 0)).card = n at hc
  have hone : (Finset.univ.filter (fun j => A i j = 0)).card = 1 := by omega
  simpa using Finset.card_eq_one_iff_existsUnique.mp hone

private theorem differentZeros {m : ℕ} {A : Matrix (Fin (4*m)) (Fin (4*m)) ℤ}
    (hA : IsWeighingMatrix (4*m-1) A) {i j p : Fin (4*m)} (hij : i ≠ j)
    (hi : ∀ k, A i k = 0 ↔ k = p) (hj : ∀ k, A j k = 0 ↔ k = p) : False := by
  classical
  have hdot := congrFun (congrFun hA.2 i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.one_apply, if_neg hij, smul_eq_mul, mul_zero] at hdot
  have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) hdot
  push_cast at hcast
  have hterm (k : Fin (4*m)) : (A i k : ZMod 2) * (A j k : ZMod 2) =
      if k = p then 0 else 1 := by
    by_cases he : k = p
    · rw [(hi k).mpr he, if_pos he]; simp
    · have hni := (hi k).not.mpr he
      have hnj := (hj k).not.mpr he
      rcases hA.1 i k with h | h | h <;> rcases hA.1 j k with h' | h' | h' <;>
        simp_all
  simp_rw [hterm] at hcast
  have hall : (∑ k : Fin (4*m), (if k = p then (0 : ZMod 2) else 1)) + 1 = 0 := by
    calc
      _ = (∑ k : Fin (4*m), (if k = p then (0 : ZMod 2) else 1)) +
          ∑ k : Fin (4*m), (if k = p then (1 : ZMod 2) else 0) := by simp
      _ = ∑ _ : Fin (4*m), (1 : ZMod 2) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp_all
      _ = 0 := by simp [show (4 : ZMod 2) = 0 by decide]
  rw [hcast] at hall
  simp at hall

private theorem align {m : ℕ} (hm : 0 < m) {A : Matrix (Fin (4*m)) (Fin (4*m)) ℤ}
    (hA : IsWeighingMatrix (4*m-1) A) :
    ∃ B, IsWeighingMatrix (n := 4*m) (4*m-1) B ∧
      (∀ i, B i i = 0) ∧ ∀ i j, i ≠ j → B i j = 1 ∨ B i j = -1 := by
  classical
  choose col hzero huniq using uniqueZero (by omega : 0 < 4*m) hA
  have hz (i k) : A i k = 0 ↔ k = col i := ⟨huniq i k, fun e => e ▸ hzero i⟩
  have hinj : Function.Injective col := by
    intro i j eqcol
    by_contra hne
    exact differentZeros hA hne (hz i) (eqcol ▸ hz j)
  let e := Equiv.ofBijective col ((Finite.injective_iff_bijective).mp hinj)
  let B := A.submatrix id e
  refine ⟨B, ⟨fun i j => hA.1 i (e j), ?_⟩, hzero, ?_⟩
  · change A.submatrix id e * A.transpose.submatrix e id = _
    rw [Matrix.submatrix_mul_equiv]
    simpa using hA.2
  · intro i j hij
    rcases hA.1 i (col j) with h | h | h
    · exact Or.inr h
    · exact (hij (hinj ((hz i _).mp h).symm)).elim
    · exact Or.inl h

/-- A conference matrix of order divisible by four has a skew representative. -/
theorem exists_skew {m : ℕ} (hm : 0 < m)
    (h : ∃ A, IsWeighingMatrix (n := 4*m) (4*m-1) A) :
    ∃ S, IsWeighingMatrix (n := 4*m) (4*m-1) S ∧ S.transpose = -S := by
  obtain ⟨A, hA⟩ := h
  obtain ⟨B, hB, hdiag, hsign⟩ := align hm hA
  obtain ⟨d, hd, hs⟩ := ConferenceParity.rowSigns B hdiag hsign hB.2
  let D := Matrix.diagonal d
  have hD : D * D = 1 := by
    rw [show D = Matrix.diagonal d from rfl, Matrix.diagonal_mul_diagonal]
    change Matrix.diagonal _ = Matrix.diagonal _
    apply congrArg Matrix.diagonal
    funext i
    rcases hd i with hi | hi <;> simp [hi]
  refine ⟨D * B, ⟨?_, ?_⟩, ?_⟩
  · intro i j
    rw [Matrix.diagonal_mul]
    rcases hd i with h | h <;> rcases hB.1 i j with h' | h' | h' <;> simp [h,h']
  · rw [Matrix.transpose_mul, show D.transpose = D from Matrix.diagonal_transpose d,
        Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.2]
    rw [smul_mul_assoc, one_mul, mul_smul_comm, hD]
  · ext i j
    simpa [D, Matrix.diagonal_mul] using hs j i

end ConferenceCompletion

/- Skew doubling realizes every weight below a power-of-two order. Adding the identity
to a skew witness of weight one less than its order gives the full-weight case. -/

namespace WeighingPowerTwo

open Matrix WeighingMatrix

private theorem diag_zero {ι : Type} {A : Matrix ι ι ℤ} (hs : A.transpose = -A) (i : ι) :
    A i i = 0 := by
  have h := congrFun (congrFun hs i) i
  change A i i = -(A i i) at h
  omega

private theorem shift_entries {ι : Type} [DecidableEq ι] {A : Matrix ι ι ℤ}
    (he : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (hs : A.transpose = -A)
    (i j : ι) :
    (-1 ≤ (A + 1) i j ∧ (A + 1) i j ≤ 1) ∧
    (-1 ≤ (A - 1) i j ∧ (A - 1) i j ≤ 1) := by
  by_cases h : i = j
  · subst j
    simp [Matrix.add_apply, Matrix.sub_apply, diag_zero hs]
  · simpa [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, h] using he i j

private theorem double_skew {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {A : Matrix ι ι ℤ} (he : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (hs : A.transpose = -A)
    (hsq : A * A = -((k : ℤ) • 1)) (b : Bool) :
    ∃ D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, (∀ i j, -1 ≤ D i j ∧ D i j ≤ 1) ∧
      D.transpose = -D ∧ D * D = -(((k + k + b.toNat : ℕ) : ℤ) • 1) := by
  have hneg (i j : ι) : -1 ≤ (-A) i j ∧ (-A) i j ≤ 1 := by
    have h := he i j
    simp only [Matrix.neg_apply]
    omega
  cases b
  · refine ⟨fromBlocks A A A (-A), ?_, ?_, ?_⟩
    · rintro (i|i) (j|j)
      exacts [he i j, he i j, he i j, hneg i j]
    · simp [fromBlocks_transpose, fromBlocks_neg, hs]
    · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_neg]
      simp [hsq, add_smul]
  · refine ⟨fromBlocks A (A+1) (A-1) (-A), ?_, ?_, ?_⟩
    · rintro (i|i) (j|j)
      exacts [he i j, (shift_entries he hs i j).1, (shift_entries he hs i j).2, hneg i j]
    · simp [fromBlocks_transpose, fromBlocks_neg, hs, sub_eq_add_neg, add_comm]
    · rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_neg]
      simp [mul_add, add_mul, mul_sub, sub_mul, hsq, add_smul]
      abel_nf
      simp

private theorem reindex_skew {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {k : ℕ} {A : Matrix ι ι ℤ} (he : ∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) (hs : A.transpose = -A)
    (hsq : A * A = -((k : ℤ) • 1)) (e : κ ≃ ι) :
    (∀ i j, -1 ≤ (A.submatrix e e) i j ∧ (A.submatrix e e) i j ≤ 1) ∧
      (A.submatrix e e).transpose = -(A.submatrix e e) ∧
      A.submatrix e e * A.submatrix e e = -((k : ℤ) • 1) := by
  refine ⟨fun i j ↦ he (e i) (e j), ?_, ?_⟩
  · rw [transpose_submatrix, hs]
    rfl
  · rw [submatrix_mul_equiv, hsq]
    change -((k : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e) = _
    rw [submatrix_one_equiv]

private theorem scaled_succ (d x : ℕ) :
    2 ^ (d + 1) * x = 2 ^ d * x + 2 ^ d * x := by
  rw [pow_succ]
  ring

theorem exists_skew_dyadic {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsWeighingMatrix k A) (hsA : A.transpose = -A)
    (t r : ℕ) (hr : r < 2 ^ t) :
    ∃ D : Matrix (Fin (2 ^ t * n)) (Fin (2 ^ t * n)) ℤ,
      (∀ i j, -1 ≤ D i j ∧ D i j ≤ 1) ∧ D.transpose = -D ∧
        D * D = -(((2 ^ t * k + r : ℕ) : ℤ) • 1) := by
  induction t generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    rw [show 2 ^ 0 * n = n by simp, show 2 ^ 0 * k + 0 = k by simp]
    refine ⟨A, ?_, hsA, ?_⟩
    · intro i j
      have h := hA.1 i j
      omega
    · have h := hA.2
      rw [hsA, mul_neg] at h
      exact neg_eq_iff_eq_neg.mp h
  | succ t ih =>
    rw [pow_succ] at hr
    obtain ⟨M, he, hs, hsq⟩ := ih (r / 2) (by omega)
    let b := decide (r % 2 = 1)
    have hb : (2 ^ t * k + r / 2) + (2 ^ t * k + r / 2) + b.toNat =
        2 ^ (t + 1) * k + r := by
      dsimp [b]
      rw [scaled_succ]
      by_cases h : r % 2 = 1 <;> simp [h] <;> omega
    obtain ⟨D, heD, hsD, hsqD⟩ := double_skew he hs hsq b
    rw [hb] at hsqD
    let e : Fin (2 ^ (t + 1) * n) ≃ Fin (2 ^ t * n) ⊕ Fin (2 ^ t * n) :=
      (finCongr (scaled_succ t n)).trans finSumFinEquiv.symm
    exact ⟨_, reindex_skew heD hsD hsqD e⟩

theorem exists_weighing_dyadic_interval {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsWeighingMatrix k A) (hs : A.transpose = -A) (t w : ℕ)
    (hl : 2 ^ t * k ≤ w) (hu : w ≤ 2 ^ t * (k + 1)) :
    ∃ W, IsWeighingMatrix (n := 2 ^ t * n) w W := by
  rw [Nat.mul_add_one] at hu
  have hp : 0 < 2 ^ t := by positivity
  by_cases h : w = 2 ^ t * k + 2 ^ t
  · obtain ⟨M, he, hsk, hsq⟩ := exists_skew_dyadic hA hs t (2 ^ t - 1) (by omega)
    refine ⟨M + 1, ?_, ?_⟩
    · intro i j
      have h := (shift_entries he hsk i j).1
      omega
    · have hx : ((2 ^ t * k + (2 ^ t - 1) : ℕ) : ℤ) + 1 = (w : ℤ) := by omega
      rw [transpose_add, transpose_one, hsk, add_mul, mul_add, mul_neg, hsq]
      simp only [neg_neg, mul_one, one_mul]
      rw [← hx, add_smul, one_smul]
      abel
  · obtain ⟨M, he, hsk, hsq⟩ := exists_skew_dyadic hA hs t (w - 2 ^ t * k) (by omega)
    rw [show 2 ^ t * k + (w - 2 ^ t * k) = w by omega] at hsq
    refine ⟨M, ?_, ?_⟩
    · intro i j
      have h := he i j
      omega
    · rw [hsk, mul_neg, hsq, neg_neg]

theorem exists_dyadic_conference_interval {q : ℕ} {A : Matrix (Fin (4 * q)) (Fin (4 * q)) ℤ}
    (hA : IsWeighingMatrix (4 * q - 1) A) (hs : A.transpose = -A) (t w : ℕ)
    (hl : 2 ^ t * (4 * q - 1) ≤ w) (hu : w ≤ 2 ^ t * (4 * q)) :
    ∃ W, IsWeighingMatrix (n := 2 ^ t * (4 * q)) w W :=
  exists_weighing_dyadic_interval hA hs t w hl
    (hu.trans (Nat.mul_le_mul_left _ (by omega)))

theorem exists_skew_power_two (d k : ℕ) (hk : k < 2 ^ d) :
    ∃ A : Matrix (Fin (2 ^ d)) (Fin (2 ^ d)) ℤ,
      (∀ i j, -1 ≤ A i j ∧ A i j ≤ 1) ∧
      A.transpose = -A ∧ A * A = -((k : ℤ) • 1) := by
  have h := exists_skew_dyadic (isWeighingMatrix_zero 1) (by simp) d k hk
  rw [Nat.mul_one] at h
  simpa using h

theorem exists_weighing_power_two (d w : ℕ) (hw : w ≤ 2 ^ d) :
    ∃ W, IsWeighingMatrix (n := 2 ^ d) w W := by
  have h := exists_weighing_dyadic_interval (isWeighingMatrix_zero 1) (by simp) d w
    (by simp) (by simpa using hw)
  rw [Nat.mul_one] at h
  exact h

end WeighingPowerTwo

/- The quadratic-character conference matrix on the projective line over a finite field. -/

open Matrix
namespace PaleyConference

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem correlation (hchar : ringChar F ≠ 2) {a b : F} (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-b) = -1 := by
  let χ := quadraticChar F
  have hdiff : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let e := (Equiv.mulLeft₀ (b-a) hdiff).trans (Equiv.addLeft a)
  have he (t : F) : e t = a + (b-a)*t := rfl
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by
    simpa only [← pow_two] using MulChar.isQuadratic_iff_sq_eq_one.mp (quadraticChar_isQuadratic F))
  have hJ := jacobiSum_nontrivial_inv (quadraticChar_ne_one hchar)
  change jacobiSum χ χ⁻¹ = -χ (-1) at hJ
  rw [hinv] at hJ
  have hterm (t : F) : χ (e t-a) * χ (e t-b) = χ (-1) * (χ t * χ (1-t)) := by
    rw [he,show a+(b-a)*t-a = (b-a)*t by ring,
      show a+(b-a)*t-b = (b-a)*(-1)*(1-t) by ring, map_mul, map_mul, map_mul]
    have hs : χ (b-a)^2 = 1 := quadraticChar_sq_one hdiff
    calc
      _ = χ (b-a)^2 * (χ (-1) * (χ t * χ (1-t))) := by ring
      _ = _ := by rw [hs,one_mul]
  calc
    _ = ∑ t, χ (e t-a) * χ (e t-b) := (e.sum_comp (fun x => χ (x-a) * χ (x-b))).symm
    _ = χ (-1)*jacobiSum χ χ := by simp only [hterm, jacobiSum, Finset.mul_sum]
    _ = -1 := by rw [hJ,mul_neg, ← pow_two, quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)]

private theorem squares (a : F) : ∑ x : F, quadraticChar F (x-a) * quadraticChar F (x-a) =
    (Fintype.card F : ℤ) - 1 := by
  calc
    _ = ∑ x : F, (1 - if x = a then (1 : ℤ) else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : x = a
      · simp [h]
      · simpa [h, ← pow_two] using quadraticChar_sq_one (sub_ne_zero.mpr h)
    _ = _ := by simp [Finset.sum_sub_distrib]

private theorem fieldMatrix (hchar : ringChar F ≠ 2) :
    ∃ W, WeighingMatrix.IsWeighingMatrix (n := Fintype.card F + 1) (Fintype.card F) W := by
  classical
  let χ := quadraticChar F
  let C : Matrix (Option F) (Option F) ℤ
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => χ (b-a)
  have hsum (a : F) : (∑ x : F, χ (x-a)) = 0 := by
    calc
      _ = ∑ x : F, χ x := (Equiv.subRight a).sum_comp χ
      _ = _ := quadraticChar_sum_zero hchar
  have hgram : C * C.transpose = (Fintype.card F : ℤ) • 1 := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [Matrix.transpose_apply]
    cases i with
    | none => cases j with
      | none => simp [C]
      | some b => simpa [C,Matrix.one_apply] using hsum b
    | some a => cases j with
      | none => simpa [C,Matrix.one_apply] using hsum a
      | some b =>
        by_cases h : a=b
        · subst b
          change 1 * 1 + (∑ x, quadraticChar F (x-a) * quadraticChar F (x-a)) = _
          rw [squares]
          simp
        · change 1 * 1 + (∑ x, quadraticChar F (x-a) * quadraticChar F (x-b)) = _
          rw [correlation hchar h]
          simp [h]
  let e : Fin (Fintype.card F + 1) ≃ Option F := (finCongr (Fintype.card_option (α := F)).symm).trans
    (Fintype.equivFin (Option F)).symm
  refine ⟨C.submatrix e e,?_,?_⟩
  · intro i j
    change C (e i) (e j) = -1 ∨ C (e i) (e j) = 0 ∨ C (e i) (e j) = 1
    cases e i with
    | none => cases e j <;> simp [C]
    | some a => cases e j with
      | none => simp [C]
      | some b =>
        rcases quadraticChar_isQuadratic F (b-a) with h | h | h
        exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
  · change C.submatrix e e * C.transpose.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv,hgram]
    change (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

/-- For every odd prime power `q`, there is a conference matrix of order `q + 1`. -/
theorem ofPrimePow {q : ℕ} (hq : IsPrimePow q) (ho : Odd q) :
    ∃ W, WeighingMatrix.IsWeighingMatrix (n := q + 1) q W := by
  classical
  obtain ⟨p,k,hp,hk,hqk⟩ := (isPrimePow_nat_iff q).mp hq
  let _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite _
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hqk]
  have hchar : ringChar F ≠ 2 := by
    intro h
    have hh := FiniteField.even_card_of_char_two h
    rw [hcard] at hh
    have := Nat.odd_iff.mp ho
    omega
  rw [← hcard]
  exact fieldMatrix hchar

end PaleyConference

/- A weighing matrix gives a skew weighing matrix of the same weight and twice its order. -/

open Matrix WeighingMatrix

namespace SkewLift

private theorem reverse_gram {n w : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hw : 0 < w) (hA : A * A.transpose = (w : ℤ) • 1) :
    A.transpose * A = (w : ℤ) • 1 := by
  let f := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
  let B := f A
  have hr : B * B.transpose = (w : ℚ) • 1 := by
    change f A * f A.transpose = _
    rw [← map_mul, hA]
    simp
    ext i j
    by_cases e : i = j <;> simp [Matrix.natCast_apply, e]
  have hne : (w : ℚ) ≠ 0 := by positivity
  have hprod : B * ((w : ℚ)⁻¹ • B.transpose) = 1 := by
    rw [mul_smul_comm, hr, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hr' := mul_eq_one_comm.mp hprod
  rw [smul_mul_assoc] at hr'
  have hh := congrArg (fun X : Matrix (Fin n) (Fin n) ℚ => (w : ℚ) • X) hr'
  simp only [smul_smul, mul_inv_cancel₀ hne, one_smul] at hh
  ext i j
  have hij := congrFun (congrFun hh i) j
  change ((f A.transpose * f A) i j) = _ at hij
  rw [← map_mul] at hij
  change (((A.transpose * A) i j : ℤ) : ℚ) = _ at hij
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at hij ⊢
  by_cases he : i = j <;> simp [he] at hij ⊢ <;> exact_mod_cast hij

theorem lift {n w : ℕ} (hw : 0 < w) {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsWeighingMatrix w A) :
    ∃ S, IsWeighingMatrix (n := n+n) w S ∧ S.transpose = -S := by
  let T := fromBlocks 0 A (-A.transpose) 0
  let e := (finSumFinEquiv (m := n) (n := n)).symm
  have hT : T * T.transpose = (w : ℤ) • 1 := by
    simp [T, fromBlocks_transpose, fromBlocks_multiply, hA.2, reverse_gram hw hA.2,
      ← fromBlocks_one, fromBlocks_smul]
  refine ⟨T.submatrix e e, ⟨?_, ?_⟩, ?_⟩
  · have he (i j : Fin n ⊕ Fin n) : T i j = -1 ∨ T i j = 0 ∨ T i j = 1 := by
      rcases i with i|i <;> rcases j with j|j
      exacts [Or.inr (Or.inl rfl), hA.1 i j, hA.neg.1 j i, Or.inr (Or.inl rfl)]
    exact fun i j => he (e i) (e j)
  · rw [transpose_submatrix, submatrix_mul_equiv, hT]
    change (w : ℤ) • (1 : Matrix (Fin n ⊕ Fin n) _ ℤ).submatrix e e = _
    rw [submatrix_one_equiv]
  · have ht : T.transpose = -T := by simp [T, fromBlocks_transpose, fromBlocks_neg]
    rw [transpose_submatrix, ht]
    rfl

end SkewLift

namespace OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2

open WeighingMatrix Matrix

private theorem pack {ι : Type} [Fintype ι] [DecidableEq ι] {n w : ℕ}
    (e : Fin n ≃ ι) (M : Matrix ι ι ℤ)
    (entries : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1)
    (gram : M * M.transpose = (w : ℤ) • 1) :
    ∃ W, IsWeighingMatrix (n := n) w W := by
  refine ⟨M.submatrix e e, fun i j => entries (e i) (e j), ?_⟩
  change M.submatrix e e * M.transpose.submatrix e e = _
  rw [submatrix_mul_equiv, gram]
  change (w : ℤ) • (1 : Matrix ι ι ℤ).submatrix e e = _
  rw [submatrix_one_equiv]

private theorem addOrders {a b w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    {B : Matrix (Fin b) (Fin b) ℤ} (ha : IsWeighingMatrix w A) (hb : IsWeighingMatrix w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  apply pack finSumFinEquiv.symm (fromBlocks A 0 0 B)
  · rintro (i|i) (j|j)
    exacts [ha.1 i j, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hb.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2, hb.2,
      ← fromBlocks_one, fromBlocks_smul]

private theorem doubleWeight {a w : ℕ} {A : Matrix (Fin a) (Fin a) ℤ}
    (ha : IsWeighingMatrix w A) :
    ∃ W, IsWeighingMatrix (n := a + a) (w + w) W := by
  apply pack finSumFinEquiv.symm (fromBlocks A A A (-A))
  · rintro (i|i) (j|j)
    exacts [ha.1 i j, ha.1 i j, ha.1 i j, ha.neg.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2,
      ← fromBlocks_one, fromBlocks_smul]

private theorem transport {n k targetN targetK : ℕ} (hn : n = targetN) (hk : k = targetK)
    (h : ∃ W, IsWeighingMatrix (n := n) k W) : ∃ W, IsWeighingMatrix (n := targetN) targetK W := by
  subst targetN targetK
  exact h

/-- Finite seeds. The inequalities force the multiplier to be at most 27. -/
def H1 : Prop := ∀ m w : ℕ, 0 < m → w ≤ 56 → 4*(m/2) < w → w ≤ 4*m →
    ∃ W, IsWeighingMatrix (n := 4*m) w W

/-- The conference boundary at odd cores outside the seed and Paley families. -/
def H2 : Prop := ∀ q : ℕ, Odd q → 56 < 4*q-1 → ¬ IsPrimePow (4*q-1) →
    ∃ W, IsWeighingMatrix (n := 4*q) (4*q-1) W

/-- Interior weights after factoring the multiplier as a power of two times an odd core. -/
def H3 : Prop := ∀ q t w : ℕ, 5 < q → Odd q → 56 < w →
    (match t with
      | 0 => 4 * (q / 2) < w
      | s+1 => Odd w ∧ 2^s*(4*q+1) < w) →
    w < 2^t*(4*q-1) → ∃ W, IsWeighingMatrix (n := 2^t*(4*q)) w W

/-- All weights at the orders obtained by doubling 24 or 40 any number of times. -/
def H4 : Prop := ∀ n : ℕ, (n = 24 ∨ n = 40) → ∀ t w : ℕ, w ≤ 2^t*n →
    ∃ W, IsWeighingMatrix (n := 2^t*n) w W

theorem coreConference (hsmall : H1) (hconf : H2) {q : ℕ} (hq : Odd q) :
    ∃ W, IsWeighingMatrix (n := 4*q) (4*q-1) W := by
  have hpos := hq.pos
  by_cases hs : 4*q-1 ≤ 56
  · exact hsmall q (4*q-1) hpos hs (by omega) (by omega)
  by_cases hp : IsPrimePow (4*q-1)
  · exact transport (by omega) rfl (PaleyConference.ofPrimePow hp (Nat.odd_iff.mpr (by omega)))
  · exact hconf q hq (by omega) hp

theorem main : H1 → H2 → H3 → H4 → type_of% @WeighingMatrix.weighing_matrix_conjecture := by
  intro small hc hi hcores m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro w hm hw
    by_cases hz : w = 0
    · subst w
      exact ⟨0, isWeighingMatrix_zero _⟩
    by_cases hs : w ≤ 4*(m/2)
    · obtain ⟨A, hA⟩ := ih (m/2) (by omega) w (by omega) hs
      obtain ⟨B, hB⟩ := ih (m-m/2) (by omega) w (by omega) (by omega)
      exact transport (by omega) rfl (addOrders hA hB)
    by_cases hsmall : w ≤ 56
    · exact small m w hm hsmall (by omega) hw
    by_cases he : Even m ∧ Even w
    · obtain ⟨a, ha⟩ := he.1
      obtain ⟨b, hb⟩ := he.2
      obtain ⟨A, hA⟩ := ih a (by omega) b (by omega) (by omega)
      exact transport (by omega) (by omega) (doubleWeight hA)
    obtain ⟨t,q,hq,hfac⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
    have hn : 2^t*(4*q) = 4*m := by rw [hfac]; ring
    by_cases hqone : q = 1
    · have hpow : 2^(t+2) = 4*m := by rw [hfac,hqone,pow_add]; ring
      exact transport hpow rfl (WeighingPowerTwo.exists_weighing_power_two (t+2) w (by omega))
    have hqgt : 1 < q := by obtain ⟨a,ha⟩ := hq; omega
    by_cases hqsmall : q ≤ 5
    · cases t with
      | zero => simp at hfac; omega
      | succ t =>
        have hwhich : 2*(4*q) = 24 ∨ 2*(4*q) = 40 := by
          obtain ⟨k,hk⟩ := hq
          omega
        have horder : 2^t*(2*(4*q)) = 4*m := by rw [← hn, pow_succ, Nat.mul_assoc]
        exact transport horder rfl (hcores _ hwhich t w (by omega))
    have hqbig : 5 < q := by omega
    apply transport hn rfl
    by_cases htop : 2^t*(4*q-1) ≤ w
    · obtain ⟨S,hS,hskew⟩ := ConferenceCompletion.exists_skew (by omega) (coreConference small hc hq)
      exact WeighingPowerTwo.exists_dyadic_conference_interval hS hskew t w htop (by omega)
    · cases t with
      | zero =>
        exact hi q 0 w hqbig hq (by omega)
          (by simp at hfac; omega) (by omega)
      | succ s =>
        have hev : Even m := by rw [hfac,pow_succ]; exact (even_two.mul_left _).mul_right _
        have how : Odd w := Nat.not_even_iff_odd.mp (fun h => he ⟨hev,h⟩)
        by_cases hband : w ≤ 2^s*(4*q+1)
        · have half : m / 2 = 2^s*q := by
            rw [hfac, pow_succ, mul_right_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
          have hlow : 2^s*(4*q) ≤ w := by
            rw [half] at hs
            rw [show 2^s*(4*q) = 4*(2^s*q) by ring]
            omega
          have hqlt : q < m := by
            have hp : 0 < 2^s := by positivity
            have hmul : q ≤ 2^s*q := Nat.le_mul_of_pos_left q hp
            rw [hfac,pow_succ,mul_right_comm]
            omega
          obtain ⟨A,hA⟩ := ih q hqlt (4*q) (by omega) le_rfl
          obtain ⟨S,hS,hskew⟩ := SkewLift.lift (by omega) hA
          apply transport (show 2^s*(4*q+4*q) = 2^(s+1)*(4*q) by rw [pow_succ]; ring) rfl
          exact WeighingPowerTwo.exists_weighing_dyadic_interval hS hskew s w hlow hband
        · exact hi q (s+1) w hqbig hq (by omega) ⟨how,by omega⟩ (by omega)

end OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2
