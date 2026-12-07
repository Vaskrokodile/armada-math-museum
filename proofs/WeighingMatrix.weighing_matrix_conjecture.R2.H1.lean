import OMAReductions.R_WeighingMatrix_weighing_matrix_conjecture_R2

/-! Proof of H1 of WeighingMatrix.weighing_matrix_conjecture.R2 via Goethals-Seidel
4-circulant matrices, Paley conference matrices, dyadic skew doubling, direct sums,
and Kronecker products with W(4,3) and W(4,4). -/

open WeighingMatrix Matrix

namespace H1Proof

private def codeOfInt (x : ℤ) : ℕ :=
  if x == 1 then 1 else if x == -1 then 2 else 0

private def intOfCode : ℕ → ℤ
  | 1 => 1
  | 2 => -1
  | _ => 0

private def okInt (x : ℤ) : Bool :=
  x == -1 || x == 0 || x == 1

private def mulPlusOne : ℕ → ℕ → ℕ
  | 1, 1 => 2
  | 2, 2 => 2
  | 1, 2 => 0
  | 2, 1 => 0
  | _, _ => 1

private def sqCode : ℕ → ℕ
  | 1 => 1
  | 2 => 1
  | _ => 0

private def sumSqCode : List ℕ → ℕ
  | [] => 0
  | x :: xs => sqCode x + sumSqCode xs

private def dotPlusOne : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => mulPlusOne x y + dotPlusOne xs ys
  | _, _ => 0

private def rot1 : List ℕ → List ℕ
  | [] => []
  | x :: xs => xs ++ [x]

private def checkShifts (m : ℕ) (ca cb cc cd : List ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | s + 1, ra, rb, rc, rd =>
    let ra' := rot1 ra
    let rb' := rot1 rb
    let rc' := rot1 rc
    let rd' := rot1 rd
    (dotPlusOne ca ra' + dotPlusOne cb rb' + dotPlusOne cc rc' + dotPlusOne cd rd' == 4 * m) &&
    checkShifts m ca cb cc cd s ra' rb' rc' rd'

private def checkGS (m w : ℕ) (a b c d : List ℤ) : Bool :=
  let ca := a.map codeOfInt
  let cb := b.map codeOfInt
  let cc := c.map codeOfInt
  let cd := d.map codeOfInt
  0 < m &&
  a.length == m && b.length == m && c.length == m && d.length == m &&
  a.all okInt && b.all okInt && c.all okInt && d.all okInt &&
  sumSqCode ca + sumSqCode cb + sumSqCode cc + sumSqCode cd == w &&
  checkShifts m ca cb cc cd (m / 2) ca cb cc cd

private lemma intOfCode_codeOfInt {x : ℤ} (hx : okInt x = true) : intOfCode (codeOfInt x) = x := by
  simp only [okInt, Bool.or_eq_true, beq_iff_eq] at hx
  rcases hx with (rfl | rfl) | rfl <;> decide

private lemma okInt_get (v : List ℤ) (hv : v.all okInt = true) (i : ℕ) :
    v[i]?.getD 0 = -1 ∨ v[i]?.getD 0 = 0 ∨ v[i]?.getD 0 = 1 := by
  cases h : v[i]? with
  | none => simp
  | some x =>
    have hx : x ∈ v := List.mem_of_getElem? h
    have hok := List.all_eq_true.mp hv x hx
    simp only [okInt, Bool.or_eq_true, beq_iff_eq] at hok
    rcases hok with (h1 | h1) | h1 <;> simp [h1]

private lemma mulPlusOne_eq (c₁ c₂ : ℕ) :
    (mulPlusOne c₁ c₂ : ℤ) = intOfCode c₁ * intOfCode c₂ + 1 := by
  rcases c₁ with _ | _ | _ | c₁ <;> rcases c₂ with _ | _ | _ | c₂ <;>
    first | decide | simp [mulPlusOne, intOfCode]

private lemma sqCode_eq (c : ℕ) : (sqCode c : ℤ) = intOfCode c * intOfCode c := by
  rcases c with _ | _ | _ | c <;> first | decide | simp [sqCode, intOfCode]

private lemma sumSqCode_eq_sum : ∀ (v : List ℤ) (m : ℕ),
    v.length = m → v.all okInt = true →
    (sumSqCode (v.map codeOfInt) : ℤ) = ∑ i : Fin m, v[i.val]?.getD 0 * v[i.val]?.getD 0
  | [], m, hv, _ => by simp at hv; subst m; simp [sumSqCode]
  | x :: xs, m, hv, hok => by
    cases m with
    | zero => simp at hv
    | succ m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hv
      simp only [List.all_cons, Bool.and_eq_true] at hok
      rw [List.map_cons, sumSqCode, Nat.cast_add, sqCode_eq, intOfCode_codeOfInt hok.1,
        Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      rw [sumSqCode_eq_sum xs m hv hok.2]

private lemma dotPlusOne_eq_sum : ∀ (u v : List ℕ) (m : ℕ),
    u.length = m → v.length = m →
    (dotPlusOne u v : ℤ) = ∑ i : Fin m, (intOfCode (u[i.val]?.getD 0) * intOfCode (v[i.val]?.getD 0) + 1)
  | [], v, m, hu, hv => by simp at hu; subst m; simp [dotPlusOne]
  | x :: xs, [], m, hu, hv => by simp at hu hv; omega
  | x :: xs, y :: ys, m, hu, hv => by
    cases m with
    | zero => simp at hu
    | succ m =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hu hv
      rw [dotPlusOne, Nat.cast_add, mulPlusOne_eq, Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.getD_some]
      rw [dotPlusOne_eq_sum xs ys m hu hv]

private lemma rot1_length (v : List ℕ) : (rot1 v).length = v.length := by
  cases v with
  | nil => rfl
  | cons x xs => simp [rot1]

private lemma rot1_getElem? (v : List ℕ) (m i : ℕ) (hv : v.length = m) (hi : i < m) :
    (rot1 v)[i]?.getD 0 = v[(i + 1) % m]?.getD 0 := by
  cases v with
  | nil => simp at hv; omega
  | cons x xs =>
    simp only [List.length_cons] at hv
    simp only [rot1]
    by_cases h : i < xs.length
    · rw [List.getElem?_append_left h]
      have hmod : (i + 1) % m = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod, List.getElem?_cons_succ]
    · have hieq : i = xs.length := by omega
      subst hieq
      rw [List.getElem?_append_right (le_refl _)]
      have hmod : (xs.length + 1) % m = 0 := by rw [← hv, Nat.mod_self]
      rw [hmod]
      simp

private lemma rot1_iter_length (v : List ℕ) (t : ℕ) : (rot1^[t] v).length = v.length := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih => simp [rot1_length, ih]

private lemma rot1_iter_getElem? (v : List ℕ) (m t i : ℕ) (hm : 0 < m) (hv : v.length = m) (hi : i < m) :
    (rot1^[t] v)[i]?.getD 0 = v[(i + t) % m]?.getD 0 := by
  induction t generalizing i with
  | zero => simp [Nat.mod_eq_of_lt hi]
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rw [rot1_getElem? (rot1^[t] v) m i (by rw [rot1_iter_length, hv]) hi]
    rw [ih ((i + 1) % m) (Nat.mod_lt _ hm)]
    congr 2
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]

private lemma checkShifts_spec (m : ℕ) (ca cb cc cd : List ℕ) :
    ∀ k t (ra rb rc rd : List ℕ),
      ra = rot1^[t] ca → rb = rot1^[t] cb → rc = rot1^[t] cc → rd = rot1^[t] cd →
      checkShifts m ca cb cc cd k ra rb rc rd = true →
      ∀ s, 1 ≤ s → s ≤ k →
        dotPlusOne ca (rot1^[t + s] ca) + dotPlusOne cb (rot1^[t + s] cb) +
        dotPlusOne cc (rot1^[t + s] cc) + dotPlusOne cd (rot1^[t + s] cd) = 4 * m
  | 0, _, _, _, _, _, _, _, _, _, hc, s, hs1, hs2 => by omega
  | k + 1, t, ra, rb, rc, rd, hra, hrb, hrc, hrd, hc, s, hs1, hs2 => by
    simp only [checkShifts, Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨hhead, htail⟩
    by_cases hs : s = 1
    · subst s
      rw [hra, hrb, hrc, hrd] at hhead
      simpa only [Function.iterate_succ_apply', Nat.add_comm] using hhead
    · have ha' : rot1 ra = rot1^[t + 1] ca := by rw [hra]; exact (Function.iterate_succ_apply' rot1 t ca).symm
      have hb' : rot1 rb = rot1^[t + 1] cb := by rw [hrb]; exact (Function.iterate_succ_apply' rot1 t cb).symm
      have hc' : rot1 rc = rot1^[t + 1] cc := by rw [hrc]; exact (Function.iterate_succ_apply' rot1 t cc).symm
      have hd' : rot1 rd = rot1^[t + 1] cd := by rw [hrd]; exact (Function.iterate_succ_apply' rot1 t cd).symm
      have hrec := checkShifts_spec m ca cb cc cd k (t + 1) (rot1 ra) (rot1 rb) (rot1 rc) (rot1 rd)
        ha' hb' hc' hd' htail (s - 1) (by omega) (by omega)
      rwa [show t + 1 + (s - 1) = t + s by omega] at hrec

private def listFun (m : ℕ) (v : List ℤ) : Fin m → ℤ := fun i => v[i.val]?.getD 0

private def circ (m : ℕ) (f : Fin m → ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => f (j - i)

private def backPerm (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if i + j = 0 then 1 else 0

private lemma circ_transpose {m : ℕ} [NeZero m] (f : Fin m → ℤ) :
    (circ m f).transpose = circ m (fun k => f (-k)) := by
  ext i j; simp [circ, neg_sub]

private lemma circ_mul_comm {m : ℕ} [NeZero m] (f g : Fin m → ℤ) :
    circ m f * circ m g = circ m g * circ m f := by
  ext i j
  simp only [Matrix.mul_apply, circ, Matrix.of_apply]
  have he : ∑ k : Fin m, f (k - i) * g (j - k) =
      ∑ k : Fin m, f ((j + i - k) - i) * g (j - (j + i - k)) :=
    (Fintype.sum_equiv (Equiv.subLeft (j + i)) _ _ fun _ => rfl).symm
  rw [he]
  apply Finset.sum_congr rfl
  intro k _
  have h1 : j + i - k - i = j - k := by abel
  have h2 : j - (j + i - k) = k - i := by abel
  rw [h1, h2, mul_comm]

private lemma backPerm_transpose {m : ℕ} [NeZero m] :
    (backPerm m).transpose = backPerm m := by
  ext i j; simp [backPerm, add_comm]

private lemma backPerm_mul_backPerm {m : ℕ} [NeZero m] :
    backPerm m * backPerm m = 1 := by
  ext i j
  simp only [Matrix.mul_apply, backPerm, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (-i)]
  · simp only [add_neg_cancel, ↓reduceIte, one_mul]
    by_cases h : i = j
    · subst j; simp
    · have hne : -i + j ≠ 0 := by
        intro h0; apply h; exact neg_inj.mp (eq_neg_of_add_eq_zero_left h0)
      simp [h, hne]
  · intro k _ hk
    have h0 : i + k ≠ 0 := by intro h; apply hk; exact eq_neg_of_add_eq_zero_right h
    simp [h0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma circ_mul_backPerm {m : ℕ} [NeZero m] (f : Fin m → ℤ) :
    circ m f * backPerm m = backPerm m * (circ m f).transpose := by
  ext i j
  simp only [Matrix.mul_apply, circ, backPerm, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_eq_single (-j), Finset.sum_eq_single (-i)]
  · simp only [add_neg_cancel, neg_add_cancel, ↓reduceIte, mul_one, one_mul]
    congr 1; abel
  · intro k _ hk
    have h0 : i + k ≠ 0 := by intro h; apply hk; exact eq_neg_of_add_eq_zero_right h
    simp [h0]
  · intro h; exact (h (Finset.mem_univ _)).elim
  · intro k _ hk
    have h0 : k + j ≠ 0 := by intro h; apply hk; exact eq_neg_of_add_eq_zero_left h
    simp [h0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma circ_mul_backPerm_transpose {m : ℕ} [NeZero m] (f : Fin m → ℤ) :
    (circ m f * backPerm m).transpose = circ m f * backPerm m := by
  rw [Matrix.transpose_mul, backPerm_transpose, ← circ_mul_backPerm]

private lemma circ_mul_backPerm_apply {m : ℕ} [NeZero m] (f : Fin m → ℤ) (i j : Fin m) :
    (circ m f * backPerm m) i j = f (-j - i) := by
  simp only [Matrix.mul_apply, circ, backPerm, Matrix.of_apply]
  rw [Finset.sum_eq_single (-j)]
  · simp
  · intro k _ hk
    have h0 : k + j ≠ 0 := by intro h; apply hk; exact eq_neg_of_add_eq_zero_left h
    simp [h0]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma circ_mul_transpose_apply {m : ℕ} [NeZero m] (f : Fin m → ℤ) (i j : Fin m) :
    (circ m f * (circ m f).transpose) i j = ∑ l : Fin m, f l * f (l + (i - j)) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, circ, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.subRight i) (fun k => f (k - i) * f (k - j))
    (fun l => f l * f (l + (i - j))) (fun k => by
      dsimp [Equiv.subRight]; congr 2; abel)

private lemma gs_diag_sum {m w : ℕ} [NeZero m] (a b c d : List ℤ) (hc : checkGS m w a b c d = true) :
    circ m (listFun m a) * (circ m (listFun m a)).transpose +
    circ m (listFun m b) * (circ m (listFun m b)).transpose +
    circ m (listFun m c) * (circ m (listFun m c)).transpose +
    circ m (listFun m d) * (circ m (listFun m d)).transpose = (w : ℤ) • 1 := by
  simp only [checkGS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, ha_len⟩, hb_len⟩, hc_len⟩, hd_len⟩, ha_ok⟩, hb_ok⟩, hc_ok⟩, hd_ok⟩, hdiag⟩, hoff⟩
  have hshifts := checkShifts_spec m (a.map codeOfInt) (b.map codeOfInt) (c.map codeOfInt) (d.map codeOfInt)
    (m / 2) 0 _ _ _ _ rfl rfl rfl rfl hoff
  simp only [Nat.zero_add] at hshifts
  have hpair (i j : Fin m) (hij : i ≠ j) (hs_le : (i - j).val ≤ m / 2) :
      (circ m (listFun m a) * (circ m (listFun m a)).transpose +
       circ m (listFun m b) * (circ m (listFun m b)).transpose +
       circ m (listFun m c) * (circ m (listFun m c)).transpose +
       circ m (listFun m d) * (circ m (listFun m d)).transpose) i j = 0 := by
    let s := (i - j).val
    have hs_pos : 1 ≤ s := by
      by_contra hs0
      have h0 : (i - j).val = 0 := by omega
      exact hij (eq_of_sub_eq_zero (Fin.ext h0))
    have hrot (v : List ℤ) (hv : v.length = m) (hok : v.all okInt = true) :
        (∑ l : Fin m, listFun m v l * listFun m v (l + (i - j))) + (m : ℤ) =
          (dotPlusOne (v.map codeOfInt) (rot1^[s] (v.map codeOfInt)) : ℤ) := by
      let cv := v.map codeOfInt
      have hcv : cv.length = m := by simp [cv, hv]
      have hlen : (rot1^[s] cv).length = m := by rw [rot1_iter_length, hcv]
      rw [dotPlusOne_eq_sum cv (rot1^[s] cv) m hcv hlen]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, add_left_inj]
      apply Finset.sum_congr rfl
      intro l _
      have hval : (l + (i - j)).val = (l.val + s) % m := Fin.val_add l (i - j)
      have h1 : intOfCode (cv[l.val]?.getD 0) = v[l.val]?.getD 0 := by
        have hlt : l.val < v.length := by omega
        simp [cv, List.getElem?_eq_getElem hlt, intOfCode_codeOfInt (List.all_eq_true.mp hok _ (List.getElem_mem hlt))]
      have h2 : intOfCode ((rot1^[s] cv)[l.val]?.getD 0) = v[(l.val + s) % m]?.getD 0 := by
        rw [rot1_iter_getElem? cv m s l.val hm hcv l.isLt]
        have hmodlt : (l.val + s) % m < v.length := by rw [hv]; exact Nat.mod_lt _ hm
        simp [cv, List.getElem?_eq_getElem hmodlt, intOfCode_codeOfInt (List.all_eq_true.mp hok _ (List.getElem_mem hmodlt))]
      simp only [listFun, hval, h1, h2]
    have hs_eq := hshifts s hs_pos hs_le
    have hsumZ : ((dotPlusOne (a.map codeOfInt) (rot1^[s] (a.map codeOfInt)) +
        dotPlusOne (b.map codeOfInt) (rot1^[s] (b.map codeOfInt)) +
        dotPlusOne (c.map codeOfInt) (rot1^[s] (c.map codeOfInt)) +
        dotPlusOne (d.map codeOfInt) (rot1^[s] (d.map codeOfInt)) : ℕ) : ℤ) =
        ((4 * m : ℕ) : ℤ) := by exact_mod_cast hs_eq
    have ha' := hrot a ha_len ha_ok
    have hb' := hrot b hb_len hb_ok
    have hc'' := hrot c hc_len hc_ok
    have hd' := hrot d hd_len hd_ok
    simp only [Matrix.add_apply, circ_mul_transpose_apply]
    push_cast at hsumZ
    linarith
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      circ_mul_transpose_apply, sub_self, add_zero, ↓reduceIte, mul_one]
    have ha := sumSqCode_eq_sum a m ha_len ha_ok
    have hb := sumSqCode_eq_sum b m hb_len hb_ok
    have hc' := sumSqCode_eq_sum c m hc_len hc_ok
    have hd := sumSqCode_eq_sum d m hd_len hd_ok
    change (∑ l : Fin m, listFun m a l * listFun m a l) +
      (∑ l : Fin m, listFun m b l * listFun m b l) +
      (∑ l : Fin m, listFun m c l * listFun m c l) +
      (∑ l : Fin m, listFun m d l * listFun m d l) = (w : ℤ)
    simp only [listFun]
    rw [← ha, ← hb, ← hc', ← hd]
    exact_mod_cast hdiag
  · simp only [Matrix.smul_apply, Matrix.one_apply, hij, ↓reduceIte]
    by_cases hs_le : (i - j).val ≤ m / 2
    · exact hpair i j hij hs_le
    · have hsymm : (circ m (listFun m a) * (circ m (listFun m a)).transpose +
          circ m (listFun m b) * (circ m (listFun m b)).transpose +
          circ m (listFun m c) * (circ m (listFun m c)).transpose +
          circ m (listFun m d) * (circ m (listFun m d)).transpose).transpose =
          circ m (listFun m a) * (circ m (listFun m a)).transpose +
          circ m (listFun m b) * (circ m (listFun m b)).transpose +
          circ m (listFun m c) * (circ m (listFun m c)).transpose +
          circ m (listFun m d) * (circ m (listFun m d)).transpose := by
        simp [Matrix.transpose_add, Matrix.transpose_mul]
      have hji : (j - i).val ≤ m / 2 := by
        have hadd : (i - j) + (j - i) = 0 := by abel
        have hval := congrArg Fin.val hadd
        rw [Fin.val_add, Fin.val_zero] at hval
        have h1 : (i - j).val < m := (i - j).isLt
        have h2 : (j - i).val < m := (j - i).isLt
        have hpos1 : 0 < (i - j).val := by
          by_contra h0; exact hij (eq_of_sub_eq_zero (Fin.ext (by omega)))
        have hsum_eq : (i - j).val + (j - i).val = m := by
          by_cases hlt : (i - j).val + (j - i).val < m
          · rw [Nat.mod_eq_of_lt hlt] at hval; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hval; omega
        omega
      have heq := congrArg (fun X : Matrix (Fin m) (Fin m) ℤ => X j i) hsymm
      rw [Matrix.transpose_apply] at heq
      rw [heq]
      simp [hpair j i (Ne.symm hij) hji]

private def gsBlock (m : ℕ) [NeZero m] (fa fb fc fd : Fin m → ℤ) :
    Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) ℤ
  | 0, 0 => circ m fa
  | 0, 1 => circ m fb * backPerm m
  | 0, 2 => circ m fc * backPerm m
  | 0, 3 => circ m fd * backPerm m
  | 1, 0 => -(circ m fb * backPerm m)
  | 1, 1 => circ m fa
  | 1, 2 => -((circ m fd).transpose * backPerm m)
  | 1, 3 => (circ m fc).transpose * backPerm m
  | 2, 0 => -(circ m fc * backPerm m)
  | 2, 1 => (circ m fd).transpose * backPerm m
  | 2, 2 => circ m fa
  | 2, 3 => -((circ m fb).transpose * backPerm m)
  | 3, 0 => -(circ m fd * backPerm m)
  | 3, 1 => -((circ m fc).transpose * backPerm m)
  | 3, 2 => (circ m fb).transpose * backPerm m
  | 3, 3 => circ m fa

private lemma gs_gram {m : ℕ} [NeZero m] (fa fb fc fd : Fin m → ℤ) (w : ℕ)
    (hdiag : circ m fa * (circ m fa).transpose + circ m fb * (circ m fb).transpose +
      circ m fc * (circ m fc).transpose + circ m fd * (circ m fd).transpose = (w : ℤ) • 1) :
    let M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℤ := Matrix.of fun p q => gsBlock m fa fb fc fd p.1 q.1 p.2 q.2
    M * M.transpose = (w : ℤ) • 1 := by
  intro M
  have hcomm (f g : Fin m → ℤ) : circ m f * circ m g = circ m g * circ m f := circ_mul_comm f g
  have hXt_X (f : Fin m → ℤ) : (circ m f).transpose * circ m f = circ m f * (circ m f).transpose := by
    rw [circ_transpose, hcomm, ← circ_transpose]
  have hXt_Y (f g : Fin m → ℤ) : (circ m f).transpose * circ m g = circ m g * (circ m f).transpose := by
    rw [circ_transpose, hcomm, ← circ_transpose]
  have hXt_Yt (f g : Fin m → ℤ) : (circ m f).transpose * (circ m g).transpose = (circ m g).transpose * (circ m f).transpose := by
    rw [circ_transpose, circ_transpose, hcomm]
  have hR_sq : backPerm m * backPerm m = 1 := backPerm_mul_backPerm
  have hXR_t (f : Fin m → ℤ) : (circ m f * backPerm m).transpose = circ m f * backPerm m :=
    circ_mul_backPerm_transpose f
  have hXtR_t (f : Fin m → ℤ) : ((circ m f).transpose * backPerm m).transpose = (circ m f).transpose * backPerm m := by
    rw [circ_transpose]; exact circ_mul_backPerm_transpose _
  have hXR_mul (f g : Fin m → ℤ) : (circ m f * backPerm m) * (circ m g * backPerm m) = circ m f * (circ m g).transpose := by
    rw [Matrix.mul_assoc, circ_mul_backPerm, ← Matrix.mul_assoc (backPerm m) (backPerm m), hR_sq, Matrix.one_mul]
  have hXtR_mul (f g : Fin m → ℤ) : ((circ m f).transpose * backPerm m) * (circ m g * backPerm m) = (circ m f).transpose * (circ m g).transpose := by
    rw [circ_transpose]; exact hXR_mul _ g
  have hXR_mul_t (f g : Fin m → ℤ) : (circ m f * backPerm m) * ((circ m g).transpose * backPerm m) = circ m f * circ m g := by
    rw [circ_transpose, hXR_mul, circ_transpose]
    congr 1; ext x y; simp [circ]
  have hXtR_mul_t (f g : Fin m → ℤ) : ((circ m f).transpose * backPerm m) * ((circ m g).transpose * backPerm m) = (circ m f).transpose * circ m g := by
    rw [circ_transpose, hXR_mul_t, ← circ_transpose]
  have hX_XR (f g : Fin m → ℤ) : circ m f * (circ m g * backPerm m) = (circ m g * backPerm m) * (circ m f).transpose := by
    calc circ m f * (circ m g * backPerm m)
        = (circ m f * circ m g) * backPerm m := (Matrix.mul_assoc _ _ _).symm
      _ = (circ m g * circ m f) * backPerm m := by rw [hcomm]
      _ = circ m g * (circ m f * backPerm m) := Matrix.mul_assoc _ _ _
      _ = circ m g * (backPerm m * (circ m f).transpose) := by rw [circ_mul_backPerm]
      _ = (circ m g * backPerm m) * (circ m f).transpose := (Matrix.mul_assoc _ _ _).symm
  have hX_XtR (f g : Fin m → ℤ) : circ m f * ((circ m g).transpose * backPerm m) = ((circ m g).transpose * backPerm m) * (circ m f).transpose := by
    rw [circ_transpose]; exact hX_XR f _
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Fintype.sum_prod_type]
  have hsum : (∑ k : Fin 4, ∑ l : Fin m, gsBlock m fa fb fc fd r k i l * gsBlock m fa fb fc fd s k j l) =
      (∑ k : Fin 4, gsBlock m fa fb fc fd r k * (gsBlock m fa fb fc fd s k).transpose) i j := by
    simp [Matrix.sum_apply, Matrix.mul_apply]
  rw [hsum]
  have h11 : circ m fb * (circ m fb).transpose + circ m fa * (circ m fa).transpose +
      circ m fd * (circ m fd).transpose + circ m fc * (circ m fc).transpose = (w : ℤ) • 1 := by
    rw [← hdiag]; abel
  have h22 : circ m fc * (circ m fc).transpose + circ m fd * (circ m fd).transpose +
      circ m fa * (circ m fa).transpose + circ m fb * (circ m fb).transpose = (w : ℤ) • 1 := by
    rw [← hdiag]; abel
  have h33 : circ m fd * (circ m fd).transpose + circ m fc * (circ m fc).transpose +
      circ m fb * (circ m fb).transpose + circ m fa * (circ m fa).transpose = (w : ℤ) • 1 := by
    rw [← hdiag]; abel
  have hc1 := hcomm fd fc
  have hc2 := hcomm fd fb
  have hc3 := hcomm fc fb
  have ht1 := hXt_Yt fd fc
  have ht2 := hXt_Yt fd fb
  have ht3 := hXt_Yt fc fb
  have hy1 := hXt_Y fc fb
  have hy2 := hXt_Y fd fb
  have hy3 := hXt_Y fd fc
  have hy4 := hXt_Y fb fc
  have hy5 := hXt_Y fb fd
  have hy6 := hXt_Y fc fd
  fin_cases r <;> fin_cases s <;>
    simp only [gsBlock, Fin.sum_univ_four, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.transpose_neg, neg_neg, hXR_t, hXtR_t, hXR_mul, hXtR_mul, hXR_mul_t, hXtR_mul_t,
      hX_XR, hX_XtR, hXt_X, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  all_goals first
    | simp only [hdiag, h11, h22, h33, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, true_and]
    | (simp only [hc1, hc2, hc3, ht1, ht2, ht3, hy1, hy2, hy3, hy4, hy5, hy6,
         Fin.mk.injEq, false_and, ↓reduceIte, mul_zero, Nat.reduceEqDiff,
         Matrix.add_apply, Matrix.neg_apply];
       abel)

private lemma gsBlock_ok {m : ℕ} [NeZero m] (a b c d : List ℤ)
    (ha_ok : a.all okInt = true) (hb_ok : b.all okInt = true)
    (hc_ok : c.all okInt = true) (hd_ok : d.all okInt = true)
    (r c_ : Fin 4) (x y : Fin m) :
    gsBlock m (listFun m a) (listFun m b) (listFun m c) (listFun m d) r c_ x y = -1 ∨
    gsBlock m (listFun m a) (listFun m b) (listFun m c) (listFun m d) r c_ x y = 0 ∨
    gsBlock m (listFun m a) (listFun m b) (listFun m c) (listFun m d) r c_ x y = 1 := by
  have hneg {z : ℤ} (hz : z = -1 ∨ z = 0 ∨ z = 1) : -z = -1 ∨ -z = 0 ∨ -z = 1 := by
    rcases hz with h | h | h <;> simp [h]
  fin_cases r <;> fin_cases c_ <;> dsimp [gsBlock]
  · exact okInt_get a ha_ok _
  · rw [circ_mul_backPerm_apply]; exact okInt_get b hb_ok _
  · rw [circ_mul_backPerm_apply]; exact okInt_get c hc_ok _
  · rw [circ_mul_backPerm_apply]; exact okInt_get d hd_ok _
  · apply hneg; rw [circ_mul_backPerm_apply]; exact okInt_get b hb_ok _
  · exact okInt_get a ha_ok _
  · apply hneg; rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get d hd_ok _
  · rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get c hc_ok _
  · apply hneg; rw [circ_mul_backPerm_apply]; exact okInt_get c hc_ok _
  · rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get d hd_ok _
  · exact okInt_get a ha_ok _
  · apply hneg; rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get b hb_ok _
  · apply hneg; rw [circ_mul_backPerm_apply]; exact okInt_get d hd_ok _
  · apply hneg; rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get c hc_ok _
  · rw [circ_transpose, circ_mul_backPerm_apply]; exact okInt_get b hb_ok _
  · exact okInt_get a ha_ok _

private lemma gs_isWeighingMatrix {m w : ℕ} (a b c d : List ℤ)
    (hc : checkGS m w a b c d = true) :
    ∃ W, IsWeighingMatrix (n := 4 * m) w W := by
  have hc0 := hc
  simp only [checkGS, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc0
  rcases hc0 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, _⟩, _⟩, _⟩, _⟩, ha_ok⟩, hb_ok⟩, hc_ok⟩, hd_ok⟩, _⟩, _⟩
  have : NeZero m := ⟨by omega⟩
  let fa := listFun m a
  let fb := listFun m b
  let fc := listFun m c
  let fd := listFun m d
  let M : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) ℤ := Matrix.of fun p q => gsBlock m fa fb fc fd p.1 q.1 p.2 q.2
  let e : Fin (4 * m) ≃ Fin 4 × Fin m := finProdFinEquiv.symm
  refine ⟨M.submatrix e e, ?_, ?_⟩
  · intro i j
    exact gsBlock_ok a b c d ha_ok hb_ok hc_ok hd_ok (e i).1 (e j).1 (e i).2 (e j).2
  · change M.submatrix e e * M.transpose.submatrix e e = _
    rw [Matrix.submatrix_mul_equiv, gs_gram fa fb fc fd w (gs_diag_sum a b c d hc)]
    change (w : ℤ) • (1 : Matrix (Fin 4 × Fin m) _ ℤ).submatrix e e = _
    rw [Matrix.submatrix_one_equiv]

private theorem transport {n k targetN targetK : ℕ} (hn : n = targetN) (hk : k = targetK)
    (h : ∃ W, IsWeighingMatrix (n := n) k W) : ∃ W, IsWeighingMatrix (n := targetN) targetK W := by
  subst targetN targetK
  exact h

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

private theorem addOrders {a b w : ℕ}
    (ha : ∃ A, IsWeighingMatrix (n := a) w A)
    (hb : ∃ B, IsWeighingMatrix (n := b) w B) :
    ∃ W, IsWeighingMatrix (n := a + b) w W := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  apply pack finSumFinEquiv.symm (fromBlocks A 0 0 B)
  · rintro (i | i) (j | j)
    exacts [ha.1 i j, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), hb.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2, hb.2, ← fromBlocks_one, fromBlocks_smul]

private theorem doubleWeight {a w : ℕ}
    (ha : ∃ A, IsWeighingMatrix (n := a) w A) :
    ∃ W, IsWeighingMatrix (n := a + a) (w + w) W := by
  obtain ⟨A, ha⟩ := ha
  apply pack finSumFinEquiv.symm (fromBlocks A A A (-A))
  · rintro (i | i) (j | j)
    exacts [ha.1 i j, ha.1 i j, ha.1 i j, ha.neg.1 i j]
  · simp [fromBlocks_transpose, fromBlocks_multiply, ha.2, ← fromBlocks_one, fromBlocks_smul]

private theorem kronecker {a wa b wb : ℕ}
    (ha : ∃ A, IsWeighingMatrix (n := a) wa A)
    (hb : ∃ B, IsWeighingMatrix (n := b) wb B) :
    ∃ W, IsWeighingMatrix (n := a * b) (wa * wb) W := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  let C : Matrix (Fin a × Fin b) (Fin a × Fin b) ℤ := Matrix.of fun p q => A p.1 q.1 * B p.2 q.2
  apply pack finProdFinEquiv.symm C
  · rintro ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    rcases ha.1 i₁ j₁ with h1 | h1 | h1 <;> rcases hb.1 i₂ j₂ with h2 | h2 | h2 <;>
      simp [C, h1, h2]
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, C, Matrix.of_apply, Fintype.sum_prod_type,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
    have hprod : (∑ k₁ : Fin a, ∑ k₂ : Fin b, (A i₁ k₁ * B i₂ k₂) * (A j₁ k₁ * B j₂ k₂)) =
        (∑ k₁ : Fin a, A i₁ k₁ * A j₁ k₁) * (∑ k₂ : Fin b, B i₂ k₂ * B j₂ k₂) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => by ring
    have ha_ij := congrFun (congrFun ha.2 i₁) j₁
    have hb_ij := congrFun (congrFun hb.2 i₂) j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul] at ha_ij hb_ij
    rw [hprod, ha_ij, hb_ij]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2, Nat.cast_mul]
    try ring

private theorem paleyPrime (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) :
    ∃ W, IsWeighingMatrix (n := p + 1) p W :=
  PaleyConference.ofPrimePow hp.isPrimePow ho

private theorem paleyPow (p k : ℕ) (hp : Nat.Prime p) (hk : k ≠ 0) (ho : Odd (p ^ k)) :
    ∃ W, IsWeighingMatrix (n := p ^ k + 1) (p ^ k) W :=
  PaleyConference.ofPrimePow (hp.isPrimePow.pow hk) ho

private theorem dyadicConf (q : ℕ) (hq : 0 < q)
    (h : ∃ A, IsWeighingMatrix (n := 4 * q) (4 * q - 1) A)
    (t w : ℕ) (hl : 2 ^ t * (4 * q - 1) ≤ w) (hu : w ≤ 2 ^ t * (4 * q)) :
    ∃ W, IsWeighingMatrix (n := 2 ^ t * (4 * q)) w W := by
  obtain ⟨S, hS, hskew⟩ := ConferenceCompletion.exists_skew hq h
  exact WeighingPowerTwo.exists_dyadic_conference_interval hS hskew t w hl hu

private theorem w43 : ∃ W, IsWeighingMatrix (n := 4) 3 W :=
  WeighingPowerTwo.exists_weighing_power_two 2 3 (by decide)

private theorem w44 : ∃ W, IsWeighingMatrix (n := 4) 4 W :=
  WeighingPowerTwo.exists_weighing_power_two 2 4 (by decide)

private theorem node_4_1 : ∃ W, IsWeighingMatrix (n := 4) 1 W :=
  ⟨1, isWeighingMatrix_one 4⟩

private theorem node_4_2 : ∃ W, IsWeighingMatrix (n := 4) 2 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 2 2 (by omega))

private theorem node_4_3 : ∃ W, IsWeighingMatrix (n := 4) 3 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 2 3 (by omega))

private theorem node_4_4 : ∃ W, IsWeighingMatrix (n := 4) 4 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 2 4 (by omega))

private theorem node_8_5 : ∃ W, IsWeighingMatrix (n := 8) 5 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 3 5 (by omega))

private theorem node_8_6 : ∃ W, IsWeighingMatrix (n := 8) 6 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 3 6 (by omega))

private theorem node_8_7 : ∃ W, IsWeighingMatrix (n := 8) 7 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 3 7 (by omega))

private theorem node_8_8 : ∃ W, IsWeighingMatrix (n := 8) 8 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 3 8 (by omega))

private theorem node_6_5 : ∃ W, IsWeighingMatrix (n := 6) 5 W :=
  transport (by decide) rfl (paleyPrime 5 (by decide) (by decide))

private theorem node_12_5 : ∃ W, IsWeighingMatrix (n := 12) 5 W :=
  transport (by decide) rfl (addOrders node_6_5 node_6_5)

private theorem node_12_6 : ∃ W, IsWeighingMatrix (n := 12) 6 W :=
  gs_isWeighingMatrix (m := 3) (w := 6) [0, 1, -1] [0, 0, 1] [1, 0, 0] [1, 1, 0] (by decide +kernel)

private theorem node_12_7 : ∃ W, IsWeighingMatrix (n := 12) 7 W :=
  gs_isWeighingMatrix (m := 3) (w := 7) [1, -1, 1] [0, 0, 1] [0, 1, 0] [1, 0, 1] (by decide +kernel)

private theorem node_12_8 : ∃ W, IsWeighingMatrix (n := 12) 8 W :=
  gs_isWeighingMatrix (m := 3) (w := 8) [1, 0, -1] [-1, 1, 0] [1, 1, 0] [0, 1, 1] (by decide +kernel)

private theorem node_12_9 : ∃ W, IsWeighingMatrix (n := 12) 9 W :=
  gs_isWeighingMatrix (m := 3) (w := 9) [-1, 1, 0] [0, -1, 1] [-1, 0, 1] [1, 1, 1] (by decide +kernel)

private theorem node_12_10 : ∃ W, IsWeighingMatrix (n := 12) 10 W :=
  transport (by decide) (by decide) (doubleWeight node_6_5)

private theorem node_12_11 : ∃ W, IsWeighingMatrix (n := 12) 11 W :=
  transport (by decide) rfl (paleyPrime 11 (by decide) (by decide))

private theorem node_12_12 : ∃ W, IsWeighingMatrix (n := 12) 12 W :=
  transport (by decide) rfl (dyadicConf 3 (by omega) node_12_11 0 12 (by decide) (by decide))

private theorem node_16_9 : ∃ W, IsWeighingMatrix (n := 16) 9 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 9 (by omega))

private theorem node_16_10 : ∃ W, IsWeighingMatrix (n := 16) 10 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 10 (by omega))

private theorem node_16_11 : ∃ W, IsWeighingMatrix (n := 16) 11 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 11 (by omega))

private theorem node_16_12 : ∃ W, IsWeighingMatrix (n := 16) 12 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 12 (by omega))

private theorem node_16_13 : ∃ W, IsWeighingMatrix (n := 16) 13 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 13 (by omega))

private theorem node_16_14 : ∃ W, IsWeighingMatrix (n := 16) 14 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 14 (by omega))

private theorem node_16_15 : ∃ W, IsWeighingMatrix (n := 16) 15 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 15 (by omega))

private theorem node_16_16 : ∃ W, IsWeighingMatrix (n := 16) 16 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 4 16 (by omega))

private theorem node_10_9 : ∃ W, IsWeighingMatrix (n := 10) 9 W :=
  transport (by decide) (by decide) (paleyPow 3 2 (by decide) (by decide) (by decide))

private theorem node_20_9 : ∃ W, IsWeighingMatrix (n := 20) 9 W :=
  transport (by decide) rfl (addOrders node_10_9 node_10_9)

private theorem node_20_10 : ∃ W, IsWeighingMatrix (n := 20) 10 W :=
  gs_isWeighingMatrix (m := 5) (w := 10) [0, 0, 0, 1, 0] [1, 0, -1, 0, 1] [-1, 1, 0, 1, 1] [0, 1, 0, 0, 1] (by decide +kernel)

private theorem node_20_11 : ∃ W, IsWeighingMatrix (n := 20) 11 W :=
  gs_isWeighingMatrix (m := 5) (w := 11) [0, -1, 0, 1, 0] [0, 1, -1, 0, 1] [1, 0, 0, 0, 0] [1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_20_12 : ∃ W, IsWeighingMatrix (n := 20) 12 W :=
  gs_isWeighingMatrix (m := 5) (w := 12) [-1, 0, 1, 0, 0] [1, 1, 0, -1, 1] [1, 0, 1, 1, -1] [1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_20_13 : ∃ W, IsWeighingMatrix (n := 20) 13 W :=
  gs_isWeighingMatrix (m := 5) (w := 13) [-1, 1, 0, 0, 0] [1, 0, 1, -1, -1] [-1, 0, 1, 1, 1] [1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_20_14 : ∃ W, IsWeighingMatrix (n := 20) 14 W :=
  gs_isWeighingMatrix (m := 5) (w := 14) [1, 1, 0, -1, -1] [-1, 1, -1, 1, 1] [0, 0, 1, 1, 0] [0, 1, 0, 1, 1] (by decide +kernel)

private theorem node_20_15 : ∃ W, IsWeighingMatrix (n := 20) 15 W :=
  gs_isWeighingMatrix (m := 5) (w := 15) [1, 1, -1, -1, 1] [1, -1, 1, -1, 1] [0, 1, 0, 0, 1] [1, 1, 1, 0, 0] (by decide +kernel)

private theorem node_20_16 : ∃ W, IsWeighingMatrix (n := 20) 16 W :=
  gs_isWeighingMatrix (m := 5) (w := 16) [0, 1, 1, 1, -1] [1, 1, -1, 1, 0] [1, -1, 0, 1, 1] [1, 0, 1, 1, -1] (by decide +kernel)

private theorem node_20_17 : ∃ W, IsWeighingMatrix (n := 20) 17 W :=
  gs_isWeighingMatrix (m := 5) (w := 17) [-1, 1, -1, 1, 0] [-1, 1, 1, -1, 0] [1, 1, 1, -1, -1] [1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_20_18 : ∃ W, IsWeighingMatrix (n := 20) 18 W :=
  transport (by decide) (by decide) (doubleWeight node_10_9)

private theorem node_20_19 : ∃ W, IsWeighingMatrix (n := 20) 19 W :=
  transport (by decide) rfl (paleyPrime 19 (by decide) (by decide))

private theorem node_20_20 : ∃ W, IsWeighingMatrix (n := 20) 20 W :=
  transport (by decide) rfl (dyadicConf 5 (by omega) node_20_19 0 20 (by decide) (by decide))

private theorem node_24_13 : ∃ W, IsWeighingMatrix (n := 24) 13 W :=
  gs_isWeighingMatrix (m := 6) (w := 13) [1, -1, -1, 1, 0, 1] [0, 0, 1, 0, 1, 0] [0, -1, 1, 0, 1, 1] [0, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_24_14 : ∃ W, IsWeighingMatrix (n := 24) 14 W :=
  transport (by decide) (by decide) (doubleWeight node_12_7)

private theorem node_24_15 : ∃ W, IsWeighingMatrix (n := 24) 15 W :=
  transport (by decide) (by decide) (kronecker w43 node_6_5)

private theorem node_24_16 : ∃ W, IsWeighingMatrix (n := 24) 16 W :=
  transport (by decide) (by decide) (doubleWeight node_12_8)

private theorem node_24_17 : ∃ W, IsWeighingMatrix (n := 24) 17 W :=
  gs_isWeighingMatrix (m := 6) (w := 17) [0, -1, 0, 0, 0, 1] [1, 0, -1, 1, -1, 0] [-1, 1, 1, 1, -1, 0] [1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_24_18 : ∃ W, IsWeighingMatrix (n := 24) 18 W :=
  transport (by decide) (by decide) (doubleWeight node_12_9)

private theorem node_24_19 : ∃ W, IsWeighingMatrix (n := 24) 19 W :=
  gs_isWeighingMatrix (m := 6) (w := 19) [-1, 1, -1, 0, 1, 1] [-1, -1, 1, 1, 1, 0] [1, -1, 1, 1, 0, -1] [0, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_24_20 : ∃ W, IsWeighingMatrix (n := 24) 20 W :=
  transport (by decide) (by decide) (kronecker w44 node_6_5)

private theorem node_24_21 : ∃ W, IsWeighingMatrix (n := 24) 21 W :=
  gs_isWeighingMatrix (m := 6) (w := 21) [1, 1, -1, 1, -1, 1] [0, 1, -1, 0, 1, 1] [1, 1, 1, 1, -1, -1] [-1, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_24_22 : ∃ W, IsWeighingMatrix (n := 24) 22 W :=
  transport (by decide) (by decide) (doubleWeight node_12_11)

private theorem node_24_23 : ∃ W, IsWeighingMatrix (n := 24) 23 W :=
  transport (by decide) rfl (paleyPrime 23 (by decide) (by decide))

private theorem node_24_24 : ∃ W, IsWeighingMatrix (n := 24) 24 W :=
  transport (by decide) rfl (dyadicConf 3 (by omega) node_12_11 1 24 (by decide) (by decide))

private theorem node_14_13 : ∃ W, IsWeighingMatrix (n := 14) 13 W :=
  transport (by decide) rfl (paleyPrime 13 (by decide) (by decide))

private theorem node_28_13 : ∃ W, IsWeighingMatrix (n := 28) 13 W :=
  transport (by decide) rfl (addOrders node_14_13 node_14_13)

private theorem node_28_14 : ∃ W, IsWeighingMatrix (n := 28) 14 W :=
  gs_isWeighingMatrix (m := 7) (w := 14) [-1, 0, 0, 1, 1, -1, 0] [0, -1, 1, 1, -1, 1, 0] [0, 0, 0, 0, 1, 1, 0] [0, 1, 1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_28_15 : ∃ W, IsWeighingMatrix (n := 28) 15 W :=
  gs_isWeighingMatrix (m := 7) (w := 15) [0, 1, 0, 1, 0, 0, -1] [1, -1, 0, 1, 0, 0, 0] [1, 0, 0, 0, 1, -1, 1] [-1, 0, 0, 1, 1, 1, 1] (by decide +kernel)

private theorem node_28_16 : ∃ W, IsWeighingMatrix (n := 28) 16 W :=
  gs_isWeighingMatrix (m := 7) (w := 16) [0, -1, 1, 0, 0, 1, 1] [1, 1, 0, 0, 0, -1, 1] [1, 1, 1, -1, 1, -1, 0] [1, 0, 0, 1, 0, 0, 0] (by decide +kernel)

private theorem node_28_17 : ∃ W, IsWeighingMatrix (n := 28) 17 W :=
  gs_isWeighingMatrix (m := 7) (w := 17) [-1, 1, 1, 0, 1, -1, -1] [1, -1, 1, 1, 0, 0, 0] [0, 0, 0, 1, 1, -1, 1] [0, 0, 0, 1, 0, 1, 1] (by decide +kernel)

private theorem node_28_18 : ∃ W, IsWeighingMatrix (n := 28) 18 W :=
  gs_isWeighingMatrix (m := 7) (w := 18) [-1, 1, 0, 1, 0, -1, 1] [1, 0, 1, 0, 0, 0, 0] [1, 0, 0, 1, 1, -1, 0] [1, 1, 1, -1, -1, 1, 1] (by decide +kernel)

private theorem node_28_19 : ∃ W, IsWeighingMatrix (n := 28) 19 W :=
  gs_isWeighingMatrix (m := 7) (w := 19) [-1, 0, 1, 1, 0, 0, -1] [-1, 1, -1, 0, 0, 1, 1] [1, -1, 1, 1, -1, 1, 1] [1, 0, 1, 0, 0, 0, 1] (by decide +kernel)

private theorem node_28_20 : ∃ W, IsWeighingMatrix (n := 28) 20 W :=
  gs_isWeighingMatrix (m := 7) (w := 20) [0, 1, 0, 1, 0, 0, -1] [1, 1, -1, 1, 0, 0, -1] [0, 1, 0, 1, -1, 1, 1] [-1, 1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_28_21 : ∃ W, IsWeighingMatrix (n := 28) 21 W :=
  gs_isWeighingMatrix (m := 7) (w := 21) [-1, 1, -1, 1, 1, 0, -1] [0, -1, 1, 1, 1, -1, 0] [1, 1, 0, 0, -1, 1, 0] [1, -1, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_28_22 : ∃ W, IsWeighingMatrix (n := 28) 22 W :=
  gs_isWeighingMatrix (m := 7) (w := 22) [-1, 0, -1, 1, 0, 1, 1] [-1, 0, -1, 1, 0, 1, 1] [1, 1, 0, 1, 1, -1, -1] [-1, 1, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_28_23 : ∃ W, IsWeighingMatrix (n := 28) 23 W :=
  gs_isWeighingMatrix (m := 7) (w := 23) [1, 1, -1, -1, 1, 1, -1] [-1, 1, 1, 1, 1, -1, 0] [1, 1, 1, 1, -1, 1, -1] [1, 1, 0, 1, 0, 0, 0] (by decide +kernel)

private theorem node_28_24 : ∃ W, IsWeighingMatrix (n := 28) 24 W :=
  gs_isWeighingMatrix (m := 7) (w := 24) [1, -1, -1, -1, 1, 0, 1] [1, 1, -1, 1, -1, 0, 1] [1, 1, -1, 0, 1, -1, 1] [1, 1, 0, 1, 1, -1, 1] (by decide +kernel)

private theorem node_28_25 : ∃ W, IsWeighingMatrix (n := 28) 25 W :=
  gs_isWeighingMatrix (m := 7) (w := 25) [-1, 0, 1, -1, -1, 1, 1] [-1, 1, 1, 1, 0, -1, -1] [1, -1, 1, -1, 1, 0, -1] [1, 1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_28_26 : ∃ W, IsWeighingMatrix (n := 28) 26 W :=
  transport (by decide) (by decide) (doubleWeight node_14_13)

private theorem node_28_27 : ∃ W, IsWeighingMatrix (n := 28) 27 W :=
  transport (by decide) (by decide) (paleyPow 3 3 (by decide) (by decide) (by decide))

private theorem node_28_28 : ∃ W, IsWeighingMatrix (n := 28) 28 W :=
  transport (by decide) rfl (dyadicConf 7 (by omega) node_28_27 0 28 (by decide) (by decide))

private theorem node_32_17 : ∃ W, IsWeighingMatrix (n := 32) 17 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 17 (by omega))

private theorem node_32_18 : ∃ W, IsWeighingMatrix (n := 32) 18 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 18 (by omega))

private theorem node_32_19 : ∃ W, IsWeighingMatrix (n := 32) 19 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 19 (by omega))

private theorem node_32_20 : ∃ W, IsWeighingMatrix (n := 32) 20 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 20 (by omega))

private theorem node_32_21 : ∃ W, IsWeighingMatrix (n := 32) 21 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 21 (by omega))

private theorem node_32_22 : ∃ W, IsWeighingMatrix (n := 32) 22 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 22 (by omega))

private theorem node_32_23 : ∃ W, IsWeighingMatrix (n := 32) 23 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 23 (by omega))

private theorem node_32_24 : ∃ W, IsWeighingMatrix (n := 32) 24 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 24 (by omega))

private theorem node_32_25 : ∃ W, IsWeighingMatrix (n := 32) 25 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 25 (by omega))

private theorem node_32_26 : ∃ W, IsWeighingMatrix (n := 32) 26 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 26 (by omega))

private theorem node_32_27 : ∃ W, IsWeighingMatrix (n := 32) 27 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 27 (by omega))

private theorem node_32_28 : ∃ W, IsWeighingMatrix (n := 32) 28 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 28 (by omega))

private theorem node_32_29 : ∃ W, IsWeighingMatrix (n := 32) 29 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 29 (by omega))

private theorem node_32_30 : ∃ W, IsWeighingMatrix (n := 32) 30 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 30 (by omega))

private theorem node_32_31 : ∃ W, IsWeighingMatrix (n := 32) 31 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 31 (by omega))

private theorem node_32_32 : ∃ W, IsWeighingMatrix (n := 32) 32 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 5 32 (by omega))

private theorem node_18_17 : ∃ W, IsWeighingMatrix (n := 18) 17 W :=
  transport (by decide) rfl (paleyPrime 17 (by decide) (by decide))

private theorem node_36_17 : ∃ W, IsWeighingMatrix (n := 36) 17 W :=
  transport (by decide) rfl (addOrders node_18_17 node_18_17)

private theorem node_36_18 : ∃ W, IsWeighingMatrix (n := 36) 18 W :=
  gs_isWeighingMatrix (m := 9) (w := 18) [0, 0, -1, 0, 1, 0, 0, 0, 0] [1, 0, 0, 1, -1, -1, 0, 0, 0] [1, -1, -1, 1, 1, 1, 0, 1, 0] [1, 0, 1, 0, 1, 0, -1, 1, 0] (by decide +kernel)

private theorem node_36_19 : ∃ W, IsWeighingMatrix (n := 36) 19 W :=
  gs_isWeighingMatrix (m := 9) (w := 19) [0, 0, 0, 1, 0, 1, -1, -1, 1] [-1, 0, 1, 1, 1, -1, 1, 0, -1] [0, 1, 0, 0, 1, -1, 0, 0, 0] [1, 0, 1, 0, 1, 1, 0, 0, 0] (by decide +kernel)

private theorem node_36_20 : ∃ W, IsWeighingMatrix (n := 36) 20 W :=
  gs_isWeighingMatrix (m := 9) (w := 20) [-1, 0, 1, 1, 1, -1, -1, 1, -1] [0, 0, 0, 1, -1, 1, -1, 0, 0] [0, 0, 1, 1, 0, 0, 1, 0, -1] [0, 0, 1, 0, 1, 1, 0, 1, 0] (by decide +kernel)

private theorem node_36_21 : ∃ W, IsWeighingMatrix (n := 36) 21 W :=
  gs_isWeighingMatrix (m := 9) (w := 21) [0, 1, 1, -1, -1, 0, 0, 0, 0] [-1, 1, 0, 0, -1, 1, 1, -1, 1] [0, -1, 0, 1, 1, 0, 1, 1, -1] [0, 0, 0, 0, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_36_22 : ∃ W, IsWeighingMatrix (n := 36) 22 W :=
  gs_isWeighingMatrix (m := 9) (w := 22) [-1, 0, 1, 0, 0, 0, 1, -1, 0] [0, -1, -1, 1, 0, 1, 1, 0, 1] [-1, 1, 0, 1, 1, -1, 0, 1, 1] [0, 1, 1, 1, 0, 0, 1, -1, 0] (by decide +kernel)

private theorem node_36_23 : ∃ W, IsWeighingMatrix (n := 36) 23 W :=
  gs_isWeighingMatrix (m := 9) (w := 23) [-1, 1, 1, 1, -1, -1, 1, -1, 1] [1, 1, 0, 1, 0, -1, 0, 0, 0] [-1, 0, 1, 1, 0, 1, 0, 0, 1] [0, -1, 0, 1, 1, 1, 0, 0, 1] (by decide +kernel)

private theorem node_36_24 : ∃ W, IsWeighingMatrix (n := 36) 24 W :=
  gs_isWeighingMatrix (m := 9) (w := 24) [1, 1, 0, -1, -1, 1, 0, -1, 0] [0, -1, 1, 0, -1, 1, 0, 1, 1] [0, 1, 0, 1, 1, 0, 0, 0, -1] [1, 0, 1, -1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_36_25 : ∃ W, IsWeighingMatrix (n := 36) 25 W :=
  gs_isWeighingMatrix (m := 9) (w := 25) [-1, 1, 1, 0, 1, -1, 0, -1, 0] [0, -1, 1, -1, 0, 0, 0, 0, 1] [1, 1, 1, -1, -1, 1, 1, -1, 1] [1, 0, 0, -1, 1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_36_26 : ∃ W, IsWeighingMatrix (n := 36) 26 W :=
  gs_isWeighingMatrix (m := 9) (w := 26) [0, 1, 1, 0, -1, 1, -1, 0, -1] [1, -1, 1, 0, 0, -1, 1, -1, 0] [0, 1, 1, 0, -1, 1, 0, -1, 0] [1, 1, -1, -1, 1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_36_27 : ∃ W, IsWeighingMatrix (n := 36) 27 W :=
  gs_isWeighingMatrix (m := 9) (w := 27) [0, 1, 1, -1, -1, 1, -1, -1, 1] [1, -1, -1, 0, 1, 1, -1, 1, 0] [0, 0, -1, 1, 1, 1, 0, 0, -1] [1, 1, -1, 1, 0, 1, 0, 1, 1] (by decide +kernel)

private theorem node_36_28 : ∃ W, IsWeighingMatrix (n := 36) 28 W :=
  gs_isWeighingMatrix (m := 9) (w := 28) [1, 1, 0, 1, -1, 0, -1, 1, -1] [-1, 1, 1, -1, 1, 1, 1, -1, -1] [1, -1, 0, 0, 0, 1, 1, -1, 0] [1, 0, 1, 0, -1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_36_29 : ∃ W, IsWeighingMatrix (n := 36) 29 W :=
  gs_isWeighingMatrix (m := 9) (w := 29) [1, -1, -1, -1, 0, 1, 1, 0, 0] [-1, 1, 1, -1, 1, 1, 1, -1, 0] [-1, 1, 1, 1, -1, 1, 1, -1, 1] [1, 1, 1, 0, 0, 1, -1, 0, 1] (by decide +kernel)

private theorem node_36_30 : ∃ W, IsWeighingMatrix (n := 36) 30 W :=
  gs_isWeighingMatrix (m := 9) (w := 30) [-1, 0, -1, 1, -1, 1, 1, 1, -1] [1, -1, -1, 1, 0, 0, 1, 1, -1] [1, 0, -1, -1, 1, 1, 1, 1, -1] [1, 1, 0, 0, 1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_36_31 : ∃ W, IsWeighingMatrix (n := 36) 31 W :=
  gs_isWeighingMatrix (m := 9) (w := 31) [1, -1, -1, 1, 1, 1, 1, -1, -1] [1, 1, -1, 1, -1, 1, 0, 0, -1] [1, -1, 0, -1, 1, 1, -1, 1, 1] [0, 0, -1, 1, 1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_36_32 : ∃ W, IsWeighingMatrix (n := 36) 32 W :=
  gs_isWeighingMatrix (m := 9) (w := 32) [-1, 1, 1, -1, -1, -1, 1, 0, 1] [1, -1, 1, -1, 0, 1, 1, -1, -1] [1, 0, -1, 1, 1, 1, 1, 1, -1] [1, 1, 1, 1, 0, 1, -1, -1, 1] (by decide +kernel)

private theorem node_36_33 : ∃ W, IsWeighingMatrix (n := 36) 33 W :=
  gs_isWeighingMatrix (m := 9) (w := 33) [1, 1, -1, -1, 0, -1, 1, -1, 1] [0, 1, 1, -1, 1, -1, -1, 1, 1] [-1, 1, 0, -1, -1, 1, 1, 1, 1] [1, 1, 1, -1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_36_34 : ∃ W, IsWeighingMatrix (n := 36) 34 W :=
  transport (by decide) (by decide) (doubleWeight node_18_17)

private theorem node_36_35 : ∃ W, IsWeighingMatrix (n := 36) 35 W :=
  gs_isWeighingMatrix (m := 9) (w := 35) [-1, -1, 0, 1, 1, 1, -1, 1, -1] [1, 1, -1, 1, -1, 1, 1, -1, -1] [1, -1, 1, 1, 1, -1, 1, 1, -1] [1, 1, 1, 1, -1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_36_36 : ∃ W, IsWeighingMatrix (n := 36) 36 W :=
  gs_isWeighingMatrix (m := 9) (w := 36) [1, -1, 1, -1, 1, -1, -1, 1, 1] [1, 1, -1, 1, -1, -1, -1, 1, 1] [1, 1, 1, 1, -1, -1, 1, 1, -1] [1, -1, 1, 1, 1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_40_21 : ∃ W, IsWeighingMatrix (n := 40) 21 W :=
  gs_isWeighingMatrix (m := 10) (w := 21) [-1, 1, -1, 0, 1, 1, 1, -1, -1, 0] [0, 1, 0, 1, -1, 0, 0, 0, 0, 0] [0, 0, -1, 0, 1, 1, -1, 1, 1, 0] [1, 0, 0, 0, 1, 0, 1, 1, 0, 0] (by decide +kernel)

private theorem node_40_22 : ∃ W, IsWeighingMatrix (n := 40) 22 W :=
  transport (by decide) (by decide) (doubleWeight node_20_11)

private theorem node_40_23 : ∃ W, IsWeighingMatrix (n := 40) 23 W :=
  gs_isWeighingMatrix (m := 10) (w := 23) [-1, 1, 1, 1, 1, -1, -1, 0, 0, 0] [1, 1, 0, -1, 1, 0, 0, 0, 0, 0] [0, 0, 1, 0, 0, 1, 1, 0, 1, -1] [1, 1, 0, 1, 0, 1, -1, 1, 0, -1] (by decide +kernel)

private theorem node_40_24 : ∃ W, IsWeighingMatrix (n := 40) 24 W :=
  transport (by decide) (by decide) (doubleWeight node_20_12)

private theorem node_40_25 : ∃ W, IsWeighingMatrix (n := 40) 25 W :=
  gs_isWeighingMatrix (m := 10) (w := 25) [1, 0, 1, 0, 0, 0, -1, 0, -1, 0] [0, -1, 1, 0, -1, 1, 1, 0, -1, 0] [0, -1, 1, 0, 1, -1, 0, 1, 1, 1] [1, 0, 0, -1, 1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_40_26 : ∃ W, IsWeighingMatrix (n := 40) 26 W :=
  transport (by decide) (by decide) (doubleWeight node_20_13)

private theorem node_40_27 : ∃ W, IsWeighingMatrix (n := 40) 27 W :=
  transport (by decide) (by decide) (kronecker w43 node_10_9)

private theorem node_40_28 : ∃ W, IsWeighingMatrix (n := 40) 28 W :=
  transport (by decide) (by decide) (doubleWeight node_20_14)

private theorem node_40_29 : ∃ W, IsWeighingMatrix (n := 40) 29 W :=
  gs_isWeighingMatrix (m := 10) (w := 29) [0, 1, -1, -1, 1, 0, -1, -1, 1, 1] [-1, 1, 0, 0, 0, -1, 1, -1, 1, 0] [-1, -1, 0, 0, 0, 1, 1, 1, 1, 0] [1, -1, 1, 1, 1, -1, 1, 1, 1, 0] (by decide +kernel)

private theorem node_40_30 : ∃ W, IsWeighingMatrix (n := 40) 30 W :=
  transport (by decide) (by decide) (doubleWeight node_20_15)

private theorem node_40_31 : ∃ W, IsWeighingMatrix (n := 40) 31 W :=
  gs_isWeighingMatrix (m := 10) (w := 31) [1, -1, -1, 1, 0, 1, 1, 0, -1, 1] [1, 1, -1, 1, 0, 1, 1, -1, 0, 0] [-1, 1, 1, 1, 1, 1, -1, 1, -1, 0] [1, -1, 0, 0, 1, 1, 1, 1, -1, 0] (by decide +kernel)

private theorem node_40_32 : ∃ W, IsWeighingMatrix (n := 40) 32 W :=
  transport (by decide) (by decide) (doubleWeight node_20_16)

private theorem node_40_33 : ∃ W, IsWeighingMatrix (n := 40) 33 W :=
  gs_isWeighingMatrix (m := 10) (w := 33) [-1, -1, 1, 1, -1, 1, 0, 1, 0, -1] [0, 1, -1, 1, -1, -1, 1, 1, 0, 0] [1, 1, -1, 0, 1, 1, -1, 1, 0, 1] [1, -1, -1, 1, 1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_40_34 : ∃ W, IsWeighingMatrix (n := 40) 34 W :=
  transport (by decide) (by decide) (doubleWeight node_20_17)

private theorem node_40_35 : ∃ W, IsWeighingMatrix (n := 40) 35 W :=
  gs_isWeighingMatrix (m := 10) (w := 35) [0, -1, 1, 1, -1, 0, -1, 1, -1, 1] [0, -1, 1, 1, -1, 1, 1, 1, -1, -1] [-1, 1, -1, 1, 1, 1, 1, 1, 0, -1] [1, -1, 1, 1, 1, -1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_40_36 : ∃ W, IsWeighingMatrix (n := 40) 36 W :=
  transport (by decide) (by decide) (kronecker w44 node_10_9)

private theorem node_40_37 : ∃ W, IsWeighingMatrix (n := 40) 37 W :=
  gs_isWeighingMatrix (m := 10) (w := 37) [-1, 1, 1, 1, -1, -1, -1, 1, 1, 1] [1, 1, -1, 1, 1, -1, 1, -1, 1, -1] [-1, 0, 1, -1, -1, 1, 0, 1, 1, 1] [1, 1, 1, 1, 1, -1, -1, 1, 0, 1] (by decide +kernel)

private theorem node_40_38 : ∃ W, IsWeighingMatrix (n := 40) 38 W :=
  transport (by decide) (by decide) (doubleWeight node_20_19)

private theorem node_40_39 : ∃ W, IsWeighingMatrix (n := 40) 39 W :=
  transport (by decide) rfl (dyadicConf 5 (by omega) node_20_19 1 39 (by decide) (by decide))

private theorem node_40_40 : ∃ W, IsWeighingMatrix (n := 40) 40 W :=
  transport (by decide) rfl (dyadicConf 5 (by omega) node_20_19 1 40 (by decide) (by decide))

private theorem node_44_21 : ∃ W, IsWeighingMatrix (n := 44) 21 W :=
  gs_isWeighingMatrix (m := 11) (w := 21) [1, 0, -1, 1, 0, 0, -1, 0, -1, 0, 1] [0, 0, 0, 0, 0, 1, 1, 0, 0, -1, 0] [1, -1, 0, -1, 1, 0, 0, 1, 1, 0, 0] [-1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1] (by decide +kernel)

private theorem node_44_22 : ∃ W, IsWeighingMatrix (n := 44) 22 W :=
  gs_isWeighingMatrix (m := 11) (w := 22) [0, 0, 1, -1, 0, 1, -1, 0, -1, 1, 0] [1, 1, -1, -1, 0, 0, 1, 0, 0, 1, 0] [0, 0, 0, 0, 1, 1, 1, -1, 0, 1, 0] [0, 0, 0, 0, 0, -1, 1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_44_23 : ∃ W, IsWeighingMatrix (n := 44) 23 W :=
  gs_isWeighingMatrix (m := 11) (w := 23) [0, -1, 0, 1, 1, -1, 0, 0, 0, 1, 0] [0, 0, -1, 1, 1, 1, 0, 1, -1, 0, 0] [1, 0, 0, 0, 0, 0, 0, 1, 1, -1, 1] [0, 1, 1, 1, 0, 0, -1, 1, -1, 0, 1] (by decide +kernel)

private theorem node_44_24 : ∃ W, IsWeighingMatrix (n := 44) 24 W :=
  gs_isWeighingMatrix (m := 11) (w := 24) [0, -1, 0, 1, 1, -1, 0, 0, 1, -1, 0] [-1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 1] [0, 1, 1, 1, 0, 0, 0, 0, -1, 0, 0] [-1, 1, -1, 1, 1, 0, 0, 1, 1, 1, 0] (by decide +kernel)

private theorem node_44_25 : ∃ W, IsWeighingMatrix (n := 44) 25 W :=
  gs_isWeighingMatrix (m := 11) (w := 25) [-1, -1, 0, 0, 1, 1, 1, -1, 0, 0, 0] [0, 1, 0, -1, 0, 0, 0, 1, -1, -1, 1] [0, 1, -1, 0, -1, 1, -1, 0, 1, 0, 0] [1, 0, 1, 1, 1, 0, -1, 1, 0, 0, 1] (by decide +kernel)

private theorem node_44_26 : ∃ W, IsWeighingMatrix (n := 44) 26 W :=
  gs_isWeighingMatrix (m := 11) (w := 26) [-1, 0, 1, -1, 0, 0, 1, 0, 1, 0, 1] [1, 1, -1, 0, 1, 1, 0, 0, -1, 0, 0] [1, 0, 0, -1, 1, 1, 1, 0, 1, 0, -1] [1, 1, 1, 1, 0, 0, 1, -1, 0, 0, -1] (by decide +kernel)

private theorem node_44_27 : ∃ W, IsWeighingMatrix (n := 44) 27 W :=
  gs_isWeighingMatrix (m := 11) (w := 27) [0, -1, 0, 0, 1, 1, 0, -1, 1, -1, 0] [1, -1, 0, 1, 1, 1, -1, 1, 1, 0, -1] [0, 0, 1, 0, -1, 0, 0, 0, 1, 1, 1] [0, 0, 1, 1, 1, -1, 1, 0, 1, 0, -1] (by decide +kernel)

private theorem node_44_28 : ∃ W, IsWeighingMatrix (n := 44) 28 W :=
  gs_isWeighingMatrix (m := 11) (w := 28) [1, 0, -1, 1, 1, -1, 0, 1, -1, 1, 0] [-1, 1, -1, 1, 0, 1, 1, 1, 1, -1, -1] [0, 0, 0, 1, 0, 0, 0, 1, 1, 0, -1] [1, -1, 0, 0, 1, 1, 0, 1, 0, 0, 1] (by decide +kernel)

private theorem node_44_29 : ∃ W, IsWeighingMatrix (n := 44) 29 W :=
  gs_isWeighingMatrix (m := 11) (w := 29) [0, 1, -1, -1, -1, 0, 1, 0, 1, 1, -1] [1, -1, -1, 0, 1, -1, 0, 1, 0, 1, 1] [0, 1, 0, 1, -1, 1, 0, 0, 1, -1, 1] [0, 1, 0, 0, 1, 1, 1, 0, -1, 0, 1] (by decide +kernel)

private theorem node_44_30 : ∃ W, IsWeighingMatrix (n := 44) 30 W :=
  gs_isWeighingMatrix (m := 11) (w := 30) [-1, -1, -1, 1, 1, 1, -1, 1, 0, 1, -1] [0, -1, 1, 0, -1, 1, 0, 1, 0, 0, 0] [0, 1, 0, -1, 1, -1, 0, 1, 1, 1, -1] [1, 1, 0, 0, 1, -1, 0, 1, 1, 1, 0] (by decide +kernel)

private theorem node_44_31 : ∃ W, IsWeighingMatrix (n := 44) 31 W :=
  gs_isWeighingMatrix (m := 11) (w := 31) [1, 0, 0, 0, 0, 1, 1, 0, -1, 1, -1] [1, -1, 0, 1, 1, 1, 0, -1, 1, -1, 1] [1, 1, 1, 0, 1, -1, 0, 0, 1, -1, 0] [1, 1, 1, 0, -1, -1, 1, 0, -1, 1, 1] (by decide +kernel)

private theorem node_44_32 : ∃ W, IsWeighingMatrix (n := 44) 32 W :=
  gs_isWeighingMatrix (m := 11) (w := 32) [0, -1, -1, -1, 1, 1, 1, 0, 1, -1, 0] [0, -1, 0, 0, 1, -1, 0, -1, 1, 0, 1] [-1, 1, 1, -1, 0, 1, 0, 1, 0, 1, 1] [1, 1, 1, -1, -1, 1, 1, -1, 1, 0, 1] (by decide +kernel)

private theorem node_44_33 : ∃ W, IsWeighingMatrix (n := 44) 33 W :=
  gs_isWeighingMatrix (m := 11) (w := 33) [1, 0, -1, 1, 1, 1, -1, 0, -1, -1, 0] [0, -1, 1, 0, 0, 1, 0, 1, 1, -1, -1] [-1, 1, 0, 0, 1, 1, 0, -1, 1, 1, 1] [1, 1, 1, 1, 1, -1, 0, 1, -1, 1, -1] (by decide +kernel)

private theorem node_44_34 : ∃ W, IsWeighingMatrix (n := 44) 34 W :=
  gs_isWeighingMatrix (m := 11) (w := 34) [1, 1, -1, 0, -1, 1, 0, 0, 0, -1, 0] [-1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1] [1, 1, 0, 1, -1, -1, 0, 1, -1, 1, 1] [1, 1, 0, 1, 1, 0, 1, -1, -1, 1, 0] (by decide +kernel)

private theorem node_44_35 : ∃ W, IsWeighingMatrix (n := 44) 35 W :=
  gs_isWeighingMatrix (m := 11) (w := 35) [-1, 0, 0, 1, 0, 0, 1, 0, -1, -1, 1] [-1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1] [1, -1, -1, 0, 1, 1, 1, -1, 1, 1, 0] [1, 1, 0, 1, 1, 0, -1, 1, -1, 1, 1] (by decide +kernel)

private theorem node_44_36 : ∃ W, IsWeighingMatrix (n := 44) 36 W :=
  gs_isWeighingMatrix (m := 11) (w := 36) [1, 1, 1, -1, -1, -1, 1, 1, -1, 1, -1] [0, 1, -1, 0, 1, 1, -1, 1, 0, 0, -1] [1, 0, 0, 1, -1, -1, 1, -1, 1, 1, 1] [0, 1, 0, 1, 1, 1, 1, 1, -1, -1, 1] (by decide +kernel)

private theorem node_44_37 : ∃ W, IsWeighingMatrix (n := 44) 37 W :=
  gs_isWeighingMatrix (m := 11) (w := 37) [-1, 0, 1, -1, -1, -1, 0, 1, 1, 1, 0] [-1, 1, 1, -1, 1, 0, -1, -1, 1, -1, 1] [-1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1] [1, 0, 1, 1, 1, 0, 1, 0, -1, 1, 1] (by decide +kernel)

private theorem node_44_38 : ∃ W, IsWeighingMatrix (n := 44) 38 W :=
  gs_isWeighingMatrix (m := 11) (w := 38) [1, 1, 0, -1, -1, 1, -1, 1, -1, 1, 1] [-1, -1, 1, 1, 0, 1, 1, -1, 1, 0, 1] [0, 1, 1, -1, -1, 0, 1, 1, -1, 1, 1] [1, 1, 1, 1, 1, -1, 0, -1, 1, 1, -1] (by decide +kernel)

private theorem node_44_39 : ∃ W, IsWeighingMatrix (n := 44) 39 W :=
  gs_isWeighingMatrix (m := 11) (w := 39) [-1, 1, -1, 1, -1, 1, 1, 0, 1, 0, -1] [-1, 1, 1, -1, 0, -1, 0, -1, 1, 1, 1] [1, 1, -1, -1, 1, 1, 1, -1, -1, 1, -1] [-1, 1, 1, 1, 1, 1, 1, 1, 0, 1, -1] (by decide +kernel)

private theorem node_44_40 : ∃ W, IsWeighingMatrix (n := 44) 40 W :=
  gs_isWeighingMatrix (m := 11) (w := 40) [1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 0] [-1, 1, -1, -1, -1, 1, 0, 1, 1, -1, 1] [1, -1, -1, 1, 1, 1, -1, 1, -1, 0, 1] [1, -1, 1, 1, 1, 1, 1, 1, 0, -1, 1] (by decide +kernel)

private theorem node_44_41 : ∃ W, IsWeighingMatrix (n := 44) 41 W :=
  gs_isWeighingMatrix (m := 11) (w := 41) [-1, 1, 0, 1, 1, -1, -1, -1, 1, -1, 1] [1, 1, 1, 1, -1, -1, 1, 1, -1, -1, 1] [-1, 1, 1, -1, 1, -1, 0, 1, 1, 1, 1] [1, 1, 1, 1, -1, 1, -1, -1, 1, 1, 0] (by decide +kernel)

private theorem node_44_42 : ∃ W, IsWeighingMatrix (n := 44) 42 W :=
  gs_isWeighingMatrix (m := 11) (w := 42) [1, 1, 1, 1, -1, -1, -1, 0, -1, 1, -1] [-1, 1, 1, -1, -1, -1, 1, 1, -1, 1, 1] [1, -1, 1, 0, 1, 1, 1, -1, 1, 1, -1] [1, 1, -1, -1, 1, 1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_44_43 : ∃ W, IsWeighingMatrix (n := 44) 43 W :=
  transport (by decide) rfl (paleyPrime 43 (by decide) (by decide))

private theorem node_44_44 : ∃ W, IsWeighingMatrix (n := 44) 44 W :=
  transport (by decide) rfl (dyadicConf 11 (by omega) node_44_43 0 44 (by decide) (by decide))

private theorem node_48_25 : ∃ W, IsWeighingMatrix (n := 48) 25 W :=
  gs_isWeighingMatrix (m := 12) (w := 25) [-1, -1, 1, 0, 1, 0, -1, 0, 0, 0, 0, 1] [0, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 1] [0, 0, 0, 1, -1, 1, 1, 1, 0, 1, 0, -1] [1, 1, 1, 0, 0, 0, 0, -1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_48_26 : ∃ W, IsWeighingMatrix (n := 48) 26 W :=
  transport (by decide) (by decide) (doubleWeight node_24_13)

private theorem node_48_27 : ∃ W, IsWeighingMatrix (n := 48) 27 W :=
  transport (by decide) (by decide) (kronecker w43 node_12_9)

private theorem node_48_28 : ∃ W, IsWeighingMatrix (n := 48) 28 W :=
  transport (by decide) (by decide) (kronecker w44 node_12_7)

private theorem node_48_29 : ∃ W, IsWeighingMatrix (n := 48) 29 W :=
  gs_isWeighingMatrix (m := 12) (w := 29) [0, 1, -1, -1, -1, 0, 1, 0, 0, 1, 1, -1] [-1, 0, 1, 0, -1, 1, -1, 1, 1, 1, 1, -1] [0, 1, 0, 1, 0, 1, 1, -1, 0, 0, -1, 1] [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_48_30 : ∃ W, IsWeighingMatrix (n := 48) 30 W :=
  transport (by decide) (by decide) (kronecker w43 node_12_10)

private theorem node_48_31 : ∃ W, IsWeighingMatrix (n := 48) 31 W :=
  gs_isWeighingMatrix (m := 12) (w := 31) [1, 0, 1, 1, -1, 0, 1, 0, 1, -1, -1, 0] [-1, 0, 1, 1, -1, 0, 0, 1, 1, -1, 1, 1] [-1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, -1] [1, 0, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0] (by decide +kernel)

private theorem node_48_32 : ∃ W, IsWeighingMatrix (n := 48) 32 W :=
  transport (by decide) (by decide) (kronecker w44 node_12_8)

private theorem node_48_33 : ∃ W, IsWeighingMatrix (n := 48) 33 W :=
  transport (by decide) (by decide) (kronecker w43 node_12_11)

private theorem node_48_34 : ∃ W, IsWeighingMatrix (n := 48) 34 W :=
  transport (by decide) (by decide) (doubleWeight node_24_17)

private theorem node_48_35 : ∃ W, IsWeighingMatrix (n := 48) 35 W :=
  gs_isWeighingMatrix (m := 12) (w := 35) [0, 0, -1, 1, 0, 1, -1, -1, 0, 1, 0, 0] [-1, -1, -1, 0, 0, 0, 1, 1, -1, 1, 1, 1] [1, 1, 1, 1, -1, 0, 0, -1, 1, 0, -1, 1] [0, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_48_36 : ∃ W, IsWeighingMatrix (n := 48) 36 W :=
  transport (by decide) (by decide) (kronecker w44 node_12_9)

private theorem node_48_37 : ∃ W, IsWeighingMatrix (n := 48) 37 W :=
  gs_isWeighingMatrix (m := 12) (w := 37) [1, 0, -1, 0, 1, -1, 0, -1, 0, 1, 0, 1] [1, -1, 0, -1, 1, -1, 1, 0, -1, 1, 1, 1] [1, 1, 1, -1, 1, 1, 1, -1, 1, -1, -1, 1] [0, 1, 1, -1, -1, 1, 0, 0, 0, 1, 1, 1] (by decide +kernel)

private theorem node_48_38 : ∃ W, IsWeighingMatrix (n := 48) 38 W :=
  transport (by decide) (by decide) (doubleWeight node_24_19)

private theorem node_48_39 : ∃ W, IsWeighingMatrix (n := 48) 39 W :=
  gs_isWeighingMatrix (m := 12) (w := 39) [1, 0, -1, 1, -1, 1, -1, -1, -1, 1, 1, 1] [-1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1, 1] [1, 0, -1, 0, 0, 1, -1, 0, 1, 1, 1, 0] [-1, 1, 1, 0, 0, 1, 1, 1, 1, 1, -1, 0] (by decide +kernel)

private theorem node_48_40 : ∃ W, IsWeighingMatrix (n := 48) 40 W :=
  transport (by decide) (by decide) (kronecker w44 node_12_10)

private theorem node_48_41 : ∃ W, IsWeighingMatrix (n := 48) 41 W :=
  gs_isWeighingMatrix (m := 12) (w := 41) [-1, -1, 0, 1, -1, 1, 1, 0, -1, 1, -1, 1] [1, 0, 0, 1, 1, 1, -1, 0, -1, -1, 1, 1] [-1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1] [-1, 1, 1, 1, 1, 1, 0, 0, 1, 1, -1, -1] (by decide +kernel)

private theorem node_48_42 : ∃ W, IsWeighingMatrix (n := 48) 42 W :=
  transport (by decide) (by decide) (doubleWeight node_24_21)

private theorem node_48_43 : ∃ W, IsWeighingMatrix (n := 48) 43 W :=
  gs_isWeighingMatrix (m := 12) (w := 43) [-1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 1] [1, -1, -1, 1, 1, 0, 1, -1, 0, 1, 1, 0] [-1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 0] [0, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1] (by decide +kernel)

private theorem node_48_44 : ∃ W, IsWeighingMatrix (n := 48) 44 W :=
  transport (by decide) (by decide) (kronecker w44 node_12_11)

private theorem node_48_45 : ∃ W, IsWeighingMatrix (n := 48) 45 W :=
  transport (by decide) rfl (dyadicConf 3 (by omega) node_12_11 2 45 (by decide) (by decide))

private theorem node_48_46 : ∃ W, IsWeighingMatrix (n := 48) 46 W :=
  transport (by decide) (by decide) (doubleWeight node_24_23)

private theorem node_48_47 : ∃ W, IsWeighingMatrix (n := 48) 47 W :=
  transport (by decide) rfl (paleyPrime 47 (by decide) (by decide))

private theorem node_48_48 : ∃ W, IsWeighingMatrix (n := 48) 48 W :=
  transport (by decide) rfl (dyadicConf 3 (by omega) node_12_11 2 48 (by decide) (by decide))

private theorem node_26_25 : ∃ W, IsWeighingMatrix (n := 26) 25 W :=
  transport (by decide) (by decide) (paleyPow 5 2 (by decide) (by decide) (by decide))

private theorem node_52_25 : ∃ W, IsWeighingMatrix (n := 52) 25 W :=
  transport (by decide) rfl (addOrders node_26_25 node_26_25)

private theorem node_52_26 : ∃ W, IsWeighingMatrix (n := 52) 26 W :=
  gs_isWeighingMatrix (m := 13) (w := 26) [-1, 1, -1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0] [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0] [1, 1, 0, 1, 1, 0, 0, 0, 0, 1, -1, -1, 0] [0, 0, -1, 0, 1, 1, 1, 0, 1, -1, 1, 1, -1] (by decide +kernel)

private theorem node_52_27 : ∃ W, IsWeighingMatrix (n := 52) 27 W :=
  gs_isWeighingMatrix (m := 13) (w := 27) [1, 0, 0, 0, -1, -1, 1, 0, 0, 0, -1, 1, 0] [0, -1, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1] [1, 1, 1, -1, -1, 0, 1, -1, 0, 1, 0, 1, 0] [0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 1, 0] (by decide +kernel)

private theorem node_52_28 : ∃ W, IsWeighingMatrix (n := 52) 28 W :=
  gs_isWeighingMatrix (m := 13) (w := 28) [0, 0, 0, 1, 1, 1, -1, -1, 1, 0, -1, 0, 0] [1, 0, 0, -1, 0, 0, 1, 1, 1, 0, 0, 1, -1] [0, 1, 1, 0, 1, -1, 0, 1, -1, 0, 1, 0, 0] [0, 0, -1, 0, 0, 1, 1, 1, -1, 1, 0, 1, 0] (by decide +kernel)

private theorem node_52_29 : ∃ W, IsWeighingMatrix (n := 52) 29 W :=
  gs_isWeighingMatrix (m := 13) (w := 29) [1, -1, 0, 0, 0, -1, 0, 0, 1, 1, -1, 0, 0] [-1, 0, 1, 1, 1, 1, 0, 0, -1, 0, 0, -1, 1] [0, 1, 1, -1, 1, 0, 1, 1, 0, -1, -1, 1, 0] [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, -1, 1] (by decide +kernel)

private theorem node_52_30 : ∃ W, IsWeighingMatrix (n := 52) 30 W :=
  gs_isWeighingMatrix (m := 13) (w := 30) [0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, -1, 1] [-1, 1, 1, -1, 1, 1, 1, 0, 1, 0, 0, -1, -1] [0, -1, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 1] [1, 0, 1, -1, 0, 0, 1, 0, 0, 1, 1, -1, 1] (by decide +kernel)

private theorem node_52_31 : ∃ W, IsWeighingMatrix (n := 52) 31 W :=
  gs_isWeighingMatrix (m := 13) (w := 31) [0, 1, 1, -1, 1, 0, -1, -1, 0, 1, 0, 1, 0] [0, 1, -1, 1, 1, 0, -1, -1, 1, 0, 1, 0, 1] [1, 1, 0, 0, 0, 0, -1, 0, 0, 1, 1, 0, 0] [0, 1, 1, 0, 0, 0, 1, 1, -1, 1, -1, -1, 1] (by decide +kernel)

private theorem node_52_32 : ∃ W, IsWeighingMatrix (n := 52) 32 W :=
  gs_isWeighingMatrix (m := 13) (w := 32) [1, 1, 0, 0, 0, 1, -1, -1, 1, -1, -1, 0, 0] [-1, 0, 0, -1, 0, 0, 0, 1, 1, 1, -1, 0, 0] [1, 1, 0, -1, 1, 1, 1, 0, -1, 0, 0, 0, 1] [1, -1, 1, 0, 0, 1, -1, 1, 0, 1, -1, 1, 1] (by decide +kernel)

private theorem node_52_33 : ∃ W, IsWeighingMatrix (n := 52) 33 W :=
  gs_isWeighingMatrix (m := 13) (w := 33) [0, 0, 0, 0, 1, 1, -1, 1, 0, 0, -1, 0, 1] [1, 1, 0, 1, 1, -1, 0, -1, 0, 1, 0, -1, 0] [1, 0, 1, 1, -1, 1, -1, -1, -1, 1, 1, 1, 0] [0, 0, 0, 1, 1, -1, 1, -1, 0, 1, 1, 0, 1] (by decide +kernel)

private theorem node_52_34 : ∃ W, IsWeighingMatrix (n := 52) 34 W :=
  gs_isWeighingMatrix (m := 13) (w := 34) [1, 1, 0, -1, 1, 0, 1, -1, 0, 0, -1, 1, -1] [0, 1, 0, 0, 1, -1, 0, 0, 1, -1, -1, 0, 1] [0, 0, 1, 1, 0, 1, 1, -1, -1, 0, 0, 1, 1] [0, 1, 1, 1, 1, 0, 0, -1, -1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_52_35 : ∃ W, IsWeighingMatrix (n := 52) 35 W :=
  gs_isWeighingMatrix (m := 13) (w := 35) [1, 1, 0, 0, 1, -1, -1, 1, 0, 1, -1, -1, -1] [1, 0, 1, 0, 1, -1, 0, 0, -1, -1, 1, -1, 1] [1, 1, 0, 0, 1, 1, 1, 0, -1, 1, -1, -1, 0] [1, 1, 0, -1, 1, 0, 1, 0, 1, 0, 0, 1, 0] (by decide +kernel)

private theorem node_52_36 : ∃ W, IsWeighingMatrix (n := 52) 36 W :=
  gs_isWeighingMatrix (m := 13) (w := 36) [1, 0, 0, 1, -1, -1, 1, -1, 1, 1, 1, 0, 0] [0, 1, 0, 1, -1, -1, 0, 1, 0, 0, 1, 1, 0] [-1, 1, 1, 0, 1, -1, 0, 1, 0, 1, 1, 0, -1] [-1, 1, -1, 1, -1, -1, 0, 1, 1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_52_37 : ∃ W, IsWeighingMatrix (n := 52) 37 W :=
  gs_isWeighingMatrix (m := 13) (w := 37) [0, -1, -1, 1, 0, 1, 0, 1, -1, 1, 0, -1, 1] [0, -1, 0, 1, 0, -1, 0, -1, 1, 0, 1, 1, 1] [-1, 0, 1, 1, 1, 1, -1, 1, 1, 0, 0, -1, 1] [1, 1, 0, 1, 1, 1, -1, -1, 0, 0, 1, 1, -1] (by decide +kernel)

private theorem node_52_38 : ∃ W, IsWeighingMatrix (n := 52) 38 W :=
  gs_isWeighingMatrix (m := 13) (w := 38) [-1, -1, 1, 0, 0, 1, 1, 1, 1, -1, 1, 0, -1] [-1, 1, 1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1] [1, -1, 1, 0, 1, 0, 1, 1, -1, 1, 1, -1, -1] [1, 1, 1, 0, 0, -1, 1, 1, 1, 0, -1, 0, 0] (by decide +kernel)

private theorem node_52_39 : ∃ W, IsWeighingMatrix (n := 52) 39 W :=
  gs_isWeighingMatrix (m := 13) (w := 39) [-1, 0, 1, -1, -1, -1, 1, 0, 1, 1, 1, -1, 1] [1, 1, 1, 1, -1, 1, 0, 0, -1, 0, 1, -1, -1] [-1, 1, 1, 0, 0, -1, 0, 0, 1, 1, -1, 1, 1] [0, 1, 1, 1, -1, 0, -1, 1, 0, 1, 1, 1, 0] (by decide +kernel)

private theorem node_52_40 : ∃ W, IsWeighingMatrix (n := 52) 40 W :=
  gs_isWeighingMatrix (m := 13) (w := 40) [-1, 1, 0, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1] [0, 0, 1, -1, 1, 0, 1, 1, 0, -1, 1, 0, -1] [0, 1, 0, -1, -1, 1, 1, 1, 1, 1, 1, 0, -1] [0, 1, 0, -1, -1, 1, 1, 1, 1, 1, -1, 1, 0] (by decide +kernel)

private theorem node_52_41 : ∃ W, IsWeighingMatrix (n := 52) 41 W :=
  gs_isWeighingMatrix (m := 13) (w := 41) [1, -1, 0, 1, -1, 1, -1, 0, -1, 0, -1, 1, 1] [1, 1, 0, 1, 0, -1, -1, -1, 0, 0, -1, 1, 0] [1, 1, 0, 1, -1, 1, 1, 0, 0, 1, -1, -1, 1] [-1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_52_42 : ∃ W, IsWeighingMatrix (n := 52) 42 W :=
  gs_isWeighingMatrix (m := 13) (w := 42) [1, -1, -1, -1, 1, 0, 0, 0, -1, 1, -1, 1, 1] [-1, 1, 1, 0, 0, 1, -1, -1, -1, 1, -1, 1, 1] [0, 1, 1, -1, 1, 1, 0, -1, -1, 1, 1, 1, 0] [0, 1, 0, 1, -1, -1, 1, -1, 1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_52_43 : ∃ W, IsWeighingMatrix (n := 52) 43 W :=
  gs_isWeighingMatrix (m := 13) (w := 43) [0, -1, 0, 1, -1, 1, 1, 1, -1, 1, 1, 1, -1] [1, -1, -1, -1, 1, -1, 1, 1, -1, 1, 1, 1, 1] [1, 0, 1, -1, 1, 1, -1, -1, 1, 0, 1, -1, 1] [0, 1, 0, 0, 1, 1, 0, 0, -1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_52_44 : ∃ W, IsWeighingMatrix (n := 52) 44 W :=
  gs_isWeighingMatrix (m := 13) (w := 44) [0, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, -1] [-1, 1, 0, 1, -1, -1, 1, 1, 1, 1, -1, 0, 0] [1, 0, 0, -1, 1, 1, 1, -1, 1, 1, -1, 0, -1] [0, 1, 1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1] (by decide +kernel)

private theorem node_52_45 : ∃ W, IsWeighingMatrix (n := 52) 45 W :=
  gs_isWeighingMatrix (m := 13) (w := 45) [1, -1, 1, 1, -1, 1, 0, 1, -1, -1, -1, -1, 1] [-1, -1, 0, 0, 0, -1, 1, 1, 1, 1, 1, -1, 1] [-1, 1, 0, 1, -1, 1, 1, -1, -1, 1, 1, 1, 1] [1, -1, 1, 0, 1, 0, 1, 1, -1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_52_46 : ∃ W, IsWeighingMatrix (n := 52) 46 W :=
  gs_isWeighingMatrix (m := 13) (w := 46) [-1, -1, 1, -1, 0, 1, -1, 1, -1, 1, -1, 1, 1] [-1, 0, -1, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1] [1, 1, 1, -1, -1, 1, 1, -1, 1, 1, 0, -1, 0] [-1, 0, 1, 1, 1, -1, 1, 1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_52_47 : ∃ W, IsWeighingMatrix (n := 52) 47 W :=
  gs_isWeighingMatrix (m := 13) (w := 47) [1, 1, 1, 1, 1, -1, -1, -1, 1, 0, -1, 1, -1] [1, -1, 1, 1, -1, 0, 1, 1, 1, 1, -1, -1, 0] [-1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, 1] [1, 1, 0, 1, 1, -1, 1, 1, -1, 0, -1, 1, 1] (by decide +kernel)

private theorem node_52_48 : ∃ W, IsWeighingMatrix (n := 52) 48 W :=
  gs_isWeighingMatrix (m := 13) (w := 48) [-1, -1, 1, 1, 1, 1, 1, -1, 0, 1, -1, 1, -1] [1, -1, 1, 1, -1, -1, 1, 0, -1, -1, 1, 1, 1] [-1, -1, 1, 1, 1, 1, -1, 0, 1, -1, 1, -1, 1] [-1, 0, 1, 1, -1, 1, -1, 1, 1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_52_49 : ∃ W, IsWeighingMatrix (n := 52) 49 W :=
  gs_isWeighingMatrix (m := 13) (w := 49) [1, -1, 1, 1, -1, -1, 0, 1, 1, -1, 1, -1, 1] [1, -1, 1, 1, 0, -1, 1, -1, 1, 1, 1, -1, -1] [1, 1, 1, 1, 1, -1, 1, -1, 1, 0, -1, -1, 1] [-1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1] (by decide +kernel)

private theorem node_52_50 : ∃ W, IsWeighingMatrix (n := 52) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_26_25)

private theorem node_52_51 : ∃ W, IsWeighingMatrix (n := 52) 51 W :=
  gs_isWeighingMatrix (m := 13) (w := 51) [1, -1, -1, -1, -1, 1, 0, -1, 1, 1, 1, 1, -1] [-1, 1, 1, -1, 1, -1, 1, -1, 1, 1, 1, -1, -1] [-1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 1, 1, 1] [1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_52_52 : ∃ W, IsWeighingMatrix (n := 52) 52 W :=
  gs_isWeighingMatrix (m := 13) (w := 52) [1, -1, -1, 1, -1, 1, -1, 1, 1, 1, -1, 1, -1] [-1, 1, -1, -1, 1, 1, 1, 1, -1, -1, 1, 1, -1] [1, 1, 1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1] [1, 1, 1, -1, 1, 1, 1, 1, -1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_56_29 : ∃ W, IsWeighingMatrix (n := 56) 29 W :=
  gs_isWeighingMatrix (m := 14) (w := 29) [0, 1, 1, 0, -1, 1, -1, -1, 0, 0, 1, 0, -1, 0] [1, 0, 1, 0, 0, 0, -1, 1, 0, -1, -1, 0, 0, 0] [-1, -1, 1, 0, 0, -1, 1, 0, 0, 1, 1, 0, 1, 0] [1, 0, 1, 1, 0, 1, 0, 0, -1, 1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_56_30 : ∃ W, IsWeighingMatrix (n := 56) 30 W :=
  transport (by decide) (by decide) (doubleWeight node_28_15)

private theorem node_56_31 : ∃ W, IsWeighingMatrix (n := 56) 31 W :=
  gs_isWeighingMatrix (m := 14) (w := 31) [0, 0, 0, -1, -1, 1, 0, 0, -1, 1, 1, 1, 1, 0] [-1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 1, 1, -1, 1] [0, -1, 1, 1, 1, 0, -1, 0, 1, -1, 1, 1, 0, 0] [-1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_56_32 : ∃ W, IsWeighingMatrix (n := 56) 32 W :=
  transport (by decide) (by decide) (doubleWeight node_28_16)

private theorem node_56_33 : ∃ W, IsWeighingMatrix (n := 56) 33 W :=
  gs_isWeighingMatrix (m := 14) (w := 33) [0, 0, 1, 0, 1, 1, 0, -1, 0, 0, -1, -1, 0, 0] [-1, 1, 1, 1, 0, 1, -1, 0, -1, -1, 1, 1, 0, -1] [1, -1, 1, -1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0] [-1, 0, 1, 0, 0, 1, 0, 0, 1, -1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_56_34 : ∃ W, IsWeighingMatrix (n := 56) 34 W :=
  transport (by decide) (by decide) (doubleWeight node_28_17)

private theorem node_56_35 : ∃ W, IsWeighingMatrix (n := 56) 35 W :=
  gs_isWeighingMatrix (m := 14) (w := 35) [0, 0, -1, 1, 0, -1, 0, 1, -1, -1, 1, 0, 1, 0] [1, 0, -1, -1, -1, 0, 0, 1, 1, -1, 1, 0, 0, 1] [1, 0, 1, -1, 1, -1, 0, 0, 0, 0, 1, 1, 0, 0] [1, 1, 0, 1, 1, 0, -1, 1, 0, 1, -1, -1, 1, 1] (by decide +kernel)

private theorem node_56_36 : ∃ W, IsWeighingMatrix (n := 56) 36 W :=
  transport (by decide) (by decide) (doubleWeight node_28_18)

private theorem node_56_37 : ∃ W, IsWeighingMatrix (n := 56) 37 W :=
  gs_isWeighingMatrix (m := 14) (w := 37) [1, -1, 1, 1, 1, -1, -1, -1, 1, 0, 0, 0, -1, 0] [0, -1, 1, -1, 0, 0, 1, 1, 0, 1, 0, -1, -1, 0] [0, 1, 0, 0, 1, 1, -1, -1, 1, -1, 0, -1, 0, 1] [-1, 1, 0, 0, 1, 1, -1, 0, 1, 1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_56_38 : ∃ W, IsWeighingMatrix (n := 56) 38 W :=
  transport (by decide) (by decide) (doubleWeight node_28_19)

private theorem node_56_39 : ∃ W, IsWeighingMatrix (n := 56) 39 W :=
  transport (by decide) (by decide) (kronecker w43 node_14_13)

private theorem node_56_40 : ∃ W, IsWeighingMatrix (n := 56) 40 W :=
  transport (by decide) (by decide) (doubleWeight node_28_20)

private theorem node_56_41 : ∃ W, IsWeighingMatrix (n := 56) 41 W :=
  gs_isWeighingMatrix (m := 14) (w := 41) [-1, -1, 1, 1, 1, 1, -1, 1, -1, 0, 0, 0, -1, 0] [1, 1, 1, -1, 1, 1, 0, -1, 1, 0, -1, -1, -1, 0] [-1, 0, 0, 1, 1, -1, 1, -1, 0, 0, -1, 1, 1, 1] [0, 0, 1, -1, 1, 1, 1, 0, 0, 1, 1, -1, 1, 1] (by decide +kernel)

private theorem node_56_42 : ∃ W, IsWeighingMatrix (n := 56) 42 W :=
  transport (by decide) (by decide) (doubleWeight node_28_21)

private theorem node_56_43 : ∃ W, IsWeighingMatrix (n := 56) 43 W :=
  gs_isWeighingMatrix (m := 14) (w := 43) [-1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 0] [1, 1, 0, -1, 1, -1, 1, 1, -1, 0, -1, 0, 1, -1] [1, 0, -1, 1, 0, 0, 0, 1, 1, -1, 0, 1, 1, 0] [0, 1, 1, 1, 1, -1, 1, 0, 1, -1, 1, 1, 0, -1] (by decide +kernel)

private theorem node_56_44 : ∃ W, IsWeighingMatrix (n := 56) 44 W :=
  transport (by decide) (by decide) (doubleWeight node_28_22)

private theorem node_56_45 : ∃ W, IsWeighingMatrix (n := 56) 45 W :=
  gs_isWeighingMatrix (m := 14) (w := 45) [1, 1, 1, 0, 1, -1, 0, -1, 0, 0, -1, 1, 1, -1] [0, 1, 1, 0, -1, -1, 1, -1, 1, 1, 1, 1, 0, -1] [1, 1, 1, 1, 1, -1, -1, 1, -1, 1, -1, 1, 1, -1] [-1, 0, 1, 1, -1, 0, 1, 1, 1, 1, -1, 0, 0, 1] (by decide +kernel)

private theorem node_56_46 : ∃ W, IsWeighingMatrix (n := 56) 46 W :=
  transport (by decide) (by decide) (doubleWeight node_28_23)

private theorem node_56_47 : ∃ W, IsWeighingMatrix (n := 56) 47 W :=
  gs_isWeighingMatrix (m := 14) (w := 47) [-1, -1, 0, 0, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1] [1, 1, 1, -1, -1, -1, -1, 1, 1, 1, -1, 1, 1, 0] [-1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 0, 1, 1, 1] [1, 1, 0, 0, 1, 1, -1, 0, 1, 0, 1, 0, -1, 1] (by decide +kernel)

private theorem node_56_48 : ∃ W, IsWeighingMatrix (n := 56) 48 W :=
  transport (by decide) (by decide) (doubleWeight node_28_24)

private theorem node_56_49 : ∃ W, IsWeighingMatrix (n := 56) 49 W :=
  gs_isWeighingMatrix (m := 14) (w := 49) [0, 1, -1, -1, -1, 1, 1, 0, 1, -1, 1, -1, -1, 1] [1, 0, 1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 0, -1] [-1, -1, 0, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1] [1, 1, 0, 1, 1, 0, 1, -1, -1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_56_50 : ∃ W, IsWeighingMatrix (n := 56) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_28_25)

private theorem node_56_51 : ∃ W, IsWeighingMatrix (n := 56) 51 W :=
  gs_isWeighingMatrix (m := 14) (w := 51) [-1, -1, -1, -1, 1, -1, 0, 1, -1, 1, 1, 1, 1, 0] [1, -1, -1, -1, 1, 0, 1, 1, -1, -1, 1, 1, 1, -1] [1, 1, -1, 1, 1, 1, 0, -1, 1, 1, -1, 1, -1, 1] [1, 1, -1, 1, 1, 1, 0, 1, 1, -1, 1, -1, -1, 1] (by decide +kernel)

private theorem node_56_52 : ∃ W, IsWeighingMatrix (n := 56) 52 W :=
  transport (by decide) (by decide) (kronecker w44 node_14_13)

private theorem node_56_53 : ∃ W, IsWeighingMatrix (n := 56) 53 W :=
  gs_isWeighingMatrix (m := 14) (w := 53) [-1, -1, -1, -1, 1, -1, 1, 1, 1, -1, -1, 1, 1, 1] [-1, 1, 1, 1, 1, -1, -1, 1, 0, -1, 1, -1, 1, -1] [-1, 1, 1, 1, 1, 1, 1, -1, 1, 1, -1, -1, 1, -1] [0, 1, -1, 1, 1, 1, 1, 0, 1, 1, -1, 1, -1, 1] (by decide +kernel)

private theorem node_56_54 : ∃ W, IsWeighingMatrix (n := 56) 54 W :=
  transport (by decide) (by decide) (doubleWeight node_28_27)

private theorem node_56_55 : ∃ W, IsWeighingMatrix (n := 56) 55 W :=
  transport (by decide) rfl (dyadicConf 7 (by omega) node_28_27 1 55 (by decide) (by decide))

private theorem node_56_56 : ∃ W, IsWeighingMatrix (n := 56) 56 W :=
  transport (by decide) rfl (dyadicConf 7 (by omega) node_28_27 1 56 (by decide) (by decide))

private theorem node_30_29 : ∃ W, IsWeighingMatrix (n := 30) 29 W :=
  transport (by decide) rfl (paleyPrime 29 (by decide) (by decide))

private theorem node_60_29 : ∃ W, IsWeighingMatrix (n := 60) 29 W :=
  transport (by decide) rfl (addOrders node_30_29 node_30_29)

private theorem node_60_30 : ∃ W, IsWeighingMatrix (n := 60) 30 W :=
  gs_isWeighingMatrix (m := 15) (w := 30) [1, 0, -1, 0, 1, 0, 0, 0, -1, 1, -1, 1, 0, -1, 1] [0, 1, 1, 0, 1, 0, 0, 0, 0, -1, 1, 1, -1, -1, 0] [0, 1, 0, 1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0] [1, 0, 0, 1, 1, 1, 1, 0, 1, -1, -1, 0, 0, 0, 0] (by decide +kernel)

private theorem node_60_31 : ∃ W, IsWeighingMatrix (n := 60) 31 W :=
  gs_isWeighingMatrix (m := 15) (w := 31) [0, 0, 0, 1, 0, 0, 0, -1, -1, 0, -1, 1, 1, 0, 1] [0, 1, 0, -1, 0, -1, 0, 0, 1, -1, 1, 0, 1, 0, 0] [0, 0, 0, 1, 1, -1, -1, 1, 1, 1, 0, 0, -1, 0, 0] [1, 0, 0, -1, 1, 1, -1, 1, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_60_32 : ∃ W, IsWeighingMatrix (n := 60) 32 W :=
  gs_isWeighingMatrix (m := 15) (w := 32) [0, 0, 0, 1, -1, 1, 1, 0, -1, 1, -1, 0, -1, 0, 0] [-1, 0, 1, 0, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0] [1, -1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0] [0, 1, 1, 1, -1, 0, -1, 1, 1, -1, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_60_33 : ∃ W, IsWeighingMatrix (n := 60) 33 W :=
  gs_isWeighingMatrix (m := 15) (w := 33) [1, -1, 0, 1, -1, -1, 0, 0, 1, 0, 1, 1, 1, -1, 0] [0, 1, 0, 0, 1, 1, 0, -1, 0, 0, 1, -1, 0, 0, 0] [1, 1, 1, -1, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 1] [1, 0, -1, 1, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_60_34 : ∃ W, IsWeighingMatrix (n := 60) 34 W :=
  gs_isWeighingMatrix (m := 15) (w := 34) [1, 1, 0, -1, 1, 0, -1, 0, 0, -1, 0, 0, 1, 0, 0] [1, 1, 1, 0, -1, 0, 0, 0, 0, 1, -1, -1, 1, -1, 0] [-1, 0, -1, 1, 1, 1, -1, 0, 0, 1, 0, 1, 0, 1, 1] [-1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, -1, 1] (by decide +kernel)

private theorem node_60_35 : ∃ W, IsWeighingMatrix (n := 60) 35 W :=
  gs_isWeighingMatrix (m := 15) (w := 35) [1, 0, 0, -1, 0, -1, -1, 0, 1, 1, 1, 0, -1, 0, 0] [1, 1, -1, 0, 0, 0, -1, 0, 1, -1, 1, -1, 1, 0, 0] [1, -1, 0, 0, 1, 0, 1, 1, -1, 1, 1, -1, 0, 0, 0] [0, 1, 1, 1, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_60_36 : ∃ W, IsWeighingMatrix (n := 60) 36 W :=
  gs_isWeighingMatrix (m := 15) (w := 36) [-1, 0, -1, 0, 0, 0, -1, -1, 1, 1, -1, 1, 1, 1, 1] [-1, 1, 0, 0, 1, 1, -1, 0, -1, 1, 0, 0, 1, -1, 0] [0, 1, 0, 0, 1, 0, -1, 0, 1, -1, 0, 0, 0, 1, 1] [1, -1, 0, 1, 1, 1, 0, 0, 0, 0, -1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_60_37 : ∃ W, IsWeighingMatrix (n := 60) 37 W :=
  gs_isWeighingMatrix (m := 15) (w := 37) [-1, 1, 0, 0, 0, 1, 1, -1, -1, 1, 0, 0, 0, 0, 0] [-1, 1, -1, 1, 1, 0, -1, 1, -1, 1, 1, 0, -1, 0, 1] [1, 0, 1, 0, -1, -1, -1, 0, 1, 0, 1, 1, 0, 1, 1] [0, 1, 1, 1, 0, -1, 0, 0, 1, 1, -1, 1, 0, 0, 0] (by decide +kernel)

private theorem node_60_38 : ∃ W, IsWeighingMatrix (n := 60) 38 W :=
  gs_isWeighingMatrix (m := 15) (w := 38) [0, 1, 0, 1, -1, 0, 0, -1, -1, 1, 1, 1, 0, -1, 1] [0, 1, 0, 1, 0, -1, 1, -1, -1, 0, -1, 1, 1, 1, 1] [1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 1, 0, 0, -1, 1] [-1, 0, 1, 0, 1, 0, 1, 1, -1, -1, 1, 0, 0, 1, 1] (by decide +kernel)

private theorem node_60_39 : ∃ W, IsWeighingMatrix (n := 60) 39 W :=
  gs_isWeighingMatrix (m := 15) (w := 39) [1, 1, -1, 0, 0, 0, -1, 1, 0, 1, 1, -1, 0, -1, 0] [1, 1, -1, 1, 0, -1, -1, -1, 1, -1, 0, 0, 1, 1, 0] [-1, 1, 0, 1, 0, 1, -1, 1, 0, -1, 0, -1, 0, 1, 0] [1, 1, 0, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 1] (by decide +kernel)

private theorem node_60_40 : ∃ W, IsWeighingMatrix (n := 60) 40 W :=
  gs_isWeighingMatrix (m := 15) (w := 40) [-1, 0, 1, -1, 0, -1, -1, 0, -1, 1, 1, 1, 1, 1, -1] [-1, 0, 0, -1, 1, 0, -1, -1, 1, 1, 0, 0, -1, 1, 1] [-1, 0, -1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, 0, 1] [1, 0, 1, 0, -1, 0, 1, 0, 1, 1, 1, 1, -1, 1, 0] (by decide +kernel)

private theorem node_60_41 : ∃ W, IsWeighingMatrix (n := 60) 41 W :=
  gs_isWeighingMatrix (m := 15) (w := 41) [-1, 1, 0, 0, -1, 0, -1, 1, 1, -1, 1, 1, 0, 0, -1] [1, -1, -1, 0, 1, 1, -1, 0, 0, -1, -1, 1, -1, 1, 1] [1, 1, 1, 0, 0, 1, 1, -1, 0, -1, 0, -1, 1, 0, 1] [0, 1, -1, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, -1] (by decide +kernel)

private theorem node_60_42 : ∃ W, IsWeighingMatrix (n := 60) 42 W :=
  gs_isWeighingMatrix (m := 15) (w := 42) [0, 1, 1, -1, -1, 1, 1, 1, 0, 0, 0, -1, -1, -1, 1] [-1, 1, 0, 1, -1, 1, 1, 1, -1, -1, 1, 0, -1, 1, -1] [-1, 1, -1, 0, 0, 0, -1, 0, 0, 1, 1, 1, 0, 0, 1] [1, 0, 1, 1, 0, 1, -1, 0, 0, 0, 1, 1, -1, 1, 1] (by decide +kernel)

private theorem node_60_43 : ∃ W, IsWeighingMatrix (n := 60) 43 W :=
  gs_isWeighingMatrix (m := 15) (w := 43) [-1, 1, -1, -1, 1, 1, 0, 1, 0, 1, 1, -1, 0, 1, 0] [0, -1, -1, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, 1, 0] [-1, -1, 0, 1, 0, 0, 0, 1, 1, 1, 1, -1, 0, 1, 0] [1, -1, 1, -1, 1, 1, 0, -1, 0, 1, 1, 0, 1, 1, -1] (by decide +kernel)

private theorem node_60_44 : ∃ W, IsWeighingMatrix (n := 60) 44 W :=
  gs_isWeighingMatrix (m := 15) (w := 44) [-1, 0, 1, -1, 1, 0, 0, -1, 1, 0, 1, 1, 0, 0, -1] [-1, 1, 0, 1, -1, -1, 1, -1, -1, 1, 1, 1, 1, 0, 1] [1, -1, 1, 1, 1, 1, 0, -1, -1, 0, 1, 0, -1, 0, 1] [0, 1, 1, 1, 0, -1, 1, -1, 1, 1, -1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_60_45 : ∃ W, IsWeighingMatrix (n := 60) 45 W :=
  gs_isWeighingMatrix (m := 15) (w := 45) [1, 0, 0, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 0] [-1, 1, 1, 0, -1, 1, 1, 1, 1, 1, -1, 1, -1, -1, -1] [0, 0, 1, 1, -1, 0, -1, 1, 1, 0, 1, 1, 0, 1, -1] [0, 0, 1, 0, 1, 0, 0, 1, -1, -1, 1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_60_46 : ∃ W, IsWeighingMatrix (n := 60) 46 W :=
  gs_isWeighingMatrix (m := 15) (w := 46) [1, 0, 0, 0, 1, -1, -1, -1, -1, 1, 0, 1, 1, 0, -1] [1, -1, 0, 1, -1, -1, -1, 0, 1, 0, -1, 1, 0, 1, 1] [1, 1, -1, 0, 1, 1, -1, -1, 1, 0, -1, 1, -1, 1, 1] [-1, 0, 1, 1, 0, 1, -1, 1, 0, 1, 1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_60_47 : ∃ W, IsWeighingMatrix (n := 60) 47 W :=
  gs_isWeighingMatrix (m := 15) (w := 47) [1, 0, 0, 1, 0, 0, -1, -1, 1, 1, -1, 1, -1, -1, 1] [-1, 1, -1, -1, -1, 0, -1, 1, 1, 1, 1, -1, 1, 0, 1] [-1, 0, 0, 0, 1, -1, 0, -1, 1, 1, -1, 1, 1, 1, 1] [1, 0, 1, 1, -1, 1, 1, 1, 0, 1, 1, 0, -1, -1, 1] (by decide +kernel)

private theorem node_60_48 : ∃ W, IsWeighingMatrix (n := 60) 48 W :=
  gs_isWeighingMatrix (m := 15) (w := 48) [1, 0, -1, -1, 0, 0, 1, -1, 1, -1, -1, 1, -1, 1, 1] [-1, 1, 1, -1, 1, 1, 1, 1, 0, 1, 1, 0, -1, 0, -1] [1, 1, 1, 1, -1, 1, 0, 1, -1, 1, -1, -1, 1, 1, -1] [0, 0, 0, 0, 1, 0, 1, 1, 1, -1, -1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_60_49 : ∃ W, IsWeighingMatrix (n := 60) 49 W :=
  gs_isWeighingMatrix (m := 15) (w := 49) [1, 0, 0, -1, -1, -1, 1, -1, 1, -1, 1, 1, -1, 1, 0] [1, 0, 0, -1, -1, 1, 0, 1, -1, -1, 1, 1, 0, 1, 0] [1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, 1, 1, -1] [0, -1, 1, 1, 1, -1, 0, 1, 1, -1, 1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_60_50 : ∃ W, IsWeighingMatrix (n := 60) 50 W :=
  gs_isWeighingMatrix (m := 15) (w := 50) [1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1] [-1, 1, 1, -1, 1, 1, 0, -1, 0, 1, 0, 1, 0, -1, 1] [1, 0, -1, -1, -1, 0, 1, 1, 1, 1, 1, 1, 0, -1, 1] [1, 0, 1, 0, -1, -1, 1, 1, -1, 0, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_60_51 : ∃ W, IsWeighingMatrix (n := 60) 51 W :=
  gs_isWeighingMatrix (m := 15) (w := 51) [0, -1, 1, 0, 0, -1, -1, 1, -1, 1, -1, -1, 1, 1, 1] [1, -1, 0, 1, -1, -1, 1, 0, 1, -1, -1, 1, 1, -1, 1] [1, -1, 1, -1, 1, 1, 1, 1, 1, 1, 1, -1, -1, 1, -1] [1, 1, 0, -1, -1, 0, 0, 1, 1, 1, -1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_60_52 : ∃ W, IsWeighingMatrix (n := 60) 52 W :=
  gs_isWeighingMatrix (m := 15) (w := 52) [1, 1, -1, -1, -1, -1, 1, 1, 1, 0, -1, 1, 0, 1, -1] [-1, 1, -1, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1] [-1, 1, 1, 1, 1, -1, 1, 1, 0, 0, -1, -1, -1, 1, -1] [1, 0, 1, 1, 0, 0, 1, 1, 1, 1, 1, -1, 0, 1, -1] (by decide +kernel)

private theorem node_60_53 : ∃ W, IsWeighingMatrix (n := 60) 53 W :=
  gs_isWeighingMatrix (m := 15) (w := 53) [-1, 0, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, 1, -1] [1, -1, 0, 1, -1, -1, 1, -1, -1, 1, -1, 1, -1, 1, 1] [-1, 0, 1, -1, 0, 1, -1, 1, 1, 0, -1, 0, 1, 1, 0] [-1, -1, 1, 1, 1, 1, 1, 1, 1, 1, 1, -1, 1, -1, 1] (by decide +kernel)

private theorem node_60_54 : ∃ W, IsWeighingMatrix (n := 60) 54 W :=
  gs_isWeighingMatrix (m := 15) (w := 54) [-1, -1, 1, 1, -1, 1, -1, 1, 1, 1, 1, -1, -1, 1, -1] [1, -1, -1, 1, 1, -1, 1, 1, 0, -1, -1, -1, 0, 1, 1] [-1, 1, -1, 1, 1, -1, 1, -1, 0, 1, 1, -1, 1, 1, 1] [1, 1, 1, 0, 1, 0, 1, 0, -1, -1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_60_55 : ∃ W, IsWeighingMatrix (n := 60) 55 W :=
  gs_isWeighingMatrix (m := 15) (w := 55) [-1, 1, 1, -1, 0, 1, -1, 1, -1, 1, -1, 0, 1, 1, -1] [0, -1, 1, 1, 1, 1, -1, 1, 0, -1, -1, -1, -1, 1, 1] [1, 1, 1, 1, 0, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1] [1, 1, -1, 1, 1, 1, -1, 1, 1, -1, 1, -1, 1, 1, 1] (by decide +kernel)

private theorem node_60_56 : ∃ W, IsWeighingMatrix (n := 60) 56 W :=
  gs_isWeighingMatrix (m := 15) (w := 56) [-1, 1, 0, -1, -1, 1, 1, -1, 1, -1, 1, 1, -1, -1, 1] [0, 1, -1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1, 1] [1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, -1, 0, 1, 1] [1, 1, -1, -1, -1, 1, 1, 1, 1, 1, 1, 1, -1, 1, 0] (by decide +kernel)

private theorem node_64_33 : ∃ W, IsWeighingMatrix (n := 64) 33 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 33 (by omega))

private theorem node_64_34 : ∃ W, IsWeighingMatrix (n := 64) 34 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 34 (by omega))

private theorem node_64_35 : ∃ W, IsWeighingMatrix (n := 64) 35 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 35 (by omega))

private theorem node_64_36 : ∃ W, IsWeighingMatrix (n := 64) 36 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 36 (by omega))

private theorem node_64_37 : ∃ W, IsWeighingMatrix (n := 64) 37 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 37 (by omega))

private theorem node_64_38 : ∃ W, IsWeighingMatrix (n := 64) 38 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 38 (by omega))

private theorem node_64_39 : ∃ W, IsWeighingMatrix (n := 64) 39 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 39 (by omega))

private theorem node_64_40 : ∃ W, IsWeighingMatrix (n := 64) 40 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 40 (by omega))

private theorem node_64_41 : ∃ W, IsWeighingMatrix (n := 64) 41 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 41 (by omega))

private theorem node_64_42 : ∃ W, IsWeighingMatrix (n := 64) 42 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 42 (by omega))

private theorem node_64_43 : ∃ W, IsWeighingMatrix (n := 64) 43 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 43 (by omega))

private theorem node_64_44 : ∃ W, IsWeighingMatrix (n := 64) 44 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 44 (by omega))

private theorem node_64_45 : ∃ W, IsWeighingMatrix (n := 64) 45 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 45 (by omega))

private theorem node_64_46 : ∃ W, IsWeighingMatrix (n := 64) 46 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 46 (by omega))

private theorem node_64_47 : ∃ W, IsWeighingMatrix (n := 64) 47 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 47 (by omega))

private theorem node_64_48 : ∃ W, IsWeighingMatrix (n := 64) 48 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 48 (by omega))

private theorem node_64_49 : ∃ W, IsWeighingMatrix (n := 64) 49 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 49 (by omega))

private theorem node_64_50 : ∃ W, IsWeighingMatrix (n := 64) 50 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 50 (by omega))

private theorem node_64_51 : ∃ W, IsWeighingMatrix (n := 64) 51 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 51 (by omega))

private theorem node_64_52 : ∃ W, IsWeighingMatrix (n := 64) 52 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 52 (by omega))

private theorem node_64_53 : ∃ W, IsWeighingMatrix (n := 64) 53 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 53 (by omega))

private theorem node_64_54 : ∃ W, IsWeighingMatrix (n := 64) 54 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 54 (by omega))

private theorem node_64_55 : ∃ W, IsWeighingMatrix (n := 64) 55 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 55 (by omega))

private theorem node_64_56 : ∃ W, IsWeighingMatrix (n := 64) 56 W :=
  transport (by decide) rfl (WeighingPowerTwo.exists_weighing_power_two 6 56 (by omega))

private theorem node_68_33 : ∃ W, IsWeighingMatrix (n := 68) 33 W :=
  gs_isWeighingMatrix (m := 17) (w := 33) [0, -1, 1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, -1, 1] [-1, -1, -1, 1, 0, -1, 0, 1, 1, 0, 0, 0, 0, 1, 1, -1, 1] [1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 1, 1, 1, 0] [1, 1, 0, 0, 0, -1, 1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 1] (by decide +kernel)

private theorem node_68_34 : ∃ W, IsWeighingMatrix (n := 68) 34 W :=
  gs_isWeighingMatrix (m := 17) (w := 34) [0, 1, 1, 0, -1, -1, -1, 1, 0, 0, 0, -1, -1, 0, 1, 1, 1] [-1, 0, 1, 0, 0, 0, -1, 0, -1, 0, 1, 0, 1, -1, 1, 0, 1] [0, 0, 1, -1, 0, 1, 0, 0, 1, 0, 1, -1, 1, 1, 0, 0, 0] [0, -1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1] (by decide +kernel)

private theorem node_68_35 : ∃ W, IsWeighingMatrix (n := 68) 35 W :=
  gs_isWeighingMatrix (m := 17) (w := 35) [0, 0, 0, 0, -1, -1, 1, 0, 1, 0, 1, -1, 0, 0, 0, 1, 0] [1, -1, -1, 1, 0, 1, 1, 0, 0, 1, 1, 1, -1, 0, 0, 0, -1] [0, 1, 1, -1, 1, -1, -1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] [1, 1, 0, 0, 0, 1, -1, -1, 0, 1, 0, 0, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_68_36 : ∃ W, IsWeighingMatrix (n := 68) 36 W :=
  gs_isWeighingMatrix (m := 17) (w := 36) [1, 0, 1, -1, -1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, -1, 1] [-1, -1, 1, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 1, 1, 1, 0] [0, 0, 1, 1, 0, 1, 0, -1, 0, 0, 0, -1, 0, -1, 1, 1, 1] [0, 0, 1, -1, 1, -1, 0, 0, 0, 1, 0, 0, 1, 1, -1, 0, 1] (by decide +kernel)

private theorem node_68_37 : ∃ W, IsWeighingMatrix (n := 68) 37 W :=
  gs_isWeighingMatrix (m := 17) (w := 37) [0, 0, 1, -1, 0, 1, -1, -1, 1, 0, 0, -1, 0, 1, 0, 0, 0] [1, 0, 1, 1, 0, 0, 0, 1, -1, 1, -1, 0, -1, -1, -1, -1, 1] [0, -1, 1, -1, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, 0, 1, 1] [-1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1] (by decide +kernel)

private theorem node_68_38 : ∃ W, IsWeighingMatrix (n := 68) 38 W :=
  gs_isWeighingMatrix (m := 17) (w := 38) [-1, 1, 0, 0, 1, 0, 1, 1, -1, -1, -1, 1, 0, 1, -1, 0, -1] [-1, 0, 0, 0, 1, 0, 1, 0, 1, -1, 0, 1, 0, 0, -1, 1, -1] [0, 0, 1, 0, -1, 1, 1, 0, 0, 0, 1, 0, -1, -1, 0, -1, 1] [0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_68_39 : ∃ W, IsWeighingMatrix (n := 68) 39 W :=
  gs_isWeighingMatrix (m := 17) (w := 39) [-1, 0, -1, 1, 0, -1, 0, 1, -1, 0, 1, 1, -1, 0, 0, 1, 1] [0, 1, 1, 1, -1, -1, -1, 0, 0, 0, 1, 0, 1, 0, 1, -1, 0] [-1, 1, -1, -1, 1, 0, 0, 1, 0, 1, 1, 1, 1, -1, 0, 0, 0] [-1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0] (by decide +kernel)

private theorem node_68_40 : ∃ W, IsWeighingMatrix (n := 68) 40 W :=
  gs_isWeighingMatrix (m := 17) (w := 40) [0, -1, -1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 1, -1, 1, 1, 0] [0, 0, 0, 1, 0, 0, 1, 1, 1, -1, 0, -1, 1, -1, -1, 0, 1] [0, 1, 1, 1, 1, 1, 0, -1, 0, -1, 0, 0, 1, 0, 0, 1, -1] [0, 1, 0, 1, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 1, 1, -1] (by decide +kernel)

private theorem node_68_41 : ∃ W, IsWeighingMatrix (n := 68) 41 W :=
  gs_isWeighingMatrix (m := 17) (w := 41) [1, 0, 0, -1, 0, 1, 1, 0, -1, -1, 0, -1, -1, 1, 0, 0, 1] [0, 0, 0, 0, 0, -1, -1, 1, -1, 0, 1, 1, -1, 1, -1, 0, 1] [0, -1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 1, -1, 0, 0] [1, 1, 0, -1, -1, 1, 0, 1, -1, 1, 1, 1, 1, -1, 1, 0, 0] (by decide +kernel)

private theorem node_68_42 : ∃ W, IsWeighingMatrix (n := 68) 42 W :=
  gs_isWeighingMatrix (m := 17) (w := 42) [0, 0, 1, 0, 1, -1, 0, 1, 0, 0, -1, 0, -1, 0, 1, 0, -1] [-1, 0, 0, -1, 1, -1, 0, -1, 0, 0, 1, 1, 0, 1, 1, 1, -1] [0, 1, 1, -1, 0, 0, 1, 0, -1, 0, 0, 1, 1, -1, 1, 1, 0] [1, 1, 1, -1, 1, -1, 1, 1, 0, 1, 1, -1, 0, 0, -1, 0, 1] (by decide +kernel)

private theorem node_68_43 : ∃ W, IsWeighingMatrix (n := 68) 43 W :=
  gs_isWeighingMatrix (m := 17) (w := 43) [0, 1, 1, 0, 1, -1, 0, -1, -1, 0, 1, 0, -1, 0, 0, 1, -1] [0, -1, 0, 0, 1, -1, -1, 1, 1, -1, 1, 0, -1, 1, 1, 1, 1] [1, -1, 0, -1, 0, -1, 1, 1, 0, 1, 0, 0, 1, 0, 1, -1, 1] [1, -1, 0, -1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0] (by decide +kernel)

private theorem node_68_44 : ∃ W, IsWeighingMatrix (n := 68) 44 W :=
  gs_isWeighingMatrix (m := 17) (w := 44) [-1, -1, -1, -1, 1, 1, 0, 0, 0, -1, 0, 1, 1, 0, 1, -1, 1] [0, 0, 0, -1, -1, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0, 1, -1] [1, 1, -1, 1, 0, 1, 0, 1, -1, 0, 1, -1, 0, -1, 1, 0, -1] [1, 0, 1, 1, 1, 1, 0, -1, 0, 1, 0, 0, -1, 1, 1, 0, 0] (by decide +kernel)

private theorem node_68_45 : ∃ W, IsWeighingMatrix (n := 68) 45 W :=
  gs_isWeighingMatrix (m := 17) (w := 45) [-1, 1, 1, 0, -1, -1, 0, 1, 0, -1, 0, 0, 1, 0, 0, 1, 1] [-1, 1, 0, 1, 0, -1, 1, 0, 1, 1, 0, 1, 0, -1, 1, -1, 0] [1, 0, 1, 1, 1, -1, 0, 0, 1, 1, 1, -1, 0, -1, -1, 1, 0] [1, -1, 0, 1, -1, 0, 0, 1, -1, 0, 1, 1, 1, 1, 1, -1, 0] (by decide +kernel)

private theorem node_68_46 : ∃ W, IsWeighingMatrix (n := 68) 46 W :=
  gs_isWeighingMatrix (m := 17) (w := 46) [-1, 1, 1, 0, 1, 1, 0, 0, -1, -1, 0, 0, -1, 0, 0, 1, -1] [1, 0, -1, 0, 0, 1, -1, 1, 1, 1, -1, -1, 0, -1, 1, 0, 0] [0, 1, -1, 1, 0, -1, 0, 0, 1, 1, -1, 1, -1, 1, 1, 1, -1] [1, 1, 1, 0, 1, 1, 1, 0, -1, 0, -1, 0, 1, 1, -1, 1, 0] (by decide +kernel)

private theorem node_68_47 : ∃ W, IsWeighingMatrix (n := 68) 47 W :=
  gs_isWeighingMatrix (m := 17) (w := 47) [0, 0, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0, 1, 0, -1, -1, -1] [-1, 0, 1, -1, -1, 0, 1, 0, 1, -1, 1, -1, 1, 1, 1, 1, 0] [-1, 1, 1, -1, 1, 1, 1, -1, 0, 0, 0, 1, -1, -1, 1, 0, 1] [0, 0, 1, 0, 1, 0, 0, 1, 1, -1, 1, -1, -1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_68_48 : ∃ W, IsWeighingMatrix (n := 68) 48 W :=
  gs_isWeighingMatrix (m := 17) (w := 48) [1, -1, -1, 0, 0, -1, 1, -1, -1, -1, 0, 1, 1, 1, 1, -1, 1] [0, 0, 1, 1, 0, -1, 0, 1, -1, -1, 0, 1, 1, 1, 1, 1, -1] [-1, 1, -1, 0, 0, 1, 1, -1, 1, -1, 1, 1, 0, 0, 1, 0, 1] [0, 1, -1, 0, 1, 0, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_68_49 : ∃ W, IsWeighingMatrix (n := 68) 49 W :=
  gs_isWeighingMatrix (m := 17) (w := 49) [0, 0, -1, -1, -1, 1, 1, -1, 1, -1, 0, 0, 1, 1, 0, -1, 1] [1, 1, 0, -1, -1, 0, -1, 0, -1, 1, 1, -1, 1, 0, 1, 0, 1] [-1, 1, 0, -1, 1, 0, 1, 1, 1, -1, 1, 1, -1, -1, -1, 1, 1] [0, 0, 1, 0, 1, 1, 0, 0, 1, 0, -1, 1, 0, 1, 1, 1, -1] (by decide +kernel)

private theorem node_68_50 : ∃ W, IsWeighingMatrix (n := 68) 50 W :=
  gs_isWeighingMatrix (m := 17) (w := 50) [1, 1, 1, -1, -1, -1, 0, -1, 1, -1, 1, 0, -1, -1, 1, 1, 0] [-1, 0, 1, -1, 0, 1, 1, 0, 1, -1, -1, 1, -1, -1, 1, 0, 0] [0, 0, 1, 0, 0, 1, 0, 1, 1, -1, 1, -1, -1, 0, -1, 1, -1] [-1, 0, 0, 1, 1, 1, -1, -1, 1, 1, 1, 0, 1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_68_51 : ∃ W, IsWeighingMatrix (n := 68) 51 W :=
  gs_isWeighingMatrix (m := 17) (w := 51) [-1, -1, 1, 1, -1, 0, -1, -1, 1, 0, 0, 1, 0, 1, 0, 1, -1] [1, 0, -1, 0, 1, 1, -1, 1, 1, -1, -1, -1, 1, -1, 1, 0, 0] [1, 0, 1, -1, -1, -1, 0, -1, -1, 1, 1, 0, 0, 0, 1, 0, 1] [1, 1, -1, 1, 0, 1, 1, 1, -1, 1, -1, 1, 1, -1, 0, 1, 1] (by decide +kernel)

private theorem node_68_52 : ∃ W, IsWeighingMatrix (n := 68) 52 W :=
  gs_isWeighingMatrix (m := 17) (w := 52) [0, 1, 1, -1, 1, -1, 1, 1, 1, -1, 0, 1, -1, -1, -1, 0, 1] [-1, -1, 1, 0, 0, 1, 0, -1, 1, 0, 1, 0, 1, 1, 1, 1, -1] [1, -1, 1, 1, 0, 1, 1, 1, -1, 0, 1, 1, -1, -1, 1, -1, 0] [1, -1, 0, -1, 1, 1, 1, 1, 1, -1, 0, 1, 0, 1, -1, 0, 0] (by decide +kernel)

private theorem node_68_53 : ∃ W, IsWeighingMatrix (n := 68) 53 W :=
  gs_isWeighingMatrix (m := 17) (w := 53) [1, -1, -1, 1, 1, -1, 1, -1, 1, 1, 1, -1, 0, -1, -1, -1, 1] [1, -1, 1, 0, -1, 1, -1, 1, 1, 1, 0, -1, -1, -1, 1, 0, -1] [1, 1, -1, 1, 0, -1, -1, 1, -1, 0, 0, -1, 0, 0, 1, 1, 1] [1, -1, 1, 1, 0, -1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1] (by decide +kernel)

private theorem node_68_54 : ∃ W, IsWeighingMatrix (n := 68) 54 W :=
  gs_isWeighingMatrix (m := 17) (w := 54) [1, 1, 1, -1, 1, -1, 0, 1, 1, -1, -1, 1, 1, 0, -1, -1, 0] [1, -1, 0, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, 0, -1, -1] [0, 0, 1, 1, 1, -1, 0, 1, -1, 1, -1, 1, 0, 1, -1, 0, 1] [0, 1, 0, 1, 1, -1, 1, 1, 1, 1, 1, 0, 1, -1, -1, -1, 0] (by decide +kernel)

private theorem node_68_55 : ∃ W, IsWeighingMatrix (n := 68) 55 W :=
  gs_isWeighingMatrix (m := 17) (w := 55) [-1, 1, -1, -1, 1, 1, 1, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1] [1, -1, -1, -1, 1, 0, 0, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1] [1, 1, -1, 0, 0, 1, -1, -1, 1, 0, 1, 1, 0, -1, 1, 0, 0] [0, 1, -1, 1, 1, 1, 1, 1, 1, -1, 0, -1, 1, 1, 1, -1, 0] (by decide +kernel)

private theorem node_68_56 : ∃ W, IsWeighingMatrix (n := 68) 56 W :=
  gs_isWeighingMatrix (m := 17) (w := 56) [1, 1, 1, -1, 1, -1, 1, -1, -1, 1, 0, -1, 0, 0, -1, -1, 1] [1, -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, 1, 1, -1, 0, -1, 1] [0, 1, 1, 1, -1, 1, -1, 1, 0, 1, 1, -1, 1, -1, -1, 0, 1] [0, 1, 1, 1, 0, -1, 1, 1, -1, -1, 1, 1, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_72_37 : ∃ W, IsWeighingMatrix (n := 72) 37 W :=
  gs_isWeighingMatrix (m := 18) (w := 37) [0, 1, 0, 0, -1, 0, -1, -1, 1, -1, 0, 1, 1, 1, 0, 1, 0, 0] [1, 1, 0, 0, 0, 0, 0, -1, 1, 1, -1, 1, -1, 0, 0, 0, -1, 1] [0, 0, 0, 0, 0, 1, -1, 0, 0, 1, 0, 0, -1, 1, 1, 1, 0, -1] [0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, -1, 1, 1, 0, -1, 0] (by decide +kernel)

private theorem node_72_38 : ∃ W, IsWeighingMatrix (n := 72) 38 W :=
  transport (by decide) (by decide) (doubleWeight node_36_19)

private theorem node_72_39 : ∃ W, IsWeighingMatrix (n := 72) 39 W :=
  gs_isWeighingMatrix (m := 18) (w := 39) [0, 1, 0, -1, 0, 1, -1, 1, 0, -1, -1, 0, -1, 1, 1, 1, 0, 0] [1, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1, 0, -1, 0, 0, 0] [-1, 0, -1, 1, 1, 0, 0, 0, 1, 1, 0, 1, -1, 0, 1, -1, -1, 0] [1, 1, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, -1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_72_40 : ∃ W, IsWeighingMatrix (n := 72) 40 W :=
  transport (by decide) (by decide) (doubleWeight node_36_20)

private theorem node_72_41 : ∃ W, IsWeighingMatrix (n := 72) 41 W :=
  gs_isWeighingMatrix (m := 18) (w := 41) [1, -1, 0, -1, 1, 0, 1, -1, -1, 0, -1, 0, 0, 0, 1, -1, 1, 1] [-1, -1, 0, 0, -1, -1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, -1] [0, 1, 0, 0, 1, 0, -1, 1, 0, 0, 1, 0, 1, -1, 0, 0, 1, 0] [0, 0, 1, 1, 0, 1, 1, 0, -1, 0, 0, 1, 1, 0, 1, -1, -1, 1] (by decide +kernel)

private theorem node_72_42 : ∃ W, IsWeighingMatrix (n := 72) 42 W :=
  transport (by decide) (by decide) (doubleWeight node_36_21)

private theorem node_72_43 : ∃ W, IsWeighingMatrix (n := 72) 43 W :=
  gs_isWeighingMatrix (m := 18) (w := 43) [0, 1, 1, 1, -1, 0, 0, 1, 0, 1, 0, 0, -1, -1, 0, -1, -1, 0] [0, -1, 1, 0, 1, 1, -1, 0, 1, -1, 0, 0, 0, -1, 1, 1, 1, 0] [1, 1, 0, -1, -1, 1, 0, 0, 0, 0, 0, 1, 0, -1, 1, 1, 0, 0] [1, 1, -1, 1, 1, 0, 0, 1, -1, 1, 0, 0, 0, -1, 1, -1, 1, 1] (by decide +kernel)

private theorem node_72_44 : ∃ W, IsWeighingMatrix (n := 72) 44 W :=
  transport (by decide) (by decide) (doubleWeight node_36_22)

private theorem node_72_45 : ∃ W, IsWeighingMatrix (n := 72) 45 W :=
  gs_isWeighingMatrix (m := 18) (w := 45) [1, 1, -1, -1, -1, 1, -1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, -1] [1, 1, 0, 0, 0, 0, 1, 0, 1, -1, 1, -1, -1, 0, 0, 0, 1, 0] [1, 1, 0, -1, -1, -1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0, -1, 1] [-1, 1, 1, 1, -1, 0, 0, 1, 1, -1, 1, 0, -1, 1, 0, 0, 0, 1] (by decide +kernel)

private theorem node_72_46 : ∃ W, IsWeighingMatrix (n := 72) 46 W :=
  transport (by decide) (by decide) (doubleWeight node_36_23)

private theorem node_72_47 : ∃ W, IsWeighingMatrix (n := 72) 47 W :=
  gs_isWeighingMatrix (m := 18) (w := 47) [1, -1, 0, 1, 1, -1, 0, 1, -1, -1, -1, 0, 0, 1, 0, 0, 0, 1] [1, 0, 0, 1, 0, -1, -1, -1, -1, 0, 1, 1, 0, -1, 0, 1, 1, 0] [0, 1, 0, 0, 1, -1, 1, 0, -1, 1, 1, 1, -1, 1, -1, 0, 0, 0] [1, 1, 1, -1, 1, -1, 0, 1, 0, 1, 0, -1, 1, 0, 1, -1, 1, 1] (by decide +kernel)

private theorem node_72_48 : ∃ W, IsWeighingMatrix (n := 72) 48 W :=
  transport (by decide) (by decide) (doubleWeight node_36_24)

private theorem node_72_49 : ∃ W, IsWeighingMatrix (n := 72) 49 W :=
  gs_isWeighingMatrix (m := 18) (w := 49) [1, -1, 1, 0, 1, 0, -1, 1, 0, 1, 0, -1, -1, 1, -1, 0, 0, -1] [-1, 1, 0, -1, 1, 1, -1, 1, 0, 0, 0, -1, -1, -1, 1, 1, 0, 0] [0, -1, 1, 0, 1, 1, 1, -1, 0, -1, 0, -1, -1, 0, 0, -1, 1, 1] [1, 0, 0, 1, 1, 1, 0, -1, -1, 0, 1, 1, 0, 1, 1, 1, -1, 1] (by decide +kernel)

private theorem node_72_50 : ∃ W, IsWeighingMatrix (n := 72) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_36_25)

private theorem node_72_51 : ∃ W, IsWeighingMatrix (n := 72) 51 W :=
  transport (by decide) (by decide) (kronecker w43 node_18_17)

private theorem node_72_52 : ∃ W, IsWeighingMatrix (n := 72) 52 W :=
  transport (by decide) (by decide) (doubleWeight node_36_26)

private theorem node_72_53 : ∃ W, IsWeighingMatrix (n := 72) 53 W :=
  gs_isWeighingMatrix (m := 18) (w := 53) [1, 1, -1, -1, -1, -1, 0, 0, 0, 1, 0, 1, 1, -1, 0, 1, 0, -1] [1, 1, -1, 0, 1, 1, 0, -1, -1, 1, -1, 0, 0, -1, 1, -1, 1, 0] [1, 1, 0, 1, 1, -1, -1, -1, 0, 1, -1, 1, 1, 0, 0, 1, -1, 1] [1, 0, -1, 0, 1, 1, 1, 1, -1, 1, 0, 1, -1, 1, -1, 0, 1, 1] (by decide +kernel)

private theorem node_72_54 : ∃ W, IsWeighingMatrix (n := 72) 54 W :=
  transport (by decide) (by decide) (doubleWeight node_36_27)

private theorem node_72_55 : ∃ W, IsWeighingMatrix (n := 72) 55 W :=
  gs_isWeighingMatrix (m := 18) (w := 55) [1, 1, -1, -1, -1, 0, 1, -1, 1, 1, 1, 0, 1, -1, -1, 1, 0, -1] [1, 1, -1, 0, -1, 1, -1, 1, 1, 0, -1, -1, 1, 1, 0, 1, -1, 0] [1, 0, 0, 1, -1, 1, 0, 1, 1, 1, 1, 0, 0, 1, 0, -1, 0, -1] [1, 0, 1, -1, 1, 1, 1, -1, 0, 1, -1, 0, -1, -1, 1, 1, 1, 1] (by decide +kernel)

private theorem node_72_56 : ∃ W, IsWeighingMatrix (n := 72) 56 W :=
  transport (by decide) (by decide) (doubleWeight node_36_28)

private theorem node_38_37 : ∃ W, IsWeighingMatrix (n := 38) 37 W :=
  transport (by decide) rfl (paleyPrime 37 (by decide) (by decide))

private theorem node_76_37 : ∃ W, IsWeighingMatrix (n := 76) 37 W :=
  transport (by decide) rfl (addOrders node_38_37 node_38_37)

private theorem node_76_38 : ∃ W, IsWeighingMatrix (n := 76) 38 W :=
  gs_isWeighingMatrix (m := 19) (w := 38) [0, 1, -1, 0, 0, -1, -1, 0, 1, -1, 1, 1, 1, 0, -1, 0, 1, 0, 1] [1, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1] [0, 0, -1, 0, -1, 0, 1, -1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1] [0, -1, -1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, -1, 0, 1, 0, 1] (by decide +kernel)

private theorem node_76_39 : ∃ W, IsWeighingMatrix (n := 76) 39 W :=
  gs_isWeighingMatrix (m := 19) (w := 39) [1, 0, -1, 0, -1, 1, 1, 0, -1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0] [-1, 0, 0, 1, -1, 0, 1, 0, 0, 1, -1, 1, 1, 1, 1, 0, 0, -1, -1] [1, 0, 0, 0, 0, 1, -1, 0, 0, 1, 1, 0, 1, 0, 0, -1, 1, -1, 0] [1, 1, 0, 0, 1, -1, 0, 1, 0, -1, 0, 0, 1, 0, 1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_76_40 : ∃ W, IsWeighingMatrix (n := 76) 40 W :=
  gs_isWeighingMatrix (m := 19) (w := 40) [1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 1, -1, 0, 0, 0] [0, -1, -1, 1, 0, 0, 1, 0, -1, -1, 1, 1, 0, 0, 0, 0, 1, -1, 0] [-1, 0, 0, -1, 1, 0, 1, 1, -1, 1, -1, 0, 0, 1, 0, 1, 0, 0, 0] [1, -1, 1, -1, 0, 0, 0, -1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1] (by decide +kernel)

private theorem node_76_41 : ∃ W, IsWeighingMatrix (n := 76) 41 W :=
  gs_isWeighingMatrix (m := 19) (w := 41) [1, -1, 0, 1, 1, 1, -1, 0, 0, -1, 0, 0, 1, 0, -1, 0, 0, -1, 0] [-1, 1, 0, 0, 0, 1, 0, 0, 1, 0, -1, 0, -1, 1, 1, 1, 0, 0, 0] [1, 0, 0, 1, 0, 1, 1, -1, 1, 1, 1, 0, 0, -1, 0, 0, 0, 0, -1] [1, 1, 0, 1, 1, 1, 0, -1, -1, 1, 0, 0, -1, 1, -1, 1, 0, 0, 0] (by decide +kernel)

private theorem node_76_42 : ∃ W, IsWeighingMatrix (n := 76) 42 W :=
  gs_isWeighingMatrix (m := 19) (w := 42) [-1, 0, 1, -1, 0, 0, -1, 0, 1, 0, -1, 0, 1, 0, 0, 1, 1, 1, 0] [0, 0, -1, 1, 1, 0, -1, 0, -1, 1, 1, 0, 1, 0, 0, 1, 0, 0, -1] [-1, 0, 0, 1, 0, 1, 1, 1, 0, 1, -1, 0, -1, 1, 1, -1, 0, -1, 1] [0, -1, 1, 1, 0, 1, 0, 1, 1, 0, 0, -1, 0, 1, 0, 1, 0, 0, 0] (by decide +kernel)

private theorem node_76_43 : ∃ W, IsWeighingMatrix (n := 76) 43 W :=
  gs_isWeighingMatrix (m := 19) (w := 43) [1, 1, -1, -1, 1, -1, 0, -1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, -1] [-1, 1, 0, 1, -1, -1, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, 1, -1, 0] [1, 1, 0, 0, 0, -1, 0, 1, 0, -1, -1, 1, 1, 0, 1, -1, 0, 1, 1] [0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0, -1, 1, 0, -1, 1, 0, 1, 0] (by decide +kernel)

private theorem node_76_44 : ∃ W, IsWeighingMatrix (n := 76) 44 W :=
  gs_isWeighingMatrix (m := 19) (w := 44) [0, 0, 0, -1, 1, -1, 0, 1, 1, -1, -1, 1, 0, 0, -1, -1, 1, 0, 1] [0, 0, -1, -1, 0, -1, -1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 1, 1] [-1, 1, -1, 0, 0, 0, 1, 1, 1, 0, 0, -1, 1, 0, 1, -1, 1, 0, -1] [0, 0, 1, 0, 0, 1, 0, 0, 0, -1, 1, 1, 1, 0, -1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_76_45 : ∃ W, IsWeighingMatrix (n := 76) 45 W :=
  gs_isWeighingMatrix (m := 19) (w := 45) [0, 1, 1, -1, 1, 1, 0, 0, 0, -1, -1, 1, 0, 0, -1, 1, 1, 0, -1] [1, 1, 0, 1, 0, 1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1] [1, 1, -1, 1, -1, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, -1, 1, 1, 0] [1, 1, 1, 1, 0, 0, -1, 1, 1, 1, 0, 0, -1, -1, 1, -1, 0, 0, 0] (by decide +kernel)

private theorem node_76_46 : ∃ W, IsWeighingMatrix (n := 76) 46 W :=
  gs_isWeighingMatrix (m := 19) (w := 46) [0, 1, -1, 0, 1, -1, 0, 0, -1, 0, 1, 1, -1, 0, 0, 0, 1, 0, 0] [1, 0, 0, 0, 1, 0, 1, 1, 1, -1, 0, 0, 1, -1, 1, -1, 0, -1, -1] [-1, 0, 0, 0, 0, 0, -1, 0, 1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 0] [-1, 0, -1, 1, -1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 1, 1, 1, 1, 0] (by decide +kernel)

private theorem node_76_47 : ∃ W, IsWeighingMatrix (n := 76) 47 W :=
  gs_isWeighingMatrix (m := 19) (w := 47) [1, 0, 0, -1, -1, 1, 0, 1, -1, 1, 1, 0, 1, 1, -1, -1, 0, 0, 0] [0, -1, 1, 0, -1, 1, 1, 0, 1, -1, -1, -1, 0, 1, 1, -1, 1, 1, 1] [1, 0, 0, -1, 0, 0, 0, -1, 1, 0, 1, 0, 1, 1, 0, 1, -1, 0, 0] [1, 0, 1, 1, 1, -1, 1, 1, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, 0] (by decide +kernel)

private theorem node_76_48 : ∃ W, IsWeighingMatrix (n := 76) 48 W :=
  gs_isWeighingMatrix (m := 19) (w := 48) [-1, 1, 0, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0, 0, 0, -1, 1, 1, -1] [1, 1, 1, 0, 1, -1, -1, 1, 1, 0, 0, 0, -1, 0, -1, -1, 0, 0, 1] [1, 1, -1, 0, 0, -1, -1, 1, -1, 1, 0, -1, 1, 0, 1, 0, 1, -1, 1] [0, 0, -1, 1, 0, 1, 1, 1, -1, 0, 1, 1, 1, 0, 0, 1, -1, 1, 0] (by decide +kernel)

private theorem node_76_49 : ∃ W, IsWeighingMatrix (n := 76) 49 W :=
  gs_isWeighingMatrix (m := 19) (w := 49) [-1, 1, 0, -1, 0, 1, -1, 0, 0, 0, 1, 1, -1, 1, -1, -1, -1, 1, 1] [-1, -1, -1, 0, 1, 1, 0, 1, 0, 1, 1, -1, 0, -1, 1, 0, -1, 0, 0] [1, 0, 0, -1, 0, 0, 0, 1, 0, -1, -1, -1, 1, -1, 1, 0, 0, 0, 1] [0, 1, 0, 0, 0, 1, 1, 0, -1, 1, 1, 1, 0, 1, 1, 1, -1, 1, -1] (by decide +kernel)

private theorem node_76_50 : ∃ W, IsWeighingMatrix (n := 76) 50 W :=
  gs_isWeighingMatrix (m := 19) (w := 50) [0, 0, -1, -1, 1, 1, 0, 0, 0, 0, -1, 0, 0, -1, 0, 1, 1, -1, 1] [1, 1, -1, -1, -1, 1, 0, 1, 0, 0, 0, 0, 1, -1, 0, 0, -1, -1, 1] [1, 0, 0, 1, -1, -1, 0, -1, 0, -1, 1, -1, 1, 1, 1, -1, 1, 1, -1] [1, 1, 1, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, -1, 1, 0, -1, 0, -1] (by decide +kernel)

private theorem node_76_51 : ∃ W, IsWeighingMatrix (n := 76) 51 W :=
  gs_isWeighingMatrix (m := 19) (w := 51) [-1, 0, 0, -1, 1, -1, 0, -1, 1, 1, 0, -1, 1, 1, 1, 0, 0, 1, -1] [-1, 0, 0, 1, -1, 1, -1, -1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0] [1, 1, -1, 1, 0, 1, 0, 1, 0, -1, -1, 0, 0, 1, 0, 0, 1, 1, -1] [0, -1, -1, 1, 1, 1, 1, -1, 0, 1, 0, 1, -1, 1, 1, 1, 1, -1, 0] (by decide +kernel)

private theorem node_76_52 : ∃ W, IsWeighingMatrix (n := 76) 52 W :=
  gs_isWeighingMatrix (m := 19) (w := 52) [0, 0, 0, -1, -1, 1, 1, 0, -1, -1, 0, 1, -1, 0, 1, 0, 0, 1, 1] [-1, -1, -1, -1, 1, 1, 1, 1, 1, 0, -1, 1, 1, -1, 1, -1, 0, 0, 0] [0, -1, 0, 1, 1, -1, 1, 0, 1, 1, -1, 0, 1, -1, 1, 0, 0, 1, 1] [0, 1, 0, 0, 1, 0, 0, -1, 1, 1, 1, 1, 0, 1, -1, 1, -1, 1, -1] (by decide +kernel)

private theorem node_76_53 : ∃ W, IsWeighingMatrix (n := 76) 53 W :=
  gs_isWeighingMatrix (m := 19) (w := 53) [-1, 1, 0, 1, 1, -1, -1, -1, -1, 1, -1, 1, 1, -1, 0, 1, 1, -1, 0] [0, -1, 1, 1, 1, 1, 0, -1, 0, 1, -1, 0, -1, 1, -1, 0, -1, -1, 1] [-1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, -1, -1, 0] [1, 0, 1, 1, 1, -1, -1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, -1] (by decide +kernel)

private theorem node_76_54 : ∃ W, IsWeighingMatrix (n := 76) 54 W :=
  gs_isWeighingMatrix (m := 19) (w := 54) [-1, 0, -1, 0, 1, 1, -1, 0, 1, 1, 0, 0, 1, 1, -1, 0, 0, -1, 0] [-1, 1, -1, 1, -1, -1, 0, 1, 0, 1, -1, 1, 1, 1, 0, 0, 1, -1, -1] [-1, 0, 1, 1, 1, 1, -1, 1, -1, 0, 1, 0, 1, -1, 0, 1, 0, 1, -1] [0, -1, 1, 1, 1, 0, 1, 0, -1, 1, 1, -1, 1, 1, 1, 1, 0, -1, 0] (by decide +kernel)

private theorem node_76_55 : ∃ W, IsWeighingMatrix (n := 76) 55 W :=
  gs_isWeighingMatrix (m := 19) (w := 55) [-1, 1, 1, -1, 1, 1, -1, -1, -1, -1, 1, -1, 0, 0, 1, 1, 1, 1, -1] [-1, 1, 0, 0, 1, 0, 0, 0, -1, 1, 1, -1, 1, 1, 0, -1, 1, -1, 1] [-1, 1, 1, 1, 0, 0, 0, 0, 1, 0, -1, 1, 1, 1, -1, -1, 0, -1, 1] [0, -1, 0, -1, 0, 1, 1, 1, -1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1] (by decide +kernel)

private theorem node_76_56 : ∃ W, IsWeighingMatrix (n := 76) 56 W :=
  gs_isWeighingMatrix (m := 19) (w := 56) [0, 1, 1, -1, 0, 0, -1, 1, 1, 0, -1, 1, -1, 1, -1, -1, 1, 0, -1] [1, -1, -1, -1, -1, 0, 1, -1, 1, 1, 0, 0, 0, 1, 0, -1, 1, 1, 1] [-1, 1, 0, -1, 1, 1, 1, -1, 0, -1, 1, 0, 0, 0, 0, 1, 0, 1, 1] [-1, 1, 0, -1, -1, -1, 1, 1, 1, 0, 1, 1, 1, 1, 1, -1, 1, 0, 1] (by decide +kernel)

private theorem node_80_41 : ∃ W, IsWeighingMatrix (n := 80) 41 W :=
  gs_isWeighingMatrix (m := 20) (w := 41) [0, -1, 0, -1, 0, 1, 0, 0, 0, 1, -1, 1, 1, -1, 0, 0, 1, 0, -1, 0] [1, 0, 0, 1, 0, 0, 1, -1, 0, -1, 1, 1, 1, 0, 0, -1, -1, 1, 0, 0] [0, -1, 0, 1, 1, -1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, -1, 1, -1] [0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, -1, 0, 1, 0, 0, 1, 1, 0, 1] (by decide +kernel)

private theorem node_80_42 : ∃ W, IsWeighingMatrix (n := 80) 42 W :=
  transport (by decide) (by decide) (kronecker w43 node_20_14)

private theorem node_80_43 : ∃ W, IsWeighingMatrix (n := 80) 43 W :=
  gs_isWeighingMatrix (m := 20) (w := 43) [0, -1, -1, 0, -1, 0, -1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0, -1, 0, 1] [0, -1, 0, 0, 1, -1, 1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 1, 1] [0, -1, 1, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 1, -1] [1, -1, 0, 0, 1, 1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, -1, 1, 0, 0] (by decide +kernel)

private theorem node_80_44 : ∃ W, IsWeighingMatrix (n := 80) 44 W :=
  transport (by decide) (by decide) (kronecker w44 node_20_11)

private theorem node_80_45 : ∃ W, IsWeighingMatrix (n := 80) 45 W :=
  transport (by decide) (by decide) (kronecker w43 node_20_15)

private theorem node_80_46 : ∃ W, IsWeighingMatrix (n := 80) 46 W :=
  transport (by decide) (by decide) (doubleWeight node_40_23)

private theorem node_80_47 : ∃ W, IsWeighingMatrix (n := 80) 47 W :=
  gs_isWeighingMatrix (m := 20) (w := 47) [1, 0, 1, -1, -1, 0, -1, 1, 1, 0, 0, -1, 0, 1, -1, 0, 1, 1, -1, 0] [0, -1, 0, -1, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0] [0, -1, 0, 1, 1, 1, 1, -1, 0, -1, 0, 1, -1, 1, 0, 1, -1, 0, 0, 1] [-1, 0, 1, 1, 0, 1, 1, 1, 0, 1, -1, 0, 1, 1, 0, 1, -1, 0, 0, 0] (by decide +kernel)

private theorem node_80_48 : ∃ W, IsWeighingMatrix (n := 80) 48 W :=
  transport (by decide) (by decide) (kronecker w44 node_20_12)

private theorem node_80_49 : ∃ W, IsWeighingMatrix (n := 80) 49 W :=
  gs_isWeighingMatrix (m := 20) (w := 49) [0, -1, -1, 0, -1, 1, 0, 1, 0, -1, 1, 0, -1, 1, -1, 0, 0, 1, 1, 1] [0, 0, 0, 0, 1, 1, 1, -1, 1, 1, 1, 0, -1, 1, -1, 0, 0, 0, -1, 1] [1, 1, 0, 1, 1, 0, -1, 0, 1, 0, 0, -1, 0, -1, 0, 0, 1, 0, 1, 0] [-1, -1, 1, 1, -1, 1, 1, 1, 0, -1, 1, 0, 0, 0, -1, 0, 1, 1, 0, 1] (by decide +kernel)

private theorem node_80_50 : ∃ W, IsWeighingMatrix (n := 80) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_40_25)

private theorem node_80_51 : ∃ W, IsWeighingMatrix (n := 80) 51 W :=
  transport (by decide) (by decide) (kronecker w43 node_20_17)

private theorem node_80_52 : ∃ W, IsWeighingMatrix (n := 80) 52 W :=
  transport (by decide) (by decide) (kronecker w44 node_20_13)

private theorem node_80_53 : ∃ W, IsWeighingMatrix (n := 80) 53 W :=
  gs_isWeighingMatrix (m := 20) (w := 53) [1, 1, -1, -1, 1, 0, 1, 0, -1, 1, 1, 1, -1, 1, -1, -1, -1, 0, 0, -1] [1, 1, -1, 1, 0, -1, -1, 0, -1, -1, 1, 0, 1, 0, -1, 0, 0, 1, 0, 1] [1, 0, -1, -1, 0, 0, 1, -1, 1, 1, -1, 1, 0, 1, 1, -1, 0, 0, 1, 1] [-1, 1, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 1] (by decide +kernel)

private theorem node_80_54 : ∃ W, IsWeighingMatrix (n := 80) 54 W :=
  transport (by decide) (by decide) (kronecker w43 node_20_18)

private theorem node_80_55 : ∃ W, IsWeighingMatrix (n := 80) 55 W :=
  gs_isWeighingMatrix (m := 20) (w := 55) [1, 0, -1, -1, 0, 0, 1, -1, 1, -1, 1, 1, 1, 0, 1, -1, 0, 1, -1, -1] [1, 0, 1, 0, 1, -1, 1, 1, 1, -1, -1, 1, -1, -1, 1, 1, -1, 0, -1, 0] [1, 0, 1, -1, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, -1, -1] [1, 0, 0, -1, -1, -1, 0, 1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 1, 1] (by decide +kernel)

private theorem node_80_56 : ∃ W, IsWeighingMatrix (n := 80) 56 W :=
  transport (by decide) (by decide) (kronecker w44 node_20_14)

private theorem node_42_41 : ∃ W, IsWeighingMatrix (n := 42) 41 W :=
  transport (by decide) rfl (paleyPrime 41 (by decide) (by decide))

private theorem node_84_41 : ∃ W, IsWeighingMatrix (n := 84) 41 W :=
  transport (by decide) rfl (addOrders node_42_41 node_42_41)

private theorem node_84_42 : ∃ W, IsWeighingMatrix (n := 84) 42 W :=
  gs_isWeighingMatrix (m := 21) (w := 42) [-1, 0, 0, 0, -1, -1, 0, -1, 1, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1] [0, -1, -1, 0, -1, 1, 1, 0, 0, 0, 0, 0, -1, 1, 0, 1, -1, 0, 1, 0, 1] [-1, 0, -1, 0, 1, 1, 1, 0, 0, 1, -1, 0, -1, 0, 1, 0, -1, 0, 1, 0, 1] [0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, -1, 0, 0] (by decide +kernel)

private theorem node_84_43 : ∃ W, IsWeighingMatrix (n := 84) 43 W :=
  gs_isWeighingMatrix (m := 21) (w := 43) [-1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, -1, -1, 1, 1, -1, 0, 1, 0, 1, -1] [1, 1, 0, 0, -1, 1, -1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, -1, -1, 1, 1] [1, 0, 1, 1, 1, -1, 1, 0, -1, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1, 0] [1, 0, 0, -1, 0, 1, 0, 0, -1, 0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0] (by decide +kernel)

private theorem node_84_44 : ∃ W, IsWeighingMatrix (n := 84) 44 W :=
  gs_isWeighingMatrix (m := 21) (w := 44) [-1, 1, 1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 1, 1, -1, 0, -1, -1, 0, -1, 1] [0, 0, 0, 0, 0, 1, 0, 1, 1, 0, -1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 1] [0, -1, 0, 1, 1, 0, -1, 0, -1, 1, -1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0] [1, 0, 1, 1, 1, 0, -1, 0, 1, 0, 0, 0, -1, 1, 0, 0, 1, 0, -1, 0, 1] (by decide +kernel)

private theorem node_84_45 : ∃ W, IsWeighingMatrix (n := 84) 45 W :=
  gs_isWeighingMatrix (m := 21) (w := 45) [0, 0, 1, -1, 0, 1, 0, 1, 1, -1, -1, -1, 0, -1, 1, 0, 0, -1, 0, 1, 1] [1, 0, 1, 1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, -1, -1, 0, -1, 0, 1, 0] [1, 0, 0, 1, -1, -1, 1, 1, 0, 0, 0, 0, 1, -1, 0, -1, 1, -1, 0, 1, 0] [0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 1, -1, -1, 0, 1, 0, 0, 0, 1] (by decide +kernel)

private theorem node_84_46 : ∃ W, IsWeighingMatrix (n := 84) 46 W :=
  gs_isWeighingMatrix (m := 21) (w := 46) [-1, 1, -1, 1, 1, 0, -1, 0, 1, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 1, 1] [0, 1, 1, 0, 0, 1, -1, 0, 1, -1, -1, -1, 1, 1, 0, 0, -1, 1, 0, 0, 0] [0, -1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, -1, 1] [-1, 1, 0, 0, 0, 0, 0, -1, 1, 1, 0, 1, 1, -1, 0, -1, 1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_84_47 : ∃ W, IsWeighingMatrix (n := 84) 47 W :=
  gs_isWeighingMatrix (m := 21) (w := 47) [-1, 1, 0, 1, 0, -1, -1, -1, 1, 1, -1, 1, 1, 0, 0, -1, 1, 0, 0, -1, 1] [0, 0, 0, 0, 0, 1, 0, 1, -1, 1, 0, 0, 1, 0, 0, 0, 1, 0, -1, -1, -1] [0, 0, 1, 1, 0, 1, -1, -1, 1, 0, 0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 1] [1, 1, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 1, 0, 1, 1, -1, 1, 0, 0, 1] (by decide +kernel)

private theorem node_84_48 : ∃ W, IsWeighingMatrix (n := 84) 48 W :=
  gs_isWeighingMatrix (m := 21) (w := 48) [-1, -1, 1, -1, 1, 1, 0, -1, 0, 1, 0, 1, 0, 0, 1, 0, -1, 0, 1, 1, -1] [-1, 0, 0, 0, 0, 1, 0, 1, 1, 1, -1, 0, -1, 1, 0, 1, 0, -1, 1, -1, 0] [0, -1, 1, 1, 0, 1, -1, 1, 0, -1, 0, 0, -1, 1, 0, -1, 1, 1, 0, 0, 0] [0, 1, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 1, 1, 0] (by decide +kernel)

private theorem node_84_49 : ∃ W, IsWeighingMatrix (n := 84) 49 W :=
  gs_isWeighingMatrix (m := 21) (w := 49) [1, 1, -1, 1, -1, 1, 1, -1, 1, 1, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, -1] [-1, 0, 0, 0, 0, -1, -1, 1, 0, 0, 0, 1, -1, 0, 1, -1, 0, -1, 1, 1, 1] [0, 0, -1, -1, -1, 0, 1, -1, 0, 0, -1, 0, 1, 1, -1, 0, 0, 1, 0, 1, 1] [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, 0, 1, 0, 1, 0, 0, -1] (by decide +kernel)

private theorem node_84_50 : ∃ W, IsWeighingMatrix (n := 84) 50 W :=
  gs_isWeighingMatrix (m := 21) (w := 50) [-1, 1, 0, 1, -1, 0, 0, 1, -1, -1, 0, 0, -1, 0, 1, -1, 0, 1, -1, 1, 1] [0, -1, -1, -1, -1, 0, 1, 0, 0, -1, 0, 1, 0, -1, 0, 0, 1, 0, 1, 1, 1] [0, -1, -1, 1, 0, 1, -1, -1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 1, 0, 1, 0] [-1, 1, 0, 0, 0, 0, -1, 1, 1, 0, 1, 0, 1, -1, 1, 0, 0, 0, 1, 1, 0] (by decide +kernel)

private theorem node_84_51 : ∃ W, IsWeighingMatrix (n := 84) 51 W :=
  gs_isWeighingMatrix (m := 21) (w := 51) [-1, -1, 0, 1, -1, 1, 0, 1, -1, -1, 0, 0, 0, 0, 0, 0, -1, 0, 1, 1, 1] [-1, 1, -1, 0, 0, 1, 0, -1, 0, 0, 1, 1, 0, 0, 1, 1, 1, -1, 0, -1, -1] [0, 0, 1, -1, 1, 1, 0, 0, 0, 0, 0, 1, -1, 1, -1, -1, 1, -1, -1, 0, 1] [1, 0, 0, -1, 0, 1, -1, 0, 1, 0, 1, 1, 1, 1, -1, 1, 0, 0, 0, 1, 1] (by decide +kernel)

private theorem node_84_52 : ∃ W, IsWeighingMatrix (n := 84) 52 W :=
  gs_isWeighingMatrix (m := 21) (w := 52) [1, 0, -1, 0, -1, 0, -1, -1, -1, 1, 1, 0, 0, 1, -1, 0, 0, 0, 1, 1, 1] [0, 1, 1, 0, -1, -1, 1, -1, 0, 0, 0, -1, 0, 0, 1, -1, 1, 1, 1, 0, -1] [0, -1, 0, 1, -1, 1, 1, 0, -1, 1, 0, 0, 1, 0, 1, 0, 1, -1, 0, 1, 1] [-1, 1, 1, 0, 1, 0, 1, 0, 1, 1, -1, 1, -1, 0, 1, 0, 0, 1, 0, -1, 0] (by decide +kernel)

private theorem node_84_53 : ∃ W, IsWeighingMatrix (n := 84) 53 W :=
  gs_isWeighingMatrix (m := 21) (w := 53) [1, -1, 0, 1, -1, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, 1, 0, 0, 1] [1, 1, 1, 1, -1, -1, 0, -1, 1, 1, -1, -1, 1, -1, 1, -1, 0, 1, 0, 0, 0] [1, 0, 0, -1, 1, 0, -1, 1, -1, 1, -1, 1, 0, 0, -1, 0, 1, 1, 0, 1, 0] [0, 0, -1, -1, 1, 1, 1, 0, 0, -1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1] (by decide +kernel)

private theorem node_84_54 : ∃ W, IsWeighingMatrix (n := 84) 54 W :=
  gs_isWeighingMatrix (m := 21) (w := 54) [0, 1, 1, 0, -1, -1, 0, 1, 0, -1, -1, -1, 0, -1, 1, 1, 0, -1, 1, 0, 1] [1, 0, -1, 1, -1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 1, -1, 1, 1, 1, -1] [1, 0, -1, -1, -1, 1, 0, 0, 1, 1, 0, -1, 1, -1, -1, 1, 0, 1, 0, 0, 1] [1, 1, -1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0, -1, 1, 0, 1, -1, 1, 1, 0] (by decide +kernel)

private theorem node_84_55 : ∃ W, IsWeighingMatrix (n := 84) 55 W :=
  gs_isWeighingMatrix (m := 21) (w := 55) [0, 0, 1, 1, 0, -1, -1, -1, 0, 0, -1, -1, 1, 1, -1, 1, 0, 1, 1, -1, 1] [1, -1, -1, -1, -1, 1, 0, 1, 1, 0, 1, 0, -1, 1, 1, 0, -1, 0, -1, 1, 0] [0, 1, 1, -1, 0, -1, 1, -1, 0, -1, 1, 0, 1, 1, 0, -1, 0, 1, -1, 0, 1] [0, 0, 0, 1, 0, 1, 0, 0, 1, 1, -1, 0, 1, 0, 0, -1, 1, 1, 0, 1, 1] (by decide +kernel)

private theorem node_84_56 : ∃ W, IsWeighingMatrix (n := 84) 56 W :=
  gs_isWeighingMatrix (m := 21) (w := 56) [-1, 0, 1, 0, 0, -1, 0, -1, 1, -1, 0, 1, 0, 0, 1, 1, -1, 0, 1, 0, -1] [0, 1, 0, -1, 0, -1, -1, -1, -1, 1, 1, 0, 1, 0, 0, 1, 1, -1, 1, 0, 1] [1, -1, 0, 1, 1, -1, 1, 1, 1, 1, 0, -1, 1, -1, 0, -1, 1, 1, 0, 0, -1] [0, -1, 0, 1, 1, 0, 1, -1, 0, 1, -1, 1, 1, 1, 1, -1, 0, 0, 0, 1, 1] (by decide +kernel)

private theorem node_88_45 : ∃ W, IsWeighingMatrix (n := 88) 45 W :=
  gs_isWeighingMatrix (m := 22) (w := 45) [-1, 0, 1, 1, 1, 1, 1, 0, 0, -1, 1, 0, -1, -1, -1, -1, 1, 0, 0, 0, 0, -1] [0, -1, 1, 0, 1, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, -1, 0, -1, 1, 0, 0] [0, 1, 0, 0, 1, -1, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, 0, 0, 0, 1] [1, 1, -1, 0, 0, 0, 0, 0, 1, 1, -1, 1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 1] (by decide +kernel)

private theorem node_88_46 : ∃ W, IsWeighingMatrix (n := 88) 46 W :=
  transport (by decide) (by decide) (doubleWeight node_44_23)

private theorem node_88_47 : ∃ W, IsWeighingMatrix (n := 88) 47 W :=
  gs_isWeighingMatrix (m := 22) (w := 47) [-1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, -1, 0, 1, 1, 1, 0, 0, -1, 0, 1, 0] [1, 0, 0, -1, 1, -1, 0, 0, 1, 0, -1, 1, 1, -1, -1, 0, 1, 0, 0, 0, 1, 1] [-1, 1, -1, 1, 1, 0, -1, 0, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1] [-1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, -1] (by decide +kernel)

private theorem node_88_48 : ∃ W, IsWeighingMatrix (n := 88) 48 W :=
  transport (by decide) (by decide) (doubleWeight node_44_24)

private theorem node_88_49 : ∃ W, IsWeighingMatrix (n := 88) 49 W :=
  gs_isWeighingMatrix (m := 22) (w := 49) [0, -1, 1, 1, -1, 1, -1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 1, 0, 0, -1, 0, 0] [0, -1, -1, -1, 0, 0, 0, 0, -1, 1, 0, 1, 0, 1, 1, 1, 0, -1, 1, 0, 0, 1] [1, 0, -1, -1, 1, 0, 0, 1, 1, -1, 1, 0, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0] [1, 0, 0, 1, 0, 0, 1, -1, 1, 1, 1, 1, 0, -1, 0, -1, 1, -1, 0, 0, 1, 1] (by decide +kernel)

private theorem node_88_50 : ∃ W, IsWeighingMatrix (n := 88) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_44_25)

private theorem node_88_51 : ∃ W, IsWeighingMatrix (n := 88) 51 W :=
  gs_isWeighingMatrix (m := 22) (w := 51) [1, 0, -1, -1, 1, 1, -1, 0, 0, -1, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 0, 0] [-1, 1, 0, 1, 0, 0, 1, 0, -1, -1, 1, 1, 0, 0, 0, 1, -1, 1, -1, -1, 0, 0] [-1, -1, 0, 0, 0, 1, -1, 1, -1, 1, 1, 1, 1, -1, 1, 1, -1, 0, 0, -1, 0, 0] [1, 1, -1, 0, 0, 1, 1, 1, 1, 0, 0, -1, 0, -1, 1, 1, 0, 0, 0, 1, 1, 0] (by decide +kernel)

private theorem node_88_52 : ∃ W, IsWeighingMatrix (n := 88) 52 W :=
  transport (by decide) (by decide) (doubleWeight node_44_26)

private theorem node_88_53 : ∃ W, IsWeighingMatrix (n := 88) 53 W :=
  gs_isWeighingMatrix (m := 22) (w := 53) [1, 0, 0, 0, 1, 0, 1, -1, -1, 0, 1, 0, 1, 1, -1, -1, -1, 1, 0, -1, -1, 0] [1, 1, -1, 0, 1, 0, -1, 1, -1, -1, 0, 0, 0, 1, -1, 1, 0, 0, 1, -1, 0, -1] [0, -1, -1, 0, 0, 0, 1, 0, 0, -1, 1, -1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0] [1, 1, 1, -1, 0, 0, 1, -1, 1, 0, -1, 0, -1, 0, 1, 1, 1, 1, 1, 1, 0, 0] (by decide +kernel)

private theorem node_88_54 : ∃ W, IsWeighingMatrix (n := 88) 54 W :=
  transport (by decide) (by decide) (doubleWeight node_44_27)

private theorem node_88_55 : ∃ W, IsWeighingMatrix (n := 88) 55 W :=
  gs_isWeighingMatrix (m := 22) (w := 55) [-1, 0, -1, 0, 0, 1, -1, 1, 0, 1, -1, -1, 0, 1, 0, 1, 0, -1, 1, 1, 1, -1] [-1, 1, 1, 0, 0, 0, 0, 1, 1, -1, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 1, 1] [1, -1, -1, -1, 1, -1, 1, 1, 0, 1, -1, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, -1] [1, 0, 1, 0, 1, 0, 1, 1, 1, -1, 0, 1, 1, 1, 0, 0, 0, -1, -1, 0, -1, 1] (by decide +kernel)

private theorem node_88_56 : ∃ W, IsWeighingMatrix (n := 88) 56 W :=
  transport (by decide) (by decide) (doubleWeight node_44_28)

private theorem node_92_45 : ∃ W, IsWeighingMatrix (n := 92) 45 W :=
  gs_isWeighingMatrix (m := 23) (w := 45) [1, 0, 0, -1, 0, 0, 1, 0, 0, 1, 1, -1, 0, 0, 0, 1, 0, -1, -1, 0, 1, 0, 0] [0, 0, -1, 1, 0, 0, 0, 1, -1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 1, -1] [1, -1, 0, 1, -1, 1, 0, 1, -1, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1] [0, -1, 0, 0, 0, 0, 1, 0, -1, 0, -1, 1, 1, 0, 1, 1, 1, 1, 0, 0, -1, 1, 0] (by decide +kernel)

private theorem node_92_46 : ∃ W, IsWeighingMatrix (n := 92) 46 W :=
  gs_isWeighingMatrix (m := 23) (w := 46) [-1, 0, -1, 1, -1, -1, 1, 1, 0, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 1, 1, -1, 1] [0, 0, 1, 0, 0, 1, 0, 0, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, -1, -1, 1, 0, -1] [1, 0, 1, 0, 0, 0, -1, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1] [0, 1, 1, 1, -1, 0, -1, -1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 1] (by decide +kernel)

private theorem node_92_47 : ∃ W, IsWeighingMatrix (n := 92) 47 W :=
  gs_isWeighingMatrix (m := 23) (w := 47) [0, 0, -1, 1, 0, 0, -1, 0, 0, -1, 0, 1, 0, 1, -1, -1, 0, -1, 1, 0, 1, 1, 1] [0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 1, -1, 0, 1, -1, 0, 0, -1, 0, 0] [0, 1, 1, 0, 0, 0, 0, 1, -1, 1, 1, 0, -1, 0, 0, -1, 0, 1, -1, 0, 0, 1, 0] [-1, 1, 1, 1, 0, 0, -1, 0, 1, -1, 0, 0, 0, -1, 1, 1, 1, 0, 0, 1, 1, 1, 0] (by decide +kernel)

private theorem node_92_48 : ∃ W, IsWeighingMatrix (n := 92) 48 W :=
  gs_isWeighingMatrix (m := 23) (w := 48) [1, 1, 1, 1, -1, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0, -1, -1, 0, -1, -1, 0] [1, 1, 1, 0, 1, 0, 1, 0, -1, 1, -1, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0, 0] [0, 0, 1, -1, 1, 1, 1, 0, -1, 0, 1, -1, 1, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1] [1, -1, -1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, -1, 1, 0, 0, -1, 1, 0] (by decide +kernel)

private theorem node_92_49 : ∃ W, IsWeighingMatrix (n := 92) 49 W :=
  gs_isWeighingMatrix (m := 23) (w := 49) [0, -1, -1, -1, 1, 1, 0, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 1, 1, 0] [1, 0, 1, 1, 0, 1, 1, -1, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1] [0, 0, 1, -1, 1, 0, 0, 0, 0, -1, 1, 0, 1, 0, 0, 1, 0, -1, 0, -1, 1, 0, 1] [0, 0, 1, 0, -1, 1, 0, 0, 1, 1, 0, -1, 0, 1, 1, 0, -1, 1, 1, 1, -1, 0, 1] (by decide +kernel)

private theorem node_92_50 : ∃ W, IsWeighingMatrix (n := 92) 50 W :=
  gs_isWeighingMatrix (m := 23) (w := 50) [-1, 1, 0, 0, 0, 0, 1, 0, 0, 1, -1, 1, -1, 0, 0, 0, -1, -1, -1, 0, 0, 1, 1] [-1, 0, 0, 1, 1, 0, 0, 0, 0, -1, 0, 0, 1, -1, 1, 1, 0, -1, 0, 0, 0, -1, 0] [0, 0, -1, 0, -1, -1, 0, 1, 1, 0, -1, 1, 1, -1, 1, 1, 0, 1, 0, -1, 0, 1, -1] [0, 1, 0, 0, -1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 1, -1, 0, 0, 1, 1, 1, 1, -1] (by decide +kernel)

private theorem node_92_51 : ∃ W, IsWeighingMatrix (n := 92) 51 W :=
  gs_isWeighingMatrix (m := 23) (w := 51) [0, 1, -1, -1, 0, 1, 1, 0, 0, -1, -1, -1, 0, 0, 1, 1, 1, 0, 0, 0, -1, 1, -1] [-1, 0, 0, 0, 0, -1, 1, 0, 1, 0, -1, 1, -1, 1, 0, 0, -1, 1, 1, 0, -1, 1, 0] [-1, 0, 1, 0, 1, -1, -1, 0, 0, -1, 0, -1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0] [1, -1, 0, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, -1, 0, 1, 0, 0, 0, 0, -1, 1, 0] (by decide +kernel)

private theorem node_92_52 : ∃ W, IsWeighingMatrix (n := 92) 52 W :=
  gs_isWeighingMatrix (m := 23) (w := 52) [-1, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, -1, 1, -1, 1, 1, 0, 0, 0, 1, 1, 0] [0, -1, -1, -1, -1, 0, 1, 1, 0, 0, -1, 0, 0, 1, 0, 1, -1, 1, 0, 1, 0, 0, 1] [0, 1, 1, 1, 0, 0, 0, -1, 0, 1, -1, 1, -1, 0, 1, 0, -1, 1, 0, 1, 0, 0, 1] [1, 1, -1, 1, 1, 0, 1, 0, -1, 0, 1, -1, 0, 1, 1, 0, 0, 1, 0, 0, -1, -1, 1] (by decide +kernel)

private theorem node_92_53 : ∃ W, IsWeighingMatrix (n := 92) 53 W :=
  gs_isWeighingMatrix (m := 23) (w := 53) [0, 0, 0, -1, -1, -1, 0, 1, 0, 1, -1, 1, -1, 1, 1, 0, 0, 0, -1, 0, 1, 1, -1] [0, -1, 0, -1, 1, -1, 0, -1, -1, 1, 0, -1, 1, 1, 0, -1, 1, 0, -1, 0, 1, 1, 1] [-1, 0, 1, -1, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 1, 0, 1] [-1, 1, 0, 1, -1, -1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem node_92_54 : ∃ W, IsWeighingMatrix (n := 92) 54 W :=
  gs_isWeighingMatrix (m := 23) (w := 54) [0, 0, 1, 1, 0, -1, 1, 1, 0, 1, 0, -1, 1, -1, -1, 0, -1, -1, 0, 0, 1, 0, 0] [-1, -1, -1, 0, -1, -1, 1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 1, 1, -1, 1, 0, 1, 1] [1, -1, -1, 1, 1, 0, -1, 1, 0, 0, 0, 1, 1, -1, 1, 0, 0, 0, -1, 0, 1, 0, 1] [0, -1, 1, 0, 1, 1, 0, 0, -1, 0, 0, 1, 0, 1, -1, 1, 0, 1, 0, 1, 1, 0, 0] (by decide +kernel)

private theorem node_92_55 : ∃ W, IsWeighingMatrix (n := 92) 55 W :=
  gs_isWeighingMatrix (m := 23) (w := 55) [1, 0, -1, 0, -1, 0, 1, -1, -1, 1, 1, -1, -1, 0, 1, 0, 1, 0, 1, -1, 1, -1, 1] [0, 0, 1, 0, 1, 1, 1, 0, -1, 0, -1, -1, -1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0] [-1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0, -1, 0, 0, 1, -1, 0, -1, 0, 1, -1, 1, 0] [0, 1, 1, -1, 1, 0, -1, 1, 1, 1, 0, -1, 1, 0, 1, 0, 1, 1, 0, 0, 0, -1, 0] (by decide +kernel)

private theorem node_92_56 : ∃ W, IsWeighingMatrix (n := 92) 56 W :=
  gs_isWeighingMatrix (m := 23) (w := 56) [0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 0, -1, 1, 1, -1, -1, 1, 1, -1, 0, 1, -1, 0] [0, -1, 0, -1, 0, 1, 1, 0, 1, 0, 1, 1, 1, 0, -1, 0, -1, 1, 0, 0, -1, 1, -1] [-1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, -1, 1, 1, 1, 1, -1, 0, -1, 0] [0, 1, 0, -1, 0, 1, 1, 1, -1, 0, 1, 1, 0, 1, 1, 1, 1, -1, -1, 0, -1, 0, 1] (by decide +kernel)

private theorem node_96_49 : ∃ W, IsWeighingMatrix (n := 96) 49 W :=
  gs_isWeighingMatrix (m := 24) (w := 49) [0, 1, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, -1, 1, 0, 0, -1, 0, 0, 1, -1, 1, 0, 1] [1, 1, -1, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -1, 1, -1, 0, 1, -1, 0, 0, 0, 1] [0, 1, 1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, -1, -1, 1, 1, 0, 1, 0] [1, 0, 1, 1, 0, -1, 0, 1, 0, -1, -1, 1, 1, 0, 1, 0, -1, 0, 0, -1, 1, 1, 0, 0] (by decide +kernel)

private theorem node_96_50 : ∃ W, IsWeighingMatrix (n := 96) 50 W :=
  transport (by decide) (by decide) (doubleWeight node_48_25)

private theorem node_96_51 : ∃ W, IsWeighingMatrix (n := 96) 51 W :=
  transport (by decide) (by decide) (kronecker w43 node_24_17)

private theorem node_96_52 : ∃ W, IsWeighingMatrix (n := 96) 52 W :=
  transport (by decide) (by decide) (kronecker w44 node_24_13)

private theorem node_96_53 : ∃ W, IsWeighingMatrix (n := 96) 53 W :=
  gs_isWeighingMatrix (m := 24) (w := 53) [-1, 1, 1, 0, -1, 0, 0, 1, 0, 1, -1, -1, 0, 1, 0, 1, 0, -1, 0, -1, -1, 1, 0, 0] [-1, -1, 0, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, -1, -1, 1] [0, 0, 1, 1, -1, 1, 0, 1, 0, 0, 0, 1, 1, -1, -1, -1, 0, -1, 0, 1, 0, 1, 0, 1] [1, 1, 1, 1, 0, -1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, -1, 1, -1, 0, 1, -1] (by decide +kernel)

private theorem node_96_54 : ∃ W, IsWeighingMatrix (n := 96) 54 W :=
  transport (by decide) (by decide) (kronecker w43 node_24_18)

private theorem node_96_55 : ∃ W, IsWeighingMatrix (n := 96) 55 W :=
  gs_isWeighingMatrix (m := 24) (w := 55) [0, 1, 1, 1, -1, 1, 1, -1, -1, 0, 0, 0, -1, 1, -1, -1, -1, 1, -1, 1, 1, 0, 0, 0] [0, 0, 1, 1, 0, 1, -1, -1, 1, 1, 0, 1, -1, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, -1] [1, -1, 0, 1, -1, 1, 0, 1, 0, 1, 0, 1, 0, -1, 0, 0, 1, 0, 0, 1, 1, 0, 0, -1] [-1, -1, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, -1, 0, 0, 1, 1, 0, 0, 0, 1, 0, -1] (by decide +kernel)

private theorem node_96_56 : ∃ W, IsWeighingMatrix (n := 96) 56 W :=
  transport (by decide) (by decide) (kronecker w44 node_24_14)

private theorem node_50_49 : ∃ W, IsWeighingMatrix (n := 50) 49 W :=
  transport (by decide) (by decide) (paleyPow 7 2 (by decide) (by decide) (by decide))

private theorem node_100_49 : ∃ W, IsWeighingMatrix (n := 100) 49 W :=
  transport (by decide) rfl (addOrders node_50_49 node_50_49)

private theorem node_100_50 : ∃ W, IsWeighingMatrix (n := 100) 50 W :=
  gs_isWeighingMatrix (m := 25) (w := 50) [0, -1, -1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 1, -1, 0, 0, 0, 1, -1] [0, -1, 0, 1, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0, -1, -1, 1, 1, -1] [-1, 1, -1, -1, 0, 1, 0, 1, 0, 1, -1, -1, 1, 1, 0, 0, 1, 0, 0, -1, 0, 0, -1, 0, 1] [1, 0, 1, 1, 0, -1, 0, -1, 0, 0, 0, -1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1] (by decide +kernel)

private theorem node_100_51 : ∃ W, IsWeighingMatrix (n := 100) 51 W :=
  gs_isWeighingMatrix (m := 25) (w := 51) [0, 0, -1, 1, 0, 1, 0, 0, 1, 0, -1, 0, -1, -1, 0, 1, 1, 0, -1, 0, 0, 1, 0, 0, -1] [0, 1, 1, -1, 0, 0, 1, -1, 1, -1, 1, 1, 0, 0, 0, 0, 0, -1, -1, 1, -1, -1, 0, 0, 1] [-1, 0, 0, -1, 0, -1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, -1, 1, 0, 0, 1, 1, 0] [-1, -1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, -1, 1, 0, 0, 0] (by decide +kernel)

private theorem node_100_52 : ∃ W, IsWeighingMatrix (n := 100) 52 W :=
  gs_isWeighingMatrix (m := 25) (w := 52) [0, 0, -1, 0, 0, 0, -1, 1, -1, 0, -1, -1, 1, 1, 1, 1, -1, 0, 0, 1, 1, 0, 0, 0, -1] [-1, 0, 0, 0, 1, 1, 0, 0, 1, 1, -1, -1, 1, 0, -1, -1, 0, 0, 0, 0, -1, 0, 1, 0, 0] [0, 0, 1, -1, 0, 1, 1, 1, 0, -1, 0, 0, 0, 0, 1, -1, 1, -1, 0, 0, 1, -1, 1, 1, 0] [0, 1, 0, -1, 0, 0, 0, 1, 0, 1, 1, 1, 0, 1, 0, -1, 1, -1, 0, 0, 0, 1, 0, 1, 0] (by decide +kernel)

private theorem node_100_53 : ∃ W, IsWeighingMatrix (n := 100) 53 W :=
  gs_isWeighingMatrix (m := 25) (w := 53) [-1, 0, 1, 1, -1, 1, 0, 0, 0, 0, 1, 1, -1, 1, -1, 0, 0, -1, 0, -1, 0, -1, 1, 0, 0] [0, -1, -1, -1, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, -1, 1, 0, 1, 0, 1, -1, 1, 0, -1, 1] [1, 0, -1, 1, 1, 0, 1, 1, -1, 0, 1, 0, 0, -1, 0, 1, 1, 0, 0, 0, -1, 0, -1, -1, 0] [0, 1, 0, 1, 1, 1, 1, 0, -1, 0, 1, 1, 0, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0] (by decide +kernel)

private theorem node_100_54 : ∃ W, IsWeighingMatrix (n := 100) 54 W :=
  gs_isWeighingMatrix (m := 25) (w := 54) [1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 1, 1, -1, 1, 1, 0, -1, -1, -1, 0, 0, 0, 0, 0] [1, 0, 1, 0, -1, 1, -1, 0, 0, 1, 0, 1, -1, 0, 1, 0, 0, 0, 0, 0, -1, 1, 0, -1, -1] [-1, -1, -1, -1, 0, 1, 0, -1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 0, -1, 1, 0, 0, 1, 0] [1, 0, 1, 1, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, 1, 0, -1, -1, 1, 0, 1, 1, -1, 1, 0] (by decide +kernel)

private theorem node_100_55 : ∃ W, IsWeighingMatrix (n := 100) 55 W :=
  gs_isWeighingMatrix (m := 25) (w := 55) [0, 1, -1, 0, 0, -1, 0, 0, -1, 1, 1, -1, 0, -1, 0, -1, 1, 0, 0, 1, 1, 1, 0, 1, -1] [-1, 0, 1, 1, 0, 1, -1, 0, 1, 1, -1, -1, 0, 1, -1, 0, 0, 1, 0, 0, 1, 0, 0, 0, -1] [0, 0, 1, 0, 1, -1, 0, 1, 0, 0, -1, 1, 1, 1, 0, 0, -1, 0, -1, 1, 1, 0, 0, 0, 1] [0, 1, -1, 1, 0, 0, 0, 1, 0, 0, -1, -1, 0, 0, 0, 1, -1, 0, 1, 0, 0, 1, 1, 1, 1] (by decide +kernel)

private theorem node_100_56 : ∃ W, IsWeighingMatrix (n := 100) 56 W :=
  gs_isWeighingMatrix (m := 25) (w := 56) [0, 0, 1, -1, 0, 0, 0, 0, -1, -1, 0, 1, 0, 0, -1, -1, 1, 1, 0, 1, 0, 1, -1, 0, 0] [0, 0, 1, 0, 0, 1, 1, -1, 0, 0, -1, 0, -1, 1, 0, -1, 0, 1, 1, 1, 0, -1, 0, -1, 1] [-1, 0, -1, 0, 1, 0, 0, 1, 0, 0, 0, 1, -1, 1, 1, 0, 0, 0, 1, -1, 1, 1, 1, 0, -1] [-1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, -1, -1, -1, 1, 0, -1, 1, 1, 0, 1] (by decide +kernel)

private theorem node_104_53 : ∃ W, IsWeighingMatrix (n := 104) 53 W :=
  gs_isWeighingMatrix (m := 26) (w := 53) [-1, 0, 0, 0, 0, -1, 0, 0, 1, 0, 1, 1, -1, 0, -1, -1, 1, 1, -1, 1, -1, 0, 0, 0, 1, 0] [0, -1, -1, 1, 0, -1, 0, -1, -1, 0, 1, 0, 0, 1, 0, 1, -1, 1, 1, 0, 0, 0, 1, 1, -1, 0] [0, 1, 1, 0, 0, 0, 0, -1, 1, 0, 0, -1, 1, 1, 1, 0, -1, 0, 1, -1, 0, -1, 0, 0, 1, 1] [1, 0, 1, 0, 1, 1, 0, 0, -1, 1, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 1, 0, 0, 0] (by decide +kernel)

private theorem node_104_54 : ∃ W, IsWeighingMatrix (n := 104) 54 W :=
  transport (by decide) (by decide) (doubleWeight node_52_27)

private theorem node_104_55 : ∃ W, IsWeighingMatrix (n := 104) 55 W :=
  gs_isWeighingMatrix (m := 26) (w := 55) [0, -1, -1, -1, 0, 1, 0, -1, 0, 1, -1, 1, -1, -1, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0] [1, -1, 0, 1, -1, 1, 0, 1, 0, 1, -1, 0, 0, 0, 1, 1, 1, -1, 0, -1, -1, 1, 0, 0, 0, 0] [0, 0, -1, 0, 1, 0, -1, 0, 0, -1, 1, 0, 1, 1, 0, 0, 1, 1, -1, 0, 0, 1, 0, 0, 0, 0] [0, 0, -1, -1, 0, 0, 1, 1, -1, 1, 1, 1, 0, 1, 0, 0, -1, 1, 0, 1, 0, 0, 1, 0, 0, 1] (by decide +kernel)

private theorem node_104_56 : ∃ W, IsWeighingMatrix (n := 104) 56 W :=
  transport (by decide) (by decide) (doubleWeight node_52_28)

private theorem node_54_53 : ∃ W, IsWeighingMatrix (n := 54) 53 W :=
  transport (by decide) rfl (paleyPrime 53 (by decide) (by decide))

private theorem node_108_53 : ∃ W, IsWeighingMatrix (n := 108) 53 W :=
  transport (by decide) rfl (addOrders node_54_53 node_54_53)

private theorem node_108_54 : ∃ W, IsWeighingMatrix (n := 108) 54 W :=
  gs_isWeighingMatrix (m := 27) (w := 54) [1, 0, 1, -1, 0, 0, 0, 1, 0, 0, 0, -1, 1, 1, -1, 0, -1, 1, 0, 0, -1, -1, 0, 0, -1, 0, 1] [-1, 0, 0, 0, 1, 1, 1, 1, -1, 0, 0, 1, -1, -1, 1, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 1, 0] [1, 1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0, 1, -1, -1, -1, 1, 0, 0, 1, 0, -1, 1, 0] [1, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 1, 1, -1] (by decide +kernel)

private theorem node_108_55 : ∃ W, IsWeighingMatrix (n := 108) 55 W :=
  gs_isWeighingMatrix (m := 27) (w := 55) [-1, -1, 1, 1, -1, 1, 1, 0, 0, -1, 0, 1, -1, 1, 0, 1, -1, 0, 0, 1, 0, -1, 0, 1, 0, 0, -1] [0, 0, 1, -1, 0, 1, -1, 1, 1, 0, 1, 0, 0, 0, 1, -1, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, -1] [0, 1, 1, 0, 0, 1, 1, 0, 0, -1, 1, -1, 1, 1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1, 0, 1, 0] [-1, -1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, -1, 0] (by decide +kernel)

private theorem node_108_56 : ∃ W, IsWeighingMatrix (n := 108) 56 W :=
  gs_isWeighingMatrix (m := 27) (w := 56) [0, 0, -1, 0, 1, -1, 0, 0, 0, -1, 0, -1, 1, 0, 1, 0, 0, 1, 1, -1, 1, -1, 0, 0, 0, 0, 0] [-1, 0, 0, 1, -1, 0, 1, 0, 0, 0, 1, -1, 0, 0, -1, 0, -1, 0, 1, 1, 1, 1, 0, -1, 0, 1, 0] [0, 1, 0, 0, 1, -1, 1, 1, 0, 0, 0, 1, -1, -1, -1, 1, 1, 0, -1, 0, -1, 1, 1, 0, 1, 0, 0] [0, 1, 1, 0, -1, 0, 0, 0, -1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0, 1, 0, -1, 0, -1] (by decide +kernel)

private theorem case_m1 (w : ℕ) (hl : 0 < w) (hu : w ≤ 4) :
    ∃ W, IsWeighingMatrix (n := 4) w W := by
  rcases (by omega : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4) with rfl | rfl | rfl | rfl
  · exact node_4_1
  · exact node_4_2
  · exact node_4_3
  · exact node_4_4

private theorem case_m2 (w : ℕ) (hl : 4 < w) (hu : w ≤ 8) :
    ∃ W, IsWeighingMatrix (n := 8) w W := by
  rcases (by omega : w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8) with rfl | rfl | rfl | rfl
  · exact node_8_5
  · exact node_8_6
  · exact node_8_7
  · exact node_8_8

private theorem case_m3 (w : ℕ) (hl : 4 < w) (hu : w ≤ 12) :
    ∃ W, IsWeighingMatrix (n := 12) w W := by
  rcases (by omega : w = 5 ∨ w = 6 ∨ w = 7 ∨ w = 8 ∨ w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_12_5
  · exact node_12_6
  · exact node_12_7
  · exact node_12_8
  · exact node_12_9
  · exact node_12_10
  · exact node_12_11
  · exact node_12_12

private theorem case_m4 (w : ℕ) (hl : 8 < w) (hu : w ≤ 16) :
    ∃ W, IsWeighingMatrix (n := 16) w W := by
  rcases (by omega : w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_16_9
  · exact node_16_10
  · exact node_16_11
  · exact node_16_12
  · exact node_16_13
  · exact node_16_14
  · exact node_16_15
  · exact node_16_16

private theorem case_m5 (w : ℕ) (hl : 8 < w) (hu : w ≤ 20) :
    ∃ W, IsWeighingMatrix (n := 20) w W := by
  rcases (by omega : w = 9 ∨ w = 10 ∨ w = 11 ∨ w = 12 ∨ w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_20_9
  · exact node_20_10
  · exact node_20_11
  · exact node_20_12
  · exact node_20_13
  · exact node_20_14
  · exact node_20_15
  · exact node_20_16
  · exact node_20_17
  · exact node_20_18
  · exact node_20_19
  · exact node_20_20

private theorem case_m6 (w : ℕ) (hl : 12 < w) (hu : w ≤ 24) :
    ∃ W, IsWeighingMatrix (n := 24) w W := by
  rcases (by omega : w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_24_13
  · exact node_24_14
  · exact node_24_15
  · exact node_24_16
  · exact node_24_17
  · exact node_24_18
  · exact node_24_19
  · exact node_24_20
  · exact node_24_21
  · exact node_24_22
  · exact node_24_23
  · exact node_24_24

private theorem case_m7 (w : ℕ) (hl : 12 < w) (hu : w ≤ 28) :
    ∃ W, IsWeighingMatrix (n := 28) w W := by
  rcases (by omega : w = 13 ∨ w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_28_13
  · exact node_28_14
  · exact node_28_15
  · exact node_28_16
  · exact node_28_17
  · exact node_28_18
  · exact node_28_19
  · exact node_28_20
  · exact node_28_21
  · exact node_28_22
  · exact node_28_23
  · exact node_28_24
  · exact node_28_25
  · exact node_28_26
  · exact node_28_27
  · exact node_28_28

private theorem case_m8 (w : ℕ) (hl : 16 < w) (hu : w ≤ 32) :
    ∃ W, IsWeighingMatrix (n := 32) w W := by
  rcases (by omega : w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_32_17
  · exact node_32_18
  · exact node_32_19
  · exact node_32_20
  · exact node_32_21
  · exact node_32_22
  · exact node_32_23
  · exact node_32_24
  · exact node_32_25
  · exact node_32_26
  · exact node_32_27
  · exact node_32_28
  · exact node_32_29
  · exact node_32_30
  · exact node_32_31
  · exact node_32_32

private theorem case_m9 (w : ℕ) (hl : 16 < w) (hu : w ≤ 36) :
    ∃ W, IsWeighingMatrix (n := 36) w W := by
  rcases (by omega : w = 17 ∨ w = 18 ∨ w = 19 ∨ w = 20 ∨ w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_36_17
  · exact node_36_18
  · exact node_36_19
  · exact node_36_20
  · exact node_36_21
  · exact node_36_22
  · exact node_36_23
  · exact node_36_24
  · exact node_36_25
  · exact node_36_26
  · exact node_36_27
  · exact node_36_28
  · exact node_36_29
  · exact node_36_30
  · exact node_36_31
  · exact node_36_32
  · exact node_36_33
  · exact node_36_34
  · exact node_36_35
  · exact node_36_36

private theorem case_m10 (w : ℕ) (hl : 20 < w) (hu : w ≤ 40) :
    ∃ W, IsWeighingMatrix (n := 40) w W := by
  rcases (by omega : w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_40_21
  · exact node_40_22
  · exact node_40_23
  · exact node_40_24
  · exact node_40_25
  · exact node_40_26
  · exact node_40_27
  · exact node_40_28
  · exact node_40_29
  · exact node_40_30
  · exact node_40_31
  · exact node_40_32
  · exact node_40_33
  · exact node_40_34
  · exact node_40_35
  · exact node_40_36
  · exact node_40_37
  · exact node_40_38
  · exact node_40_39
  · exact node_40_40

private theorem case_m11 (w : ℕ) (hl : 20 < w) (hu : w ≤ 44) :
    ∃ W, IsWeighingMatrix (n := 44) w W := by
  rcases (by omega : w = 21 ∨ w = 22 ∨ w = 23 ∨ w = 24 ∨ w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_44_21
  · exact node_44_22
  · exact node_44_23
  · exact node_44_24
  · exact node_44_25
  · exact node_44_26
  · exact node_44_27
  · exact node_44_28
  · exact node_44_29
  · exact node_44_30
  · exact node_44_31
  · exact node_44_32
  · exact node_44_33
  · exact node_44_34
  · exact node_44_35
  · exact node_44_36
  · exact node_44_37
  · exact node_44_38
  · exact node_44_39
  · exact node_44_40
  · exact node_44_41
  · exact node_44_42
  · exact node_44_43
  · exact node_44_44

private theorem case_m12 (w : ℕ) (hl : 24 < w) (hu : w ≤ 48) :
    ∃ W, IsWeighingMatrix (n := 48) w W := by
  rcases (by omega : w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_48_25
  · exact node_48_26
  · exact node_48_27
  · exact node_48_28
  · exact node_48_29
  · exact node_48_30
  · exact node_48_31
  · exact node_48_32
  · exact node_48_33
  · exact node_48_34
  · exact node_48_35
  · exact node_48_36
  · exact node_48_37
  · exact node_48_38
  · exact node_48_39
  · exact node_48_40
  · exact node_48_41
  · exact node_48_42
  · exact node_48_43
  · exact node_48_44
  · exact node_48_45
  · exact node_48_46
  · exact node_48_47
  · exact node_48_48

private theorem case_m13 (w : ℕ) (hl : 24 < w) (hu : w ≤ 52) :
    ∃ W, IsWeighingMatrix (n := 52) w W := by
  rcases (by omega : w = 25 ∨ w = 26 ∨ w = 27 ∨ w = 28 ∨ w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_52_25
  · exact node_52_26
  · exact node_52_27
  · exact node_52_28
  · exact node_52_29
  · exact node_52_30
  · exact node_52_31
  · exact node_52_32
  · exact node_52_33
  · exact node_52_34
  · exact node_52_35
  · exact node_52_36
  · exact node_52_37
  · exact node_52_38
  · exact node_52_39
  · exact node_52_40
  · exact node_52_41
  · exact node_52_42
  · exact node_52_43
  · exact node_52_44
  · exact node_52_45
  · exact node_52_46
  · exact node_52_47
  · exact node_52_48
  · exact node_52_49
  · exact node_52_50
  · exact node_52_51
  · exact node_52_52

private theorem case_m14 (w : ℕ) (hl : 28 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 56) w W := by
  rcases (by omega : w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_56_29
  · exact node_56_30
  · exact node_56_31
  · exact node_56_32
  · exact node_56_33
  · exact node_56_34
  · exact node_56_35
  · exact node_56_36
  · exact node_56_37
  · exact node_56_38
  · exact node_56_39
  · exact node_56_40
  · exact node_56_41
  · exact node_56_42
  · exact node_56_43
  · exact node_56_44
  · exact node_56_45
  · exact node_56_46
  · exact node_56_47
  · exact node_56_48
  · exact node_56_49
  · exact node_56_50
  · exact node_56_51
  · exact node_56_52
  · exact node_56_53
  · exact node_56_54
  · exact node_56_55
  · exact node_56_56

private theorem case_m15 (w : ℕ) (hl : 28 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 60) w W := by
  rcases (by omega : w = 29 ∨ w = 30 ∨ w = 31 ∨ w = 32 ∨ w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_60_29
  · exact node_60_30
  · exact node_60_31
  · exact node_60_32
  · exact node_60_33
  · exact node_60_34
  · exact node_60_35
  · exact node_60_36
  · exact node_60_37
  · exact node_60_38
  · exact node_60_39
  · exact node_60_40
  · exact node_60_41
  · exact node_60_42
  · exact node_60_43
  · exact node_60_44
  · exact node_60_45
  · exact node_60_46
  · exact node_60_47
  · exact node_60_48
  · exact node_60_49
  · exact node_60_50
  · exact node_60_51
  · exact node_60_52
  · exact node_60_53
  · exact node_60_54
  · exact node_60_55
  · exact node_60_56

private theorem case_m16 (w : ℕ) (hl : 32 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 64) w W := by
  rcases (by omega : w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_64_33
  · exact node_64_34
  · exact node_64_35
  · exact node_64_36
  · exact node_64_37
  · exact node_64_38
  · exact node_64_39
  · exact node_64_40
  · exact node_64_41
  · exact node_64_42
  · exact node_64_43
  · exact node_64_44
  · exact node_64_45
  · exact node_64_46
  · exact node_64_47
  · exact node_64_48
  · exact node_64_49
  · exact node_64_50
  · exact node_64_51
  · exact node_64_52
  · exact node_64_53
  · exact node_64_54
  · exact node_64_55
  · exact node_64_56

private theorem case_m17 (w : ℕ) (hl : 32 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 68) w W := by
  rcases (by omega : w = 33 ∨ w = 34 ∨ w = 35 ∨ w = 36 ∨ w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_68_33
  · exact node_68_34
  · exact node_68_35
  · exact node_68_36
  · exact node_68_37
  · exact node_68_38
  · exact node_68_39
  · exact node_68_40
  · exact node_68_41
  · exact node_68_42
  · exact node_68_43
  · exact node_68_44
  · exact node_68_45
  · exact node_68_46
  · exact node_68_47
  · exact node_68_48
  · exact node_68_49
  · exact node_68_50
  · exact node_68_51
  · exact node_68_52
  · exact node_68_53
  · exact node_68_54
  · exact node_68_55
  · exact node_68_56

private theorem case_m18 (w : ℕ) (hl : 36 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 72) w W := by
  rcases (by omega : w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_72_37
  · exact node_72_38
  · exact node_72_39
  · exact node_72_40
  · exact node_72_41
  · exact node_72_42
  · exact node_72_43
  · exact node_72_44
  · exact node_72_45
  · exact node_72_46
  · exact node_72_47
  · exact node_72_48
  · exact node_72_49
  · exact node_72_50
  · exact node_72_51
  · exact node_72_52
  · exact node_72_53
  · exact node_72_54
  · exact node_72_55
  · exact node_72_56

private theorem case_m19 (w : ℕ) (hl : 36 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 76) w W := by
  rcases (by omega : w = 37 ∨ w = 38 ∨ w = 39 ∨ w = 40 ∨ w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_76_37
  · exact node_76_38
  · exact node_76_39
  · exact node_76_40
  · exact node_76_41
  · exact node_76_42
  · exact node_76_43
  · exact node_76_44
  · exact node_76_45
  · exact node_76_46
  · exact node_76_47
  · exact node_76_48
  · exact node_76_49
  · exact node_76_50
  · exact node_76_51
  · exact node_76_52
  · exact node_76_53
  · exact node_76_54
  · exact node_76_55
  · exact node_76_56

private theorem case_m20 (w : ℕ) (hl : 40 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 80) w W := by
  rcases (by omega : w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_80_41
  · exact node_80_42
  · exact node_80_43
  · exact node_80_44
  · exact node_80_45
  · exact node_80_46
  · exact node_80_47
  · exact node_80_48
  · exact node_80_49
  · exact node_80_50
  · exact node_80_51
  · exact node_80_52
  · exact node_80_53
  · exact node_80_54
  · exact node_80_55
  · exact node_80_56

private theorem case_m21 (w : ℕ) (hl : 40 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 84) w W := by
  rcases (by omega : w = 41 ∨ w = 42 ∨ w = 43 ∨ w = 44 ∨ w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_84_41
  · exact node_84_42
  · exact node_84_43
  · exact node_84_44
  · exact node_84_45
  · exact node_84_46
  · exact node_84_47
  · exact node_84_48
  · exact node_84_49
  · exact node_84_50
  · exact node_84_51
  · exact node_84_52
  · exact node_84_53
  · exact node_84_54
  · exact node_84_55
  · exact node_84_56

private theorem case_m22 (w : ℕ) (hl : 44 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 88) w W := by
  rcases (by omega : w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_88_45
  · exact node_88_46
  · exact node_88_47
  · exact node_88_48
  · exact node_88_49
  · exact node_88_50
  · exact node_88_51
  · exact node_88_52
  · exact node_88_53
  · exact node_88_54
  · exact node_88_55
  · exact node_88_56

private theorem case_m23 (w : ℕ) (hl : 44 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 92) w W := by
  rcases (by omega : w = 45 ∨ w = 46 ∨ w = 47 ∨ w = 48 ∨ w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_92_45
  · exact node_92_46
  · exact node_92_47
  · exact node_92_48
  · exact node_92_49
  · exact node_92_50
  · exact node_92_51
  · exact node_92_52
  · exact node_92_53
  · exact node_92_54
  · exact node_92_55
  · exact node_92_56

private theorem case_m24 (w : ℕ) (hl : 48 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 96) w W := by
  rcases (by omega : w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_96_49
  · exact node_96_50
  · exact node_96_51
  · exact node_96_52
  · exact node_96_53
  · exact node_96_54
  · exact node_96_55
  · exact node_96_56

private theorem case_m25 (w : ℕ) (hl : 48 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 100) w W := by
  rcases (by omega : w = 49 ∨ w = 50 ∨ w = 51 ∨ w = 52 ∨ w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact node_100_49
  · exact node_100_50
  · exact node_100_51
  · exact node_100_52
  · exact node_100_53
  · exact node_100_54
  · exact node_100_55
  · exact node_100_56

private theorem case_m26 (w : ℕ) (hl : 52 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 104) w W := by
  rcases (by omega : w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl
  · exact node_104_53
  · exact node_104_54
  · exact node_104_55
  · exact node_104_56

private theorem case_m27 (w : ℕ) (hl : 52 < w) (hu : w ≤ 56) :
    ∃ W, IsWeighingMatrix (n := 108) w W := by
  rcases (by omega : w = 53 ∨ w = 54 ∨ w = 55 ∨ w = 56) with rfl | rfl | rfl | rfl
  · exact node_108_53
  · exact node_108_54
  · exact node_108_55
  · exact node_108_56

end H1Proof

theorem OMA.solution : OMA.R_WeighingMatrix_weighing_matrix_conjecture_R2.H1 := by
  intro m w hm h56 hlow hhigh
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨ m = 27) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact H1Proof.case_m1 w (by omega) (by omega)
  · exact H1Proof.case_m2 w (by omega) (by omega)
  · exact H1Proof.case_m3 w (by omega) (by omega)
  · exact H1Proof.case_m4 w (by omega) (by omega)
  · exact H1Proof.case_m5 w (by omega) (by omega)
  · exact H1Proof.case_m6 w (by omega) (by omega)
  · exact H1Proof.case_m7 w (by omega) (by omega)
  · exact H1Proof.case_m8 w (by omega) (by omega)
  · exact H1Proof.case_m9 w (by omega) (by omega)
  · exact H1Proof.case_m10 w (by omega) (by omega)
  · exact H1Proof.case_m11 w (by omega) (by omega)
  · exact H1Proof.case_m12 w (by omega) (by omega)
  · exact H1Proof.case_m13 w (by omega) (by omega)
  · exact H1Proof.case_m14 w (by omega) (by omega)
  · exact H1Proof.case_m15 w (by omega) (by omega)
  · exact H1Proof.case_m16 w (by omega) (by omega)
  · exact H1Proof.case_m17 w (by omega) (by omega)
  · exact H1Proof.case_m18 w (by omega) (by omega)
  · exact H1Proof.case_m19 w (by omega) (by omega)
  · exact H1Proof.case_m20 w (by omega) (by omega)
  · exact H1Proof.case_m21 w (by omega) (by omega)
  · exact H1Proof.case_m22 w (by omega) (by omega)
  · exact H1Proof.case_m23 w (by omega) (by omega)
  · exact H1Proof.case_m24 w (by omega) (by omega)
  · exact H1Proof.case_m25 w (by omega) (by omega)
  · exact H1Proof.case_m26 w (by omega) (by omega)
  · exact H1Proof.case_m27 w (by omega) (by omega)
