import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

private def natDist (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

private lemma coe_natDist (a b : ℕ) :
    |((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)| = (natDist a b : ℤ) := by
  unfold natDist
  split_ifs with h
  · rw [abs_of_nonpos (by omega)]; omega
  · rw [abs_of_nonneg (by omega)]; omega

private def sigmaOf (n : ℕ) [NeZero n] (tbl : List ℕ) (i : Fin n) : Fin n :=
  ⟨tbl.getD i.val 0 % n, Nat.mod_lt _ (NeZero.pos n)⟩

private def sumZipDist (xs ys : List ℕ) : ℕ :=
  match xs, ys with
  | x :: xs', y :: ys' => natDist x y + sumZipDist xs' ys'
  | _, _ => 0

private lemma sumZipDist_eq_sum (n t : ℕ) (tbl : List ℕ) (hlen : tbl.length = n)
    (hbound : ∀ i : Fin n, tbl[i.val]'(by omega) < n) (ht : t < n) :
    sumZipDist tbl (tbl.drop t ++ tbl.take t) =
      ∑ x : Fin n, natDist (tbl.getD x.val 0 % n) (tbl.getD ((x.val + t) % n) 0 % n) := by
  have hrot_len : (tbl.drop t ++ tbl.take t).length = n := by
    simp [hlen]; omega
  have hzip : ∀ (l₁ l₂ : List ℕ) (hl : l₁.length = l₂.length),
      sumZipDist l₁ l₂ = ∑ i : Fin l₁.length, natDist l₁[i.val] (l₂[i.val]'(hl ▸ i.isLt)) := by
    intro l₁ l₂ hl
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => simp [sumZipDist]
      | cons _ _ => simp at hl
    | cons a as ih =>
      cases l₂ with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.length_cons] at hl
        have hlen' : as.length = bs.length := Nat.succ.inj hl
        simp only [sumZipDist, List.length_cons, Fin.sum_univ_succ]
        congr 1
        exact ih bs hlen'
  rw [hzip tbl (tbl.drop t ++ tbl.take t) (hlen.trans hrot_len.symm)]
  have hcast : ∀ (f : Fin tbl.length → ℕ) (g : Fin n → ℕ),
      (∀ i : Fin n, f ⟨i.val, by omega⟩ = g i) →
      (∑ i : Fin tbl.length, f i) = ∑ i : Fin n, g i := by
    intro f g hfg
    subst hlen
    exact Finset.sum_congr rfl fun i _ => hfg i
  apply hcast
  intro i
  have hi_lt : i.val < tbl.length := by omega
  have h1 : tbl[i.val] = tbl.getD i.val 0 % n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
    exact (Nat.mod_eq_of_lt (hbound i)).symm
  have hmod_lt : (i.val + t) % n < tbl.length := by
    rw [hlen]; exact Nat.mod_lt _ (by omega)
  have h2 : (tbl.drop t ++ tbl.take t)[i.val]'(by omega) = tbl.getD ((i.val + t) % n) 0 % n := by
    have hget : (tbl.drop t ++ tbl.take t)[i.val]'(by omega) = tbl[(i.val + t) % n]'hmod_lt := by
      by_cases hsum : i.val + t < n
      · have hlt_drop : i.val < (tbl.drop t).length := by simp [hlen]; omega
        rw [List.getElem_append_left hlt_drop, List.getElem_drop]
        have hmod : (i.val + t) % n = i.val + t := Nat.mod_eq_of_lt hsum
        congr 1
        omega
      · have hdrop_len : (tbl.drop t).length = n - t := by simp [hlen]
        have hge_drop : (tbl.drop t).length ≤ i.val := by omega
        rw [List.getElem_append_right hge_drop, List.getElem_take]
        have hmod : (i.val + t) % n = i.val + t - n := by
          rw [Nat.mod_eq_sub_mod (by omega)]
          exact Nat.mod_eq_of_lt (by omega)
        have hidx : i.val - (tbl.drop t).length = (i.val + t) % n := by
          rw [hdrop_len, hmod]
          omega
        simp only [hidx]
    rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hmod_lt]
    exact (Nat.mod_eq_of_lt (hbound ⟨(i.val + t) % n, by omega⟩)).symm
  rw [h1, h2]

private def checkPerm (n : ℕ) (tbl : List ℕ) : Bool :=
  tbl.length == n &&
  tbl.all (fun v => v < n) &&
  (List.range n).all (fun y => tbl.elem y)

private def checkShifts (n : ℕ) (tbl : List ℕ) : Bool :=
  let k := (n - 1) * (n + 2) / 3
  (List.range (n / 2)).all fun idx =>
    let t := idx + 1
    let s := sumZipDist tbl (tbl.drop t ++ tbl.take t)
    s == k || s == k + 2

private def checkNP (n : ℕ) (tbl : List ℕ) : Bool :=
  checkPerm n tbl && checkShifts n tbl

private lemma from_cert (n : ℕ) (tbl : List ℕ) (hn : n % 3 = 1) (hn4 : 4 ≤ n)
    (hchk : checkNP n tbl = true) :
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : checkPerm n tbl = true ∧ checkShifts n tbl = true := by
    simpa [checkNP, Bool.and_eq_true] using hchk
  have h2 : (tbl.length == n && tbl.all (fun v => v < n)) = true ∧
      ((List.range n).all fun y => tbl.elem y) = true := by
    simpa [checkPerm, Bool.and_eq_true] using h1.1
  have h2a : (tbl.length == n) = true ∧ (tbl.all (fun v => v < n)) = true := by
    simpa [Bool.and_eq_true] using h2.1
  have hlen : tbl.length = n := beq_iff_eq.mp h2a.1
  have hbound : ∀ i : Fin n, tbl[i.val]'(by omega) < n := by
    intro i
    have hmem : tbl[i.val]'(by omega) ∈ tbl := List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp h2a.2 _ hmem)
  have hsurj : Function.Surjective (sigmaOf n tbl) := by
    intro y
    have hy : y.val ∈ List.range n := List.mem_range.mpr y.isLt
    have helem : tbl.elem y.val = true := List.all_eq_true.mp h2.2 y.val hy
    have hmem : y.val ∈ tbl := List.elem_iff.mp helem
    obtain ⟨x, hxlt, hxeq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨⟨x, by omega⟩, Fin.ext ?_⟩
    simp only [sigmaOf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hxlt]
    simp only [Option.getD_some, hxeq]
    exact Nat.mod_eq_of_lt y.isLt
  have hbij : Function.Bijective (sigmaOf n tbl) :=
    ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  apply OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.cyclic_half hn (sigmaOf n tbl) hbij
  intro t ht0 ht2
  have hidx_lt : t.val - 1 < n / 2 := by omega
  have hidx_eq : t.val - 1 + 1 = t.val := by omega
  have hshift := List.all_eq_true.mp h1.2 (t.val - 1) (List.mem_range.mpr hidx_lt)
  dsimp only at hshift
  rw [hidx_eq] at hshift
  have hsum_eq :
      ∑ x : Fin n, |((sigmaOf n tbl x : ℕ) : ℤ) - ((sigmaOf n tbl (x + t) : ℕ) : ℤ)| =
        (sumZipDist tbl (tbl.drop t.val ++ tbl.take t.val) : ℤ) := by
    simp_rw [coe_natDist]
    have hnat :
        (∑ x : Fin n, natDist (sigmaOf n tbl x : ℕ) (sigmaOf n tbl (x + t) : ℕ)) =
          sumZipDist tbl (tbl.drop t.val ++ tbl.take t.val) := by
      rw [sumZipDist_eq_sum n t.val tbl hlen hbound t.isLt]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [sigmaOf, Fin.val_add]
    rw [← hnat, Nat.cast_sum]
  have hk_cast : (((n - 1) * (n + 2) / 3 : ℕ) : ℤ) = ((n : ℤ) - 1) * (n + 2) / 3 := by
    have h1n : 1 ≤ n := by omega
    rw [Int.natCast_ediv]
    push_cast [Nat.cast_sub h1n]
    rfl
  rw [hsum_eq]
  rcases Bool.or_eq_true_iff.mp hshift with h | h
  · left
    have heq := beq_iff_eq.mp h
    rw [heq, hk_cast]
  · right
    have heq := beq_iff_eq.mp h
    rw [heq, Nat.cast_add, hk_cast]
    rfl

private lemma case_one :
    ∃ L : Fin 1 → Fin 1 → Fin 1, IsLatin L ∧ imbalance L = (4 * (1 : ℕ) * (1 - 1) / 9 : ℚ) := by
  refine ⟨fun _ _ => 0, ⟨?_, ?_⟩, ?_⟩
  · intro r
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · intro c
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  · simp [imbalance]

theorem OMA.solution : OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R1.H1 := by
  intro n hn h58
  rcases (by omega : n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 10 ∨ n = 13 ∨ n = 16 ∨ n = 19 ∨ n = 22 ∨ n = 25 ∨ n = 28 ∨ n = 31 ∨ n = 34 ∨ n = 37 ∨ n = 40 ∨ n = 43 ∨ n = 46 ∨ n = 49 ∨ n = 52 ∨ n = 55 ∨ n = 58) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_one
  · exact from_cert 4 [2, 0, 1, 3] (by decide) (by decide) (by decide)
  · exact from_cert 7 [5, 6, 1, 4, 2, 3, 0] (by decide) (by decide) (by decide)
  · exact from_cert 10 [4, 6, 3, 8, 9, 0, 2, 5, 1, 7] (by decide) (by decide) (by decide)
  · exact from_cert 13 [0, 11, 12, 5, 9, 2, 10, 6, 8, 4, 3, 7, 1] (by decide) (by decide) (by decide)
  · exact from_cert 16 [6, 11, 5, 0, 8, 2, 7, 12, 15, 4, 14, 13, 9, 1, 3, 10] (by decide) (by decide) (by decide)
  · exact from_cert 19 [13, 17, 15, 5, 11, 7, 10, 16, 4, 9, 2, 18, 8, 6, 3, 12, 0, 1, 14] (by decide) (by decide) (by decide)
  · exact from_cert 22 [12, 20, 18, 15, 5, 2, 6, 16, 4, 0, 11, 17, 1, 21, 3, 13, 19, 9, 14, 10, 7, 8] (by decide) (by decide) (by decide)
  · exact from_cert 25 [23, 20, 1, 19, 10, 2, 15, 14, 21, 6, 22, 5, 7, 3, 0, 12, 16, 11, 9, 4, 18, 17, 24, 8, 13] (by decide) (by decide) (by decide)
  · exact from_cert 28 [14, 9, 8, 24, 20, 19, 25, 4, 18, 16, 13, 10, 15, 27, 2, 17, 1, 5, 0, 21, 22, 6, 3, 23, 12, 26, 11, 7] (by decide) (by decide) (by decide)
  · exact from_cert 31 [5, 0, 17, 6, 7, 18, 10, 24, 14, 23, 12, 8, 30, 26, 13, 28, 15, 1, 20, 29, 19, 9, 3, 11, 25, 2, 21, 22, 27, 16, 4] (by decide) (by decide) (by decide)
  · exact from_cert 34 [30, 1, 23, 17, 10, 21, 14, 13, 6, 8, 25, 0, 16, 22, 11, 3, 9, 27, 19, 28, 12, 18, 26, 31, 32, 7, 5, 4, 29, 2, 20, 33, 24, 15] (by decide) (by decide) (by decide)
  · exact from_cert 37 [14, 13, 27, 31, 15, 25, 7, 35, 30, 16, 22, 28, 32, 11, 0, 23, 6, 9, 36, 29, 21, 33, 2, 18, 17, 24, 19, 12, 4, 5, 26, 1, 34, 3, 10, 8, 20] (by decide) (by decide) (by decide)
  · exact from_cert 40 [31, 22, 24, 1, 18, 32, 23, 30, 21, 7, 37, 8, 25, 13, 6, 17, 9, 12, 2, 0, 36, 39, 29, 10, 34, 5, 27, 15, 11, 26, 33, 4, 3, 35, 20, 14, 16, 28, 19, 38] (by decide) (by decide) (by decide)
  · exact from_cert 43 [33, 19, 36, 18, 0, 16, 34, 3, 7, 41, 5, 14, 10, 42, 26, 15, 17, 13, 1, 4, 35, 20, 31, 28, 21, 38, 23, 8, 2, 11, 29, 39, 9, 24, 6, 40, 30, 37, 27, 25, 32, 22, 12] (by decide) (by decide) (by decide)
  · exact from_cert 46 [10, 7, 39, 45, 4, 32, 31, 37, 34, 30, 0, 40, 43, 27, 9, 11, 3, 20, 2, 44, 23, 26, 15, 1, 19, 24, 21, 41, 38, 8, 25, 42, 18, 16, 5, 22, 6, 17, 36, 13, 35, 12, 33, 28, 14, 29] (by decide) (by decide) (by decide)
  · exact from_cert 49 [0, 17, 12, 15, 41, 14, 43, 48, 32, 33, 45, 13, 28, 35, 44, 19, 20, 22, 25, 16, 5, 39, 23, 29, 37, 26, 7, 34, 3, 46, 1, 11, 42, 27, 47, 2, 18, 24, 9, 4, 31, 38, 8, 21, 10, 30, 40, 36, 6] (by decide) (by decide) (by decide)
  · exact from_cert 52 [49, 15, 25, 21, 26, 43, 50, 5, 37, 44, 34, 42, 47, 38, 7, 20, 51, 23, 8, 3, 33, 12, 41, 11, 22, 39, 30, 4, 27, 31, 29, 19, 36, 2, 32, 17, 18, 9, 0, 48, 46, 35, 28, 24, 10, 6, 14, 40, 1, 45, 16, 13] (by decide) (by decide) (by decide)
  · exact from_cert 55 [4, 46, 20, 29, 33, 47, 34, 37, 54, 6, 52, 53, 5, 3, 10, 23, 39, 51, 7, 43, 16, 49, 45, 13, 17, 38, 31, 40, 28, 44, 22, 8, 25, 24, 21, 42, 36, 50, 1, 26, 9, 27, 41, 2, 48, 18, 11, 19, 35, 30, 14, 0, 32, 15, 12] (by decide) (by decide) (by decide)
  · exact from_cert 58 [57, 53, 56, 50, 28, 25, 26, 31, 9, 8, 21, 30, 37, 14, 55, 17, 46, 0, 40, 4, 27, 7, 11, 49, 20, 29, 47, 1, 19, 12, 22, 45, 15, 51, 52, 23, 5, 42, 24, 10, 54, 36, 16, 39, 33, 6, 18, 38, 44, 35, 3, 2, 41, 48, 34, 13, 43, 32] (by decide) (by decide) (by decide)
