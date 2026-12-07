import OMAReductions.R_oeis_a335315_R1

namespace OMA.Proof_oeis_a335315_R1_H1

open OMA.S_oeis_a335315
open OMA.R_oeis_a335315_R1

private def dsum (n : ℕ) : ℕ :=
  if n < 10 then n
  else if n < 100 then n / 10 + n % 10
  else n / 100 + (n / 10) % 10 + n % 10

private def p10 (n : ℕ) : ℕ :=
  if n < 10 then 10
  else if n < 100 then 100
  else 1000

private lemma digits_lt10 {n : ℕ} (h0 : 0 < n) (h1 : n < 10) :
    Nat.digits 10 n = [n] := by
  rw [Nat.digits_def' (by omega) h0]
  have hd : n / 10 = 0 := Nat.div_eq_of_lt h1
  have hm : n % 10 = n := Nat.mod_eq_of_lt h1
  rw [hd, hm, Nat.digits_zero]

private lemma digits_lt100 {n : ℕ} (h0 : 10 ≤ n) (h1 : n < 100) :
    Nat.digits 10 n = [n % 10, n / 10] := by
  rw [Nat.digits_def' (by omega) (by omega)]
  have h0' : 0 < n / 10 := Nat.div_pos h0 (by omega)
  have h1' : n / 10 < 10 := Nat.div_lt_of_lt_mul (by omega)
  rw [digits_lt10 h0' h1']

private lemma digits_lt1000 {n : ℕ} (h0 : 100 ≤ n) (h1 : n < 1000) :
    Nat.digits 10 n = [n % 10, (n / 10) % 10, n / 100] := by
  rw [Nat.digits_def' (by omega) (by omega)]
  have h0' : 10 ≤ n / 10 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h1' : n / 10 < 100 := Nat.div_lt_of_lt_mul (by omega)
  rw [digits_lt100 h0' h1', Nat.div_div_eq_div_mul]

private lemma dsum_eq {n : ℕ} (h0 : 0 < n) (h1 : n < 1000) :
    dsum n = digitSum n := by
  unfold dsum digitSum
  split_ifs with c1 c2
  · rw [digits_lt10 h0 c1]; simp
  · rw [digits_lt100 (by omega) c2]; simp; omega
  · rw [digits_lt1000 (by omega) h1]; simp; omega

private lemma p10_eq {n : ℕ} (h0 : 0 < n) (h1 : n < 1000) :
    p10 n = 10 ^ (Nat.digits 10 n).length := by
  unfold p10
  split_ifs with c1 c2
  · rw [digits_lt10 h0 c1]; norm_num
  · rw [digits_lt100 (by omega) c2]; norm_num
  · rw [digits_lt1000 (by omega) h1]; norm_num

private lemma cat_eq {x m : ℕ} (hm0 : 0 < m) (hm1 : m < 1000) :
    x * p10 m + m = cat x m := by
  unfold cat
  rw [p10_eq hm0 hm1]

private def allLt (x : ℕ) (L : List ℕ) : ℕ → Bool
  | 0 => true
  | m + 1 =>
    (m == 0 || !((x * p10 m + m) % (dsum x + dsum m) == 0) || L.contains m) &&
      allLt x L m

private lemma allLt_spec {x : ℕ} {L : List ℕ} :
    ∀ {n m : ℕ}, allLt x L n = true → m < n →
      m = 0 ∨ ((x * p10 m + m) % (dsum x + dsum m) == 0) = false ∨ L.contains m = true
  | 0, _, _, hm => by omega
  | n + 1, m, h, hm => by
    simp only [allLt, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | rfl
    · exact allLt_spec h.2 hm'
    · exact or_assoc.mp h.1

private def checkStep (L : List ℕ) (v : ℕ) : Bool :=
  0 < v && v < 1000 && !L.contains v &&
    (let x := L.getLastD 0
     (x * p10 v + v) % (dsum x + dsum v) == 0 && allLt x L v)

private lemma checkStep_spec {L : List ℕ} {v : ℕ}
    (hx0 : 0 < L.getLastD 0) (hx1 : L.getLastD 0 < 1000)
    (h : checkStep L v = true) :
    next L = v ∧ 0 < v ∧ v < 1000 := by
  unfold checkStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at h
  rcases h with ⟨⟨⟨hv0, hv1⟩, hvL⟩, ⟨hdiv, hmin⟩⟩
  have hLmem : v ∉ L := by
    intro hm
    have : L.contains v = true := List.contains_iff_mem.mpr hm
    simp_all
  have hdvd : (digitSum (L.getLastD 0) + digitSum v) ∣ cat (L.getLastD 0) v := by
    rw [← dsum_eq hx0 hx1, ← dsum_eq hv0 hv1, ← cat_eq hv0 hv1]
    exact Nat.dvd_of_mod_eq_zero hdiv
  let S : Set ℕ :=
    {m : ℕ | 0 < m ∧ m ∉ L ∧ (digitSum (L.getLastD 0) + digitSum m) ∣ cat (L.getLastD 0) m}
  have hvS : v ∈ S := ⟨hv0, hLmem, hdvd⟩
  have hle : sInf S ≤ v := Nat.sInf_le hvS
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨v, hvS⟩
  have hge : v ≤ sInf S := by
    by_contra hlt
    have hlt' : sInf S < v := by omega
    have hm1 : sInf S < 1000 := lt_trans hlt' hv1
    rcases hmem with ⟨hm0, hmL, hmdvd⟩
    rcases allLt_spec hmin hlt' with hz | hndiv | hcon
    · omega
    · rw [← dsum_eq hx0 hx1, ← dsum_eq hm0 hm1, ← cat_eq hm0 hm1] at hmdvd
      have hmod := Nat.mod_eq_zero_of_dvd hmdvd
      rw [hmod] at hndiv
      simp at hndiv
    · exact hmL (List.contains_iff_mem.mp hcon)
  refine ⟨?_, hv0, hv1⟩
  change sInf S = v
  omega

private def checkPrefix (acc : List ℕ) : List ℕ → Bool
  | [] => true
  | v :: vs => checkStep acc v && checkPrefix (acc ++ [v]) vs

private lemma checkPrefix_append (acc xs ys : List ℕ) :
    checkPrefix acc (xs ++ ys) = (checkPrefix acc xs && checkPrefix (acc ++ xs) ys) := by
  induction xs generalizing acc with
  | nil => simp [checkPrefix]
  | cons x xs ih =>
    simp [checkPrefix, ih, List.append_assoc, Bool.and_assoc]

private lemma checkPrefix_terms :
    ∀ (vs : List ℕ) (k : ℕ) (acc : List ℕ),
      terms k = acc →
      (∀ z ∈ acc, 0 < z ∧ z < 1000) →
      checkPrefix acc vs = true →
      terms (k + vs.length) = acc ++ vs
  | [], k, acc, hacc, _, _ => by
      simp [hacc]
  | v :: vs, k, acc, hacc, hbound, hchk => by
      simp only [checkPrefix, Bool.and_eq_true] at hchk
      rcases hchk with ⟨hstep, hrest⟩
      have hne : acc ≠ [] := by
        intro hemp
        have hl := terms_length k
        rw [hacc, hemp] at hl
        simp at hl
      have hlast_mem : acc.getLastD 0 ∈ acc := by
        rw [List.getLastD_eq_getLast?]
        cases hq : acc.getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.mp hq) hne
        | some z =>
          change z ∈ acc
          exact List.mem_of_getLast? hq
      have ⟨hx0, hx1⟩ := hbound (acc.getLastD 0) hlast_mem
      have ⟨hnext, hv0, hv1⟩ := checkStep_spec hx0 hx1 hstep
      have hterms1 : terms (k + 1) = acc ++ [v] := by
        rw [terms_succ, hacc, hnext]
      have hbound1 : ∀ z ∈ acc ++ [v], 0 < z ∧ z < 1000 := by
        intro z hz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hbound z hz
        · exact ⟨hv0, hv1⟩
      have ih := checkPrefix_terms vs (k + 1) (acc ++ [v]) hterms1 hbound1 hrest
      have hlen : k + (v :: vs).length = (k + 1) + vs.length := by
        simp; omega
      rw [hlen, ih, List.append_assoc]
      rfl

private def c1 : List ℕ := [2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45]
private def c2 : List ℕ := [50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58]
private def c3 : List ℕ := [59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93]
private def c4 : List ℕ := [69, 51, 87, 102, 78, 57, 114, 111, 104, 94, 77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73, 134, 136, 89, 91]

private def p1 : List ℕ := [1, 2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45]
private def p2 : List ℕ := [1, 2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58]
private def p3 : List ℕ := [1, 2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93]
private def vals : List ℕ := [1, 2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93, 69, 51, 87, 102, 78, 57, 114, 111, 104, 94, 77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73, 134, 136, 89, 91]
private def valsTail : List ℕ := [2, 4, 5, 10, 8, 20, 7, 11, 16, 30, 6, 3, 12, 15, 21, 19, 26, 18, 36, 40, 14, 13, 23, 22, 32, 31, 41, 48, 24, 45, 50, 44, 25, 34, 35, 28, 56, 52, 38, 42, 60, 62, 9, 54, 39, 27, 55, 65, 17, 29, 70, 33, 66, 47, 46, 80, 64, 43, 68, 58, 59, 67, 75, 81, 72, 90, 82, 74, 79, 92, 53, 76, 95, 85, 86, 84, 63, 99, 117, 100, 71, 110, 61, 37, 49, 88, 83, 97, 96, 93, 69, 51, 87, 102, 78, 57, 114, 111, 104, 94, 77, 112, 98, 118, 116, 115, 101, 106, 120, 105, 128, 73, 134, 136, 89, 91]

private lemma h_p1 : [1] ++ c1 = p1 := rfl
private lemma h_p2 : p1 ++ c2 = p2 := rfl
private lemma h_p3 : p2 ++ c3 = p3 := rfl
private lemma h_tail : c1 ++ c2 ++ c3 ++ c4 = valsTail := rfl
private lemma h_vals : [1] ++ valsTail = vals := rfl

private lemma chk1 : checkPrefix [1] c1 = true := by decide
private lemma chk2 : checkPrefix p1 c2 = true := by decide
private lemma chk3 : checkPrefix p2 c3 = true := by decide
private lemma chk4 : checkPrefix p3 c4 = true := by decide

private lemma checkPrefix_vals : checkPrefix [1] valsTail = true := by
  rw [← h_tail]
  rw [checkPrefix_append, checkPrefix_append, checkPrefix_append]
  simp only [← List.append_assoc, h_p1, h_p2, h_p3, chk1, chk2, chk3, chk4, Bool.and_self]

private lemma vals_cover_100 :
    (List.range 101).all (fun m => m == 0 || vals.contains m) = true := by
  decide

private lemma terms_116_eq_vals : terms 116 = vals := by
  have h := checkPrefix_terms valsTail 0 [1] rfl
    (by intro z hz; simp at hz; omega) checkPrefix_vals
  have hlen : valsTail.length = 116 := rfl
  rw [hlen, h_vals] at h
  exact h

end OMA.Proof_oeis_a335315_R1_H1

theorem OMA.solution : OMA.R_oeis_a335315_R1.H1 := by
  intro m hm1 hm100
  have hcov := OMA.Proof_oeis_a335315_R1_H1.vals_cover_100
  rw [List.all_eq_true] at hcov
  have hmem_range : m ∈ List.range 101 := List.mem_range.mpr (by omega)
  have hchk := hcov m hmem_range
  simp only [Bool.or_eq_true, beq_iff_eq] at hchk
  have hcon : OMA.Proof_oeis_a335315_R1_H1.vals.contains m = true := by
    rcases hchk with hz | hcon
    · omega
    · exact hcon
  have hmem_vals : m ∈ OMA.Proof_oeis_a335315_R1_H1.vals :=
    List.contains_iff_mem.mp hcon
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem_vals
  have hi_len : i < 117 := hi
  refine ⟨i + 1, by omega, ?_⟩
  rw [OMA.R_oeis_a335315_R1.a_eq (i + 1) 116 (by omega) (by omega)]
  rw [OMA.Proof_oeis_a335315_R1_H1.terms_116_eq_vals]
  have hsub : (i + 1) - 1 = i := by omega
  rw [hsub, List.getD_eq_getElem _ _ hi, heq]
