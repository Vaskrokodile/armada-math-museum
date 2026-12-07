import OMAStatements.S_mse_2494916
import Mathlib

namespace Mse2494916Proof

open OMA.S_mse_2494916

private abbrev T5 := Fin 5 × Fin 5 × Fin 5 × Fin 5 × Fin 5
private abbrev Swaps := List (Fin 5 × Fin 5)

private def ofSwaps : Swaps → P
  | [] => 1
  | (i, j) :: l => Equiv.swap i j * ofSwaps l

private def applySwaps (l : Swaps) (x : Fin 5) : Fin 5 :=
  match l with
  | [] => x
  | (i, j) :: l => Equiv.swap i j (applySwaps l x)

private lemma ofSwaps_append (l₁ l₂ : Swaps) :
    ofSwaps (l₁ ++ l₂) = ofSwaps l₁ * ofSwaps l₂ := by
  induction l₁ with
  | nil => simp [ofSwaps]
  | cons q l₁ ih =>
    rcases q with ⟨a, b⟩
    simp [ofSwaps, ih, mul_assoc]

private lemma ofSwaps_apply (l : Swaps) (x : Fin 5) :
    (ofSwaps l) x = applySwaps l x := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i, j⟩
    simp [ofSwaps, applySwaps, Equiv.Perm.mul_apply, ih]

private lemma ofSwaps_inv (l : Swaps) :
    (ofSwaps l)⁻¹ = ofSwaps l.reverse := by
  induction l with
  | nil => simp [ofSwaps]
  | cons p l ih =>
    rcases p with ⟨i, j⟩
    simp only [ofSwaps, mul_inv_rev, ih, List.reverse_cons, ofSwaps_append, Equiv.swap_inv]
    rfl

private lemma sign_ofSwaps_aux (l : Swaps) (hl : ∀ p ∈ l, p.1 ≠ p.2) :
    Equiv.Perm.sign (ofSwaps l) = if l.length % 2 = 0 then 1 else -1 := by
  induction l with
  | nil => simp [ofSwaps]
  | cons p l ih =>
    rcases p with ⟨i, j⟩
    have hne : i ≠ j := hl (i, j) (List.mem_cons_self ..)
    have hl2 : ∀ q ∈ l, q.1 ≠ q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have ih2 := ih hl2
    simp only [ofSwaps, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hne, ih2, List.length_cons]
    by_cases hmod : l.length % 2 = 0
    · have h1 : (l.length + 1) % 2 ≠ 0 := by omega
      simp [hmod, h1]
    · have h1 : (l.length + 1) % 2 = 0 := by omega
      simp [hmod, h1]

private lemma sign_ofSwaps_even (l : Swaps)
    (hl : ∀ p ∈ l, p.1 ≠ p.2) (he : l.length % 2 = 0) :
    Equiv.Perm.sign (ofSwaps l) = 1 := by
  rw [sign_ofSwaps_aux l hl, if_pos he]

private lemma sign_eq_signAux (f : P) : Equiv.Perm.sign f = Equiv.Perm.signAux f := by
  refine f.swap_induction_on ?_ ?_
  · simp [Equiv.Perm.signAux_one]
  · intro g i j hne ih
    rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, Equiv.Perm.sign_swap hne,
      Equiv.Perm.signAux_swap hne, ih]

private def prodSign : List Bool → ℤˣ
  | [] => 1
  | true :: l => -prodSign l
  | false :: l => prodSign l

private lemma list_prod_eq_prodSign (l : List Bool) :
    (l.map (fun b => if b then (-1 : ℤˣ) else 1)).prod = prodSign l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [prodSign, ih]

private lemma prodSign_eq_one_iff (l : List Bool) :
    prodSign l = 1 ↔ (l.count true) % 2 = 0 := by
  induction l with
  | nil => simp [prodSign]
  | cons b l ih =>
    cases b
    · simp [prodSign, ih, List.count_cons]
    · simp only [prodSign, List.count_cons, beq_self_eq_true, ↓reduceIte]
      constructor
      · intro h
        have hn : prodSign l = -1 := by
          have := congrArg (fun x : ℤˣ => -x) h
          simpa using this
        have hne : prodSign l ≠ 1 := by rw [hn]; decide
        have hodd : (l.count true) % 2 ≠ 0 := mt ih.mpr hne
        omega
      · intro h
        have hev : (l.count true) % 2 ≠ 0 := by omega
        have hne : prodSign l ≠ 1 := mt ih.mp hev
        rcases Int.units_eq_one_or (prodSign l) with h1 | h1
        · exact absurd h1 hne
        · rw [h1]; decide

private def l10 : List (Σ _ : Fin 5, Fin 5) :=
  [⟨1,0⟩, ⟨2,0⟩, ⟨2,1⟩, ⟨3,0⟩, ⟨3,1⟩, ⟨3,2⟩, ⟨4,0⟩, ⟨4,1⟩, ⟨4,2⟩, ⟨4,3⟩]

private lemma l10_nodup : l10.Nodup := by decide

private lemma finPairsLT_eq_l10 : Equiv.Perm.finPairsLT 5 = l10.toFinset := by decide

private def invBools (t : T5) : List Bool :=
  let (x0, x1, x2, x3, x4) := t
  [ decide (x1 ≤ x0), decide (x2 ≤ x0), decide (x2 ≤ x1),
    decide (x3 ≤ x0), decide (x3 ≤ x1), decide (x3 ≤ x2),
    decide (x4 ≤ x0), decide (x4 ≤ x1), decide (x4 ≤ x2), decide (x4 ≤ x3) ]

private def signBool (t : T5) : Bool :=
  ((invBools t).count true) % 2 == 0

private lemma sign_eq_one_imp_signBool {g : P} (hg : Equiv.Perm.sign g = 1) :
    signBool (g 0, g 1, g 2, g 3, g 4) = true := by
  rw [sign_eq_signAux] at hg
  unfold Equiv.Perm.signAux at hg
  rw [finPairsLT_eq_l10, List.prod_toFinset _ l10_nodup] at hg
  have hmap : l10.map (fun x : Σ _ : Fin 5, Fin 5 => if g x.1 ≤ g x.2 then (-1 : ℤˣ) else 1) =
      (invBools (g 0, g 1, g 2, g 3, g 4)).map (fun b => if b then (-1 : ℤˣ) else 1) := by
    simp [l10, invBools]
  rw [hmap, list_prod_eq_prodSign, prodSign_eq_one_iff] at hg
  simp [signBool, hg]

private def witTable : List (T5 × Swaps × Swaps) := [
  ((0, 1, 2, 3, 4), [(1, 3), (0, 4)], [(1, 3), (0, 4)]),
  ((0, 1, 3, 4, 2), [(3, 2), (2, 4)], [(3, 4), (0, 1)]),
  ((0, 1, 4, 2, 3), [(2, 4), (2, 3)], [(3, 4), (0, 1)]),
  ((0, 2, 1, 4, 3), [(2, 4), (2, 3)], [(2, 1), (1, 3)]),
  ((0, 2, 3, 1, 4), [(2, 4), (2, 3)], [(1, 0), (0, 2)]),
  ((0, 2, 4, 3, 1), [(3, 2), (2, 4)], [(1, 0), (0, 2)]),
  ((0, 3, 1, 2, 4), [(2, 0), (2, 3), (0, 4), (0, 1)], [(3, 2), (2, 0), (0, 4), (0, 1)]),
  ((0, 3, 2, 4, 1), [(2, 0), (2, 3), (0, 4), (0, 1)], [(0, 2), (2, 4), (0, 3), (0, 1)]),
  ((0, 3, 4, 1, 2), [(2, 4), (2, 3)], [(2, 1), (1, 4)]),
  ((0, 4, 1, 3, 2), [(1, 0), (0, 2)], [(3, 2), (2, 4)]),
  ((0, 4, 2, 1, 3), [(3, 2), (2, 4)], [(3, 2), (2, 1), (1, 0), (0, 4)]),
  ((0, 4, 3, 2, 1), [(2, 4), (2, 3)], [(3, 4), (1, 2)]),
  ((1, 0, 2, 4, 3), [(1, 4), (1, 3)], [(1, 0), (0, 3)]),
  ((1, 0, 3, 2, 4), [(1, 0), (0, 2)], [(1, 3), (1, 2)]),
  ((1, 0, 4, 3, 2), [(1, 0), (0, 2)], [(1, 4), (1, 2)]),
  ((1, 2, 0, 3, 4), [(1, 0), (0, 2)], [(3, 4), (1, 2)]),
  ((1, 2, 3, 4, 0), [(3, 1), (1, 4), (1, 0), (0, 2)], [(2, 1), (1, 3)]),
  ((1, 2, 4, 0, 3), [(1, 4), (1, 3), (1, 0), (0, 2)], [(2, 1), (1, 4)]),
  ((1, 3, 0, 4, 2), [(2, 4), (2, 3)], [(1, 2), (2, 0), (1, 3), (0, 4)]),
  ((1, 3, 2, 0, 4), [(1, 4), (1, 3), (1, 0), (0, 2)], [(3, 1), (1, 4)]),
  ((1, 3, 4, 2, 0), [(1, 4), (1, 3), (1, 0), (0, 2)], [(2, 3), (1, 4)]),
  ((1, 4, 0, 2, 3), [(3, 2), (2, 4)], [(2, 1), (2, 0), (1, 4), (0, 3)]),
  ((1, 4, 2, 3, 0), [(3, 1), (1, 4), (1, 0), (0, 2)], [(1, 4), (1, 3)]),
  ((1, 4, 3, 0, 2), [(3, 1), (1, 4), (1, 0), (0, 2)], [(2, 4), (1, 3)]),
  ((2, 0, 1, 3, 4), [(2, 0), (2, 3), (0, 4), (0, 1)], [(0, 4), (0, 1)]),
  ((2, 0, 3, 4, 1), [(1, 0), (0, 2)], [(1, 0), (0, 4), (1, 3), (0, 2)]),
  ((2, 0, 4, 1, 3), [(2, 0), (2, 3), (0, 4), (0, 1)], [(0, 1), (0, 3), (1, 4), (0, 2)]),
  ((2, 1, 0, 4, 3), [(2, 4), (2, 3)], [(2, 0), (0, 3)]),
  ((2, 1, 3, 0, 4), [(1, 0), (0, 2)], [(0, 4), (0, 3), (0, 2), (0, 1)]),
  ((2, 1, 4, 3, 0), [(2, 0), (2, 3), (0, 4), (0, 1)], [(1, 3), (0, 2)]),
  ((2, 3, 0, 1, 4), [(1, 0), (0, 2)], [(0, 3), (0, 1)]),
  ((2, 3, 1, 4, 0), [(1, 0), (0, 2)], [(0, 2), (2, 4), (0, 3), (0, 1)]),
  ((2, 3, 4, 0, 1), [(1, 4), (1, 3)], [(2, 4), (0, 1)]),
  ((2, 4, 0, 3, 1), [(1, 0), (0, 2)], [(0, 4), (0, 1)]),
  ((2, 4, 1, 0, 3), [(1, 0), (0, 2)], [(2, 0), (2, 3), (0, 4), (0, 1)]),
  ((2, 4, 3, 1, 0), [(2, 4), (1, 3)], [(2, 4), (2, 1), (1, 0), (0, 3)]),
  ((3, 0, 1, 4, 2), [(1, 0), (0, 2)], [(2, 4), (1, 3)]),
  ((3, 0, 2, 1, 4), [(1, 0), (0, 2)], [(1, 4), (1, 3)]),
  ((3, 0, 4, 2, 1), [(3, 2), (2, 4)], [(1, 4), (1, 0), (1, 2), (0, 3)]),
  ((3, 1, 0, 2, 4), [(3, 1), (1, 4), (1, 0), (0, 2)], [(2, 3), (1, 4)]),
  ((3, 1, 2, 4, 0), [(2, 0), (2, 3), (0, 4), (0, 1)], [(1, 4), (1, 3), (1, 0), (0, 2)]),
  ((3, 1, 4, 0, 2), [(2, 4), (2, 3)], [(2, 0), (0, 4)]),
  ((3, 2, 0, 4, 1), [(2, 0), (2, 3), (0, 4), (0, 1)], [(1, 0), (0, 2)]),
  ((3, 2, 1, 0, 4), [(1, 0), (0, 2)], [(2, 1), (1, 3)]),
  ((3, 2, 4, 1, 0), [(2, 0), (2, 3), (0, 4), (0, 1)], [(3, 1), (1, 4), (1, 0), (0, 2)]),
  ((3, 4, 0, 1, 2), [(1, 4), (1, 3), (1, 0), (0, 2)], [(1, 4), (1, 2)]),
  ((3, 4, 1, 2, 0), [(1, 4), (1, 3), (1, 0), (0, 2)], [(1, 3), (1, 2)]),
  ((3, 4, 2, 0, 1), [(1, 4), (1, 3)], [(1, 0), (0, 4)]),
  ((4, 0, 1, 2, 3), [(2, 0), (2, 3), (0, 4), (0, 1)], [(3, 0), (0, 1), (1, 4), (0, 2)]),
  ((4, 0, 2, 3, 1), [(1, 0), (0, 2)], [(3, 1), (1, 4)]),
  ((4, 0, 3, 1, 2), [(2, 4), (2, 3)], [(3, 1), (1, 0), (1, 2), (0, 4)]),
  ((4, 1, 0, 3, 2), [(1, 4), (1, 3), (1, 0), (0, 2)], [(2, 4), (1, 3)]),
  ((4, 1, 2, 0, 3), [(1, 4), (1, 3), (1, 0), (0, 2)], [(1, 4), (1, 3)]),
  ((4, 1, 3, 2, 0), [(2, 4), (2, 3)], [(3, 4), (0, 2)]),
  ((4, 2, 0, 1, 3), [(2, 0), (2, 3), (0, 4), (0, 1)], [(1, 4), (0, 2)]),
  ((4, 2, 1, 3, 0), [(1, 0), (0, 2)], [(2, 1), (1, 4)]),
  ((4, 2, 3, 0, 1), [(3, 1), (1, 4), (1, 0), (0, 2)], [(3, 4), (1, 2)]),
  ((4, 3, 0, 2, 1), [(2, 0), (2, 3), (0, 4), (0, 1)], [(0, 4), (0, 2)]),
  ((4, 3, 1, 0, 2), [(3, 1), (1, 4), (1, 0), (0, 2)], [(1, 4), (1, 2)]),
  ((4, 3, 2, 1, 0), [(1, 4), (1, 3)], [(3, 4), (0, 1)])
]

private def allDist (t : T5) : Bool :=
  let (x0, x1, x2, x3, x4) := t
  x0 != x1 && x0 != x2 && x1 != x2 &&
  x0 != x3 && x1 != x3 && x2 != x3 &&
  x0 != x4 && x1 != x4 && x2 != x4 && x3 != x4

private def commTuple (a b : Swaps) : T5 :=
  let f := fun x => applySwaps a (applySwaps b (applySwaps a.reverse (applySwaps b.reverse x)))
  (f 0, f 1, f 2, f 3, f 4)

private def rowOk (r : T5 × Swaps × Swaps) : Bool :=
  r.2.1.length % 2 == 0 &&
  r.2.1.all (fun p => p.1 != p.2) &&
  r.2.2.length % 2 == 0 &&
  r.2.2.all (fun p => p.1 != p.2) &&
  commTuple r.2.1 r.2.2 == r.1

private lemma witTable_ok : witTable.all rowOk = true := by decide

private lemma all_even_covered :
    ∀ x0 x1 x2 x3 x4 : Fin 5,
      allDist (x0, x1, x2, x3, x4) = true →
      signBool (x0, x1, x2, x3, x4) = true →
      (witTable.find? (fun r => r.1 == (x0, x1, x2, x3, x4))).isSome = true := by
  decide

private lemma dist_of_perm (g : P) : allDist (g 0, g 1, g 2, g 3, g 4) = true := by
  simp only [allDist, Bool.and_eq_true, bne_iff_ne]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact g.injective.ne (by decide)

theorem main_proof (g : P) (hg : Equiv.Perm.sign g = 1) :
    ∃ a b : P, Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧ a * b * a⁻¹ * b⁻¹ = g := by
  have hcov := all_even_covered (g 0) (g 1) (g 2) (g 3) (g 4)
    (dist_of_perm g) (sign_eq_one_imp_signBool hg)
  cases hfind : witTable.find? (fun r => r.1 == (g 0, g 1, g 2, g 3, g 4)) with
  | none => simp [hfind] at hcov
  | some row =>
    have hmem : row ∈ witTable := List.mem_of_find?_eq_some hfind
    have heq : row.1 = (g 0, g 1, g 2, g 3, g 4) := by
      have := List.find?_some hfind
      simpa using this
    have hrok : rowOk row = true := List.all_eq_true.mp witTable_ok row hmem
    simp only [rowOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at hrok
    rcases hrok with ⟨⟨⟨⟨ha_len, ha_ne⟩, hb_len⟩, hb_ne⟩, hcomm⟩
    refine ⟨ofSwaps row.2.1, ofSwaps row.2.2,
      sign_ofSwaps_even row.2.1 (fun p hp => ha_ne p hp) ha_len,
      sign_ofSwaps_even row.2.2 (fun p hp => hb_ne p hp) hb_len, ?_⟩
    have hct : commTuple row.2.1 row.2.2 = (g 0, g 1, g 2, g 3, g 4) := hcomm.trans heq
    refine Equiv.ext fun x => ?_
    simp only [Equiv.Perm.mul_apply, ofSwaps_inv, ofSwaps_apply]
    fin_cases x
    · exact congrArg (fun t : T5 => t.1) hct
    · exact congrArg (fun t : T5 => t.2.1) hct
    · exact congrArg (fun t : T5 => t.2.2.1) hct
    · exact congrArg (fun t : T5 => t.2.2.2.1) hct
    · exact congrArg (fun t : T5 => t.2.2.2.2) hct

end Mse2494916Proof

theorem OMA.solution : type_of% @OMA.S_mse_2494916.main :=
  Mse2494916Proof.main_proof
