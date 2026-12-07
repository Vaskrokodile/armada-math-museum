import OMAReductions.R_oeis_a205493_R1

open Matrix

private def myR (m : ℕ) (i j : Fin 4) : Prop :=
  4 - m ≤ i.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ i.val + j.val

private instance (m : ℕ) : DecidableRel (myR m) :=
  fun i j => inferInstanceAs (Decidable (4 - m ≤ i.val ∧ 4 - m ≤ j.val ∧ 7 - m ≤ i.val + j.val))

private def adjMat (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => if R i j then 1 else 0

private lemma walks_eq_pow (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] :
    ∀ k : ℕ, ∀ i j : Fin 4,
      ((Finset.univ.filter fun g : Fin (k + 1) → Fin 4 =>
        g 0 = i ∧ g ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g t.castSucc) (g t.succ)).card : ℝ) =
      (adjMat R ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_zero, Matrix.one_apply]
    have hcard :
        (Finset.univ.filter fun g : Fin 1 → Fin 4 =>
          g 0 = i ∧ g ⟨0, Nat.lt_succ_self 0⟩ = j ∧ ∀ t : Fin 0, R (g t.castSucc) (g t.succ)).card =
        if i = j then 1 else 0 := by
      split_ifs with hij
      · subst hij
        rw [Finset.card_eq_one]
        refine ⟨fun _ => i, ?_⟩
        ext g
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hg0, _, _⟩
          funext x
          fin_cases x
          exact hg0
        · rintro rfl
          refine ⟨rfl, rfl, fun t => Fin.elim0 t⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro g _ hg
        exact hij (hg.1.symm.trans hg.2.1)
    rw [hcard]
    split_ifs <;> simp
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [← ih]
    have hsum :
        ∑ c : Fin 4, adjMat R i c *
          ((Finset.univ.filter fun g' : Fin (k + 1) → Fin 4 =>
            g' 0 = c ∧ g' ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g' t.castSucc) (g' t.succ)).card : ℝ) =
        ((∑ c : Fin 4, if R i c then
          (Finset.univ.filter fun g' : Fin (k + 1) → Fin 4 =>
            g' 0 = c ∧ g' ⟨k, Nat.lt_succ_self k⟩ = j ∧ ∀ t : Fin k, R (g' t.castSucc) (g' t.succ)).card
          else 0 : ℕ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [adjMat]
      split_ifs <;> ring
    rw [hsum]
    congr 1
    let P : Finset (Fin (k + 2) → Fin 4) :=
      Finset.univ.filter fun g : Fin (k + 2) → Fin 4 =>
        g 0 = i ∧ g ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ = j ∧ ∀ t : Fin (k + 1), R (g t.castSucc) (g t.succ)
    change P.card = _
    rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g (Fin.succ 0)) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hric : R i c
    · rw [if_pos hric]
      refine Finset.card_bij (fun g _ => fun t : Fin (k + 1) => g t.succ) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg ⊢
        rcases hg with ⟨⟨hg0, hgk, hR⟩, hgc⟩
        refine ⟨hgc, hgk, fun t => hR t.succ⟩
      · intro g₁ hg₁ g₂ hg₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg₁ hg₂
        funext x
        induction x using Fin.cases with
        | zero => exact hg₁.1.1.trans hg₂.1.1.symm
        | succ t => exact congrFun heq t
      · intro g' hg'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg'
        rcases hg' with ⟨hg'0, hg'k, hg'R⟩
        let fcons : Fin (k + 2) → Fin 4 := fun x =>
          if hx : x.val = 0 then i else g' ⟨x.val - 1, by omega⟩
        have hf0 : fcons 0 = i := by simp [fcons]
        have hfs (s : Fin (k + 1)) : fcons s.succ = g' s := by simp [fcons]
        refine ⟨fcons, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
          refine ⟨⟨hf0, ?_, ?_⟩, ?_⟩
          · change fcons (Fin.succ ⟨k, Nat.lt_succ_self k⟩) = j
            rw [hfs]
            exact hg'k
          · intro t
            induction t using Fin.cases with
            | zero =>
              change R (fcons 0) (fcons (Fin.succ 0))
              rw [hf0, hfs, hg'0]
              exact hric
            | succ s =>
              change R (fcons (Fin.succ s.castSucc)) (fcons (Fin.succ s.succ))
              rw [hfs, hfs]
              exact hg'R s
          · rw [hfs]
            exact hg'0
        · funext t
          exact hfs t
    · rw [if_neg hric]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hg
      intro hgc
      apply hric
      have h0 := hg.2.2 0
      rw [Fin.castSucc_zero, hg.1, hgc] at h0
      exact h0

private lemma sum_walks_eq_mass (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] (k : ℕ) :
    ((Finset.univ.filter fun g : Fin (k + 1) → Fin 4 =>
      ∀ t : Fin k, R (g t.castSucc) (g t.succ)).card : ℝ) =
    ∑ i : Fin 4, ∑ j : Fin 4, (adjMat R ^ k) i j := by
  let Q : Finset (Fin (k + 1) → Fin 4) :=
    Finset.univ.filter fun g : Fin (k + 1) → Fin 4 => ∀ t : Fin k, R (g t.castSucc) (g t.succ)
  change (Q.card : ℝ) = _
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g ⟨k, Nat.lt_succ_self k⟩) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← walks_eq_pow R k i j]
  congr 2
  ext g
  simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
  tauto

theorem OMA.solution : OMA.R_oeis_a205493_R1.H1 := by
  change ∀ n m : ℕ, 1 ≤ m → m ≤ 4 →
    ((Finset.univ.filter fun f : Fin (n + 5) → Fin m =>
      ∀ i j : Fin (n + 5), j.val = i.val + 1 →
        (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)).card : ℝ) =
    ∑ i : Fin 4, ∑ j : Fin 4, (adjMat (myR m) ^ (n + 4)) i j
  intro n m hm1 hm4
  rw [← sum_walks_eq_mass (myR m) (n + 4)]
  congr 1
  refine Finset.card_bij
    (fun f _ => fun t : Fin (n + 5) =>
      if Even t.val then ⟨3 - (f t).val, by omega⟩ else ⟨(4 - m) + (f t).val, by omega⟩)
    ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    intro t
    have hstep := hf t.castSucc t.succ (by simp)
    have hf1 := (f t.castSucc).isLt
    have hf2 := (f t.succ).isLt
    dsimp only [myR]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs <;> dsimp only <;> omega
    · split_ifs <;> dsimp only <;> omega
    · by_cases he : Even t.val
      · have ho : ¬ Even (t.succ).val := by
          rw [Fin.val_succ, Nat.even_add_one]
          exact not_not.mpr he
        have hle := hstep.1 he
        rw [Fin.le_def] at hle
        simp only [Fin.val_castSucc, he, ↓reduceIte, ho]
        omega
      · have ho : Odd t.val := Nat.not_even_iff_odd.mp he
        have he2 : Even (t.succ).val := by
          rw [Fin.val_succ, Nat.even_add_one]
          exact he
        have hle := hstep.2 ho
        rw [Fin.le_def] at hle
        simp only [Fin.val_castSucc, he, ↓reduceIte, he2]
        omega
  · intro f₁ _ f₂ _ heq
    ext t
    have ht := congrArg Fin.val (congrFun heq t)
    split_ifs at ht <;> dsimp only at ht <;> omega
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    have hbound : ∀ u : Fin (n + 5), 4 - m ≤ (g u).val := by
      intro u
      by_cases hu : u.val < n + 4
      · exact (hg ⟨u.val, hu⟩).1
      · have h := hg ⟨n + 3, by omega⟩
        have hsu : (⟨n + 3, by omega⟩ : Fin (n + 4)).succ = u := by
          ext
          simp only [Fin.val_succ]
          omega
        rw [hsu] at h
        exact h.2.1
    refine ⟨fun t =>
      if Even t.val then ⟨3 - (g t).val, by have := hbound t; omega⟩
      else ⟨(g t).val - (4 - m), by have := hbound t; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      have hi : i.val < n + 4 := by omega
      have h := hg ⟨i.val, hi⟩
      have hci : (⟨i.val, hi⟩ : Fin (n + 4)).castSucc = i := rfl
      have hsi : (⟨i.val, hi⟩ : Fin (n + 4)).succ = j := by
        ext
        simp only [Fin.val_succ, hij]
      rw [hci, hsi] at h
      dsimp only [myR] at h
      have hbi := hbound i
      have hbj := hbound j
      have hgi := (g i).isLt
      have hgj := (g j).isLt
      constructor
      · intro he
        have ho : ¬ Even j.val := by
          rw [hij, Nat.even_add_one]
          exact not_not.mpr he
        rw [Fin.le_def]
        simp only [he, ↓reduceIte, ho]
        omega
      · intro ho
        have he : ¬ Even i.val := Nat.not_even_iff_odd.mpr ho
        have hej : Even j.val := by
          rw [hij, Nat.even_add_one]
          exact he
        rw [Fin.le_def]
        simp only [he, ↓reduceIte, hej]
        omega
    · ext t
      have ht := hbound t
      have hgt := (g t).isLt
      by_cases he : Even t.val <;> simp only [he, ↓reduceIte] <;> omega
