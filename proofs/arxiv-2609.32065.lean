import OMAStatements.S_arxiv_2609_32065
import Mathlib

private lemma tPos_invol (k : Fin 4) : OMA.S_arxiv_2609_32065.tPos (OMA.S_arxiv_2609_32065.tPos k) = k := by
  fin_cases k <;> rfl

private lemma rtPos_invol (k : Fin 4) : OMA.S_arxiv_2609_32065.rtPos (OMA.S_arxiv_2609_32065.rtPos k) = k := by
  fin_cases k <;> rfl

private lemma tAct_invol {r : ℕ} (p : Fin r × Fin 4) :
    OMA.S_arxiv_2609_32065.tAct (OMA.S_arxiv_2609_32065.tAct p) = p := by
  rcases p with ⟨i, k⟩
  exact Prod.ext rfl (tPos_invol k)

private lemma rtAct_invol {r : ℕ} (p : Fin r × Fin 4) :
    OMA.S_arxiv_2609_32065.rtAct (OMA.S_arxiv_2609_32065.rtAct p) = p := by
  rcases p with ⟨i, k⟩
  exact Prod.ext rfl (rtPos_invol k)

private lemma image_invol_iff {α : Type*} [DecidableEq α] (f : α → α) (hf : ∀ x, f (f x) = x)
    (S : Finset α) : S.image f = S ↔ ∀ x ∈ S, f x ∈ S := by
  constructor
  · intro h x hx
    rw [← h]
    exact Finset.mem_image_of_mem f hx
  · intro h
    ext y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact h x hx
    · intro hy
      exact Finset.mem_image.mpr ⟨f y, h y hy, hf y⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_32065.main := by
  intro r
  classical
  let T : Finset (Finset (Fin r × Fin 4)) :=
    Finset.univ.filter fun S => S.image OMA.S_arxiv_2609_32065.tAct = S
  let R : Finset (Finset (Fin r × Fin 4)) :=
    Finset.univ.filter fun S => S.image OMA.S_arxiv_2609_32065.rtAct = S
  have hT_card : T.card = 4 ^ r := by
    let e : (Fin r → Fin 2 → Bool) ≃ T :=
      { toFun := fun g =>
          ⟨Finset.univ.filter (fun p => g p.1 ⟨p.2.val / 2, by omega⟩ = true), by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [image_invol_iff _ tAct_invol]
            intro ⟨i, k⟩ hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_arxiv_2609_32065.tAct] at hk ⊢
            fin_cases k <;> simpa [OMA.S_arxiv_2609_32065.tPos] using hk⟩
        invFun := fun S i b => decide ((i, ⟨2 * b.val, by omega⟩) ∈ S.1)
        left_inv := fun g => by
          ext i b
          fin_cases b <;> simp
        right_inv := fun S => by
          ext ⟨i, k⟩
          have hinv := (image_invol_iff _ tAct_invol S.1).mp (Finset.mem_filter.mp S.2).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          fin_cases k
          · simp
          · constructor
            · intro h; exact hinv (i, 0) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.tAct, OMA.S_arxiv_2609_32065.tPos] using hinv (i, 1) h
          · simp
          · constructor
            · intro h; exact hinv (i, 2) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.tAct, OMA.S_arxiv_2609_32065.tPos] using hinv (i, 3) h }
    rw [← Fintype.card_coe T, Fintype.card_congr e.symm]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  have hR_card : R.card = 4 ^ r := by
    let e : (Fin r → Fin 2 → Bool) ≃ R :=
      { toFun := fun g =>
          ⟨Finset.univ.filter (fun p => g p.1 ⟨if p.2.val = 0 ∨ p.2.val = 3 then 0 else 1, by decide⟩ = true), by
            simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [image_invol_iff _ rtAct_invol]
            intro ⟨i, k⟩ hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, OMA.S_arxiv_2609_32065.rtAct] at hk ⊢
            fin_cases k <;> simpa [OMA.S_arxiv_2609_32065.rtPos] using hk⟩
        invFun := fun S i b => decide ((i, ⟨b.val, by omega⟩) ∈ S.1)
        left_inv := fun g => by
          ext i b
          fin_cases b <;> simp
        right_inv := fun S => by
          ext ⟨i, k⟩
          have hinv := (image_invol_iff _ rtAct_invol S.1).mp (Finset.mem_filter.mp S.2).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          fin_cases k
          · simp
          · simp
          · constructor
            · intro h; exact hinv (i, 1) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using hinv (i, 2) h
          · constructor
            · intro h; exact hinv (i, 0) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using hinv (i, 3) h }
    rw [← Fintype.card_coe R, Fintype.card_congr e.symm]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_mul]
  have hTR_card : (T ∩ R).card = 2 ^ r := by
    let e : (Fin r → Bool) ≃ ↥(T ∩ R) :=
      { toFun := fun g =>
          ⟨Finset.univ.filter (fun p => g p.1 = true), by
            simp only [T, R, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rw [image_invol_iff _ tAct_invol]
              intro ⟨i, k⟩ hk
              simpa [OMA.S_arxiv_2609_32065.tAct] using hk
            · rw [image_invol_iff _ rtAct_invol]
              intro ⟨i, k⟩ hk
              simpa [OMA.S_arxiv_2609_32065.rtAct] using hk⟩
        invFun := fun S i => decide ((i, 0) ∈ S.1)
        left_inv := fun g => by
          ext i
          simp
        right_inv := fun S => by
          ext ⟨i, k⟩
          have hmem := Finset.mem_inter.mp S.2
          have ht := (image_invol_iff _ tAct_invol S.1).mp (Finset.mem_filter.mp hmem.1).2
          have hrt := (image_invol_iff _ rtAct_invol S.1).mp (Finset.mem_filter.mp hmem.2).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          fin_cases k
          · rfl
          · constructor
            · intro h; exact ht (i, 0) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.tAct, OMA.S_arxiv_2609_32065.tPos] using ht (i, 1) h
          · constructor
            · intro h
              have h3 := hrt (i, 0) h
              simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using h3
            · intro h
              have h3 : (i, (3 : Fin 4)) ∈ S.1 := by
                simpa [OMA.S_arxiv_2609_32065.tAct, OMA.S_arxiv_2609_32065.tPos] using ht (i, 2) h
              simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using hrt (i, 3) h3
          · constructor
            · intro h; simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using hrt (i, 0) h
            · intro h; simpa [OMA.S_arxiv_2609_32065.rtAct, OMA.S_arxiv_2609_32065.rtPos] using hrt (i, 3) h }
    rw [← Fintype.card_coe (T ∩ R), Fintype.card_congr e.symm]
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hEmpty : (∅ : Finset (Fin r × Fin 4)) ∈ T ∪ R := by
    simp [T, R]
  have hTarget : Finset.univ.filter (fun S : Finset (Fin r × Fin 4) =>
      S.Nonempty ∧ (S.image OMA.S_arxiv_2609_32065.tAct = S ∨ S.image OMA.S_arxiv_2609_32065.rtAct = S)) =
      (T ∪ R).erase ∅ := by
    ext S
    simp [T, R, Finset.nonempty_iff_ne_empty, and_comm]
  rw [hTarget, Finset.card_erase_of_mem hEmpty]
  have hUnion := Finset.card_union_add_card_inter T R
  rw [hT_card, hR_card, hTR_card] at hUnion
  have hpow : 2 ^ r ≤ 2 * 4 ^ r := by
    have : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by decide) r
    omega
  omega
