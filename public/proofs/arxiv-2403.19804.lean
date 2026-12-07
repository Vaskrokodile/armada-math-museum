import OMAStatements.S_arxiv_2403_19804
import Mathlib

private def chainSet (ν μ : ℕ) : Bool → Finset (List ℕ)
  | true =>
    if h : ν < μ then
      { [μ] } ∪ (Finset.Ico ν μ).biUnion fun k =>
        (chainSet ν k false).image (μ :: ·)
    else { [μ] }
  | false =>
    if h : ν ≤ μ then
      { [μ] } ∪ (Finset.Icc ν μ).biUnion fun k =>
        (chainSet ν k true).image (μ :: ·)
    else ∅
termination_by μ b => (μ, if b then 0 else 1)
decreasing_by
  · exact Prod.Lex.left _ _ (Finset.mem_Ico.mp ‹_›).2
  · exact Prod.Lex.right _ (by decide)

private lemma chainSet_mem_head {ν μ : ℕ} {b : Bool} {l : List ℕ}
    (hl : l ∈ chainSet ν μ b) : l.head? = some μ := by
  cases b <;> unfold chainSet at hl <;> split_ifs at hl <;> simp at hl
  · subst hl; rfl
  · rcases hl with rfl | ⟨k, _, t, _, rfl⟩ <;> rfl
  · subst hl; rfl
  · rcases hl with rfl | ⟨k, _, t, _, rfl⟩ <;> rfl

private lemma chainSet_mem_bounds {ν μ : ℕ} {b : Bool} {l : List ℕ}
    (hνμ : ν ≤ μ) (hl : l ∈ chainSet ν μ b) :
    1 ≤ l.length ∧ l.length ≤ 2 * (μ - ν) + (if b then 1 else 2) ∧ ∀ m ∈ l, ν ≤ m ∧ m ≤ μ := by
  induction μ using Nat.strong_induction_on generalizing b l with
  | h μ ih =>
    cases b
    · unfold chainSet at hl
      simp only [hνμ, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image] at hl
      rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
      · exact ⟨by simp, by simp; omega, by simp [hνμ]⟩
      · have ht_mem : t ∈ chainSet ν k true := ht
        have hrec : 1 ≤ t.length ∧ t.length ≤ 2 * (k - ν) + 1 ∧ ∀ m ∈ t, ν ≤ m ∧ m ≤ k := by
          rcases lt_or_eq_of_le hk2 with hlt | rfl
          · exact ih k hlt hk1 ht_mem
          · unfold chainSet at ht_mem
            simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton] at ht_mem
            subst ht_mem
            exact ⟨by simp, by simp; omega, by simp [hνμ]⟩
        refine ⟨by simp, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro m hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hm
          · exact ⟨hνμ, le_rfl⟩
          · exact ⟨(hrec.2.2 m hm).1, (hrec.2.2 m hm).2.trans hk2⟩
    · unfold chainSet at hl
      split_ifs at hl with hlt
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_Ico, Finset.mem_image] at hl
        rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
        · exact ⟨by simp, by simp; omega, by simp [hνμ]⟩
        · have hrec := ih k hk2 hk1 ht
          refine ⟨by simp, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · intro m hm
            simp only [List.mem_cons] at hm
            rcases hm with rfl | hm
            · exact ⟨hνμ, le_rfl⟩
            · exact ⟨(hrec.2.2 m hm).1, (hrec.2.2 m hm).2.le.trans hk2.le⟩
      · simp only [Finset.mem_singleton] at hl
        subst hl
        exact ⟨by simp, by simp; omega, by simp [hνμ]⟩

private lemma chainSet_steps {ν μ : ℕ} {b : Bool} {l : List ℕ}
    (hνμ : ν ≤ μ) (hl : l ∈ chainSet ν μ b) :
    ∀ i (h : i + 1 < l.length),
      if (b ^^ (i % 2 = 1)) then l[i + 1] < l[i] else l[i + 1] ≤ l[i] := by
  induction μ using Nat.strong_induction_on generalizing b l with
  | h μ ih =>
    cases b
    · unfold chainSet at hl
      simp only [hνμ, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
        Finset.mem_Icc, Finset.mem_image] at hl
      rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
      · intro i hi; simp at hi
      · have hhead : t.head? = some k := chainSet_mem_head ht
        have hrec : ∀ i (h : i + 1 < t.length),
            if (true ^^ (i % 2 = 1)) then t[i + 1] < t[i] else t[i + 1] ≤ t[i] := by
          rcases lt_or_eq_of_le hk2 with hlt | rfl
          · exact ih k hlt hk1 ht
          · unfold chainSet at ht
            simp only [lt_irrefl, ↓reduceIte, Finset.mem_singleton] at ht
            subst ht
            intro i hi; simp at hi
        intro i hi
        cases i with
        | zero =>
          simp only [Nat.zero_mod, one_ne_zero, decide_false, Bool.xor_false, Bool.false_eq_true,
            ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ]
          cases t with
          | nil => simp at hi
          | cons hd tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            exact hk2
        | succ i' =>
          have hi' : i' + 1 < t.length := by simpa using hi
          have hstep := hrec i' hi'
          have hmod : (false ^^ ((i' + 1) % 2 = 1)) = (true ^^ (i' % 2 = 1)) := by
            rcases Nat.mod_two_eq_zero_or_one i' with h0 | h1 <;> simp [Nat.add_mod, h0, h1]
          simpa [hmod] using hstep
    · unfold chainSet at hl
      split_ifs at hl with hlt
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_Ico, Finset.mem_image] at hl
        rcases hl with rfl | ⟨k, ⟨hk1, hk2⟩, t, ht, rfl⟩
        · intro i hi; simp at hi
        · have hhead : t.head? = some k := chainSet_mem_head ht
          have hrec := ih k hk2 hk1 ht
          intro i hi
          cases i with
          | zero =>
            simp only [Nat.zero_mod, one_ne_zero, decide_false, Bool.xor_false, ↓reduceIte,
              List.getElem_cons_zero, List.getElem_cons_succ]
            cases t with
            | nil => simp at hi
            | cons hd tl =>
              simp only [List.head?_cons, Option.some.injEq] at hhead
              subst hhead
              exact hk2
          | succ i' =>
            have hi' : i' + 1 < t.length := by simpa using hi
            have hstep := hrec i' hi'
            have hmod : (true ^^ ((i' + 1) % 2 = 1)) = (false ^^ (i' % 2 = 1)) := by
              rcases Nat.mod_two_eq_zero_or_one i' with h0 | h1 <;> simp [Nat.add_mod, h0, h1]
            simpa [hmod] using hstep
      · simp only [Finset.mem_singleton] at hl
        subst hl
        intro i hi; simp at hi

private lemma list_antitone_of_step {l : List ℕ}
    (hle : ∀ i (h : i + 1 < l.length), l[i + 1] ≤ l[i]) :
    ∀ x y, l = x :: y :: _ → ∀ m ∈ y :: _, m ≤ y := by
  intro x y heq m hm
  subst heq
  rw [List.mem_iff_getElem] at hm
  rcases hm with ⟨idx, hidx, rfl⟩
  clear x
  induction idx with
  | zero => exact le_rfl
  | succ k ih =>
    have hk : k < _ := Nat.lt_of_succ_lt hidx
    have hstep := hle (k + 1) (by simpa using hidx)
    have hle' : (y :: _)[k + 1] ≤ (y :: _)[k] := by simpa using hstep
    exact hle'.trans (ih hk)

private lemma mem_chainSet_of_cond {ν μ : ℕ} {b : Bool} {l : List ℕ}
    (hlen : 1 ≤ l.length) (hhead : l.head? = some μ) (hbnd : ∀ m ∈ l, ν ≤ m ∧ m ≤ μ)
    (hstep : ∀ i (h : i + 1 < l.length),
      if (b ^^ (i % 2 = 1)) then l[i + 1] < l[i] else l[i + 1] ≤ l[i]) :
    l ∈ chainSet ν μ b := by
  induction l generalizing μ b with
  | nil => simp at hlen
  | cons x t ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hνx : ν ≤ x := (hbnd x (by simp)).1
    cases t with
    | nil =>
      cases b <;> unfold chainSet
      · simp [hνx]
      · split_ifs <;> simp
    | cons y tl =>
      have hy_bnd := hbnd y (by simp)
      have h0 := hstep 0 (by simp)
      simp only [Nat.zero_mod, one_ne_zero, decide_false, Bool.xor_false] at h0
      have hmono : ∀ i (h : i + 1 < (x :: y :: tl).length), (x :: y :: tl)[i + 1] ≤ (x :: y :: tl)[i] := by
        intro i hi
        have hs := hstep i hi
        split_ifs at hs <;> omega
      have htl_le : ∀ m ∈ (y :: tl), m ≤ y := by
        intro m hm
        rw [List.mem_iff_getElem] at hm
        rcases hm with ⟨idx, hidx, rfl⟩
        induction idx with
        | zero => exact le_rfl
        | succ k ihk =>
          have hk : k < (y :: tl).length := Nat.lt_of_succ_lt hidx
          have hs := hmono (k + 1) (by simpa using hidx)
          simp only [List.getElem_cons_succ] at hs
          exact hs.trans (ihk hk)
      have htl_bnd : ∀ m ∈ (y :: tl), ν ≤ m ∧ m ≤ y := fun m hm =>
        ⟨(hbnd m (List.mem_cons_of_mem x hm)).1, htl_le m hm⟩
      have htl_step : ∀ i (h : i + 1 < (y :: tl).length),
          if ((!b) ^^ (i % 2 = 1)) then (y :: tl)[i + 1] < (y :: tl)[i] else (y :: tl)[i + 1] ≤ (y :: tl)[i] := by
        intro i hi
        have hs := hstep (i + 1) (by simpa using hi)
        have hmod : (b ^^ ((i + 1) % 2 = 1)) = ((!b) ^^ (i % 2 = 1)) := by
          rcases Nat.mod_two_eq_zero_or_one i with hm0 | hm1 <;> cases b <;> simp [Nat.add_mod, hm0, hm1]
        simpa [hmod] using hs
      have htl_mem := ih (μ := y) (b := !b) (by simp) rfl htl_bnd htl_step
      cases b
      · unfold chainSet
        simp only [hνx, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_image]
        right
        refine ⟨y, ⟨hy_bnd.1, by simpa using h0⟩, y :: tl, htl_mem, rfl⟩
      · have hlt : y < x := by simpa using h0
        have hνx' : ν < x := lt_of_le_of_lt hy_bnd.1 hlt
        unfold chainSet
        simp only [hνx', ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion,
          Finset.mem_Ico, Finset.mem_image]
        right
        refine ⟨y, ⟨hy_bnd.1, hlt⟩, y :: tl, htl_mem, rfl⟩

private lemma chainSet_card_both (ν d : ℕ) :
    (chainSet ν (ν + d) true).card = Nat.fib (2 * d + 2) ∧
    (chainSet ν (ν + d) false).card = Nat.fib (2 * d + 3) := by
  induction d with
  | zero =>
    have ht : chainSet ν (ν + 0) true = { [ν] } := by
      unfold chainSet
      simp
    have hf : chainSet ν (ν + 0) false = { [ν] } ∪ { [ν, ν] } := by
      unfold chainSet
      simp [ht]
    rw [ht, hf]
    have hdisj : Disjoint ({ [ν] } : Finset (List ℕ)) { [ν, ν] } := by simp
    rw [Finset.card_union_of_disjoint hdisj]
    decide
  | succ d ih =>
    have hT_eq : chainSet ν (ν + (d + 1)) true =
        { [ν + (d + 1)] } ∪ (Finset.Ico ν (ν + (d + 1))).biUnion fun k =>
          (chainSet ν k false).image ((ν + (d + 1)) :: ·) := by
      unfold chainSet
      simp [show ν < ν + (d + 1) by omega]
    have hF_eq : chainSet ν (ν + (d + 1)) false =
        { [ν + (d + 1)] } ∪ (Finset.Icc ν (ν + (d + 1))).biUnion fun k =>
          (chainSet ν k true).image ((ν + (d + 1)) :: ·) := by
      unfold chainSet
      simp
    have hT_prev : chainSet ν (ν + d) true =
        { [ν + d] } ∪ (Finset.Ico ν (ν + d)).biUnion fun k =>
          (chainSet ν k false).image ((ν + d) :: ·) := by
      unfold chainSet
      split_ifs with h
      · rfl
      · have hd0 : d = 0 := by omega
        subst hd0
        simp
    have hF_prev : chainSet ν (ν + d) false =
        { [ν + d] } ∪ (Finset.Icc ν (ν + d)).biUnion fun k =>
          (chainSet ν k true).image ((ν + d) :: ·) := by
      unfold chainSet
      simp
    have hT_card_rec : ∀ k ≤ d, (chainSet ν (ν + k) false).card =
        1 + ∑ j ∈ Finset.range (k + 1), (chainSet ν (ν + j) true).card := by
      intro k _
      have heq : chainSet ν (ν + k) false =
          { [ν + k] } ∪ (Finset.Icc ν (ν + k)).biUnion fun m =>
            (chainSet ν m true).image ((ν + k) :: ·) := by
        unfold chainSet; simp
      rw [heq, Finset.card_union_of_disjoint]
      · simp only [Finset.card_singleton]
        congr 1
        rw [Finset.card_biUnion]
        · have himg : ∀ m ∈ Finset.Icc ν (ν + k),
              ((chainSet ν m true).image ((ν + k) :: ·)).card = (chainSet ν m true).card := by
            intro m _
            exact Finset.card_image_of_injective _ (List.cons_injective)
          rw [Finset.sum_congr rfl himg]
          rw [← Finset.sum_bij (fun j _ => ν + j)]
          · intro j hj; simp only [Finset.mem_range] at hj; simp; omega
          · intro j₁ _ j₂ _ h; omega
          · intro m hm; simp only [Finset.mem_Icc] at hm; exact ⟨m - ν, by simp; omega, by omega⟩
          · intro j _; rfl
        · intro m₁ _ m₂ _ hne
          rw [Finset.disjoint_left]
          intro l hl1 hl2
          simp only [Finset.mem_image] at hl1 hl2
          rcases hl1 with ⟨t₁, ht₁, rfl⟩
          rcases hl2 with ⟨t₂, ht₂, heq2⟩
          have ht := (List.cons.inj heq2).2
          subst ht
          have h1 := chainSet_mem_head ht₁
          have h2 := chainSet_mem_head ht₂
          rw [h1] at h2
          exact hne (Option.some.inj h2)
      · rw [Finset.disjoint_left]
        intro l hl1 hl2
        simp only [Finset.mem_singleton] at hl1
        subst hl1
        simp only [Finset.mem_biUnion, Finset.mem_image] at hl2
        rcases hl2 with ⟨m, _, t, ht, heq2⟩
        have hlen := (chainSet_mem_bounds (by omega : ν ≤ m) ht)
        have hcon := congrArg List.length heq2
        simp at hcon
        omega
    have hT_card_gen : ∀ m, (chainSet ν (ν + m) true).card =
        1 + ∑ j ∈ Finset.range m, (chainSet ν (ν + j) false).card := by
      intro m
      cases m with
      | zero =>
        have ht : chainSet ν (ν + 0) true = { [ν] } := by unfold chainSet; simp
        simp [ht]
      | succ m' =>
        have heq : chainSet ν (ν + (m' + 1)) true =
            { [ν + (m' + 1)] } ∪ (Finset.Ico ν (ν + (m' + 1))).biUnion fun k =>
              (chainSet ν k false).image ((ν + (m' + 1)) :: ·) := by
          unfold chainSet; simp [show ν < ν + (m' + 1) by omega]
        rw [heq, Finset.card_union_of_disjoint]
        · simp only [Finset.card_singleton]
          congr 1
          rw [Finset.card_biUnion]
          · have himg : ∀ k ∈ Finset.Ico ν (ν + (m' + 1)),
                ((chainSet ν k false).image ((ν + (m' + 1)) :: ·)).card = (chainSet ν k false).card :=
              fun k _ => Finset.card_image_of_injective _ List.cons_injective
            rw [Finset.sum_congr rfl himg]
            rw [← Finset.sum_bij (fun j _ => ν + j)]
            · intro j hj; simp only [Finset.mem_range] at hj; simp; omega
            · intro j₁ _ j₂ _ h; omega
            · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k - ν, by simp; omega, by omega⟩
            · intro j _; rfl
          · intro k₁ _ k₂ _ hne
            rw [Finset.disjoint_left]
            intro l hl1 hl2
            simp only [Finset.mem_image] at hl1 hl2
            rcases hl1 with ⟨t₁, ht₁, rfl⟩
            rcases hl2 with ⟨t₂, ht₂, heq2⟩
            have ht := (List.cons.inj heq2).2
            subst ht
            have h1 := chainSet_mem_head ht₁
            have h2 := chainSet_mem_head ht₂
            rw [h1] at h2
            exact hne (Option.some.inj h2)
        · rw [Finset.disjoint_left]
          intro l hl1 hl2
          simp only [Finset.mem_singleton] at hl1
          subst hl1
          simp only [Finset.mem_biUnion, Finset.mem_image] at hl2
          rcases hl2 with ⟨k, _, t, ht, heq2⟩
          have hcon := congrArg List.length heq2
          simp at hcon
          have hk : ν ≤ k := (Finset.mem_Ico.mp (by assumption)).1
          have hlen := (chainSet_mem_bounds hk ht).1
          omega
    have hT_succ : (chainSet ν (ν + (d + 1)) true).card =
        (chainSet ν (ν + d) true).card + (chainSet ν (ν + d) false).card := by
      rw [hT_card_gen (d + 1), hT_card_gen d, Finset.sum_range_succ]
      omega
    have hF_succ : (chainSet ν (ν + (d + 1)) false).card =
        (chainSet ν (ν + d) false).card + (chainSet ν (ν + (d + 1)) true).card := by
      rw [hT_card_rec (d + 1) le_rfl, hT_card_rec d (Nat.le_succ d), Finset.sum_range_succ]
      omega
    have hfib1 : Nat.fib (2 * (d + 1) + 2) = Nat.fib (2 * d + 2) + Nat.fib (2 * d + 3) := by
      rw [show 2 * (d + 1) + 2 = (2 * d + 2) + 2 by omega, Nat.fib_add_two]
      ring
    have hfib2 : Nat.fib (2 * (d + 1) + 3) = Nat.fib (2 * d + 3) + Nat.fib (2 * (d + 1) + 2) := by
      rw [show 2 * (d + 1) + 3 = (2 * d + 3) + 2 by omega, Nat.fib_add_two,
          show 2 * (d + 1) + 2 = (2 * d + 3) + 1 by omega]
      ring
    refine ⟨?_, ?_⟩
    · rw [hT_succ, ih.1, ih.2, hfib1]
    · rw [hF_succ, ih.2, hT_succ, ih.1, hfib2, hfib1]

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ hν hνμ hμn
  have hF1 : OMA.S_arxiv_2403_19804.F n ν μ 1 = (chainSet ν μ false : Set (List ℕ)) := by
    ext l
    simp only [OMA.S_arxiv_2403_19804.F, Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hlen, _, hhead, hbnd, hstep⟩
      refine mem_chainSet_of_cond hlen hhead hbnd fun i hi => ?_
      have hs := hstep i hi
      have hmod : (false ^^ (i % 2 = 1)) = decide (Even (i + 1)) := by
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · simp [h0, Nat.even_iff, Nat.add_mod]
        · simp [h1, Nat.even_iff, Nat.add_mod]
      cases hEven : decide (Even (i + 1)) <;> simp_all
    · intro hl
      have hb := chainSet_mem_bounds hνμ hl
      refine ⟨hb.1, by omega, chainSet_mem_head hl, hb.2, fun i hi => ?_⟩
      have hs := chainSet_steps hνμ hl i hi
      have hmod : (false ^^ (i % 2 = 1)) = decide (Even (i + 1)) := by
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · simp [h0, Nat.even_iff, Nat.add_mod]
        · simp [h1, Nat.even_iff, Nat.add_mod]
      cases hEven : decide (Even (i + 1)) <;> simp_all
  have hF2 : OMA.S_arxiv_2403_19804.F n ν μ 2 = (chainSet ν μ true : Set (List ℕ)) := by
    ext l
    simp only [OMA.S_arxiv_2403_19804.F, Set.mem_setOf_eq, Finset.mem_coe]
    constructor
    · rintro ⟨hlen, _, hhead, hbnd, hstep⟩
      refine mem_chainSet_of_cond hlen hhead hbnd fun i hi => ?_
      have hs := hstep i hi
      have hmod : (true ^^ (i % 2 = 1)) = decide (Even (i + 2)) := by
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · simp [h0, Nat.even_iff, Nat.add_mod]
        · simp [h1, Nat.even_iff, Nat.add_mod]
      cases hEven : decide (Even (i + 2)) <;> simp_all
    · intro hl
      have hb := chainSet_mem_bounds hνμ hl
      refine ⟨hb.1, by omega, chainSet_mem_head hl, hb.2, fun i hi => ?_⟩
      have hs := chainSet_steps hνμ hl i hi
      have hmod : (true ^^ (i % 2 = 1)) = decide (Even (i + 2)) := by
        rcases Nat.mod_two_eq_zero_or_one i with h0 | h1
        · simp [h0, Nat.even_iff, Nat.add_mod]
        · simp [h1, Nat.even_iff, Nat.add_mod]
      cases hEven : decide (Even (i + 2)) <;> simp_all
  have hcards := chainSet_card_both ν (μ - ν)
  have hμeq : ν + (μ - ν) = μ := by omega
  rw [hμeq] at hcards
  rw [hF1, hF2, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact ⟨hcards.2, hcards.1⟩
