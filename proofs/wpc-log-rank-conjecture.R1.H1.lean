import OMAReductions.R_wpc_log_rank_conjecture_R1

-- Step wpc-log-rank-conjecture.R1.H1: hypothesis H1 of reduction wpc-log-rank-conjecture.R1

/-!
# Canonicalization and Rank-At-Most-One Discharge for Log-Rank

Proves `OMA.R_wpc_log_rank_conjecture_R1.H1`:
1. Arbitrary finite types `X`, `Y` are transported to `Fin (Fintype.card X)` and
   `Fin (Fintype.card Y)` via `Fintype.equivFin`, preserving matrix rank (`Matrix.rank_submatrix`)
   and bounding communication complexity (`commComplexity f ≤ commComplexity f'`).
2. When `2 ≤ (commMatrix f).rank`, the finite-domain hypothesis applies directly with
   constant `max (C : ℝ) 2`.
3. When `(commMatrix f).rank ≤ 1`, either `f` is identically `false` (depth `0`) or `M` factors
   as a rank-1 outer product `commMatrix f i j = commMatrix f i₀ j * commMatrix f i j₀` via
   `finrank_le_one_iff`, yielding a depth-`2` protocol and bound `2 ≤ max (C : ℝ) 2`.
-/

namespace OMA.WpcLogRankH1

open OMA.S_wpc_log_rank_conjecture

private def comapProtocol {X Y X' Y' : Type} (ϕ : X' → X) (ψ : Y' → Y) :
    Protocol X Y → Protocol X' Y'
  | .leaf b => .leaf b
  | .alice a p q => .alice (a ∘ ϕ) (comapProtocol ϕ ψ p) (comapProtocol ϕ ψ q)
  | .bob b p q => .bob (b ∘ ψ) (comapProtocol ϕ ψ p) (comapProtocol ϕ ψ q)

private lemma comapProtocol_depth {X Y X' Y' : Type} (ϕ : X' → X) (ψ : Y' → Y)
    (P : Protocol X Y) : (comapProtocol ϕ ψ P).depth = P.depth := by
  induction P with
  | leaf _ => rfl
  | alice _ p q ihp ihq => simp [comapProtocol, Protocol.depth, ihp, ihq]
  | bob _ p q ihp ihq => simp [comapProtocol, Protocol.depth, ihp, ihq]

private lemma comapProtocol_eval {X Y X' Y' : Type} (ϕ : X' → X) (ψ : Y' → Y)
    (P : Protocol X Y) (x : X') (y : Y') :
    (comapProtocol ϕ ψ P).eval x y = P.eval (ϕ x) (ψ y) := by
  induction P with
  | leaf _ => rfl
  | alice _ p q ihp ihq => simp [comapProtocol, Protocol.eval, ihp, ihq]
  | bob _ p q ihp ihq => simp [comapProtocol, Protocol.eval, ihp, ihq]

private def buildRow {X Y : Type} [DecidableEq Y] : List Y → (Y → Bool) → Protocol X Y
  | [], _ => .leaf false
  | y :: ys, h => .bob (fun y' => decide (y' = y)) (buildRow ys h) (.leaf (h y))

private lemma buildRow_eval {X Y : Type} [DecidableEq Y] (ys : List Y) (h : Y → Bool)
    (x : X) {y : Y} (hy : y ∈ ys) :
    (buildRow (X := X) ys h).eval x y = h y := by
  induction ys with
  | nil => simp at hy
  | cons y' ys ih =>
    simp only [buildRow, Protocol.eval]
    split_ifs with hcond
    · have : y = y' := of_decide_eq_true hcond
      subst this; rfl
    · have hne : y ≠ y' := fun heq => hcond (decide_eq_true heq)
      exact ih (List.mem_of_ne_of_mem hne hy)

private def buildProtocol {X Y : Type} [DecidableEq X] [DecidableEq Y] :
    List X → List Y → (X → Y → Bool) → Protocol X Y
  | [], _, _ => .leaf false
  | x :: xs, ys, f =>
    .alice (fun x' => decide (x' = x)) (buildProtocol xs ys f) (buildRow ys (f x))

private lemma buildProtocol_eval {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (xs : List X) (ys : List Y) (f : X → Y → Bool) {x : X} {y : Y}
    (hx : x ∈ xs) (hy : y ∈ ys) :
    (buildProtocol xs ys f).eval x y = f x y := by
  induction xs with
  | nil => simp at hx
  | cons x' xs ih =>
    simp only [buildProtocol, Protocol.eval]
    split_ifs with hcond
    · have : x = x' := of_decide_eq_true hcond
      subst this
      exact buildRow_eval ys (f x) x hy
    · have hne : x ≠ x' := fun heq => hcond (decide_eq_true heq)
      exact ih (List.mem_of_ne_of_mem hne hx)

private lemma exists_protocol {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool) :
    ∃ P : Protocol X Y, ∀ x y, P.eval x y = f x y :=
  ⟨buildProtocol Finset.univ.toList Finset.univ.toList f, fun x y =>
    buildProtocol_eval _ _ f (Finset.mem_toList.mpr (Finset.mem_univ x))
      (Finset.mem_toList.mpr (Finset.mem_univ y))⟩

private lemma commComplexity_le_of_equiv {X Y X' Y' : Type}
    [Fintype X'] [Fintype Y'] [DecidableEq X'] [DecidableEq Y']
    (eX : X ≃ X') (eY : Y ≃ Y') (f : X → Y → Bool) :
    commComplexity f ≤ commComplexity (fun i j => f (eX.symm i) (eY.symm j)) := by
  let f' : X' → Y' → Bool := fun i j => f (eX.symm i) (eY.symm j)
  obtain ⟨P0, hP0⟩ := exists_protocol f'
  have hne : {d | ∃ P : Protocol X' Y', P.depth = d ∧ ∀ i j, P.eval i j = f' i j}.Nonempty :=
    ⟨P0.depth, P0, rfl, hP0⟩
  apply le_csInf hne
  rintro d ⟨P', rfl, hP'⟩
  refine Nat.sInf_le ⟨comapProtocol eX eY P', comapProtocol_depth eX eY P', fun x y => ?_⟩
  rw [comapProtocol_eval, hP']
  simp [f']

private lemma commComplexity_le_of_rank_le_one {X Y : Type} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ 1) :
    commComplexity f ≤ 2 := by
  by_cases hne : ∃ i₀ j₀, f i₀ j₀ = true
  · obtain ⟨i₀, j₀, h0⟩ := hne
    have hrank : Module.finrank ℝ ↥(commMatrix f).mulVecLin.range ≤ 1 := hr
    obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hrank
    have hcol : ∀ j : Y, ∃ c : ℝ, ∀ i : X, commMatrix f i j = c * v.1 i := by
      intro j
      have hw : (fun i => commMatrix f i j) ∈ (commMatrix f).mulVecLin.range := by
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      obtain ⟨c, hc⟩ := hv ⟨fun i => commMatrix f i j, hw⟩
      refine ⟨c, fun i => ?_⟩
      have hci := congrArg (fun w : (commMatrix f).mulVecLin.range => w.1 i) hc
      simpa [Pi.smul_apply, smul_eq_mul] using hci.symm
    choose c hc using hcol
    have hprod1 : c j₀ * v.1 i₀ = 1 := by
      have := hc j₀ i₀
      simp [commMatrix, h0] at this
      exact this.symm
    have hrect : ∀ i j, commMatrix f i j = commMatrix f i₀ j * commMatrix f i j₀ := by
      intro i j
      rw [hc j i, hc j i₀, hc j₀ i]
      calc c j * v.1 i = (c j * v.1 i) * (c j₀ * v.1 i₀) := by rw [hprod1, mul_one]
        _ = (c j * v.1 i₀) * (c j₀ * v.1 i) := by ring
    have hf : ∀ i j, f i j = (f i j₀ && f i₀ j) := by
      intro i j
      have h := hrect i j
      simp only [commMatrix] at h
      cases h1 : f i j <;> cases h2 : f i j₀ <;> cases h3 : f i₀ j <;>
        simp [h1, h2, h3] at h ⊢
    let P : Protocol X Y :=
      .alice (fun x => f x j₀) (.leaf false)
        (.bob (fun y => f i₀ y) (.leaf false) (.leaf true))
    have hPdepth : P.depth = 2 := rfl
    have hPeval : ∀ x y, P.eval x y = f x y := by
      intro x y
      rw [hf x y]
      simp only [P, Protocol.eval]
      rcases Bool.dichotomy (f x j₀) with ha | ha <;>
        rcases Bool.dichotomy (f i₀ y) with hb | hb <;>
        simp [ha, hb]
    exact Nat.sInf_le ⟨P, hPdepth, hPeval⟩
  · have hfalse : ∀ x y, f x y = false := fun x y =>
      Bool.eq_false_iff.mpr (fun h => hne ⟨x, y, h⟩)
    have hle0 : commComplexity f ≤ 0 :=
      Nat.sInf_le ⟨.leaf false, rfl, fun x y => (hfalse x y).symm⟩
    omega

private theorem main : OMA.R_wpc_log_rank_conjecture_R1.H1 := by
  rintro ⟨k, C, -, hFin⟩
  refine ⟨k, max (C : ℝ) 2, ?_⟩
  intro X Y _ _ _ _ f
  let eX := Fintype.equivFin X
  let eY := Fintype.equivFin Y
  let f' : Fin (Fintype.card X) → Fin (Fintype.card Y) → Bool :=
    fun i j => f (eX.symm i) (eY.symm j)
  have hrank : (commMatrix f').rank = (commMatrix f).rank := by
    have hm : commMatrix f' = (commMatrix f).submatrix eX.symm eY.symm := rfl
    rw [hm, Matrix.rank_submatrix]
  have hlog_nonneg : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := by
    rcases Nat.eq_zero_or_pos (commMatrix f).rank with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, Real.logb_zero]
      positivity
    · have h1 : (1 : ℝ) ≤ ((commMatrix f).rank : ℝ) := by exact_mod_cast hpos
      have hlb : 0 ≤ Real.logb 2 ((commMatrix f).rank : ℝ) :=
        Real.logb_nonneg (by norm_num) h1
      exact pow_nonneg hlb k
  have hC2 : (2 : ℝ) ≤ max (C : ℝ) 2 := le_max_right _ _
  have hCC : (C : ℝ) ≤ max (C : ℝ) 2 := le_max_left _ _
  have hC0 : (0 : ℝ) ≤ max (C : ℝ) 2 := le_trans (by norm_num) hC2
  by_cases hr : 2 ≤ (commMatrix f).rank
  · have hFin' := hFin (Fintype.card X) (Fintype.card Y) f' (hrank.symm ▸ hr)
    have hcomp : (commComplexity f : ℝ) ≤ (commComplexity f' : ℝ) := by
      exact_mod_cast commComplexity_le_of_equiv eX eY f
    rw [hrank] at hFin'
    calc (commComplexity f : ℝ)
        ≤ (commComplexity f' : ℝ) := hcomp
      _ ≤ (C : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k := hFin'
      _ ≤ max (C : ℝ) 2 * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hCC hlog_nonneg
      _ ≤ max (C : ℝ) 2 * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k + max (C : ℝ) 2 :=
          le_add_of_nonneg_right hC0
  · have hr1 : (commMatrix f).rank ≤ 1 := by omega
    have hcomp : (commComplexity f : ℝ) ≤ 2 := by
      exact_mod_cast commComplexity_le_of_rank_le_one f hr1
    have hmul : 0 ≤ max (C : ℝ) 2 * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k :=
      mul_nonneg hC0 hlog_nonneg
    linarith

end OMA.WpcLogRankH1

theorem OMA.solution : OMA.R_wpc_log_rank_conjecture_R1.H1 := OMA.WpcLogRankH1.main
