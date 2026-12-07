import OMAStatements.S_arxiv_2502_17274

/-!
# Complete Formal Proof of `arxiv-2502.17274` (Theorem 1)

Proves `OMA.S_arxiv_2502_17274.main` for all `n >= 1`:
1. All complex zeros of `negativeUnitPolynomial n` are real, strictly negative, and simple.
2. For every `N : ℕ`, there exists `r > 0` such that `negativeUnitPolynomial n` has no roots in
   `(-r, 0]` for all `1 <= n < N`.

Structure:
- `OMA.Arxiv250217274Proof`: Reversal bridge to `Q_n` and `T_n`, Part 0 (`1 <= n <= 29` via exact
  dyadic rational sign-alternation witnesses), Part 1 (Regime 1 for `n >= 30`, `1 <= i <= K`,
  `K = floor(0.55 * sqrt n)` via strict log-concavity), stitch upper bound, and final assembly.
- `OMA.Arxiv250217274Part234`: Regime 2 (`n >= 30`, `K + 1 <= i <= n - 1`) via exact zero
  classification of `1 + v * z * exp z = 0`, Mittag-Leffler expansion via Cauchy-Goursat rectangle
  contours, quadratic pole separation, uniform prefactor ratio, phase points, stitch, tail, and
  amplitude bounds.
-/

/-!
# Lean 4 Formalization of `arxiv-2502.17274` — Part 0 (`1 ≤ n ≤ 29`) & Part 1 (Regime 1, `n ≥ 30`)

This file provides a 100% sorry-free, `native_decide`-free formalization of:
1. Exact OMA definitions (`scaledPower`, `negativeUnitPolynomial`, `negativeUnitPolynomialR`,
   `B_lam`, `B`, `Q`, `T`), reversal bridge `eval_T_eq_reversal`, sign-alternation IVT engine,
   and `part1_of_sign_witness`.
2. Part 0 (`part1_le_29`): Complete proof of Part 1 for all `1 ≤ n ≤ 29` via exact dyadic
   rational sign-alternation witnesses checked in pure `ℕ` kernel arithmetic (`decide`).
3. Part 1 (Regime 1 for `n ≥ 30`, `K = ⌊0.55 √n⌋`):
   - Strict log-concavity of `aCoeff n j` (`aCoeff_strictLogConcave`).
   - Explicit strictly increasing points `0 < v1_pt n 1 < ... < v1_pt n K`.
   - Alternating unimodal lower bound and telescopic bound -> `1 < (-1)^i * n! * Q_n(v1_pt n i)`
     for all `1 ≤ i ≤ K_cut n`.
   - Stitch upper bound `v1_pt_K_le` connecting to Regime 2 (`arxiv2502_part234.lean`).
4. Final assembly combinator `main_of_regime2 : Regime2Hypothesis → ConjectureStatement`.
-/

namespace OMA.Arxiv250217274Proof

open Polynomial
open scoped BigOperators Topology

/-! ### Section 1: Exact OMA Definitions, Real Bridge, Exact Degree, and Real-Rootedness Engine -/

noncomputable def scaledPower (k : ℕ) (a : ℂ) : Polynomial ℂ :=
  Polynomial.C (a ^ k / (k.factorial : ℂ)) * Polynomial.X ^ k

noncomputable def negativeUnitPolynomial (n : ℕ) : Polynomial ℂ :=
  (∑ j ∈ Finset.range (n + 1), scaledPower (n - j) ((j : ℂ) + 1)) +
    (∑ j ∈ Finset.range n, scaledPower (n - 1 - j) ((j : ℂ) + 1)) -
    scaledPower n (-1)

def ConjectureStatement : Prop :=
  (∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0) ∧
  (∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
    ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
      ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ))

noncomputable def scaledPowerR (k : ℕ) (a : ℝ) : Polynomial ℝ :=
  Polynomial.C (a ^ k / (k.factorial : ℝ)) * Polynomial.X ^ k

noncomputable def negativeUnitPolynomialR (n : ℕ) : Polynomial ℝ :=
  (∑ j ∈ Finset.range (n + 1), scaledPowerR (n - j) ((j : ℝ) + 1)) +
    (∑ j ∈ Finset.range n, scaledPowerR (n - 1 - j) ((j : ℝ) + 1)) -
    scaledPowerR n (-1)

lemma map_scaledPowerR (k : ℕ) (a : ℝ) :
    (scaledPowerR k a).map (algebraMap ℝ ℂ) = scaledPower k (a : ℂ) := by
  simp [scaledPowerR, scaledPower, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow]

theorem negativeUnitPolynomial_eq_map (n : ℕ) :
    negativeUnitPolynomial n = (negativeUnitPolynomialR n).map (algebraMap ℝ ℂ) := by
  unfold negativeUnitPolynomial negativeUnitPolynomialR
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_sum, map_scaledPowerR]
  congr 1
  · congr 1
    · apply Finset.sum_congr rfl; intro j _; push_cast; rfl
    · apply Finset.sum_congr rfl; intro j _; push_cast; rfl
  · norm_num

lemma coeff_scaledPowerR (k m : ℕ) (a : ℝ) :
    (scaledPowerR k a).coeff m = if m = k then a ^ k / (k.factorial : ℝ) else 0 := by
  simp [scaledPowerR, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]

lemma eval_scaledPowerR (k : ℕ) (a x : ℝ) :
    (scaledPowerR k a).eval x = a ^ k / (k.factorial : ℝ) * x ^ k := by
  simp [scaledPowerR]

lemma eval_negativeUnitPolynomialR_zero {n : ℕ} (hn : 1 ≤ n) :
    (negativeUnitPolynomialR n).eval 0 = 2 := by
  unfold negativeUnitPolynomialR
  simp only [eval_sub, eval_add, eval_finsetSum, eval_scaledPowerR]
  have hzero_n : ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (0 : ℝ) ^ n = 0 := by
    rw [zero_pow (by omega : n ≠ 0), mul_zero]
  have hs1 : ∑ j ∈ Finset.range (n + 1), (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) *
      (0 : ℝ) ^ (n - j) = 1 := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [zero_pow (by omega : n - j ≠ 0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hs2 : ∑ j ∈ Finset.range n, (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ)) *
      (0 : ℝ) ^ (n - 1 - j) = 1 := by
    rw [Finset.sum_eq_single (n - 1)]
    · simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      rw [zero_pow (by omega : n - 1 - j ≠ 0), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  linarith

lemma negativeUnitPolynomialR_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    negativeUnitPolynomialR n ≠ 0 := by
  intro h0
  have h2 := eval_negativeUnitPolynomialR_zero hn
  rw [h0, eval_zero] at h2
  norm_num at h2

lemma negativeUnitPolynomial_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    negativeUnitPolynomial n ≠ 0 := by
  rw [negativeUnitPolynomial_eq_map]
  exact Polynomial.map_ne_zero (negativeUnitPolynomialR_ne_zero hn)

lemma coeff_negativeUnitPolynomialR_gt {n m : ℕ} (hm : n < m) :
    (negativeUnitPolynomialR n).coeff m = 0 := by
  unfold negativeUnitPolynomialR
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_scaledPowerR]
  have h1 : ∑ j ∈ Finset.range (n + 1),
      (if m = n - j then ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
  have h2 : ∑ j ∈ Finset.range n,
      (if m = n - 1 - j then ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
  have h3 : (if m = n then (-1 : ℝ) ^ n / (n.factorial : ℝ) else 0) = 0 := if_neg (by omega)
  rw [h1, h2, h3]; ring

lemma coeff_negativeUnitPolynomialR_self (n : ℕ) :
    (negativeUnitPolynomialR n).coeff n = (1 - (-1 : ℝ) ^ n) / (n.factorial : ℝ) := by
  unfold negativeUnitPolynomialR
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_scaledPowerR, ↓reduceIte]
  have h1 : ∑ j ∈ Finset.range (n + 1),
      (if n = n - j then ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) else 0) =
      1 / (n.factorial : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne
      rw [Finset.mem_range] at hj
      by_cases hn0 : n = 0
      · omega
      · rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h2 : ∑ j ∈ Finset.range n,
      (if n = n - 1 - j then ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j hj; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
  rw [h1, h2]; ring

lemma coeff_negativeUnitPolynomialR_pred {n : ℕ} (hn : 2 ≤ n) :
    (negativeUnitPolynomialR n).coeff (n - 1) =
      ((2 : ℝ) ^ (n - 1) + 1) / ((n - 1).factorial : ℝ) := by
  unfold negativeUnitPolynomialR
  simp only [coeff_sub, coeff_add, finsetSum_coeff, coeff_scaledPowerR]
  have h1 : ∑ j ∈ Finset.range (n + 1),
      (if n - 1 = n - j then ((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) else 0) =
      (2 : ℝ) ^ (n - 1) / ((n - 1).factorial : ℝ) := by
    rw [Finset.sum_eq_single 1]
    · norm_num
    · intro j hj hne; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h2 : ∑ j ∈ Finset.range n,
      (if n - 1 = n - 1 - j then ((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) else 0) =
      1 / ((n - 1).factorial : ℝ) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j hj hne; rw [Finset.mem_range] at hj; rw [if_neg (by omega)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have h3 : (if n - 1 = n then (-1 : ℝ) ^ n / (n.factorial : ℝ) else 0) = 0 := if_neg (by omega)
  rw [h1, h2, h3]; ring

theorem natDegree_negativeUnitPolynomialR_odd {n : ℕ} (hodd : Odd n) :
    (negativeUnitPolynomialR n).natDegree = n := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro m hm; exact coeff_negativeUnitPolynomialR_gt hm
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_negativeUnitPolynomialR_self, hodd.neg_one_pow]
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    positivity

theorem natDegree_negativeUnitPolynomialR_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (negativeUnitPolynomialR n).natDegree = n - 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    by_cases hmn : m = n
    · subst hmn; rw [coeff_negativeUnitPolynomialR_self, heven.neg_one_pow]; ring
    · exact coeff_negativeUnitPolynomialR_gt (by omega)
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_negativeUnitPolynomialR_pred hn]; positivity

theorem part2_of_part1
    (h1 : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0) :
    ∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  have hsingle : ∀ n : ℕ, 1 ≤ n →
      ∃ r : ℝ, 0 < r ∧ ∀ x : ℝ, -r < x → x ≤ 0 → ¬ (negativeUnitPolynomial n).IsRoot (x : ℂ) := by
    intro n hn
    classical
    let S : Finset ℝ := (negativeUnitPolynomial n).roots.toFinset.image (fun z : ℂ => -z.re)
    by_cases hS : S.Nonempty
    · refine ⟨S.min' hS, ?_, ?_⟩
      · rw [Finset.lt_min'_iff]
        intro y hy
        rw [Finset.mem_image] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (negativeUnitPolynomial_ne_zero hn)] at hz
        have := (h1 n hn z hz).2.1
        linarith
      · intro x hx _ hroot
        have hmem : -x ∈ S := by
          rw [Finset.mem_image]
          refine ⟨(x : ℂ), ?_, by simp⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots (negativeUnitPolynomial_ne_zero hn)]
          exact hroot
        have hle : S.min' hS ≤ -x := Finset.min'_le S (-x) hmem
        linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x _ _ hroot
      apply hS
      refine ⟨-x, Finset.mem_image.mpr ⟨(x : ℂ), ?_, by simp⟩⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (negativeUnitPolynomial_ne_zero hn)]
      exact hroot
  intro N
  induction N with
  | zero => exact ⟨1, by norm_num, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ N ih =>
    obtain ⟨r, hr, hall⟩ := ih
    by_cases hN : 1 ≤ N
    · obtain ⟨s, hs, hnew⟩ := hsingle N hN
      refine ⟨min r s, lt_min hr hs, ?_⟩
      intro n hn1 hnN x hx hx0
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hnN) with hlt | rfl
      · exact hall n hn1 hlt x (by linarith [min_le_left r s]) hx0
      · exact hnew x (by linarith [min_le_right r s]) hx0
    · exact ⟨r, hr, fun n hn1 hnN => hall n hn1 (by omega)⟩

theorem complex_roots_real_neg_simple_of_distinct_real_roots
    (p : Polynomial ℝ) (hp : p ≠ 0) (S : Finset ℝ)
    (hcard : S.card = p.natDegree)
    (hroots : ∀ x ∈ S, p.IsRoot x)
    (hneg : ∀ x ∈ S, x < 0) :
    ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (p.map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0 := by
  classical
  set q : Polynomial ℂ := p.map (algebraMap ℝ ℂ)
  have hq_ne : q ≠ 0 := Polynomial.map_ne_zero hp
  have hq_deg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective _
  let SC : Finset ℂ := S.image (fun x : ℝ => (x : ℂ))
  have hSC_card : SC.card = p.natDegree := by
    rw [Finset.card_image_of_injective _ Complex.ofReal_injective, hcard]
  have hSC_sub : SC ⊆ q.roots.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hxS, rfl⟩ := hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]
    dsimp [q]
    rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, Polynomial.eval_map_apply,
        (hroots x hxS).eq_zero, map_zero]
  have hcard_chain : q.roots.toFinset.card ≤ q.roots.card ∧ q.roots.card ≤ p.natDegree :=
    ⟨Multiset.toFinset_card_le _, by rw [← hq_deg]; exact Polynomial.card_roots' q⟩
  have htoFinset_eq : SC = q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hSC_sub (by omega)
  have hcard_eq : q.roots.toFinset.card = q.roots.card := by
    have : p.natDegree ≤ q.roots.toFinset.card := by rw [← htoFinset_eq, hSC_card]
    omega
  have hnodup : q.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard_eq
  intro z hz
  have hz_mem_roots : z ∈ q.roots := (Polynomial.mem_roots hq_ne).mpr hz
  have hz_mem_SC : z ∈ SC := by rw [htoFinset_eq, Multiset.mem_toFinset]; exact hz_mem_roots
  rw [Finset.mem_image] at hz_mem_SC
  obtain ⟨x, hxS, rfl⟩ := hz_mem_SC
  refine ⟨by simp, by simpa using hneg x hxS, ?_⟩
  have hmult1 : q.rootMultiplicity (x : ℂ) = 1 := by
    rw [← Polynomial.count_roots q]
    exact Multiset.nodup_iff_count_eq_one.mp hnodup (x : ℂ) hz_mem_roots
  intro hderiv
  have hge2 : 2 ≤ q.rootMultiplicity (x : ℂ) := by
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hz
    have hr_root : r.IsRoot (x : ℂ) := by
      have hd := congrArg Polynomial.derivative hr
      rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul] at hd
      have hev := congrArg (Polynomial.eval (x : ℂ)) hd
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero] at hev
      rw [hderiv] at hev
      exact hev.symm
    obtain ⟨s, hs⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
    have hdvd2 : (Polynomial.X - Polynomial.C (x : ℂ)) ^ 2 ∣ q := ⟨s, by rw [hr, hs]; ring⟩
    exact (Polynomial.le_rootMultiplicity_iff hq_ne).mpr hdvd2
  omega

theorem exists_distinct_roots_of_sign_alternation (p : Polynomial ℝ) (d : ℕ)
    (pts : Fin (d + 1) → ℝ) (hmono : StrictMono pts)
    (halt : ∀ i : Fin d, p.eval (pts i.castSucc) * p.eval (pts i.succ) < 0) :
    ∃ S : Finset ℝ, S.card = d ∧ (∀ x ∈ S, p.IsRoot x) ∧
      (∀ x ∈ S, pts ⟨0, by omega⟩ < x ∧ x < pts ⟨d, by omega⟩) := by
  have hex : ∀ i : Fin d, ∃ x ∈ Set.Ioo (pts i.castSucc) (pts i.succ), p.IsRoot x := by
    intro i
    have hlt : pts i.castSucc < pts i.succ := hmono Fin.castSucc_lt_succ
    have hprod := halt i
    rcases lt_trichotomy (p.eval (pts i.castSucc)) 0 with hneg | hzero | hpos
    · have hpos2 : 0 < p.eval (pts i.succ) := by nlinarith
      have h0 : (0 : ℝ) ∈ Set.Icc (p.eval (pts i.castSucc)) (p.eval (pts i.succ)) :=
        ⟨le_of_lt hneg, le_of_lt hpos2⟩
      obtain ⟨x, hx_cc, hx_eq⟩ :=
        intermediate_value_Icc (le_of_lt hlt) p.continuous.continuousOn h0
      have hxa : x ≠ pts i.castSucc := fun h => by rw [h] at hx_eq; linarith
      have hxb : x ≠ pts i.succ := fun h => by rw [h] at hx_eq; linarith
      exact ⟨x, ⟨lt_of_le_of_ne hx_cc.1 hxa.symm, lt_of_le_of_ne hx_cc.2 hxb⟩, hx_eq⟩
    · rw [hzero, zero_mul] at hprod; linarith
    · have hneg2 : p.eval (pts i.succ) < 0 := by nlinarith
      have h0 : (0 : ℝ) ∈ Set.Icc (p.eval (pts i.succ)) (p.eval (pts i.castSucc)) :=
        ⟨le_of_lt hneg2, le_of_lt hpos⟩
      obtain ⟨x, hx_cc, hx_eq⟩ :=
        intermediate_value_Icc' (le_of_lt hlt) p.continuous.continuousOn h0
      have hxa : x ≠ pts i.castSucc := fun h => by rw [h] at hx_eq; linarith
      have hxb : x ≠ pts i.succ := fun h => by rw [h] at hx_eq; linarith
      exact ⟨x, ⟨lt_of_le_of_ne hx_cc.1 hxa.symm, lt_of_le_of_ne hx_cc.2 hxb⟩, hx_eq⟩
  choose r hr_oo hr_root using hex
  have hr_strict : StrictMono r := by
    intro i j hij
    have h1 : r i < pts i.succ := (hr_oo i).2
    have h2 : pts i.succ ≤ pts j.castSucc :=
      hmono.monotone (show i.succ ≤ j.castSucc by change i.val + 1 ≤ j.val; exact hij)
    have h3 : pts j.castSucc < r j := (hr_oo j).1
    linarith
  refine ⟨Finset.univ.image r, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hr_strict.injective, Finset.card_fin]
  · intro x hx; rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx; exact hr_root i
  · intro x hx
    rw [Finset.mem_image] at hx; obtain ⟨i, _, rfl⟩ := hx
    have hlo : pts ⟨0, by omega⟩ ≤ pts i.castSucc :=
      hmono.monotone (show (⟨0, by omega⟩ : Fin (d + 1)) ≤ i.castSucc by change 0 ≤ i.val; omega)
    have hhi : pts i.succ ≤ pts ⟨d, by omega⟩ :=
      hmono.monotone (show i.succ ≤ (⟨d, by omega⟩ : Fin (d + 1)) by change i.val + 1 ≤ d; omega)
    exact ⟨lt_of_le_of_lt hlo (hr_oo i).1, lt_of_lt_of_le (hr_oo i).2 hhi⟩

/-! ### Section 2: Appell-Abel Reversal Polynomials `B`, `Q`, `T` & Universal Sign-Witness Bridge -/

noncomputable def B_lam (n : ℕ) (lam : ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (((j : ℝ) + lam) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) *
      Polynomial.X ^ j

noncomputable def B (n : ℕ) : Polynomial ℝ := B_lam n 1

noncomputable def Q (n : ℕ) : Polynomial ℝ := B n - Polynomial.X * B (n - 1)

noncomputable def T (n : ℕ) : Polynomial ℝ :=
  Q n - Polynomial.C ((-1 : ℝ) ^ n / (n.factorial : ℝ))

lemma coeff_B_lam (n j : ℕ) (lam : ℝ) :
    (B_lam n lam).coeff j =
      if j ≤ n then ((j : ℝ) + lam) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j else 0 := by
  unfold B_lam
  rw [finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ n
  · rw [if_pos hj, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; rw [if_neg (Ne.symm hkj)]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [if_neg (by omega)]

lemma eval_B_lam (n : ℕ) (lam v : ℝ) :
    (B_lam n lam).eval v =
      ∑ j ∈ Finset.range (n + 1),
        (((j : ℝ) + lam) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j := by
  unfold B_lam
  simp [eval_finsetSum]

lemma eval_B_lam_zero (n : ℕ) (lam : ℝ) :
    (B_lam n lam).eval 0 = lam ^ n / (n.factorial : ℝ) := by
  rw [eval_B_lam, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; rw [zero_pow hj0, mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

theorem eval_T_eq_reversal {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ≠ 0) :
    (T n).eval v = (-1 : ℝ) ^ n * v ^ n * (negativeUnitPolynomialR n).eval (-1 / v) := by
  unfold T Q B negativeUnitPolynomialR
  simp only [eval_sub, eval_add, eval_mul, eval_X, eval_C, eval_B_lam, eval_finsetSum,
    eval_scaledPowerR]
  have h1 : (-1 : ℝ) ^ n * v ^ n *
      ∑ j ∈ Finset.range (n + 1),
        (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) * (-1 / v) ^ (n - j) =
      ∑ j ∈ Finset.range (n + 1),
        (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv : (-1 / v) ^ (n - j) = (-1 : ℝ) ^ (n - j) / v ^ (n - j) := div_pow (-1) v (n - j)
    have hpow_v : v ^ n / v ^ (n - j) = v ^ j := by
      have hsplit : n - j + j = n := by omega
      rw [div_eq_iff (pow_ne_zero _ hv), ← pow_add, add_comm, hsplit]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ j := by
      have hsplit : n + (n - j) = 2 * (n - j) + j := by omega
      rw [← pow_add, hsplit, pow_add, pow_mul]
      norm_num
    rw [hdiv]
    calc (-1 : ℝ) ^ n * v ^ n * (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) *
            ((-1 : ℝ) ^ (n - j) / v ^ (n - j)))
        = (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) *
            ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - j))) * (v ^ n / v ^ (n - j)) := by ring
      _ = (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j := by
            rw [hsign, hpow_v]
  have h2 : (-1 : ℝ) ^ n * v ^ n *
      ∑ j ∈ Finset.range n,
        (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ)) * (-1 / v) ^ (n - 1 - j) =
      -(v * ∑ j ∈ Finset.range (n - 1 + 1),
        (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j) := by
    have hr : n - 1 + 1 = n := by omega
    rw [hr, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    have hdiv : (-1 / v) ^ (n - 1 - j) = (-1 : ℝ) ^ (n - 1 - j) / v ^ (n - 1 - j) :=
      div_pow (-1) v (n - 1 - j)
    have hpow_v : v ^ n / v ^ (n - 1 - j) = v * v ^ j := by
      have hsplit : n - 1 - j + (j + 1) = n := by omega
      rw [div_eq_iff (pow_ne_zero _ hv), ← pow_succ', ← pow_add, add_comm, hsplit]
    have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1 - j) = -((-1 : ℝ) ^ j) := by
      have hsplit : n + (n - 1 - j) = 2 * (n - 1 - j) + j + 1 := by omega
      rw [← pow_add, hsplit, pow_succ, pow_add, pow_mul]
      norm_num
    rw [hdiv]
    calc (-1 : ℝ) ^ n * v ^ n * (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) *
            ((-1 : ℝ) ^ (n - 1 - j) / v ^ (n - 1 - j)))
        = (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) *
            ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1 - j))) * (v ^ n / v ^ (n - 1 - j)) := by ring
      _ = -(v * ((((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-1 : ℝ) ^ j) *
            v ^ j)) := by rw [hsign, hpow_v]; ring
  have h3 : (-1 : ℝ) ^ n * v ^ n * (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (-1 / v) ^ n) =
      (-1 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [div_pow]
    have hvn : v ^ n ≠ 0 := pow_ne_zero n hv
    have hs : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℝ) ^ n * v ^ n * (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * ((-1 : ℝ) ^ n / v ^ n))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (v ^ n / v ^ n) := by ring
      _ = (-1 : ℝ) ^ n / (n.factorial : ℝ) := by rw [hs, div_self hvn]; ring
  have hdist : (-1 : ℝ) ^ n * v ^ n *
      ((∑ j ∈ Finset.range (n + 1),
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) * (-1 / v) ^ (n - j)) +
       (∑ j ∈ Finset.range n,
          (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ)) * (-1 / v) ^ (n - 1 - j)) -
       ((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (-1 / v) ^ n) =
      ((-1 : ℝ) ^ n * v ^ n *
        ∑ j ∈ Finset.range (n + 1),
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) * (-1 / v) ^ (n - j)) +
      ((-1 : ℝ) ^ n * v ^ n *
        ∑ j ∈ Finset.range n,
          (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ)) * (-1 / v) ^ (n - 1 - j)) -
      ((-1 : ℝ) ^ n * v ^ n * (((-1 : ℝ) ^ n / (n.factorial : ℝ)) * (-1 / v) ^ n)) := by ring
  rw [hdist, h1, h2, h3]
  ring

lemma neg_roots_of_pos_T_roots {n : ℕ} (hn : 1 ≤ n) (S : Finset ℝ)
    (hpos : ∀ v ∈ S, 0 < v) (hroots : ∀ v ∈ S, (T n).IsRoot v) :
    let S' : Finset ℝ := S.image (fun v => -1 / v)
    S'.card = S.card ∧ (∀ x ∈ S', (negativeUnitPolynomialR n).IsRoot x) ∧ (∀ x ∈ S', x < 0) := by
  intro S'
  have hinj : Set.InjOn (fun v : ℝ => -1 / v) (S : Set ℝ) := by
    intro u hu v hv hEq
    have hu0 : u ≠ 0 := ne_of_gt (hpos u hu)
    have hv0 : v ≠ 0 := ne_of_gt (hpos v hv)
    have : -1 * v = -1 * u := by
      have h := (div_eq_div_iff hu0 hv0).mp hEq
      linarith
    linarith
  refine ⟨Finset.card_image_of_injOn hinj, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hvS, rfl⟩ := hx
    have hv0 : v ≠ 0 := ne_of_gt (hpos v hvS)
    have hrev := eval_T_eq_reversal hn hv0
    rw [(hroots v hvS).eq_zero] at hrev
    have hfac : (-1 : ℝ) ^ n * v ^ n ≠ 0 := mul_ne_zero (pow_ne_zero n (by norm_num)) (pow_ne_zero n hv0)
    exact (mul_eq_zero.mp hrev.symm).resolve_left hfac
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, hvS, rfl⟩ := hx
    have hv_pos : 0 < v := hpos v hvS
    exact div_neg_of_neg_of_pos (by norm_num) hv_pos

lemma exists_large_pos_eval_T {n : ℕ} (hn : 1 ≤ n) (L : ℝ) :
    ∃ M : ℝ, L < M ∧ 0 < (-1 : ℝ) ^ n * (T n).eval M := by
  have hcont : ContinuousAt (fun x : ℝ => (negativeUnitPolynomialR n).eval x) 0 :=
    (negativeUnitPolynomialR n).continuous.continuousAt
  have hval0 : (negativeUnitPolynomialR n).eval 0 = 2 := eval_negativeUnitPolynomialR_zero hn
  have hnhds : ∀ᶠ x in 𝓝 (0 : ℝ), (1 : ℝ) < (negativeUnitPolynomialR n).eval x := by
    have h1 : Set.Ioi (1 : ℝ) ∈ 𝓝 ((negativeUnitPolynomialR n).eval 0) := by
      rw [hval0]; exact Ioi_mem_nhds (by norm_num)
    exact hcont.preimage_mem_nhds h1
  rw [Metric.eventually_nhds_iff] at hnhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hnhds
  let M : ℝ := max (L + 1) (2 / δ)
  have hM_gt_L : L < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le (div_pos (by norm_num) hδ_pos) (le_max_right _ _)
  have hM_ne : M ≠ 0 := ne_of_gt hM_pos
  have hdist : dist (-1 / M) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_neg, abs_one, abs_of_pos hM_pos]
    have h2 : 2 / δ ≤ M := le_max_right _ _
    have h1 : 1 / M ≤ δ / 2 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num)]
      have := (div_le_iff₀ hδ_pos).mp h2
      linarith
    linarith
  have hP_pos : 1 < (negativeUnitPolynomialR n).eval (-1 / M) := hδ hdist
  refine ⟨M, hM_gt_L, ?_⟩
  rw [eval_T_eq_reversal hn hM_ne]
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have heq : (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * M ^ n * (negativeUnitPolynomialR n).eval (-1 / M)) =
      M ^ n * (negativeUnitPolynomialR n).eval (-1 / M) := by
    calc (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * M ^ n * (negativeUnitPolynomialR n).eval (-1 / M))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (M ^ n * (negativeUnitPolynomialR n).eval (-1 / M)) := by ring
      _ = M ^ n * (negativeUnitPolynomialR n).eval (-1 / M) := by rw [hsq, one_mul]
  rw [heq]
  have : 0 < M ^ n := pow_pos hM_pos n
  nlinarith

lemma sign_prod_neg {k : ℕ} {a b : ℝ}
    (ha : 0 < (-1 : ℝ) ^ k * a) (hb : 0 < (-1 : ℝ) ^ (k + 1) * b) : a * b < 0 := by
  have hm := mul_pos ha hb
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have heq : ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ (k + 1) * b) = -(a * b) := by
    rw [pow_succ]
    calc ((-1 : ℝ) ^ k * a) * ((-1 : ℝ) ^ k * -1 * b)
        = -(((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (a * b)) := by ring
      _ = -(a * b) := by rw [hsq, one_mul]
  linarith

/-- Universal bridge: `n - 1` strictly increasing positive points where `(-1)^(i+1) * T_n(v_i) > 0`
immediately certify Part 1 of `arxiv-2502.17274` for any `n ≥ 1`. -/
theorem part1_of_sign_witness {n : ℕ} (hn : 1 ≤ n)
    (v : Fin (n - 1) → ℝ) (hpos : ∀ i, 0 < v i) (hmono : StrictMono v)
    (hsign : ∀ i : Fin (n - 1), 0 < (-1 : ℝ) ^ (i.val + 1) * (T n).eval (v i)) :
    ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  rcases Nat.even_or_odd n with heven | hodd
  · have hn2 : 2 ≤ n := by obtain ⟨k, rfl⟩ := heven; omega
    obtain ⟨M, hM_gt, hM_sign⟩ :=
      exists_large_pos_eval_T hn (v ⟨n - 2, by omega⟩)
    let pts : Fin ((n - 1) + 1) → ℝ := fun k =>
      if hk : k.val < n - 1 then v ⟨k.val, hk⟩ else M
    have hpts_mono : StrictMono pts := by
      intro i j hij
      dsimp [pts]
      split_ifs with hi hj
      · exact hmono (show (⟨i.val, hi⟩ : Fin (n - 1)) < ⟨j.val, hj⟩ from hij)
      · have hle : v ⟨i.val, hi⟩ ≤ v ⟨n - 2, by omega⟩ :=
          hmono.monotone (show (⟨i.val, hi⟩ : Fin (n - 1)) ≤ ⟨n - 2, by omega⟩ by
            change i.val ≤ n - 2; omega)
        exact lt_of_le_of_lt hle hM_gt
      · omega
      · omega
    have hpts_sign : ∀ k : Fin ((n - 1) + 1), 0 < (-1 : ℝ) ^ (k.val + 1) * (T n).eval (pts k) := by
      intro k
      dsimp [pts]
      split_ifs with hk
      · exact hsign ⟨k.val, hk⟩
      · have hkeq : k.val + 1 = n := by omega
        rw [hkeq]; exact hM_sign
    obtain ⟨S, hScard, hSroots, hSbounds⟩ :=
      exists_distinct_roots_of_sign_alternation (T n) (n - 1) pts hpts_mono (fun i =>
        sign_prod_neg (k := i.val + 1)
          (hpts_sign i.castSucc)
          (by simpa [Fin.val_succ, Nat.add_assoc] using hpts_sign i.succ))
    have hSpos : ∀ x ∈ S, 0 < x := fun x hx => by
      have h0 : 0 < pts ⟨0, by omega⟩ := by
        have hlt0 : (0 : ℕ) < n - 1 := by omega
        change 0 < (if hk : (0 : ℕ) < n - 1 then v ⟨0, hk⟩ else M)
        rw [dif_pos hlt0]
        exact hpos ⟨0, hlt0⟩
      exact lt_trans h0 (hSbounds x hx).1
    obtain ⟨hcard', hroots', hneg'⟩ := neg_roots_of_pos_T_roots hn S hSpos hSroots
    rw [negativeUnitPolynomial_eq_map]
    exact complex_roots_real_neg_simple_of_distinct_real_roots (negativeUnitPolynomialR n)
      (negativeUnitPolynomialR_ne_zero hn) (S.image (fun x => -1 / x))
      (by rw [hcard', hScard, natDegree_negativeUnitPolynomialR_even hn2 heven]) hroots' hneg'
  · have hbound_L : ∃ L : ℝ, (0 ≤ L) ∧ (∀ i : Fin (n - 1), v i ≤ L) := by
      by_cases hn1 : n = 1
      · exact ⟨0, le_rfl, fun i => absurd i.isLt (by omega)⟩
      · exact ⟨v ⟨n - 2, by omega⟩, le_of_lt (hpos _), fun i =>
          hmono.monotone (show i ≤ ⟨n - 2, by omega⟩ by change i.val ≤ n - 2; omega)⟩
    obtain ⟨L, hL0, hL_ge⟩ := hbound_L
    obtain ⟨M, hM_gt, hM_sign⟩ := exists_large_pos_eval_T hn L
    let pts : Fin (n + 1) → ℝ := fun k =>
      if hk0 : k.val = 0 then 0
      else if hkn : k.val < n then v ⟨k.val - 1, by omega⟩
      else M
    have hpts_mono : StrictMono pts := by
      intro i j hij
      dsimp [pts]
      split_ifs with hi0 hin hj0 hjn hjn2
      · omega
      · exact hpos ⟨j.val - 1, by omega⟩
      · linarith
      · omega
      · exact hmono (show (⟨i.val - 1, by omega⟩ : Fin (n - 1)) < ⟨j.val - 1, by omega⟩ by
          change i.val - 1 < j.val - 1; omega)
      · exact lt_of_le_of_lt (hL_ge ⟨i.val - 1, by omega⟩) hM_gt
      · omega
      · omega
      · omega
    have hpts_sign : ∀ k : Fin (n + 1), 0 < (-1 : ℝ) ^ k.val * (T n).eval (pts k) := by
      intro k
      dsimp [pts]
      split_ifs with hk0 hkn
      · rw [hk0, pow_zero, one_mul]
        unfold T Q B
        simp only [eval_sub, eval_mul, eval_X, eval_C, eval_B_lam_zero, zero_mul, sub_zero, one_pow]
        rw [hodd.neg_one_pow]
        have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
        have : 1 / (n.factorial : ℝ) - -1 / (n.factorial : ℝ) = 2 / (n.factorial : ℝ) := by ring
        rw [this]; positivity
      · have h := hsign ⟨k.val - 1, by omega⟩
        have heq : k.val - 1 + 1 = k.val := by omega
        simpa [heq] using h
      · have hkeq : k.val = n := by omega
        rw [hkeq]; exact hM_sign
    obtain ⟨S, hScard, hSroots, hSbounds⟩ :=
      exists_distinct_roots_of_sign_alternation (T n) n pts hpts_mono (fun i =>
        sign_prod_neg (k := i.val) (hpts_sign i.castSucc) (hpts_sign i.succ))
    have hSpos : ∀ x ∈ S, 0 < x := fun x hx => by
      have h0 : pts ⟨0, by omega⟩ = 0 := by simp [pts]
      rw [h0] at hSbounds
      exact (hSbounds x hx).1
    obtain ⟨hcard', hroots', hneg'⟩ := neg_roots_of_pos_T_roots hn S hSpos hSroots
    rw [negativeUnitPolynomial_eq_map]
    exact complex_roots_real_neg_simple_of_distinct_real_roots (negativeUnitPolynomialR n)
      (negativeUnitPolynomialR_ne_zero hn) (S.image (fun x => -1 / x))
      (by rw [hcard', hScard, natDegree_negativeUnitPolynomialR_odd hodd]) hroots' hneg'

/-! ### Section 3: Part 0 — Complete Proof for `1 ≤ n ≤ 29` via Exact Dyadic Kernel Arithmetic -/

def fallFac : ℕ → ℕ → ℕ
  | _, 0 => 1
  | n, j + 1 => fallFac n j * (n - j)

lemma fallFac_mul_factorial {n j : ℕ} (hj : j ≤ n) :
    fallFac n j * (n - j).factorial = n.factorial := by
  induction j with
  | zero => simp [fallFac]
  | succ j ih =>
    have hstep : (n - j) * (n - (j + 1)).factorial = (n - j).factorial := by
      have hsub : n - j = (n - (j + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
    calc fallFac n (j + 1) * (n - (j + 1)).factorial
        = fallFac n j * ((n - j) * (n - (j + 1)).factorial) := by simp [fallFac, Nat.mul_assoc]
      _ = fallFac n j * (n - j).factorial := by rw [hstep]
      _ = n.factorial := ih (by omega)

lemma fallFac_cast_eq {n j : ℕ} (hj : j ≤ n) :
    (fallFac n j : ℝ) = (n.factorial : ℝ) / ((n - j).factorial : ℝ) := by
  have hfac : ((n - j).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hfac]
  exact_mod_cast fallFac_mul_factorial hj

def pow2Step (e : ℕ) : ℕ :=
  (2 ^ 16) ^ (e / 16) * 2 ^ (e % 16)

lemma pow2Step_eq (e : ℕ) : pow2Step e = 2 ^ e := by
  unfold pow2Step
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

def termNat (n p k j : ℕ) : ℕ :=
  fallFac n j * ((j + 1) ^ (n - j) + j ^ (n - j)) * p ^ j * pow2Step (k * (n - j))

def sumEven (n p k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sumEven n p k j + if (j + 1) % 2 = 0 then termNat n p k (j + 1) else 0

def sumOdd (n p k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => sumOdd n p k j + if (j + 1) % 2 = 1 then termNat n p k (j + 1) else 0

def posSum (n p k : ℕ) : ℕ :=
  (if n % 2 = 1 then 2 * pow2Step (k * n) else 0) + sumEven n p k n

def negSum (n p k : ℕ) : ℕ :=
  sumOdd n p k n

lemma sumEven_sub_sumOdd (n p k m : ℕ) :
    (sumEven n p k m : ℝ) - (sumOdd n p k m : ℝ) =
      ∑ j ∈ Finset.Icc 1 m, (-1 : ℝ) ^ j * (termNat n p k j : ℝ) := by
  induction m with
  | zero => simp [sumEven, sumOdd]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    simp only [sumEven, sumOdd]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with hev | hodd
    · have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
        obtain ⟨q, hq⟩ : Even (m + 1) := Nat.even_iff.mpr hev
        exact (show Even (m + 1) from ⟨q, hq⟩).neg_one_pow
      rw [if_pos hev, if_neg (by omega), hpow]
      push_cast
      linarith
    · have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
        have ho : Odd (m + 1) := Nat.odd_iff.mpr hodd
        exact ho.neg_one_pow
      rw [if_neg (by omega), if_pos hodd, hpow]
      push_cast
      linarith

/-- Coefficient sequence `aCoeff n j` such that
`n! * Q_n(v) = ∑ j ∈ range (n + 1), (-1)^j * aCoeff n j * v^j`. -/
noncomputable def aCoeff (n j : ℕ) : ℝ :=
  if j = 0 then 1
  else ((n.factorial : ℝ) / ((n - j).factorial : ℝ)) *
    (((j : ℝ) + 1) ^ (n - j) + (j : ℝ) ^ (n - j))

lemma factorial_mul_eval_Q {n : ℕ} (hn : 1 ≤ n) (v : ℝ) :
    (n.factorial : ℝ) * (Q n).eval v =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ j * aCoeff n j * v ^ j := by
  unfold Q B
  simp only [eval_sub, eval_mul, eval_X, eval_B_lam]
  have hB1 : (∑ j ∈ Finset.range (n + 1),
      (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j) =
      1 / (n.factorial : ℝ) +
      ∑ j ∈ Finset.range n,
        (((j + 1 : ℕ) + 1 : ℝ) ^ (n - (j + 1)) / ((n - (j + 1)).factorial : ℝ) *
          (-1 : ℝ) ^ (j + 1)) * v ^ (j + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hB2 : v * (∑ j ∈ Finset.range (n - 1 + 1),
      (((j : ℝ) + 1) ^ (n - 1 - j) / ((n - 1 - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j) =
      -(∑ j ∈ Finset.range n,
        (((j + 1 : ℕ) : ℝ) ^ (n - (j + 1)) / ((n - (j + 1)).factorial : ℝ) *
          (-1 : ℝ) ^ (j + 1)) * v ^ (j + 1)) := by
    have hr : n - 1 + 1 = n := by omega
    rw [hr, Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hsub : n - 1 - j = n - (j + 1) := by omega
    rw [hsub, pow_succ (-1 : ℝ) j, pow_succ v j]
    push_cast
    ring
  rw [hB1, hB2, sub_neg_eq_add, add_assoc, ← Finset.sum_add_distrib, mul_add]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
  have h0 : (n.factorial : ℝ) * (1 / (n.factorial : ℝ)) = (-1 : ℝ) ^ 0 * aCoeff n 0 * v ^ 0 := by
    simp only [aCoeff, ↓reduceIte, pow_zero, mul_one]
    field_simp [hfac_ne]
  rw [h0, Finset.mul_sum]
  rw [Finset.sum_range_succ' (f := fun j => (-1 : ℝ) ^ j * aCoeff n j * v ^ j)]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [aCoeff, Nat.succ_ne_zero, ↓reduceIte]
  push_cast
  ring

lemma posSum_sub_negSum_eq_eval_T {n : ℕ} (hn : 1 ≤ n) (p k : ℕ) :
    (posSum n p k : ℝ) - (negSum n p k : ℝ) =
      (n.factorial : ℝ) * ((2 : ℝ) ^ k) ^ n * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k) := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k_pos
  have hT : (n.factorial : ℝ) * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k) =
      (1 - (-1 : ℝ) ^ n) +
      ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j * aCoeff n j * ((p : ℝ) / (2 : ℝ) ^ k) ^ j := by
    unfold T
    rw [eval_sub, eval_C, mul_sub, factorial_mul_eval_Q hn]
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := by positivity
    have hconst : (n.factorial : ℝ) * ((-1 : ℝ) ^ n / (n.factorial : ℝ)) = (-1 : ℝ) ^ n := by
      field_simp [hfac_ne]
    rw [hconst, Finset.sum_range_succ']
    have hterm0 : (-1 : ℝ) ^ 0 * aCoeff n 0 * ((p : ℝ) / (2 : ℝ) ^ k) ^ 0 = 1 := by
      simp [aCoeff]
    rw [hterm0]
    have hIcc : ∑ j ∈ Finset.range n, (-1 : ℝ) ^ (j + 1) * aCoeff n (j + 1) *
        ((p : ℝ) / (2 : ℝ) ^ k) ^ (j + 1) =
        ∑ j ∈ Finset.Icc 1 n, (-1 : ℝ) ^ j * aCoeff n j * ((p : ℝ) / (2 : ℝ) ^ k) ^ j := by
      symm
      apply Finset.sum_nbij (fun j => j - 1)
      · intro j hj
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
        dsimp only at hab; omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_range] at hj
        exact ⟨j + 1, by simp only [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        have : j - 1 + 1 = j := by omega
        rw [this]
    rw [hIcc]
    ring
  have hrhs : (n.factorial : ℝ) * ((2 : ℝ) ^ k) ^ n * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k) =
      ((2 : ℝ) ^ k) ^ n * ((n.factorial : ℝ) * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k)) := by ring
  rw [hrhs, hT, mul_add, Finset.mul_sum]
  unfold posSum negSum
  push_cast
  rw [add_sub_assoc, sumEven_sub_sumOdd]
  congr 1
  · rcases Nat.mod_two_eq_zero_or_one n with hev | hodd
    · have hpow : (-1 : ℝ) ^ n = 1 := (Nat.even_iff.mpr hev).neg_one_pow
      rw [if_neg (by omega), hpow]; norm_num
    · have hpow : (-1 : ℝ) ^ n = -1 := (Nat.odd_iff.mpr hodd).neg_one_pow
      rw [if_pos hodd, pow2Step_eq, hpow]
      push_cast
      rw [pow_mul]
      ring
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hj0 : j ≠ 0 := by omega
    simp only [termNat, pow2Step_eq, aCoeff, if_neg hj0]
    push_cast
    rw [fallFac_cast_eq hj.2, div_pow, pow_mul]
    have hpow2 : ((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ k) ^ j = ((2 : ℝ) ^ k) ^ (n - j) := by
      have hsp : n - j + j = n := by omega
      rw [div_eq_iff (pow_ne_zero j h2k_ne), ← pow_add, hsp]
    calc (-1 : ℝ) ^ j *
          ((n.factorial : ℝ) / ((n - j).factorial : ℝ) *
            (((j : ℝ) + 1) ^ (n - j) + (j : ℝ) ^ (n - j)) *
            (p : ℝ) ^ j * ((2 : ℝ) ^ k) ^ (n - j))
        = (((2 : ℝ) ^ k) ^ n / ((2 : ℝ) ^ k) ^ j) *
          ((-1 : ℝ) ^ j *
            ((n.factorial : ℝ) / ((n - j).factorial : ℝ) *
              (((j : ℝ) + 1) ^ (n - j) + (j : ℝ) ^ (n - j))) * (p : ℝ) ^ j) := by
          rw [hpow2]; ring
      _ = ((2 : ℝ) ^ k) ^ n *
          ((-1 : ℝ) ^ j *
            ((n.factorial : ℝ) / ((n - j).factorial : ℝ) *
              (((j : ℝ) + 1) ^ (n - j) + (j : ℝ) ^ (n - j))) *
            ((p : ℝ) ^ j / ((2 : ℝ) ^ k) ^ j)) := by ring

def checkPair (n i p k : ℕ) : Bool :=
  decide (0 < p) && if i % 2 = 0 then decide (negSum n p k < posSum n p k)
    else decide (posSum n p k < negSum n p k)

def checkChain (n : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | _, _, _, [] => true
  | i, p0, k0, (p, k) :: rest =>
      decide (p0 * 2 ^ k < p * 2 ^ k0) && checkPair n i p k && checkChain n (i + 1) p k rest

def checkWits (n : ℕ) (wits : List (ℕ × ℕ)) : Bool :=
  decide (wits.length = n - 1) &&
  match wits with
  | [] => true
  | (p0, k0) :: rest => checkPair n 1 p0 k0 && checkChain n 2 p0 k0 rest

lemma dyadic_pos_of_checkPair {n i p k : ℕ} (hn : 1 ≤ n) (h : checkPair n i p k = true) :
    0 < (p : ℝ) / (2 : ℝ) ^ k ∧
    0 < (-1 : ℝ) ^ i * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k) := by
  unfold checkPair at h
  rw [Bool.and_eq_true] at h
  have hp_pos : 0 < p := of_decide_eq_true h.1
  refine ⟨div_pos (Nat.cast_pos.mpr hp_pos) (by positivity), ?_⟩
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) * ((2 : ℝ) ^ k) ^ n := by positivity
  have heq := posSum_sub_negSum_eq_eval_T hn p k
  have hsign_diff : 0 < (-1 : ℝ) ^ i * ((posSum n p k : ℝ) - (negSum n p k : ℝ)) := by
    rcases Nat.mod_two_eq_zero_or_one i with hev | hodd
    · rw [if_pos hev] at h
      have hlt : negSum n p k < posSum n p k := of_decide_eq_true h.2
      have hltR : (negSum n p k : ℝ) < (posSum n p k : ℝ) := Nat.cast_lt.mpr hlt
      rw [(Nat.even_iff.mpr hev).neg_one_pow, one_mul]; linarith
    · rw [if_neg (by omega)] at h
      have hlt : posSum n p k < negSum n p k := of_decide_eq_true h.2
      have hltR : (posSum n p k : ℝ) < (negSum n p k : ℝ) := Nat.cast_lt.mpr hlt
      rw [(Nat.odd_iff.mpr hodd).neg_one_pow]; linarith
  rw [heq] at hsign_diff
  have hfact : (-1 : ℝ) ^ i * ((n.factorial : ℝ) * ((2 : ℝ) ^ k) ^ n *
      (T n).eval ((p : ℝ) / (2 : ℝ) ^ k)) =
      ((n.factorial : ℝ) * ((2 : ℝ) ^ k) ^ n) *
      ((-1 : ℝ) ^ i * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k)) := by ring
  rw [hfact] at hsign_diff
  nlinarith

lemma dyadic_lt_of_nat {p0 k0 p k : ℕ} (h : p0 * 2 ^ k < p * 2 ^ k0) :
    (p0 : ℝ) / (2 : ℝ) ^ k0 < (p : ℝ) / (2 : ℝ) ^ k := by
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma checkChain_sound {n : ℕ} (hn : 1 ≤ n) :
    ∀ (L : List (ℕ × ℕ)) (i p0 k0 : ℕ),
      checkChain n i p0 k0 L = true →
      (∀ (j : ℕ) (hj : j < L.length),
        let (p, k) := L[j]
        (p0 : ℝ) / (2 : ℝ) ^ k0 < (p : ℝ) / (2 : ℝ) ^ k ∧
        0 < (p : ℝ) / (2 : ℝ) ^ k ∧
        0 < (-1 : ℝ) ^ (i + j) * (T n).eval ((p : ℝ) / (2 : ℝ) ^ k)) ∧
      (∀ (j1 j2 : ℕ) (h1 : j1 < L.length) (h2 : j2 < L.length), j1 < j2 →
        (L[j1].1 : ℝ) / (2 : ℝ) ^ L[j1].2 < (L[j2].1 : ℝ) / (2 : ℝ) ^ L[j2].2) := by
  intro L
  induction L with
  | nil =>
    intro i p0 k0 _
    exact ⟨fun j hj => by simp at hj, fun j1 _ h1 _ _ => by simp at h1⟩
  | cons hd tl ih =>
    rcases hd with ⟨p, k⟩
    intro i p0 k0 h
    simp only [checkChain, Bool.and_eq_true] at h
    have hlt0 : (p0 : ℝ) / (2 : ℝ) ^ k0 < (p : ℝ) / (2 : ℝ) ^ k :=
      dyadic_lt_of_nat (of_decide_eq_true h.1.1)
    have hpair := dyadic_pos_of_checkPair hn h.1.2
    obtain ⟨htl_elem, htl_mono⟩ := ih (i + 1) p k h.2
    refine ⟨?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, add_zero]
        exact ⟨hlt0, hpair.1, hpair.2⟩
      | succ j' =>
        have hj' : j' < tl.length := by simpa using hj
        have hrec := htl_elem j' hj'
        have heq : i + (j' + 1) = (i + 1) + j' := by omega
        simp only [List.getElem_cons_succ, heq]
        exact ⟨lt_trans hlt0 hrec.1, hrec.2.1, hrec.2.2⟩
    · intro j1 j2 h1 h2 h12
      cases j1 with
      | zero =>
        cases j2 with
        | zero => omega
        | succ j2' =>
          have hj2' : j2' < tl.length := by simpa using h2
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          exact (htl_elem j2' hj2').1
      | succ j1' =>
        cases j2 with
        | zero => omega
        | succ j2' =>
          exact htl_mono j1' j2' (by simpa using h1) (by simpa using h2) (by omega)

theorem part1_of_checkWits {n : ℕ} (hn : 1 ≤ n) (wits : List (ℕ × ℕ))
    (h : checkWits n wits = true) :
    ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  unfold checkWits at h
  rw [Bool.and_eq_true] at h
  have hlen : wits.length = n - 1 := of_decide_eq_true h.1
  let v : Fin (n - 1) → ℝ := fun i =>
    let pair := wits[i.val]'(by omega)
    (pair.1 : ℝ) / (2 : ℝ) ^ pair.2
  apply part1_of_sign_witness hn v
  · intro i
    cases wits with
    | nil =>
      have hi := i.isLt
      simp at hlen; omega
    | cons hd tl =>
      rcases hd with ⟨p0, k0⟩
      have h2 := h.2
      simp only [Bool.and_eq_true] at h2
      have h0 := dyadic_pos_of_checkPair hn h2.1
      have htl := (checkChain_sound hn tl 2 p0 k0 h2.2).1
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => simpa [v] using h0.1
      | succ j => simpa [v] using (htl j (by simp at hlen; omega)).2.1
  · intro i j hij
    cases wits with
    | nil =>
      have hi := i.isLt
      simp at hlen; omega
    | cons hd tl =>
      rcases hd with ⟨p0, k0⟩
      have h2 := h.2
      simp only [Bool.and_eq_true] at h2
      obtain ⟨htl_elem, htl_mono⟩ := checkChain_sound hn tl 2 p0 k0 h2.2
      rcases i with ⟨iv, hiv⟩
      rcases j with ⟨jv, hjv⟩
      change iv < jv at hij
      cases iv with
      | zero =>
        cases jv with
        | zero => omega
        | succ j' => simpa [v] using (htl_elem j' (by simp at hlen; omega)).1
      | succ i' =>
        cases jv with
        | zero => omega
        | succ j' =>
          simpa [v] using htl_mono i' j' (by simp at hlen; omega) (by simp at hlen; omega) (by omega)
  · intro i
    cases wits with
    | nil =>
      have hi := i.isLt
      simp at hlen; omega
    | cons hd tl =>
      rcases hd with ⟨p0, k0⟩
      have h2 := h.2
      simp only [Bool.and_eq_true] at h2
      have h0 := dyadic_pos_of_checkPair hn h2.1
      have htl := (checkChain_sound hn tl 2 p0 k0 h2.2).1
      rcases i with ⟨iv, hiv⟩
      cases iv with
      | zero => simpa [v] using h0.2
      | succ j =>
        have hrec := (htl j (by simp at hlen; omega)).2.2
        have heq : 2 + j = j + 1 + 1 := by omega
        simpa [v, heq] using hrec

def dyadicWits : ℕ → List (ℕ × ℕ)
  | 1 => []
  | 2 => [(3, 2)]
  | 3 => [(5, 4), (5, 2)]
  | 4 => [(5, 5), (3, 2), (7, 2)]
  | 5 => [(5, 6), (3, 3), (1, 0), (2, 0)]
  | 6 => [(3, 6), (1, 2), (3, 2), (3, 1), (2, 0)]
  | 7 => [(3, 7), (5, 5), (7, 4), (1, 0), (7, 2), (9, 2)]
  | 8 => [(7, 9), (3, 5), (5, 4), (5, 3), (5, 2), (7, 2), (5, 1)]
  | 9 => [(1, 7), (1, 4), (7, 5), (1, 1), (7, 3), (3, 1), (2, 0), (5, 1)]
  | 10 => [(5, 10), (5, 7), (5, 5), (3, 3), (5, 3), (1, 0), (3, 1), (2, 0), (5, 1)]
  | 11 => [(3, 10), (7, 8), (7, 6), (1, 2), (1, 1), (7, 3), (5, 2), (7, 2), (2, 0), (5, 1)]
  | 12 => [(7, 12), (5, 8), (5, 6), (3, 4), (3, 3), (5, 3), (1, 0), (3, 1), (2, 0), (9, 2), (5, 1)]
  | 13 => [(1, 10), (7, 9), (7, 7), (5, 5), (5, 4), (1, 1), (7, 3), (5, 2), (3, 1), (2, 0), (9, 2), (5, 1)]
  | 14 => [(5, 13), (5, 9), (5, 7), (7, 6), (7, 5), (7, 4), (5, 3), (1, 0), (5, 2), (7, 2), (2, 0), (9, 2), (5, 1)]
  | 15 => [(7, 14), (3, 9), (1, 5), (5, 6), (3, 4), (5, 4), (1, 1), (3, 2), (1, 0), (3, 1), (7, 2), (2, 0), (5, 1), (21, 3)]
  | 16 => [(1, 12), (1, 8), (3, 7), (1, 4), (5, 5), (1, 2), (7, 4), (5, 3), (7, 3), (5, 2), (3, 1), (2, 0), (9, 2), (5, 1), (21, 3)]
  | 17 => [(5, 15), (3, 10), (1, 6), (3, 6), (7, 6), (7, 5), (3, 3), (1, 1), (3, 2), (1, 0), (5, 2), (7, 2), (2, 0), (9, 2), (5, 1), (21, 3)]
  | 18 => [(3, 15), (1, 9), (3, 8), (5, 7), (3, 5), (3, 4), (5, 4), (7, 4), (5, 3), (7, 3), (5, 2), (3, 1), (7, 2), (2, 0), (9, 2), (5, 1), (21, 3)]
  | 19 => [(1, 14), (3, 11), (1, 7), (1, 5), (5, 6), (5, 5), (1, 2), (3, 3), (1, 1), (3, 2), (1, 0), (5, 2), (3, 1), (7, 2), (2, 0), (9, 2), (5, 1), (21, 3)]
  | 20 => [(5, 17), (1, 10), (7, 10), (3, 7), (7, 7), (7, 6), (3, 4), (5, 4), (1, 1), (5, 3), (7, 3), (1, 0), (11, 3), (7, 2), (2, 0), (17, 3), (9, 2), (5, 1), (21, 3)]
  | 21 => [(3, 17), (3, 12), (5, 10), (5, 8), (3, 6), (3, 5), (5, 5), (1, 2), (3, 3), (9, 4), (3, 2), (1, 0), (5, 2), (3, 1), (7, 2), (2, 0), (9, 2), (19, 3), (5, 1), (21, 3)]
  | 22 => [(1, 16), (1, 11), (1, 8), (7, 9), (5, 7), (5, 6), (1, 3), (7, 5), (5, 4), (1, 1), (5, 3), (7, 3), (1, 0), (5, 2), (3, 1), (7, 2), (2, 0), (9, 2), (19, 3), (5, 1), (21, 3)]
  | 23 => [(5, 19), (3, 13), (3, 10), (3, 8), (1, 5), (1, 4), (7, 6), (3, 4), (5, 4), (7, 4), (9, 4), (3, 2), (1, 0), (5, 2), (11, 3), (13, 3), (7, 2), (2, 0), (9, 2), (5, 1), (41, 4), (21, 3)]
  | 24 => [(3, 19), (1, 12), (1, 9), (1, 7), (3, 7), (7, 7), (3, 5), (5, 5), (1, 2), (3, 3), (1, 1), (5, 3), (7, 3), (1, 0), (5, 2), (3, 1), (7, 2), (2, 0), (17, 3), (9, 2), (5, 1), (21, 3), (43, 4)]
  | 25 => [(1, 18), (3, 14), (3, 11), (7, 10), (5, 8), (3, 6), (5, 6), (1, 3), (7, 5), (5, 4), (7, 4), (5, 3), (3, 2), (7, 3), (9, 3), (5, 2), (3, 1), (7, 2), (2, 0), (17, 3), (9, 2), (5, 1), (21, 3), (43, 4)]
  | 26 => [(5, 21), (1, 13), (5, 12), (5, 10), (1, 6), (5, 7), (1, 4), (1, 3), (3, 4), (1, 2), (3, 3), (1, 1), (5, 3), (7, 3), (1, 0), (5, 2), (11, 3), (3, 1), (7, 2), (2, 0), (9, 2), (19, 3), (5, 1), (21, 3), (43, 4)]
  | 27 => [(7, 22), (3, 15), (7, 13), (1, 8), (7, 9), (1, 5), (7, 7), (3, 5), (5, 5), (7, 5), (5, 4), (7, 4), (5, 3), (3, 2), (7, 3), (1, 0), (5, 2), (3, 1), (7, 2), (15, 3), (2, 0), (9, 2), (19, 3), (5, 1), (21, 3), (43, 4)]
  | 28 => [(1, 20), (1, 14), (3, 12), (7, 11), (5, 9), (3, 7), (3, 6), (5, 6), (1, 3), (7, 5), (5, 4), (3, 3), (1, 1), (5, 3), (3, 2), (1, 0), (9, 3), (5, 2), (3, 1), (7, 2), (2, 0), (17, 3), (9, 2), (19, 3), (5, 1), (21, 3), (43, 4)]
  | 29 => [(5, 23), (3, 16), (1, 11), (5, 11), (1, 7), (5, 8), (5, 7), (5, 6), (1, 3), (3, 4), (1, 2), (3, 3), (7, 4), (5, 3), (3, 2), (7, 3), (1, 0), (5, 2), (11, 3), (3, 1), (7, 2), (2, 0), (17, 3), (9, 2), (19, 3), (5, 1), (21, 3), (43, 4)]
  | _ => []

private lemma checkWits_1 : checkWits 1 (dyadicWits 1) = true := by decide +kernel
private lemma checkWits_2 : checkWits 2 (dyadicWits 2) = true := by decide +kernel
private lemma checkWits_3 : checkWits 3 (dyadicWits 3) = true := by decide +kernel
private lemma checkWits_4 : checkWits 4 (dyadicWits 4) = true := by decide +kernel
private lemma checkWits_5 : checkWits 5 (dyadicWits 5) = true := by decide +kernel
private lemma checkWits_6 : checkWits 6 (dyadicWits 6) = true := by decide +kernel
private lemma checkWits_7 : checkWits 7 (dyadicWits 7) = true := by decide +kernel
private lemma checkWits_8 : checkWits 8 (dyadicWits 8) = true := by decide +kernel
private lemma checkWits_9 : checkWits 9 (dyadicWits 9) = true := by decide +kernel
private lemma checkWits_10 : checkWits 10 (dyadicWits 10) = true := by decide +kernel
private lemma checkWits_11 : checkWits 11 (dyadicWits 11) = true := by decide +kernel
private lemma checkWits_12 : checkWits 12 (dyadicWits 12) = true := by decide +kernel
private lemma checkWits_13 : checkWits 13 (dyadicWits 13) = true := by decide +kernel
private lemma checkWits_14 : checkWits 14 (dyadicWits 14) = true := by decide +kernel
private lemma checkWits_15 : checkWits 15 (dyadicWits 15) = true := by decide +kernel
private lemma checkWits_16 : checkWits 16 (dyadicWits 16) = true := by decide +kernel
private lemma checkWits_17 : checkWits 17 (dyadicWits 17) = true := by decide +kernel
private lemma checkWits_18 : checkWits 18 (dyadicWits 18) = true := by decide +kernel
private lemma checkWits_19 : checkWits 19 (dyadicWits 19) = true := by decide +kernel
private lemma checkWits_20 : checkWits 20 (dyadicWits 20) = true := by decide +kernel
private lemma checkWits_21 : checkWits 21 (dyadicWits 21) = true := by decide +kernel
private lemma checkWits_22 : checkWits 22 (dyadicWits 22) = true := by decide +kernel
private lemma checkWits_23 : checkWits 23 (dyadicWits 23) = true := by decide +kernel
private lemma checkWits_24 : checkWits 24 (dyadicWits 24) = true := by decide +kernel
private lemma checkWits_25 : checkWits 25 (dyadicWits 25) = true := by decide +kernel
private lemma checkWits_26 : checkWits 26 (dyadicWits 26) = true := by decide +kernel
private lemma checkWits_27 : checkWits 27 (dyadicWits 27) = true := by decide +kernel
private lemma checkWits_28 : checkWits 28 (dyadicWits 28) = true := by decide +kernel
private lemma checkWits_29 : checkWits 29 (dyadicWits 29) = true := by decide +kernel

theorem part1_le_29 (n : ℕ) (h1 : 1 ≤ n) (h29 : n ≤ 29) :
    ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  have hchk : checkWits n (dyadicWits n) = true := by
    match n with
    | 1 => exact checkWits_1
    | 2 => exact checkWits_2
    | 3 => exact checkWits_3
    | 4 => exact checkWits_4
    | 5 => exact checkWits_5
    | 6 => exact checkWits_6
    | 7 => exact checkWits_7
    | 8 => exact checkWits_8
    | 9 => exact checkWits_9
    | 10 => exact checkWits_10
    | 11 => exact checkWits_11
    | 12 => exact checkWits_12
    | 13 => exact checkWits_13
    | 14 => exact checkWits_14
    | 15 => exact checkWits_15
    | 16 => exact checkWits_16
    | 17 => exact checkWits_17
    | 18 => exact checkWits_18
    | 19 => exact checkWits_19
    | 20 => exact checkWits_20
    | 21 => exact checkWits_21
    | 22 => exact checkWits_22
    | 23 => exact checkWits_23
    | 24 => exact checkWits_24
    | 25 => exact checkWits_25
    | 26 => exact checkWits_26
    | 27 => exact checkWits_27
    | 28 => exact checkWits_28
    | 29 => exact checkWits_29
    | 0 => omega
    | m + 30 => omega
  exact part1_of_checkWits h1 (dyadicWits n) hchk

/-! ### Section 4: Part 1 — Regime 1 (`n ≥ 30`, `K = ⌊0.55 √n⌋`, `1 ≤ i ≤ K`) -/

noncomputable def K_cut (n : ℕ) : ℕ :=
  Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))

lemma K_cut_le_real (n : ℕ) : (K_cut n : ℝ) ≤ (55 : ℝ) / 100 * Real.sqrt (n : ℝ) :=
  Nat.floor_le (by positivity)

lemma K_cut_gt_sub_one (n : ℕ) : (55 : ℝ) / 100 * Real.sqrt (n : ℝ) - 1 < (K_cut n : ℝ) :=
  Nat.sub_one_lt_floor _

lemma K_cut_ge_three {n : ℕ} (hn : 30 ≤ n) : 3 ≤ K_cut n := by
  unfold K_cut
  apply Nat.le_floor
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (60 / 11 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num
    linarith
  linarith

lemma K_cut_add_two_le {n : ℕ} (hn : 30 ≤ n) : K_cut n + 2 ≤ n := by
  have hk := K_cut_le_real n
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_nonneg : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hs_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hlt : (K_cut n : ℝ) + 2 ≤ (n : ℝ) := by nlinarith
  exact_mod_cast hlt

lemma aCoeff_pos (n j : ℕ) : 0 < aCoeff n j := by
  unfold aCoeff
  split_ifs with h0
  · norm_num
  · positivity

private lemma aCoeff_one {n : ℕ} (hn : 1 ≤ n) :
    aCoeff n 1 = (n : ℝ) * ((2 : ℝ) ^ (n - 1) + 1) := by
  simp only [aCoeff, one_ne_zero, ↓reduceIte, Nat.cast_one, one_pow]
  have hfac : (n.factorial : ℝ) / ((n - 1).factorial : ℝ) = (n : ℝ) := by
    have hsub : n = (n - 1) + 1 := by omega
    have hne : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hne]
    conv_lhs => rw [hsub, Nat.factorial_succ]
    push_cast
    rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast hsub.symm]
  rw [hfac]; norm_num

private lemma aCoeff_two {n : ℕ} (hn : 2 ≤ n) :
    aCoeff n 2 = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2)) := by
  simp only [aCoeff, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
  have hfac : (n.factorial : ℝ) / ((n - 2).factorial : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
    have h1' : n = (n - 1) + 1 := by omega
    have h2' : n - 1 = (n - 2) + 1 := by omega
    have hne : ((n - 2).factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_iff hne]
    conv_lhs => rw [h1', Nat.factorial_succ, h2', Nat.factorial_succ]
    push_cast
    rw [show ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) by exact_mod_cast h2'.symm,
        show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast h1'.symm]
    ring
  rw [hfac]; norm_num

private lemma fac_succ_pred_rel {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1).factorial : ℝ) * ((m - 1).factorial : ℝ) =
      ((m + 1 : ℝ) / (m : ℝ)) * (m.factorial : ℝ) ^ 2 := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have h1 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h2 : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
    conv_lhs => rw [hm_eq, Nat.factorial_succ]
    push_cast; rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hm_eq.symm]
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  rw [h1, eq_comm, div_mul_eq_mul_div, div_eq_iff hm_ne, sq, h2]
  ring

private lemma strictLogConcave_fg_diag {j m : ℕ} (hj2 : 2 ≤ j) (hm1 : 1 ≤ m) :
    ((j : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (((j : ℝ) + 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) <
      (((j : ℝ) + 1) ^ m / (m.factorial : ℝ)) ^ 2 ∧
    (((j : ℝ) - 1) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (((j : ℝ) + 1) ^ (m - 1) / ((m - 1).factorial : ℝ)) <
      ((j : ℝ) ^ m / (m.factorial : ℝ)) ^ 2 := by
  have hfac_rel := fac_succ_pred_rel hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hjR_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hrat : (1 : ℝ) < (m + 1 : ℝ) / (m : ℝ) := by rw [one_lt_div hm_pos]; linarith
  have hsq_pos : (0 : ℝ) < (m.factorial : ℝ) ^ 2 := by positivity
  constructor
  · rw [div_mul_div_comm, div_pow, hfac_rel,
        div_lt_div_iff₀ (by positivity) (by positivity), ← pow_mul, mul_comm m 2]
    have h1 : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 2) ^ (m - 1) ≤ ((j : ℝ) + 1) ^ (2 * m) := by
      have hstep : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 2) ^ (m - 1) =
          (j : ℝ) ^ 2 * ((j : ℝ) * ((j : ℝ) + 2)) ^ (m - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
      have hstep2 : ((j : ℝ) + 1) ^ (2 * m) =
          ((j : ℝ) + 1) ^ 2 * (((j : ℝ) + 1) ^ 2) ^ (m - 1) := by
        rw [← pow_mul, ← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
      rw [hstep, hstep2]
      apply mul_le_mul
      · nlinarith
      · exact pow_le_pow_left₀ (by positivity) (by nlinarith) (m - 1)
      · positivity
      · positivity
    have hpow_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ (2 * m) := by positivity
    have hlt : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 2) ^ (m - 1) <
        ((j : ℝ) + 1) ^ (2 * m) * ((m + 1 : ℝ) / (m : ℝ)) :=
      lt_of_le_of_lt h1 (by simpa [mul_one] using mul_lt_mul_of_pos_left hrat hpow_pos)
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos
    linarith
  · rw [div_mul_div_comm, div_pow, hfac_rel,
        div_lt_div_iff₀ (by positivity) (by positivity), ← pow_mul, mul_comm m 2]
    have h1 : ((j : ℝ) - 1) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) ≤ (j : ℝ) ^ (2 * m) := by
      have hstep : ((j : ℝ) - 1) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) =
          ((j : ℝ) - 1) ^ 2 * (((j : ℝ) - 1) * ((j : ℝ) + 1)) ^ (m - 1) := by
        rw [mul_pow, ← mul_assoc, ← pow_add, show 2 + (m - 1) = m + 1 by omega]
      have hstep2 : (j : ℝ) ^ (2 * m) = (j : ℝ) ^ 2 * ((j : ℝ) ^ 2) ^ (m - 1) := by
        rw [← pow_mul, ← pow_add, show 2 + 2 * (m - 1) = 2 * m by omega]
      rw [hstep, hstep2]
      apply mul_le_mul
      · nlinarith
      · exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) (m - 1)
      · exact pow_nonneg (by nlinarith) (m - 1)
      · positivity
    have hpow_pos : (0 : ℝ) < (j : ℝ) ^ (2 * m) := by positivity
    have hlt : ((j : ℝ) - 1) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) <
        (j : ℝ) ^ (2 * m) * ((m + 1 : ℝ) / (m : ℝ)) :=
      lt_of_le_of_lt h1 (by simpa [mul_one] using mul_lt_mul_of_pos_left hrat hpow_pos)
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos
    linarith

private lemma strictLogConcave_fg_cross {j m : ℕ} (hj2 : 2 ≤ j) (hm1 : 1 ≤ m) :
    ((j : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ)) * (((j : ℝ) + 1) ^ (m - 1) / ((m - 1).factorial : ℝ)) <
      (((j : ℝ) + 1) ^ m / (m.factorial : ℝ)) * ((j : ℝ) ^ m / (m.factorial : ℝ)) ∧
    (((j : ℝ) + 2) ^ (m - 1) / ((m - 1).factorial : ℝ)) * (((j : ℝ) - 1) ^ (m + 1) / ((m + 1).factorial : ℝ)) <
      (((j : ℝ) + 1) ^ m / (m.factorial : ℝ)) * ((j : ℝ) ^ m / (m.factorial : ℝ)) := by
  have hfac_rel := fac_succ_pred_rel hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hjR_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hrat : (1 : ℝ) < (m + 1 : ℝ) / (m : ℝ) := by rw [one_lt_div hm_pos]; linarith
  have hpow_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m := by positivity
  have hsq_pos : (0 : ℝ) < (m.factorial : ℝ) ^ 2 := by positivity
  constructor
  · rw [div_mul_div_comm, div_mul_div_comm, hfac_rel, ← sq,
        div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) ≤ ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m := by
      have hL : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) =
          (j : ℝ) * ((j : ℝ) ^ m * ((j : ℝ) + 1) ^ (m - 1)) := by rw [pow_succ]; ring
      have hpm : ((j : ℝ) + 1) ^ m = ((j : ℝ) + 1) ^ (m - 1) * ((j : ℝ) + 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm_eq, pow_succ]
      have hR : ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m =
          ((j : ℝ) + 1) * ((j : ℝ) ^ m * ((j : ℝ) + 1) ^ (m - 1)) := by rw [hpm]; ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hlt : (j : ℝ) ^ (m + 1) * ((j : ℝ) + 1) ^ (m - 1) <
        ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m * ((m + 1 : ℝ) / (m : ℝ)) :=
      lt_of_le_of_lt hpow (by simpa [mul_one] using mul_lt_mul_of_pos_left hrat hpow_pos)
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos
    linarith
  · rw [div_mul_div_comm, div_mul_div_comm, mul_comm ((m - 1).factorial : ℝ), hfac_rel, ← sq,
        div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpow : ((j : ℝ) + 2) ^ (m - 1) * ((j : ℝ) - 1) ^ (m + 1) ≤ ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m := by
      have hjp2_pos : (0 : ℝ) < (j : ℝ) + 2 := by linarith
      suffices hmul : (((j : ℝ) + 2) ^ (m - 1) * ((j : ℝ) - 1) ^ (m + 1)) * ((j : ℝ) + 2) ≤
          (((j : ℝ) + 1) ^ m * (j : ℝ) ^ m) * ((j : ℝ) + 2) by
        exact le_of_mul_le_mul_right hmul hjp2_pos
      have hL : (((j : ℝ) + 2) ^ (m - 1) * ((j : ℝ) - 1) ^ (m + 1)) * ((j : ℝ) + 2) =
          (((j : ℝ) + 2) * ((j : ℝ) - 1)) ^ m * ((j : ℝ) - 1) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hpm2 : ((j : ℝ) + 2) ^ m = ((j : ℝ) + 2) ^ (m - 1) * ((j : ℝ) + 2) := by
          conv_lhs => rw [hm_eq, pow_succ]
        rw [mul_pow, pow_succ ((j : ℝ) - 1) m, hpm2]; ring
      have hR : (((j : ℝ) + 1) ^ m * (j : ℝ) ^ m) * ((j : ℝ) + 2) =
          (((j : ℝ) + 1) * (j : ℝ)) ^ m * ((j : ℝ) + 2) := by rw [mul_pow]
      rw [hL, hR]
      apply mul_le_mul
      · exact pow_le_pow_left₀ (by nlinarith) (by nlinarith) m
      · linarith
      · linarith
      · positivity
    have hlt : ((j : ℝ) + 2) ^ (m - 1) * ((j : ℝ) - 1) ^ (m + 1) <
        ((j : ℝ) + 1) ^ m * (j : ℝ) ^ m * ((m + 1 : ℝ) / (m : ℝ)) :=
      lt_of_le_of_lt hpow (by simpa [mul_one] using mul_lt_mul_of_pos_left hrat hpow_pos)
    have hmul := mul_lt_mul_of_pos_right hlt hsq_pos
    linarith

/-- **Lemma 1.1 (Strict Log-Concavity of `aCoeff`)**:
`aCoeff n (j - 1) * aCoeff n (j + 1) < aCoeff n j ^ 2` for all `2 ≤ n` and `1 ≤ j ≤ n - 1`. -/
theorem aCoeff_strictLogConcave {n j : ℕ} (hn : 2 ≤ n) (hj1 : 1 ≤ j) (hjn : j ≤ n - 1) :
    aCoeff n (j - 1) * aCoeff n (j + 1) < aCoeff n j ^ 2 := by
  by_cases hj_eq1 : j = 1
  · subst hj_eq1
    have h0 : aCoeff n 0 = 1 := by simp [aCoeff]
    have h1 := aCoeff_one (by omega : 1 ≤ n)
    have h2 := aCoeff_two hn
    rw [show 1 - 1 = 0 by rfl, show 1 + 1 = 2 by rfl, h0, one_mul, h1, h2]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
    have hpow : (3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) ≤ (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) := by
      have h34 : (3 : ℝ) ^ (n - 2) ≤ (4 : ℝ) ^ (n - 2) := by gcongr; norm_num
      have h24 : (2 : ℝ) ^ (n - 2) ≤ (4 : ℝ) ^ (n - 2) := by gcongr; norm_num
      have h4eq : (4 : ℝ) ^ (n - 1) = (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (n - 1) := by
        rw [← mul_pow]; norm_num
      have hsub : n - 1 = (n - 2) + 1 := by omega
      have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ (n - 2) := by positivity
      rw [← h4eq, hsub, pow_succ]
      linarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hpow_lt : (3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) < ((2 : ℝ) ^ (n - 1) + 1) ^ 2 := by
      nlinarith
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) := by positivity
    have hnm1_nn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by positivity
    calc (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2))
        ≤ (n : ℝ) * (n : ℝ) * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2)) := by gcongr
      _ < (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ (n - 1) + 1) ^ 2 :=
          mul_lt_mul_of_pos_left hpow_lt (mul_pos hn_pos hn_pos)
      _ = ((n : ℝ) * ((2 : ℝ) ^ (n - 1) + 1)) ^ 2 := by ring
  · have hj2 : 2 ≤ j := by omega
    set m : ℕ := n - j
    have hm1 : 1 ≤ m := by omega
    have hm_succ : n - (j - 1) = m + 1 := by omega
    have hm_pred : n - (j + 1) = m - 1 := by omega
    have hj_ne : j ≠ 0 := by omega
    have hjm1_ne : j - 1 ≠ 0 := by omega
    have hjp1_ne : j + 1 ≠ 0 := by omega
    let f : ℕ → ℝ := fun k => ((k : ℝ) + 1) ^ (n - k) / ((n - k).factorial : ℝ)
    let g : ℕ → ℝ := fun k => (k : ℝ) ^ (n - k) / ((n - k).factorial : ℝ)
    have ha_eq : ∀ k, k ≠ 0 → aCoeff n k = (n.factorial : ℝ) * (f k + g k) := by
      intro k hk; simp only [aCoeff, if_neg hk, f, g]; ring
    rw [ha_eq (j - 1) hjm1_ne, ha_eq (j + 1) hjp1_ne, ha_eq j hj_ne]
    have hfac_sq : (0 : ℝ) < (n.factorial : ℝ) ^ 2 := by positivity
    suffices hfg : (f (j - 1) + g (j - 1)) * (f (j + 1) + g (j + 1)) < (f j + g j) ^ 2 by
      have : (n.factorial : ℝ) * (f (j - 1) + g (j - 1)) *
          ((n.factorial : ℝ) * (f (j + 1) + g (j + 1))) =
          (n.factorial : ℝ) ^ 2 * ((f (j - 1) + g (j - 1)) * (f (j + 1) + g (j + 1))) := by ring
      rw [this, mul_pow]
      exact mul_lt_mul_of_pos_left hfg hfac_sq
    have hjm1_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ j by omega), Nat.cast_one]
    obtain ⟨hff0, hgg0⟩ := strictLogConcave_fg_diag hj2 hm1
    obtain ⟨hfg10, hfg20⟩ := strictLogConcave_fg_cross hj2 hm1
    have hfm : f (j - 1) = (j : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      dsimp only [f]; rw [hm_succ, hjm1_cast, show (j : ℝ) - 1 + 1 = (j : ℝ) by ring]
    have hfp : f (j + 1) = ((j : ℝ) + 2) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
      dsimp only [f]; rw [hm_pred, show ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 by push_cast; ring]
    have hfj : f j = ((j : ℝ) + 1) ^ m / (m.factorial : ℝ) := rfl
    have hgm : g (j - 1) = ((j : ℝ) - 1) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      dsimp only [g]; rw [hm_succ, hjm1_cast]
    have hgp : g (j + 1) = ((j : ℝ) + 1) ^ (m - 1) / ((m - 1).factorial : ℝ) := by
      dsimp only [g]; rw [hm_pred, show ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 by push_cast; ring]
    have hgj : g j = (j : ℝ) ^ m / (m.factorial : ℝ) := rfl
    rw [hfm, hfp, hfj, hgm, hgp, hgj]
    linarith

/-- Regime 1 explicit test points `v1_pt n i = sqrt(aCoeff n (i - 1) / aCoeff n (i + 1))`. -/
noncomputable def v1_pt (n i : ℕ) : ℝ :=
  Real.sqrt (aCoeff n (i - 1) / aCoeff n (i + 1))

lemma v1_pt_pos (n i : ℕ) : 0 < v1_pt n i :=
  Real.sqrt_pos.mpr (div_pos (aCoeff_pos n _) (aCoeff_pos n _))

lemma aCoeff_ratio_strictAnti {n : ℕ} (hn : 2 ≤ n) :
    ∀ {j k : ℕ}, 1 ≤ j → j < k → k ≤ n →
      aCoeff n k / aCoeff n (k - 1) < aCoeff n j / aCoeff n (j - 1) := by
  intro j k hj1 hjk hkn
  have hstep : ∀ m, 1 ≤ m → m ≤ n - 1 →
      aCoeff n (m + 1) / aCoeff n m < aCoeff n m / aCoeff n (m - 1) := by
    intro m hm1 hmn
    rw [div_lt_div_iff₀ (aCoeff_pos n m) (aCoeff_pos n (m - 1))]
    have := aCoeff_strictLogConcave hn hm1 hmn
    linarith
  have hind : ∀ d, j + d ≤ n → 1 ≤ d →
      aCoeff n (j + d) / aCoeff n (j + d - 1) < aCoeff n j / aCoeff n (j - 1) := by
    intro d
    induction d with
    | zero => intro _ h; omega
    | succ d ih =>
      intro hjd _
      by_cases hd0 : d = 0
      · subst hd0
        have := hstep j hj1 (by omega)
        simpa using this
      · have h1 := hstep (j + d) (by omega) (by omega)
        have h2 := ih (by omega) (by omega)
        have heq : j + (d + 1) - 1 = j + d := by omega
        rw [heq]
        exact lt_trans h1 h2
  have := hind (k - j) (by omega) (by omega)
  have heq : j + (k - j) = k := by omega
  simpa [heq] using this

lemma v1_pt_strictMono {n : ℕ} (hn : 2 ≤ n) {i j : ℕ} (hi1 : 1 ≤ i) (hij : i < j) (hjn : j ≤ n - 1) :
    v1_pt n i < v1_pt n j := by
  unfold v1_pt
  apply Real.sqrt_lt_sqrt (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
  have h1 : aCoeff n j / aCoeff n (j - 1) < aCoeff n i / aCoeff n (i - 1) :=
    aCoeff_ratio_strictAnti hn hi1 hij (by omega)
  have h2 : aCoeff n (j + 1) / aCoeff n j < aCoeff n (i + 1) / aCoeff n i :=
    aCoeff_ratio_strictAnti hn (by omega) (by omega) (by omega)
  have hprod : (aCoeff n j / aCoeff n (j - 1)) * (aCoeff n (j + 1) / aCoeff n j) <
      (aCoeff n i / aCoeff n (i - 1)) * (aCoeff n (i + 1) / aCoeff n i) :=
    mul_lt_mul'' h1 h2 (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
      (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
  have hL : (aCoeff n j / aCoeff n (j - 1)) * (aCoeff n (j + 1) / aCoeff n j) =
      aCoeff n (j + 1) / aCoeff n (j - 1) := by
    have hne : aCoeff n j ≠ 0 := ne_of_gt (aCoeff_pos n j)
    field_simp [hne]
  have hR : (aCoeff n i / aCoeff n (i - 1)) * (aCoeff n (i + 1) / aCoeff n i) =
      aCoeff n (i + 1) / aCoeff n (i - 1) := by
    have hne : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n i)
    field_simp [hne]
  rw [hL, hR] at hprod
  have hinv := inv_strictAnti₀ (div_pos (aCoeff_pos n _) (aCoeff_pos n _)) hprod
  simpa [inv_div] using hinv

private lemma alt_decreasing_sum_nonneg :
    ∀ (L : ℕ) (u : ℕ → ℝ),
      (∀ k < L, 0 ≤ u k) →
      (∀ k, k + 1 < L → u (k + 1) ≤ u k) →
      0 ≤ ∑ k ∈ Finset.range L, (-1 : ℝ) ^ k * u k := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro u h0 hdec
    match L with
    | 0 => simp
    | 1 =>
      simp only [Finset.sum_range_one, pow_zero, one_mul]
      exact h0 0 (by omega)
    | m + 2 =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hpair : 0 ≤ u 0 - u 1 := by
        have := hdec 0 (by omega); linarith
      have hrest : 0 ≤ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * u (k + 2) :=
        ih m (by omega) (fun k => u (k + 2))
          (fun k hk => h0 (k + 2) (by omega))
          (fun k hk => hdec (k + 2) (by omega))
      have hshift : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1 + 1) * u (k + 1 + 1) =
          ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * u (k + 2) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show k + 1 + 1 = k + 2 by omega, pow_add]
        norm_num
      rw [hshift]
      simp only [zero_add, pow_zero, one_mul, pow_one]
      linarith

lemma alternating_unimodal_lower {n i : ℕ} {t : ℕ → ℝ} (hi1 : 1 ≤ i) (hin : i + 1 ≤ n)
    (h0 : ∀ j ≤ n, 0 ≤ t j)
    (hinc : ∀ j < i, t j ≤ t (j + 1))
    (hdec : ∀ j, i ≤ j → j < n → t (j + 1) ≤ t j) :
    t i - t (i - 1) - t (i + 1) ≤ ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + i) * t j := by
  have hsplit1 : ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + i) * t j =
      (∑ j ∈ Finset.range i, (-1 : ℝ) ^ (j + i) * t j) +
      (-1 : ℝ) ^ (i + i) * t i +
      (∑ k ∈ Finset.range (n - i), (-1 : ℝ) ^ ((i + 1 + k) + i) * t (i + 1 + k)) := by
    have hr1 : n + 1 = (i + 1) + (n - i) := by omega
    rw [hr1, Finset.sum_range_add, Finset.sum_range_succ]
  have hmid : (-1 : ℝ) ^ (i + i) * t i = t i := by
    rw [← two_mul, pow_mul]; norm_num
  have hleft : -t (i - 1) ≤ ∑ j ∈ Finset.range i, (-1 : ℝ) ^ (j + i) * t j := by
    have hrev : ∑ j ∈ Finset.range i, (-1 : ℝ) ^ (j + i) * t j =
        ∑ k ∈ Finset.range i, (-1 : ℝ) ^ (k + 1) * t (i - 1 - k) := by
      apply Finset.sum_nbij (fun j => i - 1 - j)
      · intro j hj
        simp only [Finset.mem_range] at hj ⊢; omega
      · intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_range] at ha hb
        dsimp only at hab; omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_range] at hk
        exact ⟨i - 1 - k, by simp only [Finset.mem_coe, Finset.mem_range]; omega, by dsimp only; omega⟩
      · intro j hj
        simp only [Finset.mem_range] at hj
        have harg : i - 1 - (i - 1 - j) = j := by omega
        have hpar : (-1 : ℝ) ^ (j + i) = (-1 : ℝ) ^ ((i - 1 - j) + 1) := by
          have hadd : (j + i) + ((i - 1 - j) + 1) = 2 * i := by omega
          have hmul : (-1 : ℝ) ^ (j + i) * (-1 : ℝ) ^ ((i - 1 - j) + 1) = 1 := by
            rw [← pow_add, hadd, pow_mul]; norm_num
          rcases neg_one_pow_eq_or ℝ ((i - 1 - j) + 1) with h | h <;> (rw [h] at hmul ⊢; linarith)
        rw [harg, hpar]
    rw [hrev]
    have hr_i : Finset.range i = Finset.range ((i - 1) + 1) := by congr 1; omega
    rw [hr_i, Finset.sum_range_succ']
    have htail : 0 ≤ ∑ k ∈ Finset.range (i - 1), (-1 : ℝ) ^ k * t (i - 1 - (k + 1)) :=
      alt_decreasing_sum_nonneg (i - 1) (fun k => t (i - 1 - (k + 1)))
        (fun k hk => h0 _ (by omega))
        (fun k hk => by
          have := hinc (i - 1 - (k + 2)) (by omega)
          have heq : i - 1 - (k + 2) + 1 = i - 1 - (k + 1) := by omega
          rwa [heq] at this)
    have hshift : ∑ k ∈ Finset.range (i - 1), (-1 : ℝ) ^ (k + 1 + 1) * t (i - 1 - (k + 1)) =
        ∑ k ∈ Finset.range (i - 1), (-1 : ℝ) ^ k * t (i - 1 - (k + 1)) := by
      apply Finset.sum_congr rfl; intro k _
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
    rw [hshift]
    simp only [Nat.sub_zero, zero_add, pow_one]
    linarith
  have hright : -t (i + 1) ≤
      ∑ k ∈ Finset.range (n - i), (-1 : ℝ) ^ ((i + 1 + k) + i) * t (i + 1 + k) := by
    have hsimp : ∑ k ∈ Finset.range (n - i), (-1 : ℝ) ^ ((i + 1 + k) + i) * t (i + 1 + k) =
        ∑ k ∈ Finset.range (n - i), (-1 : ℝ) ^ (k + 1) * t (i + 1 + k) := by
      apply Finset.sum_congr rfl; intro k _
      have hexp : (i + 1 + k) + i = 2 * i + (k + 1) := by omega
      rw [hexp, pow_add, pow_mul]; norm_num
    rw [hsimp]
    have hni : n - i = (n - i - 1) + 1 := by omega
    conv_rhs => rw [hni, Finset.sum_range_succ']
    have htail : 0 ≤ ∑ k ∈ Finset.range (n - i - 1), (-1 : ℝ) ^ k * t (i + 1 + (k + 1)) :=
      alt_decreasing_sum_nonneg (n - i - 1) (fun k => t (i + 1 + (k + 1)))
        (fun k hk => h0 _ (by omega))
        (fun k hk => by
          have := hdec (i + 1 + (k + 1)) (by omega) (by omega)
          have heq : i + 1 + (k + 1) + 1 = i + 1 + (k + 1 + 1) := by omega
          rwa [heq] at this)
    have hshift : ∑ k ∈ Finset.range (n - i - 1), (-1 : ℝ) ^ (k + 1 + 1) * t (i + 1 + (k + 1)) =
        ∑ k ∈ Finset.range (n - i - 1), (-1 : ℝ) ^ k * t (i + 1 + (k + 1)) := by
      apply Finset.sum_congr rfl; intro k _
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]; norm_num
    rw [hshift]
    simp only [add_zero, zero_add, pow_one]
    linarith
  rw [hsplit1, hmid]
  linarith

noncomputable def H_ratio (n i : ℕ) : ℝ :=
  aCoeff n i ^ 2 / (aCoeff n (i - 1) * aCoeff n (i + 1))

lemma H_ratio_pos (n i : ℕ) : 0 < H_ratio n i :=
  div_pos (pow_pos (aCoeff_pos n i) 2) (mul_pos (aCoeff_pos n _) (aCoeff_pos n _))

/-- **Lemma 1.2 (Telescopic & Alternating-Series Bound)**:
If `H_ratio n 1 > 9` (for `i = 1`) or `H_ratio n i ≥ 6` (for `2 ≤ i ≤ n - 1`),
then `1 < (-1)^i * n! * Q_n(v1_pt n i)`. -/
theorem eval_Q_v1_pt_gt_one {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i ≤ n - 1)
    (hH : if i = 1 then 9 < H_ratio n 1 else 6 ≤ H_ratio n i) :
    1 < (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval (v1_pt n i) := by
  let v := v1_pt n i
  let t : ℕ → ℝ := fun j => aCoeff n j * v ^ j
  have hv_pos : 0 < v := v1_pt_pos n i
  have hv_sq : v ^ 2 = aCoeff n (i - 1) / aCoeff n (i + 1) :=
    Real.sq_sqrt (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
  have hQ_eq : (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval v =
      ∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + i) * t j := by
    rw [mul_assoc, factorial_mul_eval_Q (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [t]
    rw [pow_add]
    ring
  have ht0 : ∀ j ≤ n, 0 ≤ t j := fun j _ =>
    mul_nonneg (le_of_lt (aCoeff_pos n j)) (pow_nonneg (le_of_lt hv_pos) j)
  have ht_inc : ∀ j < i, t j ≤ t (j + 1) := by
    intro j hj
    dsimp only [t]
    rw [pow_succ v j]
    have hpow_pos : 0 < v ^ j := pow_pos hv_pos j
    suffices h1 : aCoeff n j ≤ aCoeff n (j + 1) * v by nlinarith
    have hrat_le : aCoeff n (i + 1) / aCoeff n (i - 1) ≤ (aCoeff n (j + 1) / aCoeff n j) ^ 2 := by
      have hr1 : aCoeff n i / aCoeff n (i - 1) ≤ aCoeff n (j + 1) / aCoeff n j := by
        rcases eq_or_lt_of_le (show j + 1 ≤ i by omega) with heq | hlt
        · rw [← heq, Nat.add_sub_cancel]
        · exact le_of_lt (aCoeff_ratio_strictAnti hn (by omega) hlt (by omega))
      have hr2 : aCoeff n (i + 1) / aCoeff n i ≤ aCoeff n (j + 1) / aCoeff n j :=
        le_of_lt (aCoeff_ratio_strictAnti hn (by omega) (by omega) (by omega))
      have hprod := mul_le_mul hr1 hr2
        (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
        (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
      have hL : (aCoeff n i / aCoeff n (i - 1)) * (aCoeff n (i + 1) / aCoeff n i) =
          aCoeff n (i + 1) / aCoeff n (i - 1) := by
        have hne : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n i)
        field_simp [hne]
      rw [hL, ← sq] at hprod
      exact hprod
    have hsq_le : aCoeff n j ^ 2 ≤ (aCoeff n (j + 1) * v) ^ 2 := by
      rw [mul_pow, hv_sq]
      rw [div_pow, div_le_div_iff₀ (aCoeff_pos n (i - 1)) (pow_pos (aCoeff_pos n j) 2)] at hrat_le
      rw [← mul_div_assoc, le_div_iff₀ (aCoeff_pos n (i + 1))]
      linarith
    have hR_nonneg : 0 ≤ aCoeff n (j + 1) * v := mul_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt hv_pos)
    nlinarith [aCoeff_pos n j]
  have ht_dec : ∀ j, i ≤ j → j < n → t (j + 1) ≤ t j := by
    intro j hij hjn
    dsimp only [t]
    rw [pow_succ v j]
    have hpow_pos : 0 < v ^ j := pow_pos hv_pos j
    suffices h1 : aCoeff n (j + 1) * v ≤ aCoeff n j by nlinarith
    have hrat_le : (aCoeff n (j + 1) / aCoeff n j) ^ 2 ≤ aCoeff n (i + 1) / aCoeff n (i - 1) := by
      have hr1 : aCoeff n (j + 1) / aCoeff n j ≤ aCoeff n (i + 1) / aCoeff n i := by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (aCoeff_ratio_strictAnti hn (by omega) (by omega) (by omega))
      have hr2 : aCoeff n (j + 1) / aCoeff n j ≤ aCoeff n i / aCoeff n (i - 1) :=
        le_of_lt (aCoeff_ratio_strictAnti hn hi1 (by omega) (by omega))
      have hprod := mul_le_mul hr2 hr1
        (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
        (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
      have hR : (aCoeff n i / aCoeff n (i - 1)) * (aCoeff n (i + 1) / aCoeff n i) =
          aCoeff n (i + 1) / aCoeff n (i - 1) := by
        have hne : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n i)
        field_simp [hne]
      rw [hR, ← sq] at hprod
      exact hprod
    have hsq_le : (aCoeff n (j + 1) * v) ^ 2 ≤ aCoeff n j ^ 2 := by
      rw [mul_pow, hv_sq]
      rw [div_pow, div_le_div_iff₀ (pow_pos (aCoeff_pos n j) 2) (aCoeff_pos n (i - 1))] at hrat_le
      rw [← mul_div_assoc, div_le_iff₀ (aCoeff_pos n (i + 1))]
      linarith
    have hL_nonneg : 0 ≤ aCoeff n (j + 1) * v := mul_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt hv_pos)
    nlinarith [aCoeff_pos n j]
  have haltern := alternating_unimodal_lower hi1 (by omega) ht0 ht_inc ht_dec
  rw [hQ_eq]
  -- Exact identity t(i-1) = t(i+1) = t(i) / sqrt(H_ratio n i)
  have hH_pos : 0 < H_ratio n i := H_ratio_pos n i
  have hsqrtH_pos : 0 < Real.sqrt (H_ratio n i) := Real.sqrt_pos.mpr hH_pos
  have h_prev : t (i - 1) = t i / Real.sqrt (H_ratio n i) := by
    have hL_pos : 0 < t (i - 1) := mul_pos (aCoeff_pos n _) (pow_pos hv_pos _)
    have hR_pos : 0 < t i / Real.sqrt (H_ratio n i) :=
      div_pos (mul_pos (aCoeff_pos n _) (pow_pos hv_pos _)) hsqrtH_pos
    suffices hsq : t (i - 1) ^ 2 = (t i / Real.sqrt (H_ratio n i)) ^ 2 by nlinarith
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (le_of_lt hH_pos), mul_pow, mul_pow]
    have hpow : (v ^ i) ^ 2 = (v ^ (i - 1)) ^ 2 * v ^ 2 := by
      have hi_eq : i = (i - 1) + 1 := by omega
      conv_lhs => rw [hi_eq, pow_succ]
      ring
    rw [hpow, hv_sq]
    unfold H_ratio
    have h1 : aCoeff n (i - 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
    have h2 : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n _)
    have h3 : aCoeff n (i + 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
    field_simp [h1, h2, h3]
  have h_next : t (i + 1) = t i / Real.sqrt (H_ratio n i) := by
    have hL_pos : 0 < t (i + 1) := mul_pos (aCoeff_pos n _) (pow_pos hv_pos _)
    have hR_pos : 0 < t i / Real.sqrt (H_ratio n i) :=
      div_pos (mul_pos (aCoeff_pos n _) (pow_pos hv_pos _)) hsqrtH_pos
    suffices hsq : t (i + 1) ^ 2 = (t i / Real.sqrt (H_ratio n i)) ^ 2 by nlinarith
    dsimp only [t]
    rw [div_pow, Real.sq_sqrt (le_of_lt hH_pos), mul_pow, mul_pow]
    have hpow : (v ^ (i + 1)) ^ 2 = (v ^ i) ^ 2 * v ^ 2 := by
      rw [pow_succ]; ring
    rw [hpow, hv_sq]
    unfold H_ratio
    have h1 : aCoeff n (i - 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
    have h2 : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n _)
    have h3 : aCoeff n (i + 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
    field_simp [h1, h2, h3]
  -- Telescopic bound: H_ratio n i ^ i ≤ t i ^ 2
  have ht_tele : H_ratio n i ^ i ≤ t i ^ 2 := by
    dsimp only [t]
    rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, hv_sq]
    let r : ℕ → ℝ := fun k => aCoeff n k / aCoeff n (k - 1)
    have hprod_a : ∏ k ∈ Finset.Icc 1 i, r k = aCoeff n i := by
      have hind : ∀ m, ∏ k ∈ Finset.Icc 1 m, r k = aCoeff n m := by
        intro m
        induction m with
        | zero => simp [aCoeff]
        | succ m ihm =>
          rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ihm]
          dsimp only [r]
          simp only [Nat.add_sub_cancel]
          exact mul_div_cancel₀ _ (ne_of_gt (aCoeff_pos n m))
      exact hind i
    have hri_prod : r i * r (i + 1) = aCoeff n (i + 1) / aCoeff n (i - 1) := by
      dsimp only [r]
      simp only [Nat.add_sub_cancel]
      have hne : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n i)
      field_simp [hne]
    have hH_eq : H_ratio n i = r i / r (i + 1) := by
      unfold H_ratio
      dsimp only [r]
      simp only [Nat.add_sub_cancel]
      have h1 : aCoeff n (i - 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
      have h2 : aCoeff n i ≠ 0 := ne_of_gt (aCoeff_pos n _)
      have h3 : aCoeff n (i + 1) ≠ 0 := ne_of_gt (aCoeff_pos n _)
      field_simp [h1, h2, h3]
    have hrew : aCoeff n i ^ 2 * (aCoeff n (i - 1) / aCoeff n (i + 1)) ^ i =
        ∏ k ∈ Finset.Icc 1 i, (r k ^ 2 / (r i * r (i + 1))) := by
      rw [Finset.prod_div_distrib, Finset.prod_pow, hprod_a, Finset.prod_const,
          Nat.card_Icc, show i + 1 - 1 = i by omega, hri_prod]
      rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]
    rw [hrew]
    have hconst : H_ratio n i ^ i = ∏ _k ∈ Finset.Icc 1 i, H_ratio n i := by
      rw [Finset.prod_const, Nat.card_Icc, show i + 1 - 1 = i by omega]
    rw [hconst]
    apply Finset.prod_le_prod
    · intro k _; exact le_of_lt hH_pos
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [hH_eq]
      have hrk_ge : r i ≤ r k := by
        rcases eq_or_lt_of_le hk.2 with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (aCoeff_ratio_strictAnti hn hk.1 hlt (by omega))
      have hri_pos : 0 < r i := div_pos (aCoeff_pos n _) (aCoeff_pos n _)
      have hrip1_pos : 0 < r (i + 1) := div_pos (aCoeff_pos n _) (aCoeff_pos n _)
      have hsq : r i ^ 2 ≤ r k ^ 2 := by nlinarith
      have hdiv : r i / r (i + 1) = r i ^ 2 / (r i * r (i + 1)) := by
        have hne : r i ≠ 0 := ne_of_gt hri_pos
        field_simp [hne]
      rw [hdiv]
      exact div_le_div_of_nonneg_right hsq (le_of_lt (mul_pos hri_pos hrip1_pos))
  by_cases hi_eq1 : i = 1
  · subst hi_eq1
    rw [if_pos rfl] at hH
    have ht1_eq : t 1 = Real.sqrt (H_ratio n 1) := by
      have hL : 0 < t 1 := mul_pos (aCoeff_pos n 1) (pow_pos hv_pos 1)
      suffices hsq : t 1 ^ 2 = H_ratio n 1 by
        have : t 1 ^ 2 = Real.sqrt (H_ratio n 1) ^ 2 := by
          rw [Real.sq_sqrt (le_of_lt hH_pos)]; exact hsq
        nlinarith [hsqrtH_pos]
      dsimp only [t]
      rw [pow_one, mul_pow, hv_sq]
      unfold H_ratio
      have h0 : aCoeff n 0 = 1 := by simp [aCoeff]
      simp [h0, div_eq_mul_inv]
    have hgt3 : 3 < Real.sqrt (H_ratio n 1) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hdiff : t 1 - t 0 - t 2 = Real.sqrt (H_ratio n 1) - 2 := by
      rw [h_prev, h_next, ht1_eq, div_self (ne_of_gt hsqrtH_pos)]
      ring
    norm_num at haltern
    linarith
  · rw [if_neg hi_eq1] at hH
    have hi2 : 2 ≤ i := by omega
    have hH_le_t : H_ratio n i ≤ t i := by
      have hpow2 : H_ratio n i ^ 2 ≤ H_ratio n i ^ i :=
        pow_le_pow_right₀ (by linarith) hi2
      have htsq : H_ratio n i ^ 2 ≤ t i ^ 2 := le_trans hpow2 ht_tele
      have ht_pos : 0 < t i := mul_pos (aCoeff_pos n i) (pow_pos hv_pos i)
      nlinarith
    have hsqrt_gt : 2 < Real.sqrt (H_ratio n i) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    have hfac_nonneg : 0 ≤ 1 - 2 / Real.sqrt (H_ratio n i) := by
      have : 2 / Real.sqrt (H_ratio n i) ≤ 1 := by
        rw [div_le_one hsqrtH_pos]; linarith
      linarith
    have hdiff : t i - t (i - 1) - t (i + 1) =
        t i * (1 - 2 / Real.sqrt (H_ratio n i)) := by
      rw [h_prev, h_next]; ring
    have hstep : H_ratio n i * (1 - 2 / Real.sqrt (H_ratio n i)) ≤
        t i * (1 - 2 / Real.sqrt (H_ratio n i)) :=
      mul_le_mul_of_nonneg_right hH_le_t hfac_nonneg
    have hsimp : H_ratio n i * (1 - 2 / Real.sqrt (H_ratio n i)) =
        H_ratio n i - 2 * Real.sqrt (H_ratio n i) := by
      have hne : Real.sqrt (H_ratio n i) ≠ 0 := ne_of_gt hsqrtH_pos
      have hsq : Real.sqrt (H_ratio n i) ^ 2 = H_ratio n i := Real.sq_sqrt (le_of_lt hH_pos)
      field_simp [hne]
      nlinarith
    have hgt1 : 1 < H_ratio n i - 2 * Real.sqrt (H_ratio n i) := by
      have hsq : Real.sqrt (H_ratio n i) ^ 2 = H_ratio n i := Real.sq_sqrt (le_of_lt hH_pos)
      -- (sqrt H - 1)^2 = H - 2 sqrt H + 1 > 2 iff sqrt H > 1 + sqrt 2 iff H > 3 + 2 sqrt 2 < 6
      have hgt : 2 * Real.sqrt (H_ratio n i) < H_ratio n i - 1 := by
        have : (2 * Real.sqrt (H_ratio n i)) ^ 2 < (H_ratio n i - 1) ^ 2 := by
          rw [mul_pow, hsq]; nlinarith
        nlinarith
      linarith
    linarith

lemma H_ratio_one_gt_nine {n : ℕ} (hn : 30 ≤ n) : 9 < H_ratio n 1 := by
  unfold H_ratio
  have h0 : aCoeff n 0 = 1 := by simp [aCoeff]
  have h1 := aCoeff_one (by omega : 1 ≤ n)
  have h2 := aCoeff_two (by omega : 2 ≤ n)
  rw [show 1 - 1 = 0 by rfl, show 1 + 1 = 2 by rfl, h0, one_mul, h1, h2]
  have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  rw [lt_div_iff₀ (by positivity)]
  have hnm1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show n - 1 ≤ n by omega)
  have h32 : (3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) ≤ 2 * (3 : ℝ) ^ (n - 2) := by
    have : (2 : ℝ) ^ (n - 2) ≤ (3 : ℝ) ^ (n - 2) := by gcongr; norm_num
    linarith
  have hpow : 18 * (3 : ℝ) ^ (n - 2) < (4 : ℝ) ^ (n - 1) := by
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, pow_succ]
    have h6 : (4 / 3 : ℝ) ^ 6 ≤ (4 / 3 : ℝ) ^ (n - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h6num : (9 / 2 : ℝ) < (4 / 3 : ℝ) ^ 6 := by norm_num
    have hdiv : (9 / 2 : ℝ) < (4 / 3 : ℝ) ^ (n - 2) := lt_of_lt_of_le h6num h6
    rw [div_pow, lt_div_iff₀ (by positivity)] at hdiv
    linarith
  have h4eq : (4 : ℝ) ^ (n - 1) = ((2 : ℝ) ^ (n - 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hsq : 9 * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2)) < ((2 : ℝ) ^ (n - 1) + 1) ^ 2 := by
    nlinarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2) := by positivity
  calc 9 * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2)))
      ≤ (n : ℝ) * (n : ℝ) * (9 * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2))) := by
        have hstep : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) := by gcongr
        have h9pos : (0 : ℝ) < 9 * ((3 : ℝ) ^ (n - 2) + (2 : ℝ) ^ (n - 2)) := by positivity
        nlinarith
    _ < (n : ℝ) * (n : ℝ) * ((2 : ℝ) ^ (n - 1) + 1) ^ 2 :=
        mul_lt_mul_of_pos_left hsq (mul_pos hn_pos hn_pos)
    _ = ((n : ℝ) * ((2 : ℝ) ^ (n - 1) + 1)) ^ 2 := by ring

private lemma exp_161_gt_5 : (5 : ℝ) < Real.exp (161 / 100 : ℝ) := by
  have he1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (61 / 100 : ℝ) by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have he61 : (18396 / 10000 : ℝ) < Real.exp (61 / 100 : ℝ) := by norm_num at hsum ⊢; linarith
  have hsplit : Real.exp (161 / 100 : ℝ) = Real.exp 1 * Real.exp (61 / 100 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

private lemma exp_190_gt_66 : (66 / 10 : ℝ) < Real.exp (19 / 10 : ℝ) := by
  have he1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (9 / 10 : ℝ) by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
  have he9 : (245 / 100 : ℝ) < Real.exp (9 / 10 : ℝ) := by norm_num at hsum ⊢; linarith
  have hsplit : Real.exp (19 / 10 : ℝ) = Real.exp 1 * Real.exp (9 / 10 : ℝ) := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

private lemma exp_221_gt_75 : (75 / 10 : ℝ) < Real.exp (221 / 100 : ℝ) := by
  have he1 : (2718281828 / 1000000000 : ℝ) < Real.exp 1 := by
    linarith [Real.exp_one_gt_d9]
  have he21 : (121 / 100 : ℝ) ≤ Real.exp (21 / 100 : ℝ) := by
    have := Real.add_one_le_exp (21 / 100 : ℝ); linarith
  have hsplit : Real.exp (221 / 100 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp (21 / 100 : ℝ) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [hsplit]
  nlinarith

private lemma exp_div_one_add_le_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x / (1 + x)) ≤ 1 + x := by
  have hpos : 0 < 1 + x := by linarith
  have hlog : x / (1 + x) ≤ Real.log (1 + x) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at h
    have heq : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    linarith
  calc Real.exp (x / (1 + x)) ≤ Real.exp (Real.log (1 + x)) := Real.exp_le_exp.mpr hlog
    _ = 1 + x := Real.exp_log hpos

private lemma H_ratio_fact {n i : ℕ} (hi2 : 2 ≤ i) (him : i + 2 ≤ n) :
    H_ratio n i =
      ((((n - i : ℕ) + 1 : ℝ) / ((n - i : ℕ) : ℝ)) * (((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2) *
        (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (n - i - 1)) *
      ((1 + ((i : ℝ) / ((i : ℝ) + 1)) ^ (n - i)) ^ 2 /
        ((1 + (((i - 1 : ℕ) : ℝ) / (((i - 1 : ℕ) : ℝ) + 1)) ^ (n - (i - 1))) *
          (1 + (((i + 1 : ℕ) : ℝ) / (((i + 1 : ℕ) : ℝ) + 1)) ^ (n - (i + 1))))) := by
  set m : ℕ := n - i
  have hm2 : 2 ≤ m := by omega
  have hm_succ : n - (i - 1) = m + 1 := by omega
  have hm_pred : n - (i + 1) = m - 1 := by omega
  let phi : ℕ → ℝ := fun k => ((k : ℝ) / ((k : ℝ) + 1)) ^ (n - k)
  change H_ratio n i =
      (((m + 1 : ℝ) / (m : ℝ)) * (((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2) *
        (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (m - 1)) *
      ((1 + phi i) ^ 2 / ((1 + phi (i - 1)) * (1 + phi (i + 1))))
  unfold H_ratio aCoeff
  have hi_ne : i ≠ 0 := by omega
  have him1_ne : i - 1 ≠ 0 := by omega
  have hip1_ne : i + 1 ≠ 0 := by omega
  rw [if_neg hi_ne, if_neg him1_ne, if_neg hip1_ne, hm_succ, hm_pred]
  have him1_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ i by omega), Nat.cast_one]
  have hip1_cast : ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 := by push_cast; ring
  have hfac_rel : ((m + 1).factorial : ℝ) * ((m - 1).factorial : ℝ) =
      ((m + 1 : ℝ) / (m : ℝ)) * (m.factorial : ℝ) ^ 2 := by
    have hm_eq : m = (m - 1) + 1 := by omega
    have h1 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have h2 : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
      conv_lhs => rw [hm_eq, Nat.factorial_succ]
      push_cast; rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hm_eq.symm]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    rw [h1, eq_comm, div_mul_eq_mul_div, div_eq_iff hm_ne, sq, h2]
    ring
  have hni : n - i = m := rfl
  have hphi_i : ((i : ℝ) + 1) ^ m + (i : ℝ) ^ m = ((i : ℝ) + 1) ^ m * (1 + phi i) := by
    dsimp only [phi]; rw [hni, div_pow]; field_simp
  have hphi_im1 : (((i - 1 : ℕ) : ℝ) + 1) ^ (m + 1) + ((i - 1 : ℕ) : ℝ) ^ (m + 1) =
      (i : ℝ) ^ (m + 1) * (1 + phi (i - 1)) := by
    dsimp only [phi]; rw [hm_succ, him1_cast, show (i : ℝ) - 1 + 1 = (i : ℝ) by ring, div_pow]
    have hi0 : (i : ℝ) ≠ 0 := by positivity
    field_simp [hi0]
  have hphi_ip1 : (((i + 1 : ℕ) : ℝ) + 1) ^ (m - 1) + ((i + 1 : ℕ) : ℝ) ^ (m - 1) =
      ((i : ℝ) + 2) ^ (m - 1) * (1 + phi (i + 1)) := by
    dsimp only [phi]; rw [hm_pred, hip1_cast, show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring, div_pow]
    have h2ne : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp [h2ne]
  rw [hni, hphi_i, hphi_im1, hphi_ip1]
  have hbase : 1 + 1 / ((i : ℝ) * ((i : ℝ) + 2)) =
      ((i : ℝ) + 1) ^ 2 / ((i : ℝ) * ((i : ℝ) + 2)) := by
    have hi0 : (i : ℝ) ≠ 0 := by positivity
    have h2ne : (i : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hi0, h2ne]; ring
  rw [hbase, div_pow, mul_pow, ← pow_mul]
  have hexp1 : 2 * (m - 1) + 2 = 2 * m := by omega
  have hexp2 : m - 1 + 2 = m + 1 := by omega
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hm1f : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
  have hmpf : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
  have hpi1 : (1 + phi (i - 1)) ≠ 0 := by
    have : 0 ≤ phi (i - 1) := by dsimp only [phi]; positivity
    linarith
  have hpi2 : (1 + phi (i + 1)) ≠ 0 := by
    have : 0 ≤ phi (i + 1) := by dsimp only [phi]; positivity
    linarith
  have hi0 : (i : ℝ) ≠ 0 := by positivity
  have hip10 : (i : ℝ) + 1 ≠ 0 := by positivity
  have hip20 : (i : ℝ) + 2 ≠ 0 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hpow_num : ((i : ℝ) + 1) ^ (2 * (m - 1)) * ((i : ℝ) + 1) ^ 2 = ((i : ℝ) + 1) ^ (2 * m) := by
    rw [← pow_add, hexp1]
  have hpow_i : (i : ℝ) ^ (m - 1) * (i : ℝ) ^ 2 = (i : ℝ) ^ (m + 1) := by
    rw [← pow_add, hexp2]
  have hpow_ip1_sq : (((i : ℝ) + 1) ^ m) ^ 2 = ((i : ℝ) + 1) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  have hfac_mul : ((m + 1).factorial : ℝ) * ((m - 1).factorial : ℝ) * (m : ℝ) =
      (m + 1 : ℝ) * (m.factorial : ℝ) ^ 2 := by
    rw [hfac_rel]; field_simp [hm0]
  field_simp [hnf, hmf, hm1f, hmpf, hpi1, hpi2, hi0, hip10, hip20, hm0]
  have hpow_ip1_2m : (((i : ℝ) + 1) ^ m) ^ 2 = ((i : ℝ) + 1) ^ (2 * (m - 1)) * ((i : ℝ) + 1) ^ 2 := by
    rw [hpow_ip1_sq, hpow_num]
  have hpow_i_m1 : (i : ℝ) ^ (m + 1) = (i : ℝ) ^ (m - 1) * (i : ℝ) ^ 2 := hpow_i.symm
  rw [hpow_ip1_2m, hpow_i_m1, mul_pow]
  linear_combination
    (((i : ℝ) + 1) ^ (2 * (m - 1)) * ((i : ℝ) + 1) ^ 2) * (1 + phi i) ^ 2 *
      ((i : ℝ) ^ 2 * ((i : ℝ) ^ (m - 1) * ((i : ℝ) + 2) ^ (m - 1))) * hfac_mul

private lemma H_ratio_3interval {s : ℝ} (hs_ge : (5477 / 1000 : ℝ) ≤ s) :
    (6 : ℝ) ≤ (4 / 5 : ℝ) * (((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s)) *
      Real.exp ((s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2) := by
  have hs_pos : (0 : ℝ) < s := by linarith
  by_cases hs1 : s ≤ 72 / 10
  · have hf : (1505 / 1000 : ℝ) ≤ ((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have ha : (161 / 100 : ℝ) ≤ (s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have he : (5 : ℝ) ≤ Real.exp ((s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2) :=
      le_trans (le_of_lt exp_161_gt_5) (Real.exp_le_exp.mpr ha)
    nlinarith
  · by_cases hs2 : s ≤ 10
    · have hf : (15 / 11 : ℝ) ≤ ((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have ha : (19 / 10 : ℝ) ≤ (s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have he : (66 / 10 : ℝ) ≤ Real.exp ((s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2) :=
        le_trans (le_of_lt exp_190_gt_66) (Real.exp_le_exp.mpr ha)
      nlinarith
    · have hf : (1 : ℝ) ≤ ((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s) := by
        rw [one_le_div (by positivity)]; linarith
      have ha : (221 / 100 : ℝ) ≤ (s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have he : (75 / 10 : ℝ) ≤ Real.exp ((s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2) :=
        le_trans (le_of_lt exp_221_gt_75) (Real.exp_le_exp.mpr ha)
      nlinarith

private lemma H_ratio_phi_corr {n i : ℕ} (hn : 30 ≤ n) (hi2 : 2 ≤ i) (hiK : i ≤ K_cut n) :
    (4 / 5 : ℝ) ≤
      (1 + ((i : ℝ) / ((i : ℝ) + 1)) ^ (n - i)) ^ 2 /
        ((1 + (((i - 1 : ℕ) : ℝ) / (((i - 1 : ℕ) : ℝ) + 1)) ^ (n - (i - 1))) *
          (1 + (((i + 1 : ℕ) : ℝ) / (((i + 1 : ℕ) : ℝ) + 1)) ^ (n - (i + 1)))) := by
  have hK_le : K_cut n + 2 ≤ n := K_cut_add_two_le hn
  set m : ℕ := n - i
  have hm2 : 2 ≤ m := by omega
  have hm_succ : n - (i - 1) = m + 1 := by omega
  have hm_pred : n - (i + 1) = m - 1 := by omega
  let phi : ℕ → ℝ := fun k => ((k : ℝ) / ((k : ℝ) + 1)) ^ (n - k)
  change (4 / 5 : ℝ) ≤ (1 + phi i) ^ 2 / ((1 + phi (i - 1)) * (1 + phi (i + 1)))
  have hphi_le : phi (i - 1) ≤ phi i := by
    dsimp only [phi]
    have hni : n - i = m := rfl
    rw [hm_succ, hni]
    have him1_cast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ i by omega), Nat.cast_one]
    rw [him1_cast, show (i : ℝ) - 1 + 1 = (i : ℝ) by ring]
    have hfrac_le : ((i : ℝ) - 1) / (i : ℝ) ≤ (i : ℝ) / ((i : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hfrac_le1 : ((i : ℝ) - 1) / (i : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hfrac_nn : 0 ≤ ((i : ℝ) - 1) / (i : ℝ) := div_nonneg (by
      have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi2
      linarith) (by positivity)
    calc (((i : ℝ) - 1) / (i : ℝ)) ^ (m + 1)
        ≤ (((i : ℝ) - 1) / (i : ℝ)) ^ m := pow_le_pow_of_le_one hfrac_nn hfrac_le1 (by omega)
      _ ≤ ((i : ℝ) / ((i : ℝ) + 1)) ^ m := pow_le_pow_left₀ hfrac_nn hfrac_le m
  set s : ℝ := Real.sqrt (n : ℝ)
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hs_ge : (5477 / 1000 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
  have hi_le_s : (i : ℝ) ≤ (55 / 100 : ℝ) * s :=
    le_trans (Nat.cast_le.mpr hiK) (K_cut_le_real n)
  have hphi_ip1_le : phi (i + 1) ≤ 1 / 4 := by
    dsimp only [phi]
    rw [hm_pred, show ((i + 1 : ℕ) : ℝ) = (i : ℝ) + 1 by push_cast; ring,
        show (i : ℝ) + 1 + 1 = (i : ℝ) + 2 by ring]
    have hbase_le : ((i : ℝ) + 1) / ((i : ℝ) + 2) ≤ Real.exp (-(1 / ((i : ℝ) + 2))) := by
      have heq : ((i : ℝ) + 1) / ((i : ℝ) + 2) = -(1 / ((i : ℝ) + 2)) + 1 := by
        have : (i : ℝ) + 2 ≠ 0 := by positivity
        field_simp [this]; ring
      rw [heq]; exact Real.add_one_le_exp _
    have hpow_le : (((i : ℝ) + 1) / ((i : ℝ) + 2)) ^ (m - 1) ≤
        Real.exp (-((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2)) := by
      calc (((i : ℝ) + 1) / ((i : ℝ) + 2)) ^ (m - 1)
          ≤ (Real.exp (-(1 / ((i : ℝ) + 2)))) ^ (m - 1) :=
            pow_le_pow_left₀ (by positivity) hbase_le (m - 1)
        _ = Real.exp (((m - 1 : ℕ) : ℝ) * (-(1 / ((i : ℝ) + 2)))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (-((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2)) := by ring_nf
    have hge4 : (4 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hm_cast : ((m - 1 : ℕ) : ℝ) = (n : ℝ) - (i : ℝ) - 1 := by
        have h1 : (m - 1) + i + 1 = n := by omega
        have h2 : ((m - 1 : ℕ) : ℝ) + (i : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        linarith
      rw [hm_cast]; nlinarith
    have hexp4 : Real.exp (-((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2)) ≤ Real.exp (-4) := by
      apply Real.exp_le_exp.mpr
      have : -((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2) = -(((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 2)) := by ring
      linarith
    have he4_gt : (4 : ℝ) < Real.exp 4 := by
      have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      have h24 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [h4]; linarith
    have hexp_m4 : Real.exp (-4) ≤ 1 / 4 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (le_of_lt he4_gt)
    exact le_trans hpow_le (le_trans hexp4 hexp_m4)
  have hpi_nn : 0 ≤ phi i := by dsimp only [phi]; positivity
  have hpm_nn : 0 ≤ phi (i - 1) := by dsimp only [phi]; positivity
  have hpp_nn : 0 ≤ phi (i + 1) := by dsimp only [phi]; positivity
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- **Lemma 1.3 (Hutchinson Bound for Regime 1)**:
`6 ≤ H_ratio n i` for all `n ≥ 30` and `2 ≤ i ≤ K_cut n`. -/
theorem H_ratio_ge_six {n i : ℕ} (hn : 30 ≤ n) (hi2 : 2 ≤ i) (hiK : i ≤ K_cut n) :
    6 ≤ H_ratio n i := by
  have hK_le : K_cut n + 2 ≤ n := K_cut_add_two_le hn
  set m : ℕ := n - i
  have hm2 : 2 ≤ m := by omega
  let phi : ℕ → ℝ := fun k => ((k : ℝ) / ((k : ℝ) + 1)) ^ (n - k)
  have hH_fact : H_ratio n i =
      (((m + 1 : ℝ) / (m : ℝ)) * (((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2) *
        (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (m - 1)) *
      ((1 + phi i) ^ 2 / ((1 + phi (i - 1)) * (1 + phi (i + 1)))) :=
    H_ratio_fact hi2 (by omega)
  have hcorr : (4 / 5 : ℝ) ≤ (1 + phi i) ^ 2 / ((1 + phi (i - 1)) * (1 + phi (i + 1))) :=
    H_ratio_phi_corr hn hi2 hiK
  set s : ℝ := Real.sqrt (n : ℝ)
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
  have hs_ge : (5477 / 1000 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    norm_num; linarith
  have hi_le_s : (i : ℝ) ≤ (55 / 100 : ℝ) * s :=
    le_trans (Nat.cast_le.mpr hiK) (K_cut_le_real n)
  -- Bound (1 + 1/(i*(i+2)))^(m-1) >= exp((m-1)/(i+1)^2)
  have hexp_pow : Real.exp (((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2) ≤
      (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (m - 1) := by
    have hx_nn : (0 : ℝ) ≤ 1 / ((i : ℝ) * ((i : ℝ) + 2)) := by positivity
    have h1 := exp_div_one_add_le_one_add hx_nn
    have hsimp : (1 / ((i : ℝ) * ((i : ℝ) + 2))) / (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) =
        1 / ((i : ℝ) + 1) ^ 2 := by
      have hi0 : (i : ℝ) ≠ 0 := by positivity
      have h20 : (i : ℝ) + 2 ≠ 0 := by positivity
      have h10 : (i : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hi0, h20, h10]; ring
    rw [hsimp] at h1
    calc Real.exp (((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2)
        = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / ((i : ℝ) + 1) ^ 2)) := by ring_nf
      _ = (Real.exp (1 / ((i : ℝ) + 1) ^ 2)) ^ (m - 1) := by rw [Real.exp_nat_mul]
      _ ≤ (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (m - 1) :=
          pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 (m - 1)
  -- Combine into lower bound in terms of s = sqrt n
  have hm_rat : (1 : ℝ) ≤ (m + 1 : ℝ) / (m : ℝ) := by
    rw [one_le_div (by positivity)]; linarith
  have hbase_lb : (4 / 5 : ℝ) * (((i : ℝ) + 2) / (i : ℝ)) *
      Real.exp (((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2) ≤ H_ratio n i := by
    rw [hH_fact]
    have hsq_ge : ((i : ℝ) + 2) / (i : ℝ) ≤ ((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h1 : (((i : ℝ) + 2) / (i : ℝ)) * Real.exp (((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2) ≤
        ((m + 1 : ℝ) / (m : ℝ)) * (((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2) *
          (1 + 1 / ((i : ℝ) * ((i : ℝ) + 2))) ^ (m - 1) := by
      have ha : ((i : ℝ) + 2) / (i : ℝ) ≤ ((m + 1 : ℝ) / (m : ℝ)) * (((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2) := by
        have hpos : (0 : ℝ) < ((i : ℝ) + 1) ^ 2 / (i : ℝ) ^ 2 := by positivity
        nlinarith
      exact mul_le_mul ha hexp_pow (le_of_lt (Real.exp_pos _)) (by positivity)
    have h2 := mul_le_mul h1 hcorr (by norm_num) (by positivity)
    linarith
  have hm_cast : ((m - 1 : ℕ) : ℝ) = s ^ 2 - (i : ℝ) - 1 := by
    have h1 : (m - 1) + i + 1 = n := by omega
    have h2 : ((m - 1 : ℕ) : ℝ) + (i : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
    linarith
  have hfac_ge_s : ((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s) ≤ ((i : ℝ) + 2) / (i : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hexp_arg_ge : (s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2 ≤
      ((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2 := by
    have hnum_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) := by positivity
    rw [hm_cast] at hnum_nn ⊢
    have hnum : s ^ 2 - (55 / 100 : ℝ) * s - 1 ≤ s ^ 2 - (i : ℝ) - 1 := by linarith
    have hden : ((i : ℝ) + 1) ^ 2 ≤ ((55 / 100 : ℝ) * s + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact div_le_div₀ hnum_nn hnum (by positivity) hden
  have htarget := H_ratio_3interval hs_ge
  have hmono_comb : (4 / 5 : ℝ) * (((55 / 100 : ℝ) * s + 2) / ((55 / 100 : ℝ) * s)) *
      Real.exp ((s ^ 2 - (55 / 100 : ℝ) * s - 1) / ((55 / 100 : ℝ) * s + 1) ^ 2) ≤
      (4 / 5 : ℝ) * (((i : ℝ) + 2) / (i : ℝ)) *
      Real.exp (((m - 1 : ℕ) : ℝ) / ((i : ℝ) + 1) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hfac_ge_s (show (0 : ℝ) ≤ 4 / 5 by norm_num)
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hexp_arg_ge) (le_of_lt (Real.exp_pos _)) (by positivity)
  exact le_trans htarget (le_trans hmono_comb hbase_lb)

/-- **Regime 1 Main Theorem**: For all `n ≥ 30` and `1 ≤ i ≤ K_cut n`,
`1 < (-1)^i * n! * Q_n(v1_pt n i)`. -/
theorem regime1_bound {n i : ℕ} (hn : 30 ≤ n) (hi1 : 1 ≤ i) (hiK : i ≤ K_cut n) :
    1 < (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval (v1_pt n i) := by
  have hK_le : K_cut n + 2 ≤ n := K_cut_add_two_le hn
  apply eval_Q_v1_pt_gt_one (by omega) hi1 (by omega)
  split_ifs with h1
  · exact H_ratio_one_gt_nine hn
  · exact H_ratio_ge_six hn (by omega) hiK

/-- Padé lower bound `2 * t / (2 + t) ≤ Real.log (1 + t)` for `0 ≤ t`. -/
lemma log_one_add_ge_pade {t : ℝ} (ht : 0 ≤ t) :
    2 * t / (2 + t) ≤ Real.log (1 + t) := by
  let f : ℝ → ℝ := fun s => Real.log (1 + s) - 2 * s / (2 + s)
  have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (s ^ 2 / ((1 + s) * (2 + s) ^ 2)) s := by
    intro s hs
    have hs1 : (1 + s) ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    have hs2 : (2 + s) ≠ 0 := by linarith [Set.mem_Ici.mp hs]
    have h1 := ((hasDerivAt_id' s).const_add 1).log hs1
    have h2 := ((hasDerivAt_id' s).const_mul 2).div ((hasDerivAt_id' s).const_add 2) hs2
    have hd : HasDerivAt f _ s := h1.sub h2
    convert hd using 1
    field_simp
    ring
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
    · exact fun s hs => (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsm : s ∈ Set.Ici (0 : ℝ) := interior_subset hs
      rw [(hderiv s hsm).deriv]
      have hs0 : 0 ≤ s := Set.mem_Ici.mp hsm
      have hs1 : 0 < 1 + s := by linarith
      have hs2 : 0 < 2 + s := by linarith
      positivity
  have hf0 : f 0 ≤ f t := hmono (Set.mem_Ici.mpr le_rfl) ht ht
  dsimp [f] at hf0
  norm_num at hf0
  linarith

/-- **Stitch Upper Bound**: For all `n ≥ 30` with `K = K_cut n`,
`v1_pt n K ≤ sqrt 2 * K / (n - K) * exp (-(n - K - 1) / (K + 1))`. -/
theorem v1_pt_K_le {n : ℕ} (hn : 30 ≤ n) :
    v1_pt n (K_cut n) ≤
      Real.sqrt 2 * (K_cut n : ℝ) / ((n - K_cut n : ℕ) : ℝ) *
        Real.exp (-((n - K_cut n - 1 : ℕ) : ℝ) / ((K_cut n + 1 : ℕ) : ℝ)) := by
  set K : ℕ := K_cut n
  have hK3 : 3 ≤ K := K_cut_ge_three hn
  have hK_le : K + 2 ≤ n := K_cut_add_two_le hn
  set m : ℕ := n - K
  have hm2 : 2 ≤ m := by omega
  have hm_succ : n - (K - 1) = m + 1 := by omega
  have hm_pred : n - (K + 1) = m - 1 := by omega
  have hL_nn : 0 ≤ v1_pt n K := le_of_lt (v1_pt_pos n K)
  have hR_nn : 0 ≤ Real.sqrt 2 * (K : ℝ) / (m : ℝ) *
      Real.exp (-((m - 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) := by positivity
  suffices hsq : v1_pt n K ^ 2 ≤
      (Real.sqrt 2 * (K : ℝ) / (m : ℝ) *
        Real.exp (-((m - 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ 2 by
    nlinarith
  have hv_sq : v1_pt n K ^ 2 = aCoeff n (K - 1) / aCoeff n (K + 1) :=
    Real.sq_sqrt (div_nonneg (le_of_lt (aCoeff_pos n _)) (le_of_lt (aCoeff_pos n _)))
  rw [hv_sq]
  have hR_sq : (Real.sqrt 2 * (K : ℝ) / (m : ℝ) *
      Real.exp (-((m - 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ 2 =
      2 * (K : ℝ) ^ 2 / (m : ℝ) ^ 2 *
        (Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ (m - 1) := by
    rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_nat_mul,
        ← Real.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  rw [hR_sq]
  -- Simplify aCoeff n (K - 1) / aCoeff n (K + 1)
  have hKm1_ne : K - 1 ≠ 0 := by omega
  have hKp1_ne : K + 1 ≠ 0 := by omega
  have ha_div : aCoeff n (K - 1) / aCoeff n (K + 1) =
      (1 / (((m + 1 : ℝ) * (m : ℝ)))) *
      (((K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1)) /
        (((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1))) := by
    unfold aCoeff
    rw [if_neg hKm1_ne, if_neg hKp1_ne, hm_succ, hm_pred]
    have hKm1_c : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ K by omega), Nat.cast_one]
    have hKp1_c : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rw [hKm1_c, hKp1_c, show (K : ℝ) - 1 + 1 = (K : ℝ) by ring,
        show (K : ℝ) + 1 + 1 = (K : ℝ) + 2 by ring]
    have hfac_ratio : ((m - 1).factorial : ℝ) / ((m + 1).factorial : ℝ) =
        1 / ((m + 1 : ℝ) * (m : ℝ)) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      have h1 : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h2 : (m.factorial : ℝ) = (m : ℝ) * ((m - 1).factorial : ℝ) := by
        conv_lhs => rw [hm_eq, Nat.factorial_succ]
        push_cast; rw [show ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) by exact_mod_cast hm_eq.symm]
      have hmp : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      have hm10 : (m + 1 : ℝ) ≠ 0 := by positivity
      rw [h1, h2]
      field_simp [hmp, hm0, hm10]
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    have h1f : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    have h2f : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    have hd : ((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1) ≠ 0 := by positivity
    have : (n.factorial : ℝ) / ((m + 1).factorial : ℝ) *
        ((K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1)) /
        ((n.factorial : ℝ) / ((m - 1).factorial : ℝ) *
          (((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1))) =
        (((m - 1).factorial : ℝ) / ((m + 1).factorial : ℝ)) *
        (((K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1)) /
          (((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1))) := by
      field_simp [hnf, h1f, h2f, hd]
    rw [this, hfac_ratio]
  rw [ha_div]
  have h1 : 1 / ((m + 1 : ℝ) * (m : ℝ)) ≤ 1 / (m : ℝ) ^ 2 := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have h2 : ((K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1)) /
      (((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1)) ≤
      2 * (K : ℝ) ^ 2 * ((K : ℝ) / ((K : ℝ) + 2)) ^ (m - 1) := by
    have hnum : (K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1) ≤ 2 * (K : ℝ) ^ (m + 1) := by
      have hK_ge : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 1 ≤ K by omega)
      have : ((K : ℝ) - 1) ^ (m + 1) ≤ (K : ℝ) ^ (m + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (m + 1)
      linarith
    have hden : ((K : ℝ) + 2) ^ (m - 1) ≤
        ((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1) := by
      have : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ (m - 1) := by positivity
      linarith
    have hstep := div_le_div₀ (by positivity) hnum (by positivity) hden
    have heq : 2 * (K : ℝ) ^ (m + 1) / ((K : ℝ) + 2) ^ (m - 1) =
        2 * (K : ℝ) ^ 2 * ((K : ℝ) / ((K : ℝ) + 2)) ^ (m - 1) := by
      rw [div_pow]
      have hpow : (K : ℝ) ^ (m + 1) = (K : ℝ) ^ 2 * (K : ℝ) ^ (m - 1) := by
        rw [← pow_add, show 2 + (m - 1) = m + 1 by omega]
      rw [hpow]; ring
    rwa [heq] at hstep
  have h3 : (K : ℝ) / ((K : ℝ) + 2) ≤ Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ)) := by
    have hu : (0 : ℝ) ≤ 2 / (K : ℝ) := by positivity
    have hpade := log_one_add_ge_pade hu
    have hK0 : (K : ℝ) ≠ 0 := by positivity
    have hKp10 : (K : ℝ) + 1 ≠ 0 := by positivity
    have hKp20 : (K : ℝ) + 2 ≠ 0 := by positivity
    have hL : 2 * (2 / (K : ℝ)) / (2 + 2 / (K : ℝ)) = 2 / ((K + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hK0, hKp10]
    have hR : 1 + 2 / (K : ℝ) = ((K : ℝ) + 2) / (K : ℝ) := by
      field_simp [hK0]
    rw [hL, hR] at hpade
    have hneg : Real.log ((K : ℝ) / ((K : ℝ) + 2)) ≤ -(2 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      rw [show (K : ℝ) / ((K : ℝ) + 2) = (((K : ℝ) + 2) / (K : ℝ))⁻¹ by rw [inv_div],
          Real.log_inv]
      have : -(2 : ℝ) / ((K + 1 : ℕ) : ℝ) = -(2 / ((K + 1 : ℕ) : ℝ)) := by ring
      linarith
    calc (K : ℝ) / ((K : ℝ) + 2)
        = Real.exp (Real.log ((K : ℝ) / ((K : ℝ) + 2))) :=
          (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hneg
  have h3p : ((K : ℝ) / ((K : ℝ) + 2)) ^ (m - 1) ≤
      (Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ (m - 1) :=
    pow_le_pow_left₀ (by positivity) h3 (m - 1)
  have hKm1_nn : (0 : ℝ) ≤ (K : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    linarith
  calc (1 / ((m + 1 : ℝ) * (m : ℝ))) *
        (((K : ℝ) ^ (m + 1) + ((K : ℝ) - 1) ^ (m + 1)) /
          (((K : ℝ) + 2) ^ (m - 1) + ((K : ℝ) + 1) ^ (m - 1)))
      ≤ (1 / (m : ℝ) ^ 2) * (2 * (K : ℝ) ^ 2 * ((K : ℝ) / ((K : ℝ) + 2)) ^ (m - 1)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ ≤ (1 / (m : ℝ) ^ 2) * (2 * (K : ℝ) ^ 2 * (Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ (m - 1)) := by
        gcongr
    _ = 2 * (K : ℝ) ^ 2 / (m : ℝ) ^ 2 * (Real.exp (-(2 : ℝ) / ((K + 1 : ℕ) : ℝ))) ^ (m - 1) := by
        ring

/-! ### Section 5: Final Assembly Combinator (`main_of_regime2`) -/

/-- Exact Regime 2 interface satisfied by `arxiv2502_part234.lean`. -/
def Regime2Hypothesis : Prop :=
  ∀ n : ℕ, 30 ≤ n →
    ∃ v2 : Fin (n - 1 - K_cut n) → ℝ,
      StrictMono v2 ∧
      (∀ h : 0 < n - 1 - K_cut n,
        Real.sqrt 2 * (K_cut n : ℝ) / ((n - K_cut n : ℕ) : ℝ) *
          Real.exp (-((n - K_cut n - 1 : ℕ) : ℝ) / ((K_cut n + 1 : ℕ) : ℝ)) < v2 ⟨0, h⟩) ∧
      (∀ j : Fin (n - 1 - K_cut n),
        1 < (-1 : ℝ) ^ (K_cut n + 1 + j.val) * (n.factorial : ℝ) * (Q n).eval (v2 j))

lemma sign_T_of_Q_gt_one {n i : ℕ} {v : ℝ}
    (hQ : 1 < (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval v) :
    0 < (-1 : ℝ) ^ i * (T n).eval v := by
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := ne_of_gt hfac_pos
  have hT_eq : (-1 : ℝ) ^ i * (n.factorial : ℝ) * (T n).eval v =
      (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval v - (-1 : ℝ) ^ (i + n) := by
    unfold T
    rw [eval_sub, eval_C, pow_add]
    field_simp [hfac_ne]
  have hpow_le : (-1 : ℝ) ^ (i + n) ≤ 1 := by
    rcases Nat.even_or_odd (i + n) with he | ho
    · rw [he.neg_one_pow]
    · rw [ho.neg_one_pow]; norm_num
  have hprod : 0 < (n.factorial : ℝ) * ((-1 : ℝ) ^ i * (T n).eval v) := by
    have : (n.factorial : ℝ) * ((-1 : ℝ) ^ i * (T n).eval v) =
        (-1 : ℝ) ^ i * (n.factorial : ℝ) * (T n).eval v := by ring
    linarith
  nlinarith

theorem part1_ge_30 (hR2 : Regime2Hypothesis) {n : ℕ} (hn : 30 ≤ n) :
    ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  set K : ℕ := K_cut n
  have hK3 : 3 ≤ K := K_cut_ge_three hn
  have hK_le : K + 2 ≤ n := K_cut_add_two_le hn
  have hrem_pos : 0 < n - 1 - K := by omega
  obtain ⟨v2, hv2_mono, hv2_stitch, hv2_Q⟩ := hR2 n hn
  have hstitch : v1_pt n K < v2 ⟨0, hrem_pos⟩ :=
    lt_of_le_of_lt (v1_pt_K_le hn) (hv2_stitch hrem_pos)
  let v : Fin (n - 1) → ℝ := fun i =>
    if hi : i.val < K then v1_pt n (i.val + 1)
    else v2 ⟨i.val - K, by omega⟩
  apply part1_of_sign_witness (by omega) v
  · intro i
    dsimp [v]
    split_ifs with hi
    · exact v1_pt_pos n (i.val + 1)
    · have hv2_0_pos : 0 < v2 ⟨0, hrem_pos⟩ := lt_trans (v1_pt_pos n K) hstitch
      have hle : v2 ⟨0, hrem_pos⟩ ≤ v2 ⟨i.val - K, by omega⟩ :=
        hv2_mono.monotone (show (⟨0, hrem_pos⟩ : Fin (n - 1 - K)) ≤ ⟨i.val - K, by omega⟩ by
          change 0 ≤ i.val - K; omega)
      exact lt_of_lt_of_le hv2_0_pos hle
  · intro i j hij
    dsimp [v]
    split_ifs with hi hj
    · exact v1_pt_strictMono (by omega) (by omega) (by omega) (by omega)
    · have h1 : v1_pt n (i.val + 1) ≤ v1_pt n K := by
        rcases eq_or_lt_of_le (show i.val + 1 ≤ K by omega) with heq | hlt
        · rw [heq]
        · exact le_of_lt (v1_pt_strictMono (by omega) (by omega) hlt (by omega))
      have h2 : v2 ⟨0, hrem_pos⟩ ≤ v2 ⟨j.val - K, by omega⟩ :=
        hv2_mono.monotone (show (⟨0, hrem_pos⟩ : Fin (n - 1 - K)) ≤ ⟨j.val - K, by omega⟩ by
          change 0 ≤ j.val - K; omega)
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le hstitch h2)
    · omega
    · exact hv2_mono (show (⟨i.val - K, by omega⟩ : Fin (n - 1 - K)) < ⟨j.val - K, by omega⟩ by
        change i.val - K < j.val - K; omega)
  · intro i
    dsimp [v]
    split_ifs with hi
    · exact sign_T_of_Q_gt_one (regime1_bound hn (by omega) (by omega))
    · have hq := hv2_Q ⟨i.val - K, by omega⟩
      have heq : K + 1 + (i.val - K) = i.val + 1 := by omega
      rw [heq] at hq
      exact sign_T_of_Q_gt_one hq

/-- **Final Assembly Theorem**: Given `Regime2Hypothesis` from `arxiv2502_part234.lean`,
proves the entire `arxiv-2502.17274` conjecture (`ConjectureStatement`) with 0 `sorry`. -/
theorem main_of_regime2 (hR2 : Regime2Hypothesis) : ConjectureStatement := by
  have hpart1 : ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
    intro n hn
    by_cases h29 : n ≤ 29
    · exact part1_le_29 n hn h29
    · exact part1_ge_30 hR2 (by omega)
  exact ⟨hpart1, part2_of_part1 hpart1⟩

end OMA.Arxiv250217274Proof

/-!
# Parts 2, 3, and 4 of the Complete Proof of `arxiv-2502.17274` (Theorem 1)

Proves the entire Regime 2 (`n >= 30`, `K + 1 <= i <= n - 1`, `K = floor(0.55 * sqrt n)`)
sign-alternation & stitch theorem for `Q n`:
- Section 1 (Lemma 2.1): Complete classification and simplicity of zeros `z_m`, `conj z_m` of
  `1 + v * z * exp z = 0` for `v in (0, e)` via `f_strip y = (sin y / y) * exp (y / tan y)`.
- Section 2 (Lemma 2.2): Exact Mittag-Leffler expansion of `(Q n).eval v` for `v in (0, e)` and
  `n >= 1` via Cauchy-Goursat on rectangles `[-L, L] x [-2*M*pi, 2*M*pi]`.
- Section 3 (Lemmas 3.1 - 3.3): Pole separation `|z_m|^2 - |z_0|^2 >= 3 * m^2 * pi^2` and
  prefactor ratio `||1 - v*z_m|| / ||1 + z_m|| < 6 * (||1 - v*z_0|| / ||1 + z_0||)`.
- Section 4 (Lemmas 4.1 - 4.3): Phase points `beta2 n i`, stitch with Regime 1's upper bound
  on `v1_pt n K`, tail `< 1/2`, amplitude `n! * A_n > 2`, and exported `part234_main`.
-/

namespace OMA.Arxiv250217274Part234

open Polynomial Complex Real MeasureTheory Filter Topology
open scoped BigOperators

/-! ### Section 1: Polynomial Definitions & Lemma 2.1 (Zeros of `1 + v * z * exp z = 0`) -/

noncomputable def B (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n + 1),
    Polynomial.C (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) *
      Polynomial.X ^ j

noncomputable def Q (n : ℕ) : Polynomial ℝ :=
  B n - Polynomial.X * B (n - 1)

lemma eval_B (n : ℕ) (v : ℝ) :
    (B n).eval v =
      ∑ j ∈ Finset.range (n + 1),
        (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j := by
  unfold B
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j _
  simp

/-- Strip function `f_strip y = (sin y / y) * exp (y * cos y / sin y)`. -/
noncomputable def f_strip (y : ℝ) : ℝ :=
  (Real.sin y / y) * Real.exp (y * Real.cos y / Real.sin y)

/-- Real part `alpha_of y = - y * cos y / sin y` of the zero with imaginary part `y`. -/
noncomputable def alpha_of (y : ℝ) : ℝ :=
  -(y * Real.cos y / Real.sin y)

/-- Complex zero candidate `z_of y = alpha_of y + I * y`. -/
noncomputable def z_of (y : ℝ) : ℂ :=
  (alpha_of y : ℂ) + (y : ℂ) * Complex.I

/-- On any upper strip `(2*m*π, (2*m+1)*π)`, `0 < sin y`. -/
lemma sin_pos_on_strip (m : ℕ) {y : ℝ}
    (hlo : 2 * (m : ℝ) * Real.pi < y) (hhi : y < (2 * (m : ℝ) + 1) * Real.pi) :
    0 < Real.sin y := by
  have hper : Real.sin y = Real.sin (y - 2 * (m : ℝ) * Real.pi) := by
    have h1 : y = (y - 2 * (m : ℝ) * Real.pi) + (m : ℕ) * (2 * Real.pi) := by ring
    conv_lhs => rw [h1]
    exact Real.sin_add_nat_mul_two_pi _ m
  rw [hper]
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

lemma f_strip_pos {y : ℝ} (hy : 0 < y) (hsin : 0 < Real.sin y) : 0 < f_strip y := by
  unfold f_strip
  positivity

/-- Exact derivative of `f_strip` at any `y > 0` with `sin y ≠ 0`:
`f_strip'(y) = -((y - sin y * cos y)^2 + sin^4 y) / (y * sin^2 y) * f_strip y`. -/
lemma hasDerivAt_f_strip {y : ℝ} (hy : y ≠ 0) (hsin : Real.sin y ≠ 0) :
    HasDerivAt f_strip
      (-(((y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4) / (y * Real.sin y ^ 2)) *
        f_strip y) y := by
  have h1 : HasDerivAt (fun t => Real.sin t / t)
      ((Real.cos y * y - Real.sin y * 1) / y ^ 2) y :=
    (Real.hasDerivAt_sin y).div (hasDerivAt_id y) hy
  have hnum : HasDerivAt (fun t => t * Real.cos t)
      (1 * Real.cos y + y * (-Real.sin y)) y :=
    (hasDerivAt_id y).mul (Real.hasDerivAt_cos y)
  have harg : HasDerivAt (fun t => t * Real.cos t / Real.sin t)
      (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
        (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2) y :=
    hnum.div (Real.hasDerivAt_sin y) hsin
  have hexp : HasDerivAt (fun t => Real.exp (t * Real.cos t / Real.sin t))
      (Real.exp (y * Real.cos y / Real.sin y) *
        (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
          (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2)) y :=
    harg.exp
  have hprod := h1.mul hexp
  have hEq :
      ((Real.cos y * y - Real.sin y * 1) / y ^ 2) * Real.exp (y * Real.cos y / Real.sin y) +
        (Real.sin y / y) * (Real.exp (y * Real.cos y / Real.sin y) *
          (((1 * Real.cos y + y * (-Real.sin y)) * Real.sin y -
            (y * Real.cos y) * Real.cos y) / Real.sin y ^ 2)) =
      -(((y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4) / (y * Real.sin y ^ 2)) *
        f_strip y := by
    unfold f_strip
    have hsc := Real.sin_sq_add_cos_sq y
    have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
    have hs2 : Real.sin y ^ 2 ≠ 0 := pow_ne_zero 2 hsin
    field_simp
    linear_combination (Real.sin y ^ 2 - y ^ 2) * hsc
  rw [hEq] at hprod
  exact hprod

lemma f_strip_strictAntiOn_strip (m : ℕ) :
    StrictAntiOn f_strip (Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
  · intro y hy
    have hsin : Real.sin y ≠ 0 := ne_of_gt (sin_pos_on_strip m hy.1 hy.2)
    have hy0 : y ≠ 0 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : 0 < y := by nlinarith [hy.1]
      exact ne_of_gt this
    exact (hasDerivAt_f_strip hy0 hsin).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioo] at hy
    have hsin_pos : 0 < Real.sin y := sin_pos_on_strip m hy.1 hy.2
    have hy_pos : 0 < y := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith [hy.1]
    have hd := hasDerivAt_f_strip (ne_of_gt hy_pos) (ne_of_gt hsin_pos)
    rw [hd.deriv]
    have hf_pos : 0 < f_strip y := f_strip_pos hy_pos hsin_pos
    have hnum_pos : 0 < (y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4 := by
      have h1 : 0 ≤ (y - Real.sin y * Real.cos y) ^ 2 := sq_nonneg _
      have h2 : 0 < Real.sin y ^ 4 := pow_pos hsin_pos 4
      linarith
    have hden_pos : 0 < y * Real.sin y ^ 2 := mul_pos hy_pos (pow_pos hsin_pos 2)
    have hq_pos : 0 < ((y - Real.sin y * Real.cos y) ^ 2 + Real.sin y ^ 4) / (y * Real.sin y ^ 2) :=
      div_pos hnum_pos hden_pos
    nlinarith

/-- Elementary inequality: for `x > 0`, `sin x < x` gives `x * cos x < sin x` on `(0, π/2]`,
and `cos x > 1 - x^2 / 2`, etc. Here we prove `f_strip` takes arbitrarily small values near `(2m+1)π⁻`
and values `> v` near `(2mπ)⁺` for any `v ∈ (0, e)`. -/
lemma exists_strip_point_lt (m : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi), f_strip y < v := by
  -- Pick `y = (2m + 1)π - δ` with `δ ∈ (0, π/4)` small enough that `f_strip y < δ / π < v`
  let δ : ℝ := min (Real.pi / 4) (v * Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le2 : δ ≤ v * Real.pi / 2 := min_le_right _ _
  let y : ℝ := (2 * (m : ℝ) + 1) * Real.pi - δ
  have hy_mem : y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) := by
    constructor <;> dsimp [y] <;> linarith [Real.pi_pos]
  refine ⟨y, hy_mem, ?_⟩
  have hsin_eq : Real.sin y = Real.sin δ := by
    have h1 : y = (Real.pi - δ) + (m : ℕ) * (2 * Real.pi) := by dsimp [y]; ring
    rw [h1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_sub]
  have hcos_eq : Real.cos y = -Real.cos δ := by
    have h1 : y = (Real.pi - δ) + (m : ℕ) * (2 * Real.pi) := by dsimp [y]; ring
    rw [h1, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hy_ge : Real.pi / 2 < y := by
    dsimp [y]
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [Real.pi_pos]
  have hy_pos : 0 < y := by linarith [Real.pi_pos]
  have hexp_le : Real.exp (y * Real.cos y / Real.sin y) ≤ 1 := by
    rw [Real.exp_le_one_iff, hsin_eq, hcos_eq, mul_neg, neg_div]
    have : 0 < y * Real.cos δ / Real.sin δ := by positivity
    linarith
  have hsin_lt : Real.sin δ < δ := Real.sin_lt hδ_pos
  unfold f_strip
  have h1 : Real.sin y / y < v := by
    rw [hsin_eq, div_lt_iff₀ hy_pos]
    have h2 : δ ≤ v * (Real.pi / 2) := by linarith
    have h3 : v * (Real.pi / 2) < v * y := mul_lt_mul_of_pos_left hy_ge hv
    linarith
  have hnonneg : 0 ≤ Real.sin y / y := by rw [hsin_eq]; positivity
  nlinarith

lemma exists_strip_point_gt_zero {v : ℝ} (hve : v < Real.exp 1) :
    ∃ y ∈ Set.Ioo (0 : ℝ) Real.pi, v < f_strip y := by
  -- As `y → 0⁺`, `sin y / y → 1` and `y * cos y / sin y → 1`, so `f_strip y → exp 1 > v`.
  -- Elementary bound on `(0, 1]`: `sin y > y - y^3/6`, `cos y ≥ 1 - y^2/2`, `sin y < y`,
  -- so `y * cos y / sin y > 1 - y^2/2`, and `f_strip y > (1 - y^2/6) * exp (1 - y^2/2) ≥ exp 1 * (1 - 2*y^2/3)`.
  have hgap : 0 < Real.exp 1 - v := sub_pos.mpr hve
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  let ε : ℝ := (Real.exp 1 - v) / Real.exp 1
  have hε_pos : 0 < ε := div_pos hgap he_pos
  let y : ℝ := min (1 / 2) (Real.sqrt (ε / 2))
  have hy_pos : 0 < y := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hy_le1 : y ≤ 1 / 2 := min_le_left _ _
  have hy_le2 : y ≤ Real.sqrt (ε / 2) := min_le_right _ _
  have hy_sq : y ^ 2 ≤ ε / 2 := by
    have h1 : y ^ 2 ≤ (Real.sqrt (ε / 2)) ^ 2 := by nlinarith [Real.sqrt_nonneg (ε / 2)]
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hy_pos, by linarith [Real.pi_gt_three]⟩
  refine ⟨y, hy_mem, ?_⟩
  have hsin_gt : y - y ^ 3 / 6 < Real.sin y := Real.sin_gt_sub_cube hy_pos
  have hsin_lt : Real.sin y < y := Real.sin_lt hy_pos
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy_pos hy_mem.2
  have hcos_ge : 1 - y ^ 2 / 2 ≤ Real.cos y := by
    have h := Real.one_sub_sq_div_two_le_cos (x := y)
    linarith
  have hratio1 : 1 - y ^ 2 / 6 < Real.sin y / y := by
    rw [lt_div_iff₀ hy_pos]; nlinarith
  have hratio2 : 1 - y ^ 2 / 2 ≤ y * Real.cos y / Real.sin y := by
    rw [le_div_iff₀ hsin_pos]
    have hcos_pos : 0 < Real.cos y := by nlinarith
    have h1 : (1 - y ^ 2 / 2) * Real.sin y ≤ (1 - y ^ 2 / 2) * y :=
      mul_le_mul_of_nonneg_left (le_of_lt hsin_lt) (by nlinarith)
    have h2 : (1 - y ^ 2 / 2) * y ≤ y * Real.cos y := by nlinarith
    linarith
  have hexp_ge : Real.exp 1 * (1 - y ^ 2 / 2) ≤ Real.exp (y * Real.cos y / Real.sin y) := by
    have h1 : Real.exp (1 - y ^ 2 / 2) ≤ Real.exp (y * Real.cos y / Real.sin y) :=
      Real.exp_le_exp.mpr hratio2
    have h2 : Real.exp (1 - y ^ 2 / 2) = Real.exp 1 * Real.exp (-(y ^ 2 / 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have h3 : 1 - y ^ 2 / 2 ≤ Real.exp (-(y ^ 2 / 2)) := by
      have := Real.add_one_le_exp (-(y ^ 2 / 2))
      linarith
    rw [h2] at h1
    exact le_trans (mul_le_mul_of_nonneg_left h3 (le_of_lt he_pos)) h1
  unfold f_strip
  have hprod : (1 - y ^ 2 / 6) * (Real.exp 1 * (1 - y ^ 2 / 2)) <
      (Real.sin y / y) * Real.exp (y * Real.cos y / Real.sin y) := by
    have hpos1 : 0 < 1 - y ^ 2 / 6 := by nlinarith
    have hpos2 : 0 < Real.exp 1 * (1 - y ^ 2 / 2) := mul_pos he_pos (by nlinarith)
    calc (1 - y ^ 2 / 6) * (Real.exp 1 * (1 - y ^ 2 / 2))
        < (Real.sin y / y) * (Real.exp 1 * (1 - y ^ 2 / 2)) := mul_lt_mul_of_pos_right hratio1 hpos2
      _ ≤ (Real.sin y / y) * Real.exp (y * Real.cos y / Real.sin y) :=
          mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (div_pos hsin_pos hy_pos))
  have hlb : v < (1 - y ^ 2 / 6) * (Real.exp 1 * (1 - y ^ 2 / 2)) := by
    have hmul : (1 - y ^ 2 / 6) * (1 - y ^ 2 / 2) ≥ 1 - 2 * y ^ 2 / 3 := by nlinarith
    have hε_eq : Real.exp 1 * (1 - ε) = v := by
      dsimp [ε]; field_simp; ring
    have h1 : 1 - ε < 1 - 2 * y ^ 2 / 3 := by nlinarith
    have h2 : v < Real.exp 1 * (1 - 2 * y ^ 2 / 3) := by
      rw [← hε_eq]; exact mul_lt_mul_of_pos_left h1 he_pos
    nlinarith
  linarith

lemma exists_strip_point_gt_succ (m : ℕ) (hm : 1 ≤ m) {v : ℝ} (hv : 0 < v) :
    ∃ y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi), v < f_strip y := by
  -- Set `y = 2mπ + t` with tiny `t ∈ (0, 1/4]`: `sin y = sin t ≥ t/2`, `cos y = cos t ≥ 1/2`,
  -- `y / sin y ≥ 2mπ / t`, so `y * cos y / sin y ≥ mπ / t ≥ 3 / t`, and
  -- `f_strip y ≥ (t / (2 * (2m+1)π)) * exp (3 / t) ≥ (t / (2*(2m+1)π)) * (9 / (2 t^2)) = 9 / (4*(2m+1)π*t)`.
  let C : ℝ := 4 * (2 * (m : ℝ) + 1) * Real.pi
  have hC_pos : 0 < C := by positivity
  let t : ℝ := min (1 / 4) (1 / (C * v))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le1 : t ≤ 1 / 4 := min_le_left _ _
  have ht_le2 : t ≤ 1 / (C * v) := min_le_right _ _
  let y : ℝ := 2 * (m : ℝ) * Real.pi + t
  have hy_mem : y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) := by
    constructor <;> dsimp [y] <;> linarith [Real.pi_gt_three]
  refine ⟨y, hy_mem, ?_⟩
  have hsin_eq : Real.sin y = Real.sin t := by
    have h1 : y = t + (m : ℕ) * (2 * Real.pi) := by dsimp [y]; ring
    rw [h1, Real.sin_add_nat_mul_two_pi]
  have hcos_eq : Real.cos y = Real.cos t := by
    have h1 : y = t + (m : ℕ) * (2 * Real.pi) := by dsimp [y]; ring
    rw [h1, Real.cos_add_nat_mul_two_pi]
  have hsin_gt : t / 2 < Real.sin t := by
    have := Real.sin_gt_sub_cube ht_pos
    have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hsin_lt : Real.sin t < t := Real.sin_lt ht_pos
  have hsin_pos : 0 < Real.sin t := by linarith
  have hcos_ge : 1 / 2 ≤ Real.cos t := by
    have := Real.one_sub_sq_div_two_le_cos (x := t)
    nlinarith
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hy_gt : 6 < y := by dsimp [y]; nlinarith [Real.pi_gt_three]
  have harg_ge : 3 / t < y * Real.cos y / Real.sin y := by
    rw [hsin_eq, hcos_eq, div_lt_div_iff₀ ht_pos hsin_pos]
    have h1 : 3 * Real.sin t < 3 * t := by linarith
    have h2 : 3 < y * Real.cos t := by nlinarith
    have h3 : 3 * t < y * Real.cos t * t := by nlinarith
    linarith
  have hexp_ge : 9 / (2 * t ^ 2) < Real.exp (y * Real.cos y / Real.sin y) := by
    have h1 : Real.exp (3 / t) < Real.exp (y * Real.cos y / Real.sin y) :=
      Real.exp_lt_exp.mpr harg_ge
    have h2 : 9 / (2 * t ^ 2) ≤ Real.exp (3 / t) := by
      have hpos : 0 ≤ 3 / t := by positivity
      have hsq := Real.sum_le_exp_of_nonneg hpos 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsq
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have hcalc : (3 / t) ^ 2 / (2 : ℝ) = 9 / (2 * t ^ 2) := by field_simp; ring
      nlinarith
    linarith
  have hy_lt : y < (2 * (m : ℝ) + 1) * Real.pi := hy_mem.2
  have hratio_ge : t / (2 * ((2 * (m : ℝ) + 1) * Real.pi)) < Real.sin y / y := by
    rw [hsin_eq, div_lt_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  unfold f_strip
  have hprod : (t / (2 * ((2 * (m : ℝ) + 1) * Real.pi))) * (9 / (2 * t ^ 2)) <
      (Real.sin y / y) * Real.exp (y * Real.cos y / Real.sin y) :=
    mul_lt_mul'' hratio_ge hexp_ge (by positivity) (by positivity)
  have hsimp : (t / (2 * ((2 * (m : ℝ) + 1) * Real.pi))) * (9 / (2 * t ^ 2)) = 9 / (C * t) := by
    dsimp [C]
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hm_ne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [hsimp] at hprod
  have hCt : C * t ≤ 1 / v := by
    have := mul_le_mul_of_nonneg_left ht_le2 (le_of_lt hC_pos)
    have hCne : C ≠ 0 := ne_of_gt hC_pos
    have hvne : v ≠ 0 := ne_of_gt hv
    have : C * (1 / (C * v)) = 1 / v := by field_simp
    linarith
  have h9 : v < 9 / (C * t) := by
    rw [lt_div_iff₀ (mul_pos hC_pos ht_pos)]
    have : v * (C * t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hCt (le_of_lt hv)
      rwa [mul_one_div_cancel (ne_of_gt hv)] at this
    linarith
  linarith

/-- Existence and uniqueness of `β_m ∈ (2mπ, (2m+1)π)` solving `f_strip β_m = v` for `v ∈ (0, e)`. -/
lemma existsUnique_beta_on_strip {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    ∃! y, y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) ∧ f_strip y = v := by
  obtain ⟨y₂, hy₂_mem, hy₂_lt⟩ := exists_strip_point_lt m hv0
  obtain ⟨y₁, hy₁_mem, hy₁_gt⟩ :
      ∃ y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi), v < f_strip y := by
    cases m with
    | zero => simpa using exists_strip_point_gt_zero hve
    | succ k => exact exists_strip_point_gt_succ (k + 1) (by omega) hv0
  have hy12 : y₁ < y₂ := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := f_strip_strictAntiOn_strip m hy₂_mem hy₁_mem hlt
      linarith
  have hcont : ContinuousOn f_strip (Set.Icc y₁ y₂) := by
    intro y hy
    have hmem : y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) :=
      ⟨lt_of_lt_of_le hy₁_mem.1 hy.1, lt_of_le_of_lt hy.2 hy₂_mem.2⟩
    have hsin : Real.sin y ≠ 0 := ne_of_gt (sin_pos_on_strip m hmem.1 hmem.2)
    have hy0 : y ≠ 0 := by
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : 0 < y := by nlinarith [hmem.1, Real.pi_pos]
      exact ne_of_gt this
    exact (hasDerivAt_f_strip hy0 hsin).continuousAt.continuousWithinAt
  have hv_mem : v ∈ Set.Icc (f_strip y₂) (f_strip y₁) := ⟨le_of_lt hy₂_lt, le_of_lt hy₁_gt⟩
  obtain ⟨y, hy_icc, hy_eq⟩ := intermediate_value_Icc' (le_of_lt hy12) hcont hv_mem
  have hy_mem : y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) :=
    ⟨lt_of_lt_of_le hy₁_mem.1 hy_icc.1, lt_of_le_of_lt hy_icc.2 hy₂_mem.2⟩
  refine ⟨y, ⟨hy_mem, hy_eq⟩, ?_⟩
  intro y' ⟨hy'_mem, hy'_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := f_strip_strictAntiOn_strip m hy'_mem hy_mem hlt
    linarith
  · have := f_strip_strictAntiOn_strip m hy_mem hy'_mem hgt
    linarith

/-- Canonical imaginary part `β_m(v) ∈ (2mπ, (2m+1)π)` of the `m`-th upper-half-plane zero. -/
noncomputable def beta_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) : ℝ :=
  (existsUnique_beta_on_strip hv0 hve m).choose

lemma beta_zero_mem {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    beta_zero hv0 hve m ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi) :=
  (existsUnique_beta_on_strip hv0 hve m).choose_spec.1.1

lemma f_strip_beta_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    f_strip (beta_zero hv0 hve m) = v :=
  (existsUnique_beta_on_strip hv0 hve m).choose_spec.1.2

lemma beta_zero_unique {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) {y : ℝ}
    (hmem : y ∈ Set.Ioo (2 * (m : ℝ) * Real.pi) ((2 * (m : ℝ) + 1) * Real.pi))
    (hf : f_strip y = v) : y = beta_zero hv0 hve m :=
  (existsUnique_beta_on_strip hv0 hve m).choose_spec.2 y ⟨hmem, hf⟩

noncomputable def alpha_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) : ℝ :=
  alpha_of (beta_zero hv0 hve m)

noncomputable def z_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) : ℂ :=
  z_of (beta_zero hv0 hve m)

lemma beta_zero_pos {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    0 < beta_zero hv0 hve m := by
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  nlinarith [(beta_zero_mem hv0 hve m).1, Real.pi_pos]

lemma sin_beta_zero_pos {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    0 < Real.sin (beta_zero hv0 hve m) :=
  sin_pos_on_strip m (beta_zero_mem hv0 hve m).1 (beta_zero_mem hv0 hve m).2

/-- Exact polar formula `z_of y = (y / sin y) * exp (I * (π - y))` for `y > 0, sin y > 0`. -/
lemma z_of_polar {y : ℝ} (hsin : Real.sin y ≠ 0) :
    z_of y = ((y / Real.sin y : ℝ) : ℂ) * Complex.exp (((Real.pi - y : ℝ) : ℂ) * Complex.I) := by
  apply Complex.ext
  · simp only [z_of, alpha_of, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Real.cos_pi_sub]
    ring
  · simp only [z_of, alpha_of, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.exp_ofReal_mul_I_im,
      Real.sin_pi_sub]
    field_simp
    ring

lemma norm_z_of {y : ℝ} (hy : 0 < y) (hsin : 0 < Real.sin y) :
    ‖z_of y‖ = y / Real.sin y := by
  rw [z_of_polar (ne_of_gt hsin), Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (le_of_lt hy) (le_of_lt hsin)),
      Complex.norm_exp_ofReal_mul_I, mul_one]

lemma norm_z_of_gt_one {y : ℝ} (hy : 0 < y) (hsin : 0 < Real.sin y) :
    1 < ‖z_of y‖ := by
  rw [norm_z_of hy hsin, one_lt_div hsin]
  exact Real.sin_lt hy

lemma norm_z_of_mul_exp_alpha {y : ℝ} (hy : 0 < y) (hsin : 0 < Real.sin y) :
    ‖z_of y‖ * Real.exp (alpha_of y) = 1 / f_strip y := by
  rw [norm_z_of hy hsin]
  unfold alpha_of f_strip
  rw [Real.exp_neg]
  have hy_ne : y ≠ 0 := ne_of_gt hy
  have hsin_ne : Real.sin y ≠ 0 := ne_of_gt hsin
  have hexp_ne : Real.exp (y * Real.cos y / Real.sin y) ≠ 0 := ne_of_gt (Real.exp_pos _)
  field_simp

lemma one_add_v_z_exp_eq_zero_of_f_strip {y : ℝ} (hsin : Real.sin y ≠ 0) :
    1 + (f_strip y : ℂ) * z_of y * Complex.exp (z_of y) = 0 := by
  have hz : z_of y = -(((y / Real.sin y : ℝ) : ℂ) * Complex.exp (-(y : ℂ) * Complex.I)) := by
    apply Complex.ext
    · simp only [z_of, alpha_of, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.neg_re,
        show -(y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      ring
    · simp only [z_of, alpha_of, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.neg_im,
        show -(y : ℂ) * Complex.I = ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      field_simp
      ring
  have hexp : Complex.exp (z_of y) =
      (Real.exp (alpha_of y) : ℂ) * Complex.exp ((y : ℂ) * Complex.I) := by
    unfold z_of
    rw [Complex.exp_add, Complex.ofReal_exp]
  rw [hexp, hz]
  have hcancel_I : Complex.exp (-(y : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hcancel_R : f_strip y * (y / Real.sin y) * Real.exp (alpha_of y) = 1 := by
    unfold f_strip alpha_of
    rw [Real.exp_neg]
    have hexp_ne : Real.exp (y * Real.cos y / Real.sin y) ≠ 0 := ne_of_gt (Real.exp_pos _)
    by_cases hy0 : y = 0
    · exfalso; rw [hy0, Real.sin_zero] at hsin; exact hsin rfl
    · field_simp
  calc 1 + (f_strip y : ℂ) * -(((y / Real.sin y : ℝ) : ℂ) * Complex.exp (-(y : ℂ) * Complex.I)) *
        ((Real.exp (alpha_of y) : ℂ) * Complex.exp ((y : ℂ) * Complex.I))
      = 1 - ((f_strip y * (y / Real.sin y) * Real.exp (alpha_of y) : ℝ) : ℂ) *
          (Complex.exp (-(y : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I)) := by
        push_cast; ring
    _ = 1 - (1 : ℂ) * 1 := by rw [hcancel_R, hcancel_I]; norm_num
    _ = 0 := by ring

lemma z_zero_is_root {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    1 + (v : ℂ) * z_zero hv0 hve m * Complex.exp (z_zero hv0 hve m) = 0 := by
  have hf := f_strip_beta_zero hv0 hve m
  have hsin := ne_of_gt (sin_beta_zero_pos hv0 hve m)
  simpa [z_zero, hf] using one_add_v_z_exp_eq_zero_of_f_strip hsin

lemma conj_z_zero_is_root {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    1 + (v : ℂ) * starRingEnd ℂ (z_zero hv0 hve m) *
      Complex.exp (starRingEnd ℂ (z_zero hv0 hve m)) = 0 := by
  have h := congrArg (starRingEnd ℂ) (z_zero_is_root hv0 hve m)
  simp only [map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_zero] at h
  exact h

/-- Elementary inequality `x * exp x ≥ -exp (-1)` for all `x : ℝ`. -/
lemma mul_exp_ge_neg_exp_neg_one (x : ℝ) : -Real.exp (-1) ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x - 1)
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul := mul_le_mul_of_nonneg_right h (le_of_lt hexp_pos)
  rw [← Real.exp_add] at hmul
  have h1 : -x - 1 + x = -1 := by ring
  rw [h1] at hmul
  linarith

/-- Completeness of Lemma 2.1: EVERY complex zero of `1 + v * z * exp z = 0` (`v ∈ (0, e)`) is
either `z_zero m` or `conj (z_zero m)` for a unique `m : ℕ`. -/
lemma eq_z_zero_or_conj {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {z : ℂ}
    (hz : 1 + (v : ℂ) * z * Complex.exp z = 0) :
    ∃ m : ℕ, z = z_zero hv0 hve m ∨ z = starRingEnd ℂ (z_zero hv0 hve m) := by
  -- Helper: classify any zero with `0 < z.im`
  have hpos_im : ∀ w : ℂ, 1 + (v : ℂ) * w * Complex.exp w = 0 → 0 < w.im →
      ∃ m : ℕ, w = z_zero hv0 hve m := by
    intro w hw hwy
    set x : ℝ := w.re
    set y : ℝ := w.im
    have hw_eq : w = (x : ℂ) + (y : ℂ) * Complex.I := (Complex.re_add_im w).symm
    have hre := congrArg Complex.re hw
    have him := congrArg Complex.im hw
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_re, Complex.exp_im, Complex.zero_re,
      Complex.add_im, Complex.one_im, Complex.mul_im, Complex.zero_im,
      zero_mul, sub_zero, add_zero, zero_add] at hre him
    -- From `him`: `v * exp x * (x * sin y + y * cos y) = 0`
    have hvex : 0 < v * Real.exp x := mul_pos hv0 (Real.exp_pos x)
    have him' : x * Real.sin y + y * Real.cos y = 0 := by nlinarith
    have hre' : 1 + v * Real.exp x * (x * Real.cos y - y * Real.sin y) = 0 := by nlinarith
    have hsin_ne : Real.sin y ≠ 0 := by
      intro hs0
      rw [hs0, mul_zero, zero_add] at him'
      have hc0 : Real.cos y = 0 := (mul_eq_zero.mp him').resolve_left (ne_of_gt hwy)
      have hsc := Real.sin_sq_add_cos_sq y
      rw [hs0, hc0] at hsc; norm_num at hsc
    have hx_eq : x = -(y * Real.cos y / Real.sin y) := by
      rw [← neg_div, eq_div_iff hsin_ne]
      linarith
    have hcomb : x * Real.cos y - y * Real.sin y = -(y / Real.sin y) := by
      rw [hx_eq]
      have hsc := Real.sin_sq_add_cos_sq y
      field_simp
      nlinarith
    rw [hcomb] at hre'
    have hsin_pos : 0 < Real.sin y := by
      have h1 : 0 < y / Real.sin y := by nlinarith
      by_contra hle
      push Not at hle
      have hneg : Real.sin y < 0 := lt_of_le_of_ne hle hsin_ne
      have : y / Real.sin y < 0 := div_neg_of_pos_of_neg hwy hneg
      linarith
    -- Locate `m : ℕ` with `2*m*π < y < (2*m + 1)*π`
    let q : ℕ := Nat.floor (y / (2 * Real.pi))
    have hq_le : (q : ℝ) ≤ y / (2 * Real.pi) := Nat.floor_le (by positivity)
    have hq_lt : y / (2 * Real.pi) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2pi : 0 < 2 * Real.pi := by positivity
    have hy_ge : 2 * (q : ℝ) * Real.pi ≤ y := by
      have := (le_div_iff₀ h2pi).mp hq_le; linarith
    have hy_lt2 : y < (2 * (q : ℝ) + 2) * Real.pi := by
      have := (div_lt_iff₀ h2pi).mp hq_lt; linarith
    have hy_gt : 2 * (q : ℝ) * Real.pi < y := by
      rcases eq_or_lt_of_le hy_ge with heq | hlt
      · exfalso
        have : Real.sin y = 0 := by
          rw [← heq, show 2 * (q : ℝ) * Real.pi = 0 + (q : ℕ) * (2 * Real.pi) by ring,
              Real.sin_add_nat_mul_two_pi, Real.sin_zero]
        linarith
      · exact hlt
    have hy_lt1 : y < (2 * (q : ℝ) + 1) * Real.pi := by
      by_contra hge
      push Not at hge
      have hper : Real.sin y = Real.sin (y - 2 * (q : ℝ) * Real.pi) := by
        have h1 : y = (y - 2 * (q : ℝ) * Real.pi) + (q : ℕ) * (2 * Real.pi) := by ring
        conv_lhs => rw [h1]
        exact Real.sin_add_nat_mul_two_pi _ q
      have hsin_nonpos : Real.sin y ≤ 0 := by
        rw [hper]
        have h2 : y - 2 * (q : ℝ) * Real.pi = (y - (2 * (q : ℝ) + 1) * Real.pi) + Real.pi := by ring
        rw [h2, Real.sin_add_pi]
        have h3 : 0 ≤ Real.sin (y - (2 * (q : ℝ) + 1) * Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      linarith
    have hf_eq : f_strip y = v := by
      unfold f_strip
      have hexp_eq : Real.exp (y * Real.cos y / Real.sin y) = (Real.exp x)⁻¹ := by
        rw [hx_eq, Real.exp_neg, inv_inv]
      rw [hexp_eq]
      have hexp_ne : Real.exp x ≠ 0 := ne_of_gt (Real.exp_pos x)
      have hy_ne : y ≠ 0 := ne_of_gt hwy
      have h1 : v * Real.exp x * (y / Real.sin y) = 1 := by linarith
      field_simp at h1 ⊢
      linarith
    have hy_eq : y = beta_zero hv0 hve q :=
      beta_zero_unique hv0 hve q ⟨hy_gt, hy_lt1⟩ hf_eq
    refine ⟨q, ?_⟩
    rw [hw_eq]
    unfold z_zero z_of alpha_of
    rw [hx_eq, hy_eq]
  rcases lt_trichotomy z.im 0 with hneg | hzero | hpos
  · have hz' : 1 + (v : ℂ) * starRingEnd ℂ z * Complex.exp (starRingEnd ℂ z) = 0 := by
      have h := congrArg (starRingEnd ℂ) hz
      simp only [map_add, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_zero] at h
      exact h
    obtain ⟨m, hm⟩ := hpos_im (starRingEnd ℂ z) hz' (by simpa using neg_pos.mpr hneg)
    refine ⟨m, Or.inr ?_⟩
    have := congrArg (starRingEnd ℂ) hm
    simpa using this
  · exfalso
    have hz_eq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzero]
    rw [hz_eq] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_exp, Complex.zero_re, zero_mul, sub_zero] at hre
    have hbound := mul_exp_ge_neg_exp_neg_one z.re
    have h1 : -(v * Real.exp (-1)) ≤ v * (z.re * Real.exp z.re) := by nlinarith
    have h2 : v * Real.exp (-1) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 1)]
      exact hve
    nlinarith
  · obtain ⟨m, hm⟩ := hpos_im z hz hpos
    exact ⟨m, Or.inl hm⟩

lemma z_zero_ne_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    z_zero hv0 hve m ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [z_zero, z_of, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.zero_im] at him
  linarith [beta_zero_pos hv0 hve m]

lemma one_add_z_zero_ne_zero {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    1 + z_zero hv0 hve m ≠ 0 := by
  intro h0
  have him := congrArg Complex.im h0
  simp only [z_zero, z_of, Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add,
    Complex.zero_im] at him
  linarith [beta_zero_pos hv0 hve m]

lemma z_zero_injective {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) :
    Function.Injective (z_zero hv0 hve) := by
  intro m₁ m₂ hEq
  have him := congrArg Complex.im hEq
  simp only [z_zero, z_of, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add] at him
  have h1 := beta_zero_mem hv0 hve m₁
  have h2 := beta_zero_mem hv0 hve m₂
  rw [him] at h1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (2 * (m₁ : ℝ) + 1) * Real.pi ≤ 2 * (m₂ : ℝ) * Real.pi := by
      have : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    linarith [h1.2, h2.1]
  · have : (2 * (m₂ : ℝ) + 1) * Real.pi ≤ 2 * (m₁ : ℝ) * Real.pi := by
      have : (m₂ : ℝ) + 1 ≤ (m₁ : ℝ) := by exact_mod_cast hgt
      nlinarith [Real.pi_pos]
    linarith [h2.2, h1.1]

lemma z_zero_ne_conj {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m₁ m₂ : ℕ) :
    z_zero hv0 hve m₁ ≠ starRingEnd ℂ (z_zero hv0 hve m₂) := by
  intro hEq
  have him := congrArg Complex.im hEq
  simp only [z_zero, z_of, Complex.conj_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add] at him
  linarith [beta_zero_pos hv0 hve m₁, beta_zero_pos hv0 hve m₂]

/-! ### Section 3: Lemmas 3.1 - 3.3 (Pole Separation & Prefactor Bound) -/

/-- On `(0, π/2]`, `0 ≤ y * cos y / sin y < 1`, i.e., `-1 < alpha_of y ≤ 0`. -/
lemma alpha_of_bounds_first_quad {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ Real.pi / 2) :
    -1 < alpha_of y ∧ alpha_of y ≤ 0 := by
  have hsin_pos : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hy1⟩
  unfold alpha_of
  constructor
  · have hstrict : y * Real.cos y < Real.sin y := by
      -- `g t = sin t - t * cos t` has `g 0 = 0` and `g' t = t * sin t > 0` on `(0, y)`
      let g : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
      have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t => by
        have h1 := Real.hasDerivAt_sin t
        have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
        have h3 := h1.sub h2
        have hEq : Real.cos t - (1 * Real.cos t + t * (-Real.sin t)) = t * Real.sin t := by ring
        rw [hEq] at h3
        exact h3
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t => t * Real.sin t) hy0
        (fun t _ => (hderiv t).continuousAt.continuousWithinAt) (fun t _ => hderiv t)
      have hc_sin : 0 < Real.sin c := Real.sin_pos_of_pos_of_lt_pi hc.1 (by linarith [hc.2, Real.pi_pos])
      have hpos : 0 < (g y - g 0) / (y - 0) := hslope ▸ mul_pos hc.1 hc_sin
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0, sub_zero, sub_zero, div_pos_iff_of_pos_right hy0] at hpos
      dsimp [g] at hpos
      linarith
    have : y * Real.cos y / Real.sin y < 1 := (div_lt_one hsin_pos).mpr hstrict
    linarith
  · have : 0 ≤ y * Real.cos y / Real.sin y := div_nonneg (mul_nonneg (le_of_lt hy0) hcos_nn) (le_of_lt hsin_pos)
    linarith

lemma norm_z_zero_gt_one {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    1 < ‖z_zero hv0 hve m‖ :=
  norm_z_of_gt_one (beta_zero_pos hv0 hve m) (sin_beta_zero_pos hv0 hve m)

lemma norm_z_zero_sq {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    ‖z_zero hv0 hve m‖ ^ 2 = alpha_zero hv0 hve m ^ 2 + beta_zero hv0 hve m ^ 2 := by
  have h := Complex.sq_norm (z_zero hv0 hve m)
  rw [h, Complex.normSq_apply]
  simp only [z_zero, z_of, alpha_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

lemma norm_z_zero_mul_exp {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) (m : ℕ) :
    ‖z_zero hv0 hve m‖ * Real.exp (alpha_zero hv0 hve m) = 1 / v := by
  have h := norm_z_of_mul_exp_alpha (beta_zero_pos hv0 hve m) (sin_beta_zero_pos hv0 hve m)
  simpa [z_zero, alpha_zero, f_strip_beta_zero hv0 hve m] using h

/-- **Lemma 3.1**: For all `m ≥ 1`, `‖z_0‖ < ‖z_m‖`. -/
lemma norm_z_zero_lt {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖z_zero hv0 hve 0‖ < ‖z_zero hv0 hve m‖ := by
  have h0_mem := beta_zero_mem hv0 hve 0
  have hm_mem := beta_zero_mem hv0 hve m
  have hsq0 := norm_z_zero_sq hv0 hve 0
  have hsqm := norm_z_zero_sq hv0 hve m
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hbm_gt : 2 * Real.pi < beta_zero hv0 hve m := by nlinarith [hm_mem.1, Real.pi_pos]
  have hb0_lt : beta_zero hv0 hve 0 < Real.pi := by simpa using h0_mem.2
  have hb0_pos : 0 < beta_zero hv0 hve 0 := beta_zero_pos hv0 hve 0
  by_cases ha0 : alpha_zero hv0 hve 0 ≤ 0
  · have hb0_le : beta_zero hv0 hve 0 ≤ Real.pi / 2 := by
      by_contra hgt
      push Not at hgt
      have hsin := sin_beta_zero_pos hv0 hve 0
      have hcos_neg : Real.cos (beta_zero hv0 hve 0) < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
      have : 0 < alpha_zero hv0 hve 0 := by
        unfold alpha_zero alpha_of
        have : beta_zero hv0 hve 0 * Real.cos (beta_zero hv0 hve 0) /
            Real.sin (beta_zero hv0 hve 0) < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb0_pos hcos_neg) hsin
        linarith
      linarith
    have ha0_gt : -1 < alpha_zero hv0 hve 0 := (alpha_of_bounds_first_quad hb0_pos hb0_le).1
    have hlt_sq : ‖z_zero hv0 hve 0‖ ^ 2 < ‖z_zero hv0 hve m‖ ^ 2 := by
      rw [hsq0, hsqm]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith [sq_nonneg (alpha_zero hv0 hve m)]
    nlinarith [norm_nonneg (z_zero hv0 hve 0), norm_nonneg (z_zero hv0 hve m)]
  · push Not at ha0
    by_contra hle
    push Not at hle
    have heq := (norm_z_zero_mul_exp hv0 hve 0).trans (norm_z_zero_mul_exp hv0 hve m).symm
    have hexp_le : Real.exp (alpha_zero hv0 hve 0) ≤ Real.exp (alpha_zero hv0 hve m) := by
      have hposm : 0 < ‖z_zero hv0 hve m‖ := by linarith [norm_z_zero_gt_one hv0 hve m]
      nlinarith [Real.exp_pos (alpha_zero hv0 hve 0), Real.exp_pos (alpha_zero hv0 hve m)]
    have ha_le : alpha_zero hv0 hve 0 ≤ alpha_zero hv0 hve m := Real.exp_le_exp.mp hexp_le
    have hlt_sq : ‖z_zero hv0 hve 0‖ ^ 2 < ‖z_zero hv0 hve m‖ ^ 2 := by
      rw [hsq0, hsqm]; nlinarith
    nlinarith [norm_nonneg (z_zero hv0 hve 0), norm_nonneg (z_zero hv0 hve m)]

set_option maxHeartbeats 400000 in
/-- **Lemma 3.2**: For all `m ≥ 1`, `3 * m^2 * π^2 ≤ ‖z_m‖^2 - ‖z_0‖^2`. -/
lemma norm_z_zero_sq_sub_ge {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {m : ℕ} (hm : 1 ≤ m) :
    3 * (m : ℝ) ^ 2 * Real.pi ^ 2 ≤ ‖z_zero hv0 hve m‖ ^ 2 - ‖z_zero hv0 hve 0‖ ^ 2 := by
  set a0 := alpha_zero hv0 hve 0
  set b0 := beta_zero hv0 hve 0
  set am := alpha_zero hv0 hve m
  set bm := beta_zero hv0 hve m
  set r0 := ‖z_zero hv0 hve 0‖
  set rm := ‖z_zero hv0 hve m‖
  set Δ := rm ^ 2 - r0 ^ 2
  have hsq0 : r0 ^ 2 = a0 ^ 2 + b0 ^ 2 := norm_z_zero_sq hv0 hve 0
  have hsqm : rm ^ 2 = am ^ 2 + bm ^ 2 := norm_z_zero_sq hv0 hve m
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h0_mem := beta_zero_mem hv0 hve 0
  have hm_mem := beta_zero_mem hv0 hve m
  have hb0_pos : 0 < b0 := beta_zero_pos hv0 hve 0
  have hb0_lt : b0 < Real.pi := by simpa using h0_mem.2
  have hbm_gt : 2 * (m : ℝ) * Real.pi < bm := hm_mem.1
  have hr0_gt1 : 1 < r0 := norm_z_zero_gt_one hv0 hve 0
  have hlt_r : r0 < rm := norm_z_zero_lt hv0 hve hm
  have hΔ_pos : 0 < Δ := by dsimp [Δ]; nlinarith
  have heq_exp : r0 * Real.exp a0 = rm * Real.exp am :=
    (norm_z_zero_mul_exp hv0 hve 0).trans (norm_z_zero_mul_exp hv0 hve m).symm
  -- Case 1: `a0 ≤ 0`
  by_cases ha0 : a0 ≤ 0
  · have hb0_le : b0 ≤ Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hsin := sin_beta_zero_pos hv0 hve 0
      have hcos_neg : Real.cos b0 < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith)
      have : 0 < a0 := by
        dsimp [a0, alpha_zero, alpha_of]
        have : b0 * Real.cos b0 / Real.sin b0 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb0_pos hcos_neg) hsin
        linarith
      linarith
    have ha0_gt : -1 < a0 := (alpha_of_bounds_first_quad hb0_pos hb0_le).1
    have hr0_lt : r0 ^ 2 < Real.pi ^ 2 := by
      rw [hsq0]; nlinarith
    have hrm_gt : 4 * (m : ℝ) ^ 2 * Real.pi ^ 2 < rm ^ 2 := by
      have h1 : (2 * (m : ℝ) * Real.pi) ^ 2 < bm ^ 2 :=
        mul_self_lt_mul_self (by positivity) hbm_gt |> fun h => by simpa [sq] using h
      rw [hsqm]; nlinarith [sq_nonneg am]
    have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    nlinarith [sq_nonneg Real.pi]
  · push Not at ha0
    -- Since `a0 > 0`, `b0 > π / 2`
    have hb0_gt : Real.pi / 2 < b0 := by
      by_contra hle; push Not at hle
      have h := (alpha_of_bounds_first_quad hb0_pos hle).2
      change a0 ≤ 0 at h
      linarith
    -- `a0 - am = (1/2) * log (rm^2 / r0^2) ≤ Δ / (2 * r0^2)`
    have hdiff_exp : Real.exp (a0 - am) = rm / r0 := by
      rw [Real.exp_sub, eq_div_iff (by linarith), div_mul_eq_mul_div,
          div_eq_iff (ne_of_gt (Real.exp_pos am))]
      linarith
    have hdiff_le : a0 - am ≤ Δ / (2 * r0 ^ 2) := by
      have h1 : 2 * (a0 - am) = Real.log (rm ^ 2 / r0 ^ 2) := by
        have hpos : 0 < rm / r0 := div_pos (by linarith) (by linarith)
        rw [show rm ^ 2 / r0 ^ 2 = (rm / r0) ^ 2 by ring, Real.log_pow, ← hdiff_exp, Real.log_exp]
        ring
      have h2 : Real.log (rm ^ 2 / r0 ^ 2) ≤ rm ^ 2 / r0 ^ 2 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by nlinarith) (by nlinarith))
      have h3 : rm ^ 2 / r0 ^ 2 - 1 = Δ / r0 ^ 2 := by
        dsimp [Δ]; field_simp
      rw [h3] at h2
      have h4 : 2 * (a0 - am) ≤ Δ / r0 ^ 2 := by linarith
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * r0 ^ 2)]
      have h5 := (le_div_iff₀ (by positivity : (0 : ℝ) < r0 ^ 2)).mp h4
      linarith
    -- Case 2: `am ≥ 0`
    by_cases ham : 0 ≤ am
    · have ham_lt : am < a0 := by
        have h1 : 1 < Real.exp (a0 - am) := by rw [hdiff_exp, one_lt_div (by linarith)]; exact hlt_r
        have h2 : 0 < a0 - am := by rwa [Real.one_lt_exp_iff] at h1
        linarith
      -- Since `am ≥ 0`, `cos bm ≤ 0`, so `bm ≥ (2m + 1/2)π`
      have hbm_ge : (2 * (m : ℝ) + 1 / 2) * Real.pi ≤ bm := by
        by_contra hlt; push Not at hlt
        have hcos_pos : 0 < Real.cos bm := by
          have hper : Real.cos bm = Real.cos (bm - 2 * (m : ℝ) * Real.pi) := by
            have h1 : bm = (bm - 2 * (m : ℝ) * Real.pi) + (m : ℕ) * (2 * Real.pi) := by ring
            conv_lhs => rw [h1]
            exact Real.cos_add_nat_mul_two_pi _ m
          rw [hper]
          exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        have hsin := sin_beta_zero_pos hv0 hve m
        have hbm_pos : 0 < bm := beta_zero_pos hv0 hve m
        have : am < 0 := by
          dsimp [am, alpha_zero, alpha_of]
          have : 0 < bm * Real.cos bm / Real.sin bm := by positivity
          linarith
        linarith
      -- `a0^2 - am^2 = (a0 - am)*(a0 + am) ≤ (Δ / (2*r0^2)) * (2*a0) = (a0 / r0^2) * Δ < (1/3) * Δ`
      have hratio_lt : a0 / r0 ^ 2 < 1 / 3 := by
        rw [div_lt_iff₀ (by nlinarith)]
        have h1 : 2 * a0 * b0 ≤ a0 ^ 2 + b0 ^ 2 := by nlinarith [sq_nonneg (a0 - b0)]
        rw [← hsq0] at h1
        nlinarith
      have ha_diff_sq : a0 ^ 2 - am ^ 2 < Δ / 3 := by
        have h1 : a0 ^ 2 - am ^ 2 = (a0 - am) * (a0 + am) := by ring
        rw [h1]
        have h2 : (a0 - am) * (a0 + am) ≤ (Δ / (2 * r0 ^ 2)) * (2 * a0) := by
          have hnn : 0 ≤ a0 - am := by linarith
          exact mul_le_mul hdiff_le (by linarith) (by linarith) (by positivity)
        have h3 : (Δ / (2 * r0 ^ 2)) * (2 * a0) = (a0 / r0 ^ 2) * Δ := by field_simp
        rw [h3] at h2
        have h4 : (a0 / r0 ^ 2) * Δ < (1 / 3) * Δ := mul_lt_mul_of_pos_right hratio_lt hΔ_pos
        linarith
      have hΔ_eq : Δ = (bm ^ 2 - b0 ^ 2) - (a0 ^ 2 - am ^ 2) := by dsimp [Δ]; rw [hsqm, hsq0]; ring
      have hb_diff : (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 / 4) * Real.pi ^ 2 < bm ^ 2 - b0 ^ 2 := by
        have h1 : ((2 * (m : ℝ) + 1 / 2) * Real.pi) ^ 2 ≤ bm ^ 2 := by
          have := mul_self_le_mul_self (by positivity) hbm_ge; simpa [sq] using this
        have h2 : b0 ^ 2 < Real.pi ^ 2 := by
          have := mul_self_lt_mul_self (le_of_lt hb0_pos) hb0_lt; simpa [sq] using this
        have h3 : ((2 * (m : ℝ) + 1 / 2) * Real.pi) ^ 2 = (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) + 1 / 4) * Real.pi ^ 2 := by
          ring
        linarith
      have hfin : 4 * (m : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 / 4 := by linarith
      have hfin2 : 4 * (m : ℝ) ^ 2 * Real.pi ^ 2 ≤ (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3 / 4) * Real.pi ^ 2 :=
        mul_le_mul_of_nonneg_right hfin (sq_nonneg Real.pi)
      linarith
    · -- Case 3: `am < 0`
      push Not at ham
      -- Since `am < 0`, `exp am < 1`, so `r0 * exp a0 < rm`, hence `Δ > r0^2 * (exp(2*a0) - 1) > 4 * a0^2`
      have hrm_gt_exp : r0 * Real.exp a0 < rm := by
        have h1 : Real.exp am < 1 := Real.exp_lt_one_iff.mpr ham
        nlinarith [norm_nonneg (z_zero hv0 hve m)]
      have hΔ_gt_4a0 : 4 * a0 ^ 2 < Δ := by
        have h1 : r0 ^ 2 * Real.exp (2 * a0) < rm ^ 2 := by
          have h2 : (r0 * Real.exp a0) ^ 2 < rm ^ 2 := by
            have := mul_self_lt_mul_self (by positivity) hrm_gt_exp
            simpa [sq] using this
          have h3 : (r0 * Real.exp a0) ^ 2 = r0 ^ 2 * Real.exp (2 * a0) := by
            rw [mul_pow, ← Real.exp_nat_mul]; push_cast; rfl
          linarith
        have hexp2 : 1 + 2 * a0 + 2 * a0 ^ 2 ≤ Real.exp (2 * a0) := by
          have h := Real.sum_le_exp_of_nonneg (show 0 ≤ 2 * a0 by linarith) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
          linarith
        have hr0_sq_gt : 2 < r0 ^ 2 := by
          rw [hsq0]
          have hb0_gt32 : (3 / 2 : ℝ) < b0 := by linarith
          have hb0_sq : (3 / 2 : ℝ) ^ 2 < b0 ^ 2 := by
            have := mul_self_lt_mul_self (by norm_num) hb0_gt32
            simpa [sq] using this
          have ha0_sq : 0 ≤ a0 ^ 2 := sq_nonneg a0
          linarith
        have hmul : r0 ^ 2 * (1 + 2 * a0 + 2 * a0 ^ 2) ≤ r0 ^ 2 * Real.exp (2 * a0) :=
          mul_le_mul_of_nonneg_left hexp2 (sq_nonneg r0)
        have hprod1 : 2 * (2 * a0 ^ 2) ≤ r0 ^ 2 * (2 * a0 ^ 2) :=
          mul_le_mul_of_nonneg_right (le_of_lt hr0_sq_gt) (by positivity)
        have hprod2 : 0 ≤ r0 ^ 2 * (2 * a0) := by positivity
        dsimp [Δ]
        linarith
      by_cases hbm_split : bm ≤ (2 * (m : ℝ) + 1 / 4) * Real.pi
      · -- Subcase 3a: `bm ∈ (2mπ, (2m + 1/4)π]` → `cos bm ≥ sin bm > 0` → `|am| ≥ bm > 2mπ` → `rm^2 > 8 m^2 π^2`
        have hsin_le_cos : Real.sin bm ≤ Real.cos bm := by
          let t := bm - 2 * (m : ℝ) * Real.pi
          have ht0 : 0 < t := by dsimp [t]; linarith
          have ht1 : t ≤ Real.pi / 4 := by dsimp [t]; linarith
          have hs : Real.sin bm = Real.sin t := by
            have h1 : bm = t + (m : ℕ) * (2 * Real.pi) := by dsimp [t]; ring
            conv_lhs => rw [h1]; exact Real.sin_add_nat_mul_two_pi _ m
          have hc : Real.cos bm = Real.cos t := by
            have h1 : bm = t + (m : ℕ) * (2 * Real.pi) := by dsimp [t]; ring
            conv_lhs => rw [h1]; exact Real.cos_add_nat_mul_two_pi _ m
          rw [hs, hc, ← Real.sin_pi_div_two_sub]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have hbm_pos : 0 < bm := beta_zero_pos hv0 hve m
        have ham_sq : bm ^ 2 ≤ am ^ 2 := by
          have hsin := sin_beta_zero_pos hv0 hve m
          have h1 : bm ≤ -am := by
            dsimp [am, alpha_zero, alpha_of]
            rw [neg_neg, le_div_iff₀ hsin]
            exact mul_le_mul_of_nonneg_left hsin_le_cos (le_of_lt hbm_pos)
          have := mul_self_le_mul_self (le_of_lt hbm_pos) h1
          simpa [sq] using this
        have hrm_gt8 : 8 * (m : ℝ) ^ 2 * Real.pi ^ 2 < rm ^ 2 := by
          have hbm_sq : (2 * (m : ℝ) * Real.pi) ^ 2 < bm ^ 2 := by
            have := mul_self_lt_mul_self (by positivity) hbm_gt
            simpa [sq] using this
          have hrew : (2 * (m : ℝ) * Real.pi) ^ 2 = 4 * (m : ℝ) ^ 2 * Real.pi ^ 2 := by ring
          rw [hsqm]; linarith
        by_cases hr0_le5 : r0 ^ 2 ≤ 5 * (m : ℝ) ^ 2 * Real.pi ^ 2
        · dsimp [Δ]; linarith
        · push Not at hr0_le5
          have ha0_sq : 4 * (m : ℝ) ^ 2 * Real.pi ^ 2 < a0 ^ 2 := by
            have hb0_sq : b0 ^ 2 < Real.pi ^ 2 := by
              have := mul_self_lt_mul_self (le_of_lt hb0_pos) hb0_lt
              simpa [sq] using this
            have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
              have := mul_self_le_mul_self zero_le_one hm_ge1
              simpa [sq] using this
            have hpi2 : Real.pi ^ 2 ≤ (m : ℝ) ^ 2 * Real.pi ^ 2 := by
              simpa using mul_le_mul_of_nonneg_right hm2 (sq_nonneg Real.pi)
            rw [hsq0] at hr0_le5
            linarith
          linarith
      · -- Subcase 3b: `bm > (2m + 1/4)π`
        push Not at hbm_split
        have hΔ_lb1 : (4 * (m : ℝ) ^ 2 + (m : ℝ) - 15 / 16) * Real.pi ^ 2 - a0 ^ 2 < Δ := by
          have h1 : ((2 * (m : ℝ) + 1 / 4) * Real.pi) ^ 2 < bm ^ 2 := by
            rw [sq, sq]; exact mul_self_lt_mul_self (by positivity) hbm_split
          have h1' : ((2 * (m : ℝ) + 1 / 4) * Real.pi) ^ 2 =
              (4 * (m : ℝ) ^ 2 + (m : ℝ) + 1 / 16) * Real.pi ^ 2 := by ring
          have h2 : b0 ^ 2 < Real.pi ^ 2 := by
            rw [sq, sq]; exact mul_self_lt_mul_self (le_of_lt hb0_pos) hb0_lt
          dsimp [Δ]; rw [hsqm, hsq0]
          linarith [sq_nonneg am]
        -- Combine `4 * hΔ_lb1 + 1 * hΔ_gt_4a0`!
        have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
          rw [sq]; simpa using mul_self_le_mul_self zero_le_one hm_ge1
        have hcoeff : 15 * (m : ℝ) ^ 2 ≤ 4 * (4 * (m : ℝ) ^ 2 + (m : ℝ) - 15 / 16) := by linarith
        have hprod : (15 * (m : ℝ) ^ 2) * Real.pi ^ 2 ≤
            (4 * (4 * (m : ℝ) ^ 2 + (m : ℝ) - 15 / 16)) * Real.pi ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg Real.pi)
        have hprod' : 15 * (m : ℝ) ^ 2 * Real.pi ^ 2 ≤
            4 * ((4 * (m : ℝ) ^ 2 + (m : ℝ) - 15 / 16) * Real.pi ^ 2) := by
          simpa [mul_assoc] using hprod
        linarith

/-- Helper: `‖1 + z_0‖ < ‖1 + z_m‖` for `m ≥ 1`. -/
lemma norm_one_add_z_zero_lt {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖1 + z_zero hv0 hve 0‖ < ‖1 + z_zero hv0 hve m‖ := by
  set r0 := ‖z_zero hv0 hve 0‖
  set rm := ‖z_zero hv0 hve m‖
  set a0 := alpha_zero hv0 hve 0
  set am := alpha_zero hv0 hve m
  have hr0_gt1 : 1 < r0 := norm_z_zero_gt_one hv0 hve 0
  have hlt_r : r0 < rm := norm_z_zero_lt hv0 hve hm
  have hΔ_pos : 0 < rm ^ 2 - r0 ^ 2 := by nlinarith
  have heq_exp : r0 * Real.exp a0 = rm * Real.exp am :=
    (norm_z_zero_mul_exp hv0 hve 0).trans (norm_z_zero_mul_exp hv0 hve m).symm
  have hdiff_exp : Real.exp (a0 - am) = rm / r0 := by
    rw [Real.exp_sub, eq_div_iff (by linarith), div_mul_eq_mul_div,
        div_eq_iff (ne_of_gt (Real.exp_pos am))]
    linarith
  have h2diff_lt : 2 * (a0 - am) < rm ^ 2 - r0 ^ 2 := by
    have h1 : 2 * (a0 - am) = Real.log (rm ^ 2 / r0 ^ 2) := by
      rw [show rm ^ 2 / r0 ^ 2 = (rm / r0) ^ 2 by ring, Real.log_pow, ← hdiff_exp, Real.log_exp]
      ring
    have h2 : Real.log (rm ^ 2 / r0 ^ 2) ≤ (rm ^ 2 - r0 ^ 2) / r0 ^ 2 := by
      have := Real.log_le_sub_one_of_pos (div_pos (by nlinarith : 0 < rm ^ 2) (by nlinarith : 0 < r0 ^ 2))
      have h3 : rm ^ 2 / r0 ^ 2 - 1 = (rm ^ 2 - r0 ^ 2) / r0 ^ 2 := by field_simp
      linarith
    have h4 : (rm ^ 2 - r0 ^ 2) / r0 ^ 2 < rm ^ 2 - r0 ^ 2 :=
      div_lt_self hΔ_pos (by nlinarith)
    linarith
  have hsq : ∀ k : ℕ, ‖1 + z_zero hv0 hve k‖ ^ 2 =
      ‖z_zero hv0 hve k‖ ^ 2 + 2 * alpha_zero hv0 hve k + 1 := fun k => by
    rw [Complex.sq_norm, Complex.normSq_apply, norm_z_zero_sq hv0 hve k]
    simp only [z_zero, z_of, alpha_zero, Complex.add_re, Complex.one_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.one_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hlt_sq : ‖1 + z_zero hv0 hve 0‖ ^ 2 < ‖1 + z_zero hv0 hve m‖ ^ 2 := by
    rw [hsq 0, hsq m]; linarith
  nlinarith [norm_nonneg (1 + z_zero hv0 hve 0), norm_nonneg (1 + z_zero hv0 hve m)]

/-- Helper: `2 / 3 ≤ ‖1 - v * z_0‖`, and `1 ≤ ‖1 - v * z_0‖` whenever `alpha_zero 0 ≤ 0`. -/
lemma norm_one_sub_v_z0_ge {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) :
    (2 / 3 : ℝ) ≤ ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ := by
  set a0 := alpha_zero hv0 hve 0
  set b0 := beta_zero hv0 hve 0
  have hb0_pos : 0 < b0 := beta_zero_pos hv0 hve 0
  have hb0_lt : b0 < Real.pi := by simpa using (beta_zero_mem hv0 hve 0).2
  have hsin := sin_beta_zero_pos hv0 hve 0
  by_cases ha0 : a0 ≤ 0
  · have hre : 1 ≤ (1 - (v : ℂ) * z_zero hv0 hve 0).re := by
      simp only [z_zero, z_of, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.I_re, mul_zero]
      have : v * a0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv0) ha0
      dsimp [a0, alpha_zero] at this
      linarith
    have hnorm := Complex.re_le_norm (1 - (v : ℂ) * z_zero hv0 hve 0)
    linarith
  · push Not at ha0
    -- Compute `‖1 - v * z_0‖^2 = 1 + 2 * cos b0 * exp(-a0) + exp(-2*a0)`
    have hv_a0 : v * a0 = (-Real.cos b0) * Real.exp (-a0) := by
      have hf := f_strip_beta_zero hv0 hve 0
      dsimp [a0, b0, alpha_zero, alpha_of] at hf ⊢
      conv_lhs => arg 1; rw [← hf]
      unfold f_strip
      rw [neg_neg]
      have hb_ne : beta_zero hv0 hve 0 ≠ 0 := ne_of_gt hb0_pos
      have hs_ne : Real.sin (beta_zero hv0 hve 0) ≠ 0 := ne_of_gt hsin
      field_simp
    have hv_b0 : v * b0 = Real.sin b0 * Real.exp (-a0) := by
      have hf := f_strip_beta_zero hv0 hve 0
      dsimp [a0, b0, alpha_zero, alpha_of] at hf ⊢
      conv_lhs => arg 1; rw [← hf]
      unfold f_strip
      rw [neg_neg]
      have hb_ne : beta_zero hv0 hve 0 ≠ 0 := ne_of_gt hb0_pos
      field_simp
    have hsq_eq : ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ ^ 2 =
        1 + 2 * Real.cos b0 * Real.exp (-a0) + Real.exp (-a0) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [z_zero, z_of, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, Complex.sub_im,
        Complex.one_im, Complex.mul_im, Complex.add_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      have ha0_eq : alpha_of (beta_zero hv0 hve 0) = a0 := rfl
      have hb0_eq : beta_zero hv0 hve 0 = b0 := rfl
      rw [ha0_eq, hb0_eq]
      have hexp_sq :
          (1 - (v * a0 - 0 * b0)) * (1 - (v * a0 - 0 * b0)) +
            (0 - (v * b0 + 0 * a0)) * (0 - (v * b0 + 0 * a0)) =
          1 - 2 * (v * a0) + (v * a0) ^ 2 + (v * b0) ^ 2 := by ring
      rw [hexp_sq, hv_a0, hv_b0]
      have hsc := Real.sin_sq_add_cos_sq b0
      nlinarith
    have hb0_gt : Real.pi / 2 < b0 := by
      by_contra hle; push Not at hle
      have h := (alpha_of_bounds_first_quad hb0_pos hle).2
      change a0 ≤ 0 at h
      linarith
    have hsq_ge : (4 / 9 : ℝ) ≤ ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ ^ 2 := by
      rw [hsq_eq]
      by_cases hb34 : b0 ≤ 3 * Real.pi / 4
      · -- `1 + 2*cos b0 * E + E^2 = (E + cos b0)^2 + sin^2 b0 ≥ sin^2 b0 ≥ 1/2 > 4/9`
        have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin b0 := by
          have h1 : Real.sin b0 = Real.sin (Real.pi - b0) := (Real.sin_pi_sub b0).symm
          rw [h1, ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
        have hsin_sq : 1 / 2 ≤ Real.sin b0 ^ 2 := by
          have : (Real.sqrt 2 / 2) ^ 2 ≤ Real.sin b0 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
          have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          linarith
        have hsc := Real.sin_sq_add_cos_sq b0
        nlinarith [sq_nonneg (Real.exp (-a0) + Real.cos b0)]
      · -- `b0 > 3π/4`: `a0 = b0 * (-cos b0 / sin b0) ≥ b0 > 3π/4 > 2`, so `exp(-a0) < 1/6`
        push Not at hb34
        have hneg_cos_ge : Real.sin b0 ≤ -Real.cos b0 := by
          have h1 : Real.sin b0 = Real.sin (Real.pi - b0) := (Real.sin_pi_sub b0).symm
          have h2 : -Real.cos b0 = Real.cos (Real.pi - b0) := by rw [Real.cos_pi_sub]
          rw [h1, h2, ← Real.sin_pi_div_two_sub]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
        have ha0_gt2 : 2 < a0 := by
          have h1 : b0 ≤ a0 := by
            dsimp [a0, alpha_zero, alpha_of]
            rw [← neg_div, le_div_iff₀ hsin]
            have : -(b0 * Real.cos b0) = b0 * (-Real.cos b0) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hneg_cos_ge (le_of_lt hb0_pos)
          linarith [Real.pi_gt_three]
        have hexp_lt : Real.exp (-a0) < 1 / 6 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos a0) (by norm_num)]
          have h3 : (1 : ℝ) + a0 + a0 ^ 2 / 2 + a0 ^ 3 / 6 ≤ Real.exp a0 := by
            have := Real.sum_le_exp_of_nonneg (le_of_lt ha0) 4
            simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
            norm_num at this ⊢
            linarith
          nlinarith
        have hcos_ge_neg1 : -1 ≤ Real.cos b0 := Real.neg_one_le_cos b0
        have hexp_pos : 0 < Real.exp (-a0) := Real.exp_pos _
        nlinarith [sq_nonneg (Real.exp (-a0))]
    nlinarith [norm_nonneg (1 - (v : ℂ) * z_zero hv0 hve 0)]

/-- **Lemma 3.3**: For all `m ≥ 1`,
`‖1 - v * z_m‖ / ‖1 + z_m‖ < 6 * (‖1 - v * z_0‖ / ‖1 + z_0‖)`. -/
lemma prefactor_ratio_lt_six {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {m : ℕ} (hm : 1 ≤ m) :
    ‖1 - (v : ℂ) * z_zero hv0 hve m‖ / ‖1 + z_zero hv0 hve m‖ <
      6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) := by
  have h1z0_pos : 0 < ‖1 + z_zero hv0 hve 0‖ := norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
  have h1zm_pos : 0 < ‖1 + z_zero hv0 hve m‖ := norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve m)
  have h1zm_gt_1z0 : ‖1 + z_zero hv0 hve 0‖ < ‖1 + z_zero hv0 hve m‖ :=
    norm_one_add_z_zero_lt hv0 hve hm
  -- `‖1 + z_m‖ ≥ β_m > 2π > 6`
  have h1zm_gt6 : 6 < ‖1 + z_zero hv0 hve m‖ := by
    have him : beta_zero hv0 hve m ≤ ‖1 + z_zero hv0 hve m‖ := by
      have h := Complex.im_le_norm (1 + z_zero hv0 hve m)
      simpa [z_zero, z_of] using h
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [(beta_zero_mem hv0 hve m).1, Real.pi_gt_three]
  -- Triangle inequality: `‖1 - v * z_m‖ / ‖1 + z_m‖ ≤ 1 / ‖1 + z_m‖ + v * (1 + 1 / ‖1 + z_m‖)`
  have htri : ‖1 - (v : ℂ) * z_zero hv0 hve m‖ / ‖1 + z_zero hv0 hve m‖ ≤
      1 / ‖1 + z_zero hv0 hve m‖ + v * (1 + 1 / ‖1 + z_zero hv0 hve m‖) := by
    have h1 : ‖1 - (v : ℂ) * z_zero hv0 hve m‖ ≤ 1 + v * ‖z_zero hv0 hve m‖ := by
      have := norm_sub_le (1 : ℂ) ((v : ℂ) * z_zero hv0 hve m)
      rw [norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0)] at this
      exact this
    have h2 : ‖z_zero hv0 hve m‖ ≤ ‖1 + z_zero hv0 hve m‖ + 1 := by
      have := norm_sub_le (1 + z_zero hv0 hve m) (1 : ℂ)
      simpa using this
    rw [div_le_iff₀ h1zm_pos]
    have h3 : (1 / ‖1 + z_zero hv0 hve m‖ + v * (1 + 1 / ‖1 + z_zero hv0 hve m‖)) *
        ‖1 + z_zero hv0 hve m‖ = 1 + v * (‖1 + z_zero hv0 hve m‖ + 1) := by
      field_simp
    rw [h3]
    nlinarith
  -- Multiply by `‖1 + z_0‖`: suffices `1 + (7/6) * v * ‖1 + z_0‖ < 6 * ‖1 - v * z_0‖`
  have hLHS_lt : ‖1 - (v : ℂ) * z_zero hv0 hve m‖ / ‖1 + z_zero hv0 hve m‖ *
      ‖1 + z_zero hv0 hve 0‖ < 1 + (7 / 6 : ℝ) * (v * ‖1 + z_zero hv0 hve 0‖) := by
    have hmul := mul_le_mul_of_nonneg_right htri (le_of_lt h1z0_pos)
    have hterm1 : 1 / ‖1 + z_zero hv0 hve m‖ * ‖1 + z_zero hv0 hve 0‖ < 1 := by
      rw [one_div_mul_eq_div, div_lt_one h1zm_pos]; exact h1zm_gt_1z0
    have hterm2 : 1 + 1 / ‖1 + z_zero hv0 hve m‖ < 7 / 6 := by
      have : 1 / ‖1 + z_zero hv0 hve m‖ < 1 / 6 := one_div_lt_one_div_of_lt (by norm_num) h1zm_gt6
      linarith
    have hpos_v1 : 0 < v * ‖1 + z_zero hv0 hve 0‖ := mul_pos hv0 h1z0_pos
    nlinarith
  suffices hmain : 1 + (7 / 6 : ℝ) * (v * ‖1 + z_zero hv0 hve 0‖) ≤
      6 * ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ by
    rw [show 6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) =
        (6 * ‖1 - (v : ℂ) * z_zero hv0 hve 0‖) / ‖1 + z_zero hv0 hve 0‖ by ring,
        lt_div_iff₀ h1z0_pos]
    linarith
  set a0 := alpha_zero hv0 hve 0
  set b0 := beta_zero hv0 hve 0
  have hb0_pos : 0 < b0 := beta_zero_pos hv0 hve 0
  have hsin := sin_beta_zero_pos hv0 hve 0
  by_cases ha0 : a0 ≤ 0
  · -- When `a0 ≤ 0`: `‖1 - v * z_0‖ ≥ 1` and `v * ‖1 + z_0‖ ≤ 1 + e < 3.8`
    have h1mv_ge1 : 1 ≤ ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ := by
      have hre : 1 ≤ (1 - (v : ℂ) * z_zero hv0 hve 0).re := by
        simp only [z_zero, z_of, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.I_re, mul_zero]
        have : v * a0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hv0) ha0
        dsimp [a0, alpha_zero] at this
        linarith
      exact le_trans hre (Complex.re_le_norm _)
    have hb0_le : b0 ≤ Real.pi / 2 := by
      by_contra hgt; push Not at hgt
      have hb0_lt : b0 < Real.pi := by simpa using (beta_zero_mem hv0 hve 0).2
      have hcos_neg : Real.cos b0 < 0 :=
        Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
      have : 0 < a0 := by
        dsimp [a0, alpha_zero, alpha_of]
        have : b0 * Real.cos b0 / Real.sin b0 < 0 :=
          div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb0_pos hcos_neg) hsin
        linarith
      linarith
    have ha0_gt : -1 < a0 := (alpha_of_bounds_first_quad hb0_pos hb0_le).1
    have hnorm_1z0 : ‖1 + z_zero hv0 hve 0‖ ≤ (1 + a0) + b0 := by
      have h1 : ‖1 + z_zero hv0 hve 0‖ ^ 2 = (1 + a0) ^ 2 + b0 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z_zero, z_of, a0, b0, alpha_zero, Complex.add_re, Complex.one_re, Complex.ofReal_re,
          Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
          Complex.one_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        ring
      have h2 : (1 + a0) ^ 2 + b0 ^ 2 ≤ ((1 + a0) + b0) ^ 2 := by nlinarith
      nlinarith [norm_nonneg (1 + z_zero hv0 hve 0)]
    have hv_eq : v = (Real.sin b0 / b0) * Real.exp (-a0) := by
      have hf := f_strip_beta_zero hv0 hve 0
      dsimp [a0, b0, alpha_zero, alpha_of] at hf ⊢
      conv_lhs => rw [← hf]
      unfold f_strip; rw [neg_neg]
    have hv1 : v * (1 + a0) ≤ 1 := by
      rw [hv_eq]
      have hsb : Real.sin b0 / b0 ≤ 1 := (div_le_one hb0_pos).mpr (le_of_lt (Real.sin_lt hb0_pos))
      have hea : Real.exp (-a0) * (1 + a0) ≤ 1 := by
        have h := Real.add_one_le_exp a0
        have hmul := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos (-a0)))
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
        linarith
      have hnn1 : 0 ≤ Real.exp (-a0) * (1 + a0) := by nlinarith [Real.exp_pos (-a0)]
      nlinarith
    have hv2 : v * b0 ≤ Real.exp 1 := by
      rw [hv_eq]
      have hb_ne : b0 ≠ 0 := ne_of_gt hb0_pos
      have hrew : (Real.sin b0 / b0) * Real.exp (-a0) * b0 = Real.sin b0 * Real.exp (-a0) := by
        field_simp
      rw [hrew]
      have hsin1 : Real.sin b0 ≤ 1 := Real.sin_le_one b0
      have hexp1 : Real.exp (-a0) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      simpa using mul_le_mul hsin1 hexp1 (le_of_lt (Real.exp_pos (-a0))) zero_le_one
    have hv_norm : v * ‖1 + z_zero hv0 hve 0‖ ≤ 1 + Real.exp 1 := by nlinarith
    linarith [Real.exp_one_lt_d9]
  · -- When `a0 > 0`: `‖1 - v * z_0‖ ≥ 2/3` and `v * ‖1 + z_0‖ ≤ v + exp(-a0) ≤ 2/π + 1 < 1.65`
    push Not at ha0
    have h1mv_ge := norm_one_sub_v_z0_ge hv0 hve
    have hb0_gt : Real.pi / 2 < b0 := by
      by_contra hle; push Not at hle
      have h := (alpha_of_bounds_first_quad hb0_pos hle).2
      change a0 ≤ 0 at h
      linarith
    have hv_le : v ≤ 2 / Real.pi := by
      have hf := f_strip_beta_zero hv0 hve 0
      have hanti := f_strip_strictAntiOn_strip 0
        (show Real.pi / 2 ∈ Set.Ioo (2 * (0 : ℕ) * Real.pi) ((2 * (0 : ℕ) + 1) * Real.pi) by
          simp [Real.pi_pos])
        (beta_zero_mem hv0 hve 0) hb0_gt
      have hval : f_strip (Real.pi / 2) = 2 / Real.pi := by
        unfold f_strip
        rw [Real.sin_pi_div_two, Real.cos_pi_div_two]
        simp [div_div_eq_mul_div]
      linarith
    have hv_norm : v * ‖1 + z_zero hv0 hve 0‖ ≤ 2 / Real.pi + 1 := by
      have htri0 : ‖1 + z_zero hv0 hve 0‖ ≤ 1 + ‖z_zero hv0 hve 0‖ := by
        simpa using norm_add_le (1 : ℂ) (z_zero hv0 hve 0)
      have hv_r0 : v * ‖z_zero hv0 hve 0‖ = Real.exp (-a0) := by
        have h := norm_z_zero_mul_exp hv0 hve 0
        have hv_ne : v ≠ 0 := ne_of_gt hv0
        have he_ne : Real.exp a0 ≠ 0 := ne_of_gt (Real.exp_pos a0)
        rw [Real.exp_neg]
        have : v * ‖z_zero hv0 hve 0‖ * Real.exp a0 = 1 := by
          calc v * ‖z_zero hv0 hve 0‖ * Real.exp a0
              = v * (‖z_zero hv0 hve 0‖ * Real.exp a0) := by ring
            _ = v * (1 / v) := by rw [h]
            _ = 1 := by field_simp
        field_simp
        linarith
      have hexp_le1 : Real.exp (-a0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    have h2pi : 2 / Real.pi < 2 / 3 := by
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith [Real.pi_gt_three]
    linarith

/-! ### Section 2: Lemma 2.2 (Exact Mittag-Leffler Expansion via Rectangle Cauchy-Goursat) -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[-L, L] × [-Y, Y]`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (L Y : ℝ) : ℂ :=
  (∫ x : ℝ in (-L)..L, f ((x : ℂ) + (-Y : ℂ) * Complex.I)) -
  (∫ x : ℝ in (-L)..L, f ((x : ℂ) + (Y : ℂ) * Complex.I)) +
  Complex.I * (∫ y : ℝ in (-Y)..Y, f ((L : ℂ) + (y : ℂ) * Complex.I)) -
  Complex.I * (∫ y : ℝ in (-Y)..Y, f ((-L : ℂ) + (y : ℂ) * Complex.I))

/-- Helper predicate: `f` is continuous on all four boundary edges of `[-L, L] × [-Y, Y]`. -/
def RectEdgeCont (f : ℂ → ℂ) (L Y : ℝ) : Prop :=
  ContinuousOn (fun x : ℝ => f ((x : ℂ) + (-Y : ℂ) * Complex.I)) (Set.uIcc (-L) L) ∧
  ContinuousOn (fun x : ℝ => f ((x : ℂ) + (Y : ℂ) * Complex.I)) (Set.uIcc (-L) L) ∧
  ContinuousOn (fun y : ℝ => f ((L : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-Y) Y) ∧
  ContinuousOn (fun y : ℝ => f ((-L : ℂ) + (y : ℂ) * Complex.I)) (Set.uIcc (-Y) Y)

lemma rectEdgeCont_add {f g : ℂ → ℂ} {L Y : ℝ}
    (hf : RectEdgeCont f L Y) (hg : RectEdgeCont g L Y) :
    RectEdgeCont (fun z => f z + g z) L Y :=
  ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, hf.2.2.1.add hg.2.2.1, hf.2.2.2.add hg.2.2.2⟩

lemma rectEdgeCont_sub {f g : ℂ → ℂ} {L Y : ℝ}
    (hf : RectEdgeCont f L Y) (hg : RectEdgeCont g L Y) :
    RectEdgeCont (fun z => f z - g z) L Y :=
  ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, hf.2.2.1.sub hg.2.2.1, hf.2.2.2.sub hg.2.2.2⟩

lemma rectEdgeCont_const_mul {c : ℂ} {f : ℂ → ℂ} {L Y : ℝ} (hf : RectEdgeCont f L Y) :
    RectEdgeCont (fun z => c * f z) L Y :=
  ⟨continuousOn_const.mul hf.1, continuousOn_const.mul hf.2.1,
   continuousOn_const.mul hf.2.2.1, continuousOn_const.mul hf.2.2.2⟩

lemma rectEdgeCont_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {L Y : ℝ}
    (hf : ∀ i ∈ s, RectEdgeCont (f i) L Y) :
    RectEdgeCont (fun z => ∑ i ∈ s, f i z) L Y :=
  ⟨continuousOn_finsetSum s (fun i hi => (hf i hi).1),
   continuousOn_finsetSum s (fun i hi => (hf i hi).2.1),
   continuousOn_finsetSum s (fun i hi => (hf i hi).2.2.1),
   continuousOn_finsetSum s (fun i hi => (hf i hi).2.2.2)⟩

lemma rectIntegral_add {f g : ℂ → ℂ} {L Y : ℝ}
    (hf : RectEdgeCont f L Y) (hg : RectEdgeCont g L Y) :
    rectIntegral (fun z => f z + g z) L Y = rectIntegral f L Y + rectIntegral g L Y := by
  unfold rectIntegral
  rw [intervalIntegral.integral_add hf.1.intervalIntegrable hg.1.intervalIntegrable,
      intervalIntegral.integral_add hf.2.1.intervalIntegrable hg.2.1.intervalIntegrable,
      intervalIntegral.integral_add hf.2.2.1.intervalIntegrable hg.2.2.1.intervalIntegrable,
      intervalIntegral.integral_add hf.2.2.2.intervalIntegrable hg.2.2.2.intervalIntegrable]
  ring

lemma rectIntegral_sub {f g : ℂ → ℂ} {L Y : ℝ}
    (hf : RectEdgeCont f L Y) (hg : RectEdgeCont g L Y) :
    rectIntegral (fun z => f z - g z) L Y = rectIntegral f L Y - rectIntegral g L Y := by
  unfold rectIntegral
  rw [intervalIntegral.integral_sub hf.1.intervalIntegrable hg.1.intervalIntegrable,
      intervalIntegral.integral_sub hf.2.1.intervalIntegrable hg.2.1.intervalIntegrable,
      intervalIntegral.integral_sub hf.2.2.1.intervalIntegrable hg.2.2.1.intervalIntegrable,
      intervalIntegral.integral_sub hf.2.2.2.intervalIntegrable hg.2.2.2.intervalIntegrable]
  ring

lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (L Y : ℝ) :
    rectIntegral (fun z => c * f z) L Y = c * rectIntegral f L Y := by
  unfold rectIntegral
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {L Y : ℝ}
    (hf : ∀ i ∈ s, RectEdgeCont (f i) L Y) :
    rectIntegral (fun z => ∑ i ∈ s, f i z) L Y = ∑ i ∈ s, rectIntegral (f i) L Y := by
  unfold rectIntegral
  rw [intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).1.intervalIntegrable),
      intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.1.intervalIntegrable),
      intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.1.intervalIntegrable),
      intervalIntegral.integral_finsetSum (fun i hi => (hf i hi).2.2.2.intervalIntegrable)]
  simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]

/-- Exact elementary FTC evaluation of `∫_{-L}^L (x - x0 + I * b)⁻¹ dx` for `b ≠ 0`. -/
private lemma horiz_inv_sub_integral (L x0 b : ℝ) (hb : b ≠ 0) :
    (∫ x : ℝ in (-L)..L, (((x : ℂ) - (x0 : ℂ) + (b : ℂ) * Complex.I)⁻¹)) =
      (((1 / 2 : ℝ) * Real.log ((L - x0) ^ 2 + b ^ 2) -
        (1 / 2 : ℝ) * Real.log ((-L - x0) ^ 2 + b ^ 2) : ℝ) : ℂ) +
      Complex.I * (((-Real.arctan ((L - x0) / b) + Real.arctan ((-L - x0) / b) : ℝ) : ℂ)) := by
  let F : ℝ → ℂ := fun x =>
    (((1 / 2 : ℝ) * Real.log ((x - x0) ^ 2 + b ^ 2) : ℝ) : ℂ) -
    Complex.I * ((Real.arctan ((x - x0) / b) : ℝ) : ℂ)
  have hderiv : ∀ x ∈ Set.uIcc (-L) L,
      HasDerivAt F (((x : ℂ) - (x0 : ℂ) + (b : ℂ) * Complex.I)⁻¹) x := by
    intro x _
    have hpos : 0 < (x - x0) ^ 2 + b ^ 2 := by nlinarith [sq_pos_of_ne_zero hb]
    have h1 : HasDerivAt (fun t : ℝ => (t - x0) ^ 2 + b ^ 2) (2 * (x - x0)) x := by
      have hsub : HasDerivAt (fun t : ℝ => t - x0) 1 x := (hasDerivAt_id x).sub_const x0
      have hadd := (hsub.pow 2).add_const (b ^ 2)
      have hEq : ((2 : ℕ) : ℝ) * (x - x0) ^ (2 - 1) * 1 = 2 * (x - x0) := by norm_num
      rwa [hEq] at hadd
    have hlog : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log ((t - x0) ^ 2 + b ^ 2))
        ((x - x0) / ((x - x0) ^ 2 + b ^ 2)) x := by
      have h := (h1.log (ne_of_gt hpos)).const_mul (1 / 2 : ℝ)
      have hEq : (1 / 2 : ℝ) * (2 * (x - x0) / ((x - x0) ^ 2 + b ^ 2)) =
          (x - x0) / ((x - x0) ^ 2 + b ^ 2) := by ring
      rwa [hEq] at h
    have harctan : HasDerivAt (fun t : ℝ => Real.arctan ((t - x0) / b))
        (b / ((x - x0) ^ 2 + b ^ 2)) x := by
      have hlin : HasDerivAt (fun t : ℝ => (t - x0) / b) (1 / b) x :=
        ((hasDerivAt_id x).sub_const x0).div_const b
      have hcomp := (Real.hasDerivAt_arctan ((x - x0) / b)).comp x hlin
      have hEq : 1 / (1 + ((x - x0) / b) ^ 2) * (1 / b) = b / ((x - x0) ^ 2 + b ^ 2) := by
        have hpos_ne : (x - x0) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hpos
        have hden : 1 + ((x - x0) / b) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rwa [hEq] at hcomp
    have hF := hlog.ofReal_comp.sub (harctan.ofReal_comp.const_mul Complex.I)
    have hEq_F :
        ((((x - x0) / ((x - x0) ^ 2 + b ^ 2) : ℝ) : ℂ) -
          Complex.I * ((b / ((x - x0) ^ 2 + b ^ 2) : ℝ) : ℂ)) =
        ((x : ℂ) - (x0 : ℂ) + (b : ℂ) * Complex.I)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.sub_im,
          Complex.add_im, Complex.one_re, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hpos_ne : (x - x0) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp; ring
      · simp only [Complex.mul_im, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.sub_im,
          Complex.add_im, Complex.one_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hpos_ne : (x - x0) ^ 2 + b ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp; ring
    rwa [hEq_F] at hF
  have hint : IntervalIntegrable (fun x : ℝ => (((x : ℂ) - (x0 : ℂ) + (b : ℂ) * Complex.I)⁻¹))
      volume (-L) L := by
    apply ContinuousOn.intervalIntegrable
    intro x _
    have hne : ((x : ℂ) - (x0 : ℂ) + (b : ℂ) * Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; exact hb this
    exact (((Complex.continuous_ofReal.sub continuous_const).add continuous_const).continuousAt.inv₀ hne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  push_cast
  ring

/-- Exact elementary FTC evaluation of `I * ∫_{-Y}^Y (a + I * (y - y0))⁻¹ dy` for `a ≠ 0`. -/
private lemma vert_inv_sub_integral (Y y0 a : ℝ) (ha : a ≠ 0) :
    Complex.I * (∫ y : ℝ in (-Y)..Y, (((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹)) =
      (((1 / 2 : ℝ) * Real.log (a ^ 2 + (Y - y0) ^ 2) -
        (1 / 2 : ℝ) * Real.log (a ^ 2 + (-Y - y0) ^ 2) : ℝ) : ℂ) +
      Complex.I * (((Real.arctan ((Y - y0) / a) - Real.arctan ((-Y - y0) / a) : ℝ) : ℂ)) := by
  rw [← intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun y =>
    (((1 / 2 : ℝ) * Real.log (a ^ 2 + (y - y0) ^ 2) : ℝ) : ℂ) +
    Complex.I * ((Real.arctan ((y - y0) / a) : ℝ) : ℂ)
  have hderiv : ∀ y ∈ Set.uIcc (-Y) Y,
      HasDerivAt F (Complex.I * (((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹)) y := by
    intro y _
    have hpos : 0 < a ^ 2 + (y - y0) ^ 2 := by nlinarith [sq_pos_of_ne_zero ha]
    have h1 : HasDerivAt (fun t : ℝ => a ^ 2 + (t - y0) ^ 2) (2 * (y - y0)) y := by
      have hsub : HasDerivAt (fun t : ℝ => t - y0) 1 y := (hasDerivAt_id y).sub_const y0
      have hadd := (hsub.pow 2).const_add (a ^ 2)
      have hEq : ((2 : ℕ) : ℝ) * (y - y0) ^ (2 - 1) * 1 = 2 * (y - y0) := by norm_num
      rwa [hEq] at hadd
    have hlog : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log (a ^ 2 + (t - y0) ^ 2))
        ((y - y0) / (a ^ 2 + (y - y0) ^ 2)) y := by
      have h := (h1.log (ne_of_gt hpos)).const_mul (1 / 2 : ℝ)
      have hEq : (1 / 2 : ℝ) * (2 * (y - y0) / (a ^ 2 + (y - y0) ^ 2)) =
          (y - y0) / (a ^ 2 + (y - y0) ^ 2) := by ring
      rwa [hEq] at h
    have harctan : HasDerivAt (fun t : ℝ => Real.arctan ((t - y0) / a))
        (a / (a ^ 2 + (y - y0) ^ 2)) y := by
      have hlin : HasDerivAt (fun t : ℝ => (t - y0) / a) (1 / a) y :=
        ((hasDerivAt_id y).sub_const y0).div_const a
      have hcomp := (Real.hasDerivAt_arctan ((y - y0) / a)).comp y hlin
      have hEq : 1 / (1 + ((y - y0) / a) ^ 2) * (1 / a) = a / (a ^ 2 + (y - y0) ^ 2) := by
        have hpos_ne : a ^ 2 + (y - y0) ^ 2 ≠ 0 := ne_of_gt hpos
        have hden : 1 + ((y - y0) / a) ^ 2 ≠ 0 := by positivity
        field_simp
      rwa [hEq] at hcomp
    have hF := hlog.ofReal_comp.add (harctan.ofReal_comp.const_mul Complex.I)
    have hEq_F :
        ((((y - y0) / (a ^ 2 + (y - y0) ^ 2) : ℝ) : ℂ) +
          Complex.I * ((a / (a ^ 2 + (y - y0) ^ 2) : ℝ) : ℂ)) =
        Complex.I * (((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹) := by
      have hden_ne : ((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
      rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hden_ne]
      apply Complex.ext
      · simp only [Complex.I_re, Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_im, Complex.mul_im, Complex.add_im, Complex.sub_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hpos_ne : a ^ 2 + (y - y0) ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp; ring
      · simp only [Complex.I_im, Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.mul_re, Complex.add_im, Complex.sub_im,
          mul_zero, mul_one, sub_zero, add_zero, zero_add]
        have hpos_ne : a ^ 2 + (y - y0) ^ 2 ≠ 0 := ne_of_gt hpos
        field_simp; ring
    rwa [hEq_F] at hF
  have hint : IntervalIntegrable
      (fun y : ℝ => Complex.I * (((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹))
      volume (-Y) Y := by
    apply ContinuousOn.intervalIntegrable
    intro y _
    have hne : ((a : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
    exact (continuousAt_const.mul
      ((continuousAt_const.add ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul continuousAt_const)).inv₀ hne)).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  push_cast
  ring

/-- Exact rectangle winding integral: `rectIntegral (fun z => (z - w)⁻¹) L Y = 2 * π * I`
for any `w` strictly inside `(-L, L) × (-Y, Y)`. -/
lemma rectIntegral_inv_sub {L Y : ℝ} {w : ℂ}
    (hx1 : -L < w.re) (hx2 : w.re < L) (hy1 : -Y < w.im) (hy2 : w.im < Y) :
    rectIntegral (fun z => (z - w)⁻¹) L Y = 2 * (Real.pi : ℂ) * Complex.I := by
  set x0 := w.re
  set y0 := w.im
  have hw : w = (x0 : ℂ) + (y0 : ℂ) * Complex.I := (Complex.re_add_im w).symm
  set a1 := -L - x0
  set a2 := L - x0
  set b1 := -Y - y0
  set b2 := Y - y0
  have ha1 : a1 < 0 := by dsimp [a1]; linarith
  have ha2 : 0 < a2 := by dsimp [a2]; linarith
  have hb1 : b1 < 0 := by dsimp [b1]; linarith
  have hb2 : 0 < b2 := by dsimp [b2]; linarith
  have hbot : (∫ x : ℝ in (-L)..L, (((x : ℂ) + (-Y : ℂ) * Complex.I) - w)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (a2 ^ 2 + b1 ^ 2) - (1 / 2 : ℝ) * Real.log (a1 ^ 2 + b1 ^ 2) : ℝ) : ℂ) +
      Complex.I * (((-Real.arctan (a2 / b1) + Real.arctan (a1 / b1) : ℝ) : ℂ)) := by
    have heq : (fun x : ℝ => (((x : ℂ) + (-Y : ℂ) * Complex.I) - w)⁻¹) =
        (fun x : ℝ => ((x : ℂ) - (x0 : ℂ) + (b1 : ℂ) * Complex.I)⁻¹) := by
      ext x; rw [hw]; dsimp [b1]; push_cast; ring_nf
    rw [heq]
    simpa [a1, a2] using horiz_inv_sub_integral L x0 b1 (ne_of_lt hb1)
  have htop : (∫ x : ℝ in (-L)..L, (((x : ℂ) + (Y : ℂ) * Complex.I) - w)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (a2 ^ 2 + b2 ^ 2) - (1 / 2 : ℝ) * Real.log (a1 ^ 2 + b2 ^ 2) : ℝ) : ℂ) +
      Complex.I * (((-Real.arctan (a2 / b2) + Real.arctan (a1 / b2) : ℝ) : ℂ)) := by
    have heq : (fun x : ℝ => (((x : ℂ) + (Y : ℂ) * Complex.I) - w)⁻¹) =
        (fun x : ℝ => ((x : ℂ) - (x0 : ℂ) + (b2 : ℂ) * Complex.I)⁻¹) := by
      ext x; rw [hw]; dsimp [b2]; push_cast; ring_nf
    rw [heq]
    simpa [a1, a2] using horiz_inv_sub_integral L x0 b2 (ne_of_gt hb2)
  have hright : Complex.I * (∫ y : ℝ in (-Y)..Y, (((L : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (a2 ^ 2 + b2 ^ 2) - (1 / 2 : ℝ) * Real.log (a2 ^ 2 + b1 ^ 2) : ℝ) : ℂ) +
      Complex.I * (((Real.arctan (b2 / a2) - Real.arctan (b1 / a2) : ℝ) : ℂ)) := by
    have heq : (fun y : ℝ => (((L : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) =
        (fun y : ℝ => ((a2 : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹) := by
      ext y; rw [hw]; dsimp [a2]; push_cast; ring_nf
    rw [heq]
    simpa [b1, b2] using vert_inv_sub_integral Y y0 a2 (ne_of_gt ha2)
  have hleft : Complex.I * (∫ y : ℝ in (-Y)..Y, (((-L : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) =
      (((1 / 2 : ℝ) * Real.log (a1 ^ 2 + b2 ^ 2) - (1 / 2 : ℝ) * Real.log (a1 ^ 2 + b1 ^ 2) : ℝ) : ℂ) +
      Complex.I * (((Real.arctan (b2 / a1) - Real.arctan (b1 / a1) : ℝ) : ℂ)) := by
    have heq : (fun y : ℝ => (((-L : ℂ) + (y : ℂ) * Complex.I) - w)⁻¹) =
        (fun y : ℝ => ((a1 : ℂ) + ((y : ℂ) - (y0 : ℂ)) * Complex.I)⁻¹) := by
      ext y; rw [hw]; dsimp [a1]; push_cast; ring_nf
    rw [heq]
    simpa [b1, b2] using vert_inv_sub_integral Y y0 a1 (ne_of_lt ha1)
  have hc1 : Real.arctan (a2 / b2) + Real.arctan (b2 / a2) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos ha2 hb2)
    rw [inv_div] at h; linarith
  have hc2 : -Real.arctan (a2 / b1) - Real.arctan (b1 / a2) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_neg (div_neg_of_pos_of_neg ha2 hb1)
    rw [inv_div] at h; linarith
  have hc3 : -Real.arctan (a1 / b2) - Real.arctan (b2 / a1) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha1 hb2)
    rw [inv_div] at h; linarith
  have hc4 : Real.arctan (a1 / b1) + Real.arctan (b1 / a1) = Real.pi / 2 := by
    have h := Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha1 hb1)
    rw [inv_div] at h; linarith
  unfold rectIntegral
  rw [hbot, htop, hright, hleft]
  have hsum_pi :
      (-Real.arctan (a2 / b1) + Real.arctan (a1 / b1)) -
      (-Real.arctan (a2 / b2) + Real.arctan (a1 / b2)) +
      (Real.arctan (b2 / a2) - Real.arctan (b1 / a2)) -
      (Real.arctan (b2 / a1) - Real.arctan (b1 / a1)) = 2 * Real.pi := by linarith
  have hsum_piC :
      (((-Real.arctan (a2 / b1) + Real.arctan (a1 / b1) : ℝ) : ℂ) -
       ((-Real.arctan (a2 / b2) + Real.arctan (a1 / b2) : ℝ) : ℂ) +
       ((Real.arctan (b2 / a2) - Real.arctan (b1 / a2) : ℝ) : ℂ) -
       ((Real.arctan (b2 / a1) - Real.arctan (b1 / a1) : ℝ) : ℂ)) = 2 * (Real.pi : ℂ) := by
    exact_mod_cast hsum_pi
  calc _ = Complex.I * (((-Real.arctan (a2 / b1) + Real.arctan (a1 / b1) : ℝ) : ℂ) -
              ((-Real.arctan (a2 / b2) + Real.arctan (a1 / b2) : ℝ) : ℂ) +
              ((Real.arctan (b2 / a2) - Real.arctan (b1 / a2) : ℝ) : ℂ) -
              ((Real.arctan (b2 / a1) - Real.arctan (b1 / a1) : ℝ) : ℂ)) := by push_cast; ring
    _ = Complex.I * (2 * (Real.pi : ℂ)) := by rw [hsum_piC]
    _ = 2 * (Real.pi : ℂ) * Complex.I := by ring

/-- Exact rectangle integral of `z⁻¹ ^ r` vanishes for `r ≥ 2` when `L > 0, Y > 0`. -/
lemma rectIntegral_inv_pow_ge_two {L Y : ℝ} (hL : 0 < L) (hY : 0 < Y) {r : ℕ} (hr : 2 ≤ r) :
    rectIntegral (fun z : ℂ => (z ^ r)⁻¹) L Y = 0 := by
  let k : ℕ := r - 1
  have hk1 : 1 ≤ k := by omega
  have hkr : k + 1 = r := by omega
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  let F : ℂ → ℂ := fun z => -((k : ℂ) * z ^ k)⁻¹
  have hderivF : ∀ z : ℂ, z ≠ 0 → HasDerivAt F ((z ^ r)⁻¹) z := by
    intro z hz
    have hpow : HasDerivAt (fun w : ℂ => w ^ k) ((k : ℂ) * z ^ (k - 1)) z :=
      hasDerivAt_pow k z
    have hmul : HasDerivAt (fun w : ℂ => (k : ℂ) * w ^ k) ((k : ℂ) * ((k : ℂ) * z ^ (k - 1))) z :=
      hpow.const_mul (k : ℂ)
    have hne : (k : ℂ) * z ^ k ≠ 0 := mul_ne_zero hkC (pow_ne_zero k hz)
    have hinv := (hmul.inv hne).neg
    have hEq : -(-((k : ℂ) * ((k : ℂ) * z ^ (k - 1))) / ((k : ℂ) * z ^ k) ^ 2) = (z ^ r)⁻¹ := by
      have h2 : z ^ k = z ^ (k - 1) * z := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have h1 : z ^ r = z ^ (k - 1) * z * z := by rw [← hkr, pow_succ, h2]
      rw [h1, h2]
      have hne1 : z ^ (k - 1) ≠ 0 := pow_ne_zero _ hz
      field_simp
    rwa [hEq] at hinv
  have hhoriz : ∀ b : ℝ, b ≠ 0 →
      (∫ x : ℝ in (-L)..L, (((x : ℂ) + (b : ℂ) * Complex.I) ^ r)⁻¹) =
        F ((L : ℂ) + (b : ℂ) * Complex.I) - F ((-L : ℂ) + (b : ℂ) * Complex.I) := by
    intro b hb
    have hd : ∀ x ∈ Set.uIcc (-L) L,
        HasDerivAt (fun t : ℝ => F ((t : ℂ) + (b : ℂ) * Complex.I))
          ((((x : ℂ) + (b : ℂ) * Complex.I) ^ r)⁻¹) x := by
      intro x _
      have hne : (x : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; exact hb this
      have hlin : HasDerivAt (fun t : ℝ => (t : ℂ) + (b : ℂ) * Complex.I) 1 x := by
        have h := ((hasDerivAt_id' x).ofReal_comp).add_const ((b : ℂ) * Complex.I)
        simpa using h
      have hc := (hderivF _ hne).scomp x hlin
      rw [one_smul] at hc
      exact hc
    have hi : IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (b : ℂ) * Complex.I) ^ r)⁻¹) volume (-L) L := by
      apply ContinuousOn.intervalIntegrable
      intro x _
      have hne : (x : ℂ) + (b : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.im h0; simp at this; exact hb this
      exact (((Complex.continuous_ofReal.continuousAt.add continuousAt_const).pow r).inv₀
        (pow_ne_zero r hne)).continuousWithinAt
    simpa [Complex.ofReal_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hvert : ∀ a : ℝ, a ≠ 0 →
      Complex.I * (∫ y : ℝ in (-Y)..Y, (((a : ℂ) + (y : ℂ) * Complex.I) ^ r)⁻¹) =
        F ((a : ℂ) + (Y : ℂ) * Complex.I) - F ((a : ℂ) + (-Y : ℂ) * Complex.I) := by
    intro a ha
    rw [← intervalIntegral.integral_const_mul]
    have hd : ∀ y ∈ Set.uIcc (-Y) Y,
        HasDerivAt (fun t : ℝ => F ((a : ℂ) + (t : ℂ) * Complex.I))
          (Complex.I * (((a : ℂ) + (y : ℂ) * Complex.I) ^ r)⁻¹) y := by
      intro y _
      have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
      have hlin : HasDerivAt (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) Complex.I y := by
        have h := (((hasDerivAt_id' y).ofReal_comp).mul_const Complex.I).const_add (a : ℂ)
        simpa using h
      have hc := (hderivF _ hne).scomp y hlin
      rw [smul_eq_mul] at hc
      exact hc
    have hi : IntervalIntegrable
        (fun y : ℝ => Complex.I * (((a : ℂ) + (y : ℂ) * Complex.I) ^ r)⁻¹) volume (-Y) Y := by
      apply ContinuousOn.intervalIntegrable
      intro y _
      have hne : (a : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this; exact ha this
      exact (continuousAt_const.mul
        (((continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)).pow r).inv₀
          (pow_ne_zero r hne))).continuousWithinAt
    simpa [Complex.ofReal_neg] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  unfold rectIntegral
  dsimp only
  have h1 := hhoriz (-Y) (neg_ne_zero.mpr (ne_of_gt hY))
  have h2 := hhoriz Y (ne_of_gt hY)
  have h3 := hvert L (ne_of_gt hL)
  have h4 := hvert (-L) (neg_ne_zero.mpr (ne_of_gt hL))
  rw [Complex.ofReal_neg] at h1 h4
  rw [h1, h2, h3, h4]
  ring

/-- Convolution identity for `B_k(v)`:
`B_r(v) + v * ∑_{k < r} (1 / (r - 1 - k)!) * B_k(v) = 1 / r!` for all `r ≥ 1`. -/
lemma B_conv_identity (v : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    (B r).eval v + v * ∑ k ∈ Finset.range r, (1 / ((r - 1 - k).factorial : ℝ)) * (B k).eval v =
      1 / (r.factorial : ℝ) := by
  have hsum_eval :
      v * ∑ k ∈ Finset.range r, (1 / ((r - 1 - k).factorial : ℝ)) * (B k).eval v =
      - ∑ j ∈ Finset.Icc 1 r,
          (((j : ℝ) + 1) ^ (r - j) / ((r - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j := by
    simp_rw [eval_B]
    have h1 : ∑ k ∈ Finset.range r, (1 / ((r - 1 - k).factorial : ℝ)) *
        ∑ j ∈ Finset.range (k + 1),
          (((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j =
        ∑ j ∈ Finset.range r,
          ((-1 : ℝ) ^ j * v ^ j) *
            ∑ k ∈ Finset.Ico j r,
              (1 / ((r - 1 - k).factorial : ℝ)) *
                (((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ)) := by
      simp_rw [Finset.mul_sum]
      have hswap : ∀ k ∈ Finset.range r,
          ∑ j ∈ Finset.range (k + 1),
            1 / ((r - 1 - k).factorial : ℝ) *
              ((((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j) =
          ∑ j ∈ Finset.range r,
            if j ≤ k then
              1 / ((r - 1 - k).factorial : ℝ) *
                ((((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ) * (-1 : ℝ) ^ j) * v ^ j)
            else 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        rw [← Finset.sum_filter]
        have hfilt : Finset.filter (fun j => j ≤ k) (Finset.range r) = Finset.range (k + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hfilt]
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Finset.sum_filter]
      have hfilt : Finset.filter (fun k => j ≤ k) (Finset.range r) = Finset.Ico j r := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      apply Finset.sum_congr rfl
      intro k _; ring
    rw [h1, Finset.mul_sum]
    have hinner : ∀ j ∈ Finset.range r,
        ∑ k ∈ Finset.Ico j r,
          (1 / ((r - 1 - k).factorial : ℝ)) * (((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ)) =
        ((j : ℝ) + 2) ^ (r - 1 - j) / ((r - 1 - j).factorial : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hshift :
          ∑ k ∈ Finset.Ico j r,
            (1 / ((r - 1 - k).factorial : ℝ)) * (((j : ℝ) + 1) ^ (k - j) / ((k - j).factorial : ℝ)) =
          (∑ s ∈ Finset.range (r - 1 - j + 1),
            ((j : ℝ) + 1) ^ s * (1 : ℝ) ^ (r - 1 - j - s) * ((r - 1 - j).choose s : ℝ)) /
            ((r - 1 - j).factorial : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        simp_rw [← div_eq_mul_inv]
        refine Finset.sum_bij (fun k _ => k - j) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ hEq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro s hs; rw [Finset.mem_range] at hs
          refine ⟨s + j, ?_, by omega⟩; rw [Finset.mem_Ico]; omega
        · intro k hk
          rw [Finset.mem_Ico] at hk
          have hle : k - j ≤ r - 1 - j := by omega
          have hsub : r - 1 - j - (k - j) = r - 1 - k := by omega
          have hch := Nat.choose_mul_factorial_mul_factorial hle
          have hchR : ((r - 1 - j).choose (k - j) : ℝ) * ((k - j).factorial : ℝ) *
              ((r - 1 - k).factorial : ℝ) = ((r - 1 - j).factorial : ℝ) := by
            rw [← hsub]; exact_mod_cast hch
          have hf1 : ((k - j).factorial : ℝ) ≠ 0 := by positivity
          have hf2 : ((r - 1 - k).factorial : ℝ) ≠ 0 := by positivity
          have hf3 : ((r - 1 - j).factorial : ℝ) ≠ 0 := by positivity
          rw [one_pow, mul_one]
          field_simp
          rw [← hchR]
          ring
      rw [hshift, ← add_pow]
      congr 2; ring
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro j₁ _ j₂ _ hEq; omega
    · intro j' hj'; rw [Finset.mem_Icc] at hj'
      refine ⟨j' - 1, ?_, by omega⟩; rw [Finset.mem_range]; omega
    · intro j hj
      rw [hinner j hj]
      have hsub : r - (j + 1) = r - 1 - j := by omega
      rw [hsub, pow_succ (-1 : ℝ) j, pow_succ v j]
      push_cast
      ring
  rw [hsum_eval, eval_B]
  have hsplit : Finset.range (r + 1) = insert 0 (Finset.Icc 1 r) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  simp only [Nat.cast_zero, zero_add, one_pow, Nat.sub_zero, pow_zero, mul_one]
  ring

/-- Uniform horizontal lower bound `1 / 4 ≤ ‖1 + v * (x + s * 2*M*π * I) * exp (x + s * 2*M*π * I)‖`
for `v ∈ (0, e)`, `M ≥ 1`, `s ∈ {-1, 1}`, and all `x : ℝ`. -/
lemma norm_denom_horiz_ge {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1)
    {M : ℕ} (hM : 1 ≤ M) (x : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    (1 / 4 : ℝ) ≤
      ‖1 + (v : ℂ) * ((x : ℂ) + ((s * (2 * (M : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((x : ℂ) + ((s * (2 * (M : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I)‖ := by
  set Y : ℝ := 2 * (M : ℝ) * Real.pi
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hY_ge : 2 * Real.pi ≤ Y := by dsimp [Y]; nlinarith [Real.pi_pos]
  have hexp_eq : Complex.exp ((x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I) = (Real.exp x : ℂ) := by
    rw [Complex.exp_add, Complex.ofReal_exp]
    have h1 : Complex.exp (((s * Y : ℝ) : ℂ) * Complex.I) = 1 := by
      rcases hs with rfl | rfl
      · simp only [one_mul, Y]
        rw [show ((2 * (M : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I = (M : ℕ) * (2 * Real.pi * Complex.I) by
          push_cast; ring]
        exact Complex.exp_nat_mul_two_pi_mul_I M
      · simp only [neg_mul, one_mul, Y]
        rw [show ((-(2 * (M : ℝ) * Real.pi) : ℝ) : ℂ) * Complex.I =
            ((-M : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-M)
    rw [h1, mul_one]
  rw [hexp_eq]
  set w : ℂ := 1 + (v : ℂ) * ((x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I) * (Real.exp x : ℂ)
  have hre_w : w.re = 1 + v * x * Real.exp x := by
    dsimp [w]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero]
    ring
  have him_w : w.im = s * (v * Y * Real.exp x) := by
    dsimp [w]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
    ring
  by_cases hv_half : v ≤ Real.exp 1 / 2
  · have hge := mul_exp_ge_neg_exp_neg_one x
    have hprod : -(v * Real.exp (-1)) ≤ v * (x * Real.exp x) := by nlinarith
    have hve1 : v * Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos 1)]
      linarith
    have hre_ge : 1 / 2 ≤ w.re := by rw [hre_w]; nlinarith
    have := Complex.re_le_norm w
    linarith
  · push Not at hv_half
    by_cases hx2 : x ≤ -2
    · -- For `x ≤ -2`: `(-x) * exp x = (-x) / exp(-x) ≤ (-x) / (1 + (-x) + (-x)^2 / 2) ≤ 2 / 5`?
      -- Actually `exp(-x) ≥ exp(2) * (1 + (-x - 2))` or `exp(t) ≥ 1 + t + t^2/2 + t^3/6` for `t = -x ≥ 2`:
      -- `t / (1 + t + t^2/2 + t^3/6) ≤ 2 / (1 + 2 + 2 + 4/3) = 6/19`, and `e * 6/19 < 2.72 * 6/19 < 0.86` -> wait:
      -- Better: `exp(-x) ≥ 1 + (-x) + (-x)^2/2 + (-x)^3/6 + (-x)^4/24` -> at `t = 2`: `1 + 2 + 2 + 4/3 + 2/3 = 7`,
      -- `t / exp(t) ≤ 2/7`? Check `2 * (1 + t + t^2/2 + t^3/6 + t^4/24) ≥ 7 * t` for `t ≥ 2`!
      -- At `t = 2`: `2 * 7 = 14 = 7 * 2`; derivative `2*(1 + t + t^2/2 + t^3/6) - 7 ≥ 2*(1+2+2+4/3) - 7 > 0`!
      -- So `(-x) * exp x ≤ 2/7`, and `v * (-x) * exp x < e * 2/7 < 2.72 * 2/7 < 0.78` -> wait we need `≤ 3/4`!
      -- Check `t * 11 / 3 ≤ exp t` for `t ≥ 2`! At `t = 2`: `22/3 = 7.333 < exp 2 = 7.389`!
      -- Easier: `exp t ≥ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120` at `t = 2` is `7 + 32/120 = 109/15 = 7.2667`,
      -- and `e * (2 / (109/15)) = e * 30 / 109 < 2.72 * 30 / 109 = 0.7486 < 3/4`!!
      have ht : 2 ≤ -x := by linarith
      have hexp_lb : (109 / 30 : ℝ) * (-x) ≤ Real.exp (-x) := by
        have h6 := Real.sum_le_exp_of_nonneg (show 0 ≤ -x by linarith) 6
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h6
        norm_num at h6
        set t := -x
        have hpoly : (109 / 30 : ℝ) * t ≤
            1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 := by
          have hfac : 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 - (109 / 30 : ℝ) * t =
              (t - 2) * (1 / 120 * t ^ 4 + 7 / 120 * t ^ 3 + 17 / 60 * t ^ 2 + 16 / 15 * t - 1 / 2) := by
            ring
          have hpos2 : 0 ≤ 1 / 120 * t ^ 4 + 7 / 120 * t ^ 3 + 17 / 60 * t ^ 2 + 16 / 15 * t - 1 / 2 := by
            have ht0 : 0 ≤ t := by linarith
            have ht4 : 0 ≤ t ^ 4 := by positivity
            have ht3 : 0 ≤ t ^ 3 := by positivity
            have ht2 : 0 ≤ t ^ 2 := by positivity
            linarith
          have hmul := mul_nonneg (show 0 ≤ t - 2 by linarith) hpos2
          linarith
        linarith
      have hnegx_exp : (-x) * Real.exp x ≤ 30 / 109 := by
        rw [show Real.exp x = (Real.exp (-x))⁻¹ by rw [Real.exp_neg, inv_inv],
            ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (-x))]
        linarith
      have hre_ge : 1 / 4 ≤ w.re := by
        rw [hre_w]
        have h1 : v * ((-x) * Real.exp x) ≤ Real.exp 1 * (30 / 109) := by
          have hnn : 0 ≤ (-x) * Real.exp x := by positivity
          nlinarith [Real.exp_one_lt_d9]
        have h2 : Real.exp 1 * (30 / 109) < 3 / 4 := by linarith [Real.exp_one_lt_d9]
        linarith
      have := Complex.re_le_norm w
      linarith
    · -- For `x > -2`: `|w.im| = v * Y * exp x ≥ (e / 2) * (2π) * exp(-2) = π / e > 1 > 1/4`
      push Not at hx2
      have habs_im : 1 / 4 ≤ |w.im| := by
        rw [him_w, abs_mul]
        have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
        rw [hs_abs, one_mul, abs_of_pos (by positivity)]
        have hexp_ge : Real.exp (-2) ≤ Real.exp x := Real.exp_le_exp.mpr (le_of_lt hx2)
        have hprod : (Real.exp 1 / 2) * (2 * Real.pi) * Real.exp (-2) ≤ v * Y * Real.exp x := by
          have h1 : (Real.exp 1 / 2) * (2 * Real.pi) ≤ v * Y :=
            mul_le_mul (le_of_lt hv_half) hY_ge (by positivity) (le_of_lt hv0)
          exact mul_le_mul h1 hexp_ge (le_of_lt (Real.exp_pos (-2))) (by positivity)
        have hsimp : (Real.exp 1 / 2) * (2 * Real.pi) * Real.exp (-2) = Real.pi / Real.exp 1 := by
          rw [show (-2 : ℝ) = -1 + -1 by ring, Real.exp_add, Real.exp_neg]
          have he_ne : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
          field_simp
        rw [hsimp] at hprod
        have hpie : 1 < Real.pi / Real.exp 1 := by
          rw [one_lt_div (Real.exp_pos 1)]
          linarith [Real.pi_gt_three, Real.exp_one_lt_d9]
        linarith
      have := Complex.abs_im_le_norm w
      linarith

/-- Horizontal integral bound `∫_{-L}^L (x^2 + Y^2)⁻¹ dx ≤ π / Y` for `L ≥ 0, Y > 0`. -/
lemma integral_inv_sq_add_sq_le {L Y : ℝ} (_hL : 0 ≤ L) (hY : 0 < Y) :
    (∫ x : ℝ in (-L)..L, (x ^ 2 + Y ^ 2)⁻¹) ≤ Real.pi / Y := by
  let F : ℝ → ℝ := fun x => Real.arctan (x / Y) / Y
  have hd : ∀ x ∈ Set.uIcc (-L) L, HasDerivAt F ((x ^ 2 + Y ^ 2)⁻¹) x := by
    intro x _
    have h1 := ((Real.hasDerivAt_arctan (x / Y)).comp x ((hasDerivAt_id x).div_const Y)).div_const Y
    have hEq : 1 / (1 + (x / Y) ^ 2) * (1 / Y) / Y = (x ^ 2 + Y ^ 2)⁻¹ := by
      have hY_ne : Y ≠ 0 := ne_of_gt hY
      have hden_ne : x ^ 2 + Y ^ 2 ≠ 0 := by positivity
      have h1_ne : 1 + (x / Y) ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rwa [hEq] at h1
  have hi : IntervalIntegrable (fun x : ℝ => (x ^ 2 + Y ^ 2)⁻¹) volume (-L) L := by
    apply ContinuousOn.intervalIntegrable
    intro x _
    have hden_ne : x ^ 2 + Y ^ 2 ≠ 0 := by positivity
    exact (((continuousAt_id.pow 2).add continuousAt_const).inv₀ hden_ne).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  dsimp [F]
  have h1 : Real.arctan (L / Y) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have h2 : -(Real.pi / 2) < Real.arctan (-L / Y) := Real.neg_pi_div_two_lt_arctan _
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hY)

/-- Residue of `(v*z - 1) / (v * z * (1 + v*z*exp z) * z^(n+1))` at a zero `w` of `1 + v*w*exp w = 0`. -/
noncomputable def mlRes (v : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  (1 - (v : ℂ) * w) / ((v : ℂ) * (1 + w) * w ^ (n + 1))

/-- Exact Mittag-Leffler core integrand `g_n(z) = (v*z - 1) / (v * z * (1 + v*z*exp z) * z^(n+1))`. -/
noncomputable def mlIntegrand (v : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((v : ℂ) * z - 1) / ((v : ℂ) * z * (1 + (v : ℂ) * z * Complex.exp z) * z ^ (n + 1))

/-- Local removable-singularity limit at any simple zero `w` of `1 + v*w*exp w = 0` (`w ≠ 0, 1 + w ≠ 0`). -/
private lemma hasLimit_sub_pole_at_zero {v : ℝ} (hv0 : 0 < v) (n : ℕ) {w : ℂ}
    (hw_root : 1 + (v : ℂ) * w * Complex.exp w = 0) (hw0 : w ≠ 0) (hw1 : 1 + w ≠ 0) :
    ∃ L : ℂ, Tendsto (fun z : ℂ => mlIntegrand v n z - mlRes v n w * (z - w)⁻¹) (𝓝[≠] w) (𝓝 L) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  let D : ℂ → ℂ := fun z => 1 + (v : ℂ) * z * Complex.exp z
  let A : ℂ → ℂ := fun z => ((v : ℂ) * z - 1) / ((v : ℂ) * z * z ^ (n + 1))
  have hD_w : D w = 0 := hw_root
  have hD'_val : (v : ℂ) * (1 + w) * Complex.exp w = -(1 + w) / w := by
    have hew : (v : ℂ) * w * Complex.exp w = -1 := eq_neg_of_add_eq_zero_right hw_root
    rw [eq_div_iff hw0]
    calc (v : ℂ) * (1 + w) * Complex.exp w * w
        = (1 + w) * ((v : ℂ) * w * Complex.exp w) := by ring
      _ = (1 + w) * (-1) := by rw [hew]
      _ = -(1 + w) := by ring
  have hD'_ne : (v : ℂ) * (1 + w) * Complex.exp w ≠ 0 := by
    rw [hD'_val]; exact div_ne_zero (neg_ne_zero.mpr hw1) hw0
  have hA_deriv : HasDerivAt A (deriv A w) w := by
    have hnum : DifferentiableAt ℂ (fun z : ℂ => (v : ℂ) * z - 1) w :=
      (differentiableAt_id.const_mul _).sub (differentiableAt_const _)
    have hden : DifferentiableAt ℂ (fun z : ℂ => (v : ℂ) * z * z ^ (n + 1)) w :=
      (differentiableAt_id.const_mul _).mul (differentiableAt_id.pow _)
    have hden_ne : (v : ℂ) * w * w ^ (n + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hvC hw0) (pow_ne_zero _ hw0)
    exact (hnum.div hden hden_ne).hasDerivAt
  have hD_deriv : HasDerivAt D ((v : ℂ) * (1 + w) * Complex.exp w) w := by
    have h1 : HasDerivAt (fun z : ℂ => (v : ℂ) * z) (v : ℂ) w := by
      simpa using (hasDerivAt_id w).const_mul (v : ℂ)
    have h2 : HasDerivAt Complex.exp (Complex.exp w) w := Complex.hasDerivAt_exp w
    have h3 := (h1.mul h2).const_add 1
    have hEq : (v : ℂ) * Complex.exp w + (v : ℂ) * w * Complex.exp w =
        (v : ℂ) * (1 + w) * Complex.exp w := by ring
    rwa [hEq] at h3
  have hres_eq : A w / ((v : ℂ) * (1 + w) * Complex.exp w) = mlRes v n w := by
    dsimp [A, mlRes]
    rw [hD'_val]
    have hwn : w ^ (n + 1) ≠ 0 := pow_ne_zero _ hw0
    field_simp; ring
  -- Second-order Taylor limit: `(D z - D'(w) * (z - w)) / (z - w)^2 → v * exp w * (1 + w / 2)`
  have hD_quad : Tendsto
      (fun z : ℂ => (D z - ((v : ℂ) * (1 + w) * Complex.exp w) * (z - w)) / (z - w) ^ 2)
      (𝓝[≠] w) (𝓝 ((v : ℂ) * Complex.exp w * (1 + w / 2))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := 2 * (v * ‖Complex.exp w‖ * (‖w‖ + 1) + v * ‖Complex.exp w‖) + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min 1 (ε / C)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε hC_pos)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds w hδ_pos), self_mem_nhdsWithin] with z hz hne
    rw [Metric.mem_ball, dist_eq_norm] at hz
    set h : ℂ := z - w
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
    have hh_lt1 : ‖h‖ < 1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hh_div : ‖h‖ / (3 : ℕ).succ ≤ 1 / 2 := by norm_num; linarith
    have hexp_b := Complex.exp_bound' (x := h) (n := 3) hh_div
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add] at hexp_b
    norm_num at hexp_b
    set rem : ℂ := Complex.exp h - (1 + h + h ^ 2 / 2)
    have hrem_le : ‖rem‖ ≤ ‖h‖ ^ 3 / 3 := by
      have h1 : rem = Complex.exp h - (1 + h + h ^ 2 / 2) := rfl
      dsimp [rem]
      linarith
    have hDz : D z = (v : ℂ) * (1 + w) * Complex.exp w * h +
        (v : ℂ) * Complex.exp w * (1 + w / 2) * h ^ 2 +
        (v : ℂ) * Complex.exp w * (h ^ 3 / 2 + (w + h) * rem) := by
      have hze : Complex.exp z = Complex.exp w * Complex.exp h := by
        rw [← Complex.exp_add]; congr 1; dsimp [h]; ring
      have heh : Complex.exp h = 1 + h + h ^ 2 / 2 + rem := by dsimp [rem]; ring
      dsimp [D]
      rw [hze, heh, show z = w + h by dsimp [h]; ring]
      linear_combination hw_root
    have hquot : (D z - ((v : ℂ) * (1 + w) * Complex.exp w) * h) / h ^ 2 -
        (v : ℂ) * Complex.exp w * (1 + w / 2) =
        (v : ℂ) * Complex.exp w * (h / 2 + (w + h) * (rem / h ^ 2)) := by
      rw [hDz]
      have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh_ne
      field_simp; ring
    rw [dist_eq_norm, hquot]
    have hnorm_rem : ‖rem / h ^ 2‖ ≤ ‖h‖ / 3 := by
      rw [norm_div, norm_pow]
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
      rw [div_le_iff₀ (pow_pos hh_pos 2)]
      calc ‖rem‖ ≤ ‖h‖ ^ 3 / 3 := hrem_le
        _ = ‖h‖ / 3 * ‖h‖ ^ 2 := by ring
    have hnorm_wh : ‖w + h‖ ≤ ‖w‖ + 1 := by
      calc ‖w + h‖ ≤ ‖w‖ + ‖h‖ := norm_add_le w h
        _ ≤ ‖w‖ + 1 := by linarith
    have hnorm_in : ‖h / 2 + (w + h) * (rem / h ^ 2)‖ ≤ ‖h‖ * (1 + (‖w‖ + 1)) := by
      calc ‖h / 2 + (w + h) * (rem / h ^ 2)‖
          ≤ ‖h / 2‖ + ‖(w + h) * (rem / h ^ 2)‖ := norm_add_le _ _
        _ = ‖h‖ / 2 + ‖w + h‖ * ‖rem / h ^ 2‖ := by rw [norm_div, Complex.norm_ofNat, norm_mul]
        _ ≤ ‖h‖ / 2 + (‖w‖ + 1) * (‖h‖ / 3) := by
            have := mul_le_mul hnorm_wh hnorm_rem (norm_nonneg _) (by positivity)
            linarith
        _ ≤ ‖h‖ * (1 + (‖w‖ + 1)) := by nlinarith [norm_nonneg h, norm_nonneg w]
    calc ‖(v : ℂ) * Complex.exp w * (h / 2 + (w + h) * (rem / h ^ 2))‖
        = v * ‖Complex.exp w‖ * ‖h / 2 + (w + h) * (rem / h ^ 2)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0)]
      _ ≤ v * ‖Complex.exp w‖ * (‖h‖ * (1 + (‖w‖ + 1))) :=
          mul_le_mul_of_nonneg_left hnorm_in (by positivity)
      _ ≤ C * ‖h‖ := by dsimp [C]; nlinarith [norm_nonneg h, norm_nonneg (Complex.exp w), norm_nonneg w]
      _ < C * δ := mul_lt_mul_of_pos_left hz hC_pos
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hC_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  -- Ratio `(z - w) / D z → (D'(w))⁻¹` and `(A z - A w) / (z - w) → deriv A w`
  have hD_slope : Tendsto (fun z : ℂ => D z / (z - w)) (𝓝[≠] w)
      (𝓝 ((v : ℂ) * (1 + w) * Complex.exp w)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hD_deriv
    refine hs.congr' (Eventually.of_forall fun z => ?_)
    rw [slope_def_field, hD_w, sub_zero]
  have hD_inv : Tendsto (fun z : ℂ => (z - w) / D z) (𝓝[≠] w)
      (𝓝 (((v : ℂ) * (1 + w) * Complex.exp w)⁻¹)) := by
    have h := hD_slope.inv₀ hD'_ne
    simpa [inv_div] using h
  have hA_slope : Tendsto (fun z : ℂ => (A z - A w) / (z - w)) (𝓝[≠] w) (𝓝 (deriv A w)) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hA_deriv
    refine hs.congr' (Eventually.of_forall fun z => ?_)
    rw [slope_def_field]
  have hterm1 : Tendsto (fun z : ℂ => ((A z - A w) / (z - w)) * ((z - w) / D z)) (𝓝[≠] w)
      (𝓝 (deriv A w * ((v : ℂ) * (1 + w) * Complex.exp w)⁻¹)) :=
    hA_slope.mul hD_inv
  have hterm2 : Tendsto
      (fun z : ℂ => -(A w / ((v : ℂ) * (1 + w) * Complex.exp w)) *
        ((D z - ((v : ℂ) * (1 + w) * Complex.exp w) * (z - w)) / (z - w) ^ 2) * ((z - w) / D z))
      (𝓝[≠] w)
      (𝓝 (-(A w / ((v : ℂ) * (1 + w) * Complex.exp w)) *
        ((v : ℂ) * Complex.exp w * (1 + w / 2)) * ((v : ℂ) * (1 + w) * Complex.exp w)⁻¹)) :=
    (tendsto_const_nhds.mul hD_quad).mul hD_inv
  refine ⟨deriv A w * ((v : ℂ) * (1 + w) * Complex.exp w)⁻¹ +
      -(A w / ((v : ℂ) * (1 + w) * Complex.exp w)) *
        ((v : ℂ) * Complex.exp w * (1 + w / 2)) * ((v : ℂ) * (1 + w) * Complex.exp w)⁻¹, ?_⟩
  have hev_D_ne : ∀ᶠ z in 𝓝[≠] w, D z ≠ 0 := by
    have hne0 : ∀ᶠ z in 𝓝[≠] w, D z / (z - w) ≠ 0 :=
      hD_slope.eventually (eventually_ne_nhds hD'_ne)
    filter_upwards [hne0, self_mem_nhdsWithin] with z hz hzw
    intro h0; rw [h0, zero_div] at hz; exact hz rfl
  have hev_z_ne : ∀ᶠ z in 𝓝[≠] w, z ≠ 0 :=
    nhdsWithin_le_nhds (eventually_ne_nhds hw0)
  refine (hterm1.add hterm2).congr' ?_
  filter_upwards [hev_D_ne, hev_z_ne, self_mem_nhdsWithin] with z hDz_ne hz0 hzw
  have hsub_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
  have hml : mlIntegrand v n z = A z / D z := by
    dsimp [mlIntegrand, A, D]; rw [div_div]; congr 1; ring
  rw [hml, ← hres_eq]
  field_simp
  ring

/-- Local removable-singularity limit at `z = 0` of `mlIntegrand v n z + S_0(z) / z^(n+1)` where
`S_0(z) = 1/(v*z) - 2 - ∑_{k=1}^n Q_k(v) * z^k`. -/
private lemma hasLimit_at_zero {v : ℝ} (hv0 : 0 < v) {n : ℕ} (hn : 1 ≤ n) :
    ∃ L : ℂ, Tendsto
      (fun z : ℂ => mlIntegrand v n z +
        ((v : ℂ)⁻¹ * (z ^ (n + 2))⁻¹ - 2 * (z ^ (n + 1))⁻¹ -
          ∑ k ∈ Finset.Icc 1 n, (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹))
      (𝓝[≠] 0) (𝓝 L) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  -- Define polynomials `PB(z) = ∑_{k=0}^n B_k(v) z^k`, `PQ(z) = 1 + ∑_{k=1}^n Q_k(v) z^k`,
  -- and truncated exponential `E(z) = ∑_{r=0}^{n+1} z^r / r!`.
  let PB : Polynomial ℂ := ∑ k ∈ Finset.range (n + 1), Polynomial.C (((B k).eval v : ℝ) : ℂ) * Polynomial.X ^ k
  let PQ : Polynomial ℂ := 1 + ∑ k ∈ Finset.Icc 1 n, Polynomial.C (((Q k).eval v : ℝ) : ℂ) * Polynomial.X ^ k
  let E : Polynomial ℂ := ∑ r ∈ Finset.range (n + 2), Polynomial.C ((1 / (r.factorial : ℝ) : ℝ) : ℂ) * Polynomial.X ^ r
  -- Algebraic identity: `(1 - v*X) * PB = PQ - C (v * B_n(v)) * X^(n+1)`
  have hPQ_PB : (1 - Polynomial.C (v : ℂ) * Polynomial.X) * PB =
      PQ - Polynomial.C ((v * (B n).eval v : ℝ) : ℂ) * Polynomial.X ^ (n + 1) := by
    ext r
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hcoeff_PB : ∀ m, PB.coeff m = if m ≤ n then (((B m).eval v : ℝ) : ℂ) else 0 := by
      intro m; dsimp [PB]; rw [Polynomial.finsetSum_coeff]
      by_cases hm : m ≤ n
      · rw [if_pos hm, Finset.sum_eq_single m]
        · simp
        · intro k _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · rw [if_neg hm]; apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_range] at hk
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show m ≠ k by omega]
    have hcoeff_PQ : ∀ m, PQ.coeff m =
        if m = 0 then 1 else if m ≤ n then (((Q m).eval v : ℝ) : ℂ) else 0 := by
      intro m; dsimp [PQ]; rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.finsetSum_coeff]
      by_cases hm0 : m = 0
      · subst hm0; simp only [↓reduceIte]
        have hz : ∑ k ∈ Finset.Icc 1 n, (Polynomial.C (((Q k).eval v : ℝ) : ℂ) * Polynomial.X ^ k).coeff 0 = 0 := by
          apply Finset.sum_eq_zero; intro k hk; rw [Finset.mem_Icc] at hk
          simp [Polynomial.coeff_X_pow, show (0 : ℕ) ≠ k by omega]
        rw [hz, add_zero]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hmn : m ≤ n
        · rw [if_pos hmn, Finset.sum_eq_single m]
          · simp
          · intro k _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_Icc.mpr (by omega)) hnot
        · rw [if_neg hmn]; apply Finset.sum_eq_zero; intro k hk
          rw [Finset.mem_Icc] at hk
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show m ≠ k by omega]
    have hLHS : ((1 - Polynomial.C (v : ℂ) * Polynomial.X) * PB).coeff r =
        PB.coeff r - (v : ℂ) * (if 1 ≤ r then PB.coeff (r - 1) else 0) := by
      rw [sub_mul, one_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul]
      cases r with
      | zero => simp
      | succ m => simp
    rw [hLHS, hcoeff_PB, hcoeff_PQ]
    by_cases hr0 : r = 0
    · subst hr0; simp [eval_B]
    · by_cases hrn : r ≤ n
      · rw [if_pos hrn, if_pos (by omega : 1 ≤ r), hcoeff_PB, if_pos (by omega : r - 1 ≤ n),
            if_neg hr0, if_pos hrn, if_neg (by omega : r ≠ n + 1), mul_zero, sub_zero]
        unfold Q
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
        push_cast; ring
      · by_cases hreq : r = n + 1
        · subst hreq
          rw [if_neg (by omega : ¬ n + 1 ≤ n), if_pos (by omega : 1 ≤ n + 1), hcoeff_PB,
              if_pos (by omega : n + 1 - 1 ≤ n), if_neg (by omega : n + 1 ≠ 0),
              if_neg (by omega : ¬ n + 1 ≤ n), if_pos rfl]
          simp
        · rw [if_neg hrn, if_pos (by omega : 1 ≤ r), hcoeff_PB, if_neg (by omega : ¬ r - 1 ≤ n),
              if_neg hr0, if_neg hrn, if_neg hreq]
          simp
  -- Polynomial numerator `Npoly = (1 - v*X)*E - (1 + v*X*E)*PQ` has zero coefficients for `0 ≤ r ≤ n`!
  let Npoly : Polynomial ℂ :=
    (1 - Polynomial.C (v : ℂ) * Polynomial.X) * E -
      (1 + Polynomial.C (v : ℂ) * Polynomial.X * E) * PQ
  have hNpoly_zero : ∀ r ≤ n, Npoly.coeff r = 0 := by
    intro r hr
    -- First show `((1 + v*X*E) * PB - E).coeff r = 0` for all `r ≤ n`
    have hBE : ∀ m ≤ n, ((1 + Polynomial.C (v : ℂ) * Polynomial.X * E) * PB - E).coeff m = 0 := by
      intro m hm
      have hcoeff_PB : ∀ k, PB.coeff k = if k ≤ n then (((B k).eval v : ℝ) : ℂ) else 0 := by
        intro k; dsimp [PB]; rw [Polynomial.finsetSum_coeff]
        by_cases hk : k ≤ n
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · rw [if_neg hk]; apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j by omega]
      have hcoeff_E : ∀ k, E.coeff k = if k < n + 2 then ((1 / (k.factorial : ℝ) : ℝ) : ℂ) else 0 := by
        intro k; dsimp [E]; rw [Polynomial.finsetSum_coeff]
        by_cases hk : k < n + 2
        · rw [if_pos hk, Finset.sum_eq_single k]
          · simp
          · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
          · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
        · rw [if_neg hk]; apply Finset.sum_eq_zero; intro j hj
          rw [Finset.mem_range] at hj
          simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show k ≠ j by omega]
      rw [add_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_add, hcoeff_PB, if_pos hm,
          hcoeff_E, if_pos (by omega : m < n + 2)]
      cases m with
      | zero =>
        rw [show Polynomial.C (v : ℂ) * Polynomial.X * E * PB =
            Polynomial.C (v : ℂ) * (Polynomial.X * (E * PB)) by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul_zero]
        simp [eval_B]
      | succ m' =>
        rw [show Polynomial.C (v : ℂ) * Polynomial.X * E * PB =
            Polynomial.C (v : ℂ) * (Polynomial.X * (E * PB)) by ring,
            Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
            Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        have hsum : ∑ k ∈ Finset.range (m' + 1), E.coeff (m' - k) * PB.coeff k =
            ∑ k ∈ Finset.range (m' + 1),
              (((1 / ((m' - k).factorial : ℝ)) * (B k).eval v : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mem_range] at hk
          rw [hcoeff_E, if_pos (by omega), hcoeff_PB, if_pos (by omega)]
          push_cast; rfl
        have hsum' : ∑ x ∈ Finset.range (m' + 1), E.coeff x * PB.coeff (m' - x) =
            ∑ k ∈ Finset.range (m' + 1), E.coeff (m' - k) * PB.coeff k := by
          refine Finset.sum_bij (fun x _ => m' - x) ?_ ?_ ?_ ?_
          · intro x hx; rw [Finset.mem_range] at hx ⊢; omega
          · intro x₁ hx₁ x₂ hx₂ hEq; rw [Finset.mem_range] at hx₁ hx₂; omega
          · intro k hk; rw [Finset.mem_range] at hk
            refine ⟨m' - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro x hx; rw [Finset.mem_range] at hx; congr 2; omega
        rw [hsum', hsum]
        have hconv := B_conv_identity v (r := m' + 1) (by omega)
        have hconvC : (((B (m' + 1)).eval v : ℝ) : ℂ) +
            (v : ℂ) * ∑ k ∈ Finset.range (m' + 1),
              (((1 / ((m' - k).factorial : ℝ)) * (B k).eval v : ℝ) : ℂ) =
            ((1 / ((m' + 1).factorial : ℝ) : ℝ) : ℂ) := by
          have : m' + 1 - 1 = m' := by omega
          rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          exact_mod_cast (by simpa [this] using hconv)
        rw [hconvC, sub_self]
    -- Now rewrite `Npoly = -(1 - v*X)*((1 + v*X*E)*PB - E) - (1 + v*X*E)*C(v*B_n(v))*X^(n+1)`!
    have hN_eq : Npoly =
        -(1 - Polynomial.C (v : ℂ) * Polynomial.X) * ((1 + Polynomial.C (v : ℂ) * Polynomial.X * E) * PB - E) -
          (1 + Polynomial.C (v : ℂ) * Polynomial.X * E) *
            (Polynomial.C ((v * (B n).eval v : ℝ) : ℂ) * Polynomial.X ^ (n + 1)) := by
      dsimp [Npoly]
      linear_combination (1 + Polynomial.C (v : ℂ) * Polynomial.X * E) * hPQ_PB
    rw [hN_eq, Polynomial.coeff_sub]
    have hpart1 : (-(1 - Polynomial.C (v : ℂ) * Polynomial.X) *
        ((1 + Polynomial.C (v : ℂ) * Polynomial.X * E) * PB - E)).coeff r = 0 := by
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hp' : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [hBE p.2 (by omega), mul_zero]
    have hpart2 : ((1 + Polynomial.C (v : ℂ) * Polynomial.X * E) *
        (Polynomial.C ((v * (B n).eval v : ℝ) : ℂ) * Polynomial.X ^ (n + 1))).coeff r = 0 := by
      rw [Polynomial.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      have hp' : p.1 + p.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero, mul_zero]
    rw [hpart1, hpart2, sub_self]
  -- Factor `Npoly = X^(n+1) * Rpoly` so `Npoly.eval z / z^(n+1) = Rpoly.eval z`!
  let Rpoly : Polynomial ℂ :=
    ∑ k ∈ Finset.range (Npoly.natDegree + 1),
      Polynomial.C (Npoly.coeff (k + (n + 1))) * Polynomial.X ^ k
  have hNpoly_div : ∀ z : ℂ, Npoly.eval z = z ^ (n + 1) * Rpoly.eval z := by
    intro z
    rw [Polynomial.eval_eq_sum_range]
    dsimp [Rpoly]
    rw [Polynomial.eval_finsetSum, Finset.mul_sum]
    have hsplit : ∑ i ∈ Finset.range (Npoly.natDegree + 1), Npoly.coeff i * z ^ i =
        ∑ i ∈ Finset.range (Npoly.natDegree + 1),
          if n + 1 ≤ i then Npoly.coeff i * z ^ i else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · rw [hNpoly_zero i (by omega), zero_mul]
    rw [hsplit, ← Finset.sum_filter]
    symm
    have hsplitR : ∑ x ∈ Finset.range (Npoly.natDegree + 1),
        z ^ (n + 1) * (Polynomial.C (Npoly.coeff (x + (n + 1))) * Polynomial.X ^ x).eval z =
        ∑ x ∈ Finset.range (Npoly.natDegree + 1),
          if x + (n + 1) < Npoly.natDegree + 1 then
            Npoly.coeff (x + (n + 1)) * z ^ (x + (n + 1))
          else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      split_ifs with hx
      · rw [pow_add]; ring
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, mul_zero]
    rw [hsplitR, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => x + (n + 1)) ?_ ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
    · intro x₁ _ x₂ _ hEq; omega
    · intro i hi; rw [Finset.mem_filter, Finset.mem_range] at hi
      refine ⟨i - (n + 1), ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]; omega
    · intro x _; rfl
  -- Now show `(mlIntegrand v n z + S0) = (Rpoly.eval z + err(z) / z^(n+1)) / (1 + v*z*exp z)` → `Rpoly.eval 0`!
  refine ⟨Rpoly.eval 0, ?_⟩
  -- First prove `((1 - v*z - v*z*PQ.eval z) * (exp z - E.eval z)) / z^(n+1) → 0` as `z → 0`
  have herr_tendsto : Tendsto
      (fun z : ℂ => ((1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z) *
        (Complex.exp z - E.eval z)) / z ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hcont_P : ContinuousAt (fun z : ℂ => 1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z) 0 :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).sub
        ((continuousAt_const.mul continuousAt_id).mul PQ.continuous.continuousAt)
    obtain ⟨δ₁, hδ₁_pos, hP_bd⟩ := Metric.continuousAt_iff.mp hcont_P 1 zero_lt_one
    let M0 : ℝ := ‖1 - (v : ℂ) * 0 - (v : ℂ) * 0 * PQ.eval 0‖ + 1
    have hM0_pos : 0 < M0 := by positivity
    let C : ℝ := M0 * (2 / ((n + 2).factorial : ℝ)) + 1
    have hC_pos : 0 < C := by positivity
    let δ : ℝ := min (min δ₁ 1) (ε / C)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos zero_lt_one) (div_pos hε hC_pos)
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ_pos), self_mem_nhdsWithin] with z hz hne
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz_lt1 : ‖z‖ < 1 := lt_of_lt_of_le hz (le_trans (min_le_left _ _) (min_le_right _ _))
    have hz_ltδ1 : ‖z‖ < δ₁ := lt_of_lt_of_le hz (le_trans (min_le_left _ _) (min_le_left _ _))
    have hP_le : ‖1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z‖ ≤ M0 := by
      have h1 := hP_bd (by simpa [dist_zero_right] using hz_ltδ1)
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z)
        (1 - (v : ℂ) * 0 - (v : ℂ) * 0 * PQ.eval 0)
      dsimp [M0]; linarith
    have hE_eq : E.eval z = ∑ m ∈ Finset.range (n + 2), z ^ m / (m.factorial : ℂ) := by
      dsimp [E]; rw [Polynomial.eval_finsetSum]
      apply Finset.sum_congr rfl; intro m _
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      push_cast; ring
    have hdiv : ‖z‖ / ((n + 2).succ : ℝ) ≤ 1 / 2 := by
      have hge : (2 : ℝ) ≤ ((n + 2).succ : ℝ) := by exact_mod_cast (show 2 ≤ n + 3 by omega)
      rw [div_le_iff₀ (by positivity)]; linarith
    have hexp_b := Complex.exp_bound' (x := z) (n := n + 2) hdiv
    rw [← hE_eq] at hexp_b
    rw [dist_zero_right, norm_div, norm_mul, norm_pow]
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hne
    calc ‖1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z‖ * ‖Complex.exp z - E.eval z‖ / ‖z‖ ^ (n + 1)
        ≤ M0 * (‖z‖ ^ (n + 2) / ((n + 2).factorial : ℝ) * 2) / ‖z‖ ^ (n + 1) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul hP_le hexp_b (norm_nonneg _) (le_of_lt hM0_pos)
      _ = M0 * (2 / ((n + 2).factorial : ℝ)) * ‖z‖ := by
          rw [pow_succ ‖z‖ (n + 1)]
          have hzn : ‖z‖ ^ (n + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hz_pos)
          field_simp
      _ ≤ C * ‖z‖ := by dsimp [C]; nlinarith
      _ < C * δ := mul_lt_mul_of_pos_left hz hC_pos
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hC_pos)
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  have hnum_tendsto : Tendsto
      (fun z : ℂ => Rpoly.eval z +
        ((1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z) * (Complex.exp z - E.eval z)) / z ^ (n + 1))
      (𝓝[≠] 0) (𝓝 (Rpoly.eval 0 + 0)) :=
    (Rpoly.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add herr_tendsto
  have hden_tendsto : Tendsto (fun z : ℂ => 1 + (v : ℂ) * z * Complex.exp z) (𝓝[≠] 0) (𝓝 1) := by
    have h : ContinuousAt (fun z : ℂ => 1 + (v : ℂ) * z * Complex.exp z) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have hquot_tendsto : Tendsto
      (fun z : ℂ => (Rpoly.eval z +
        ((1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z) * (Complex.exp z - E.eval z)) / z ^ (n + 1)) /
        (1 + (v : ℂ) * z * Complex.exp z))
      (𝓝[≠] 0) (𝓝 (Rpoly.eval 0)) := by
    have h := hnum_tendsto.div hden_tendsto one_ne_zero
    rwa [add_zero, div_one] at h
  refine hquot_tendsto.congr' ?_
  have hev_ne : ∀ᶠ z in 𝓝[≠] 0, 1 + (v : ℂ) * z * Complex.exp z ≠ 0 :=
    hden_tendsto.eventually (eventually_ne_nhds one_ne_zero)
  filter_upwards [hev_ne, self_mem_nhdsWithin] with z hDz hz0
  have hzn : z ^ (n + 1) ≠ 0 := pow_ne_zero _ hz0
  -- Show `(S0 terms) = (1/(v*z) - 1 - PQ.eval z) / z^(n+1)`
  have hPQ_eval : PQ.eval z / z ^ (n + 1) =
      (z ^ (n + 1))⁻¹ + ∑ k ∈ Finset.Icc 1 n, (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹ := by
    dsimp [PQ]
    rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum, add_div, one_div,
        div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsplit : z ^ (n + 1) = z ^ k * z ^ (n + 1 - k) := by rw [← pow_add]; congr 1; omega
    have hzk : z ^ k ≠ 0 := pow_ne_zero _ hz0
    have hznk : z ^ (n + 1 - k) ≠ 0 := pow_ne_zero _ hz0
    rw [hsplit]
    field_simp
  have hS0 : (v : ℂ)⁻¹ * (z ^ (n + 2))⁻¹ - 2 * (z ^ (n + 1))⁻¹ -
      ∑ k ∈ Finset.Icc 1 n, (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹ =
      ((1 / ((v : ℂ) * z) - 1) - PQ.eval z) / z ^ (n + 1) := by
    rw [sub_div, hPQ_eval]
    have hpow2 : z ^ (n + 2) = z * z ^ (n + 1) := by rw [pow_succ']
    rw [hpow2]
    field_simp
    ring
  have hN_exp : (1 - (v : ℂ) * z) * Complex.exp z - (1 + (v : ℂ) * z * Complex.exp z) * PQ.eval z =
      Npoly.eval z + (1 - (v : ℂ) * z - (v : ℂ) * z * PQ.eval z) * (Complex.exp z - E.eval z) := by
    dsimp [Npoly]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hLHS_comb :
      mlIntegrand v n z + ((1 / ((v : ℂ) * z) - 1) - PQ.eval z) / z ^ (n + 1) =
      ((1 - (v : ℂ) * z) * Complex.exp z - (1 + (v : ℂ) * z * Complex.exp z) * PQ.eval z) /
        ((1 + (v : ℂ) * z * Complex.exp z) * z ^ (n + 1)) := by
    have hz0' : z ≠ 0 := hz0
    dsimp [mlIntegrand]
    field_simp
    ring
  rw [hS0, hLHS_comb, hN_exp, hNpoly_div z]
  field_simp

private lemma continuousAt_finsetSum {ι α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β) {x : α}
    (h : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun a => ∑ i ∈ s, f i a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma mittagleffler_summable {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun m : ℕ => ‖mlRes v n (z_zero hv0 hve m)‖) := by
  let C : ℝ := 6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v
  have hC_nn : 0 ≤ C := by positivity
  have hdom : Summable (fun m : ℕ => C / ((m : ℝ) + 1) ^ 2) := by
    have hp1 : Summable (fun m : ℕ => ((m : ℝ) ^ (2 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hp2 := hp1.comp_injective Nat.succ_injective
    have hp : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ (-(2 : ℝ))) := by
      refine hp2.congr (fun m => ?_)
      simp [Real.rpow_neg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    have hconv : (fun m : ℕ => C / ((m : ℝ) + 1) ^ 2) = fun m : ℕ => C * ((m : ℝ) + 1) ^ (-(2 : ℝ)) := by
      ext m; rw [Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
    rw [hconv]
    exact hp.mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hdom
  intro m
  by_cases hm0 : m = 0
  · subst hm0
    dsimp [mlRes, C]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
    have hr0 : 1 < ‖z_zero hv0 hve 0‖ := norm_z_zero_gt_one hv0 hve 0
    have hrn : 1 ≤ ‖z_zero hv0 hve 0‖ ^ (n + 1) := one_le_pow₀ (le_of_lt hr0)
    have h1z : 0 < ‖1 + z_zero hv0 hve 0‖ := norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
    have hden1 : v * ‖1 + z_zero hv0 hve 0‖ ≤ v * ‖1 + z_zero hv0 hve 0‖ * ‖z_zero hv0 hve 0‖ ^ (n + 1) :=
      le_mul_of_one_le_right (by positivity) hrn
    have h1 : ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ /
        (v * ‖1 + z_zero hv0 hve 0‖ * ‖z_zero hv0 hve 0‖ ^ (n + 1)) ≤
        ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / (v * ‖1 + z_zero hv0 hve 0‖) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden1
    have h2 : ‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / (v * ‖1 + z_zero hv0 hve 0‖) =
        (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v := by ring
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have hnn : 0 ≤ (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v := by positivity
    have h6 : 6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v =
        6 * ((‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v) := by ring
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hpref := prefactor_ratio_lt_six hv0 hve hm1
    have hbm : 2 * (m : ℝ) * Real.pi < beta_zero hv0 hve m := (beta_zero_mem hv0 hve m).1
    have hrm_ge : (m : ℝ) + 1 ≤ ‖z_zero hv0 hve m‖ := by
      have him : beta_zero hv0 hve m ≤ ‖z_zero hv0 hve m‖ := by
        have := Complex.im_le_norm (z_zero hv0 hve m); simpa [z_zero, z_of] using this
      have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      nlinarith [Real.pi_gt_three]
    have hrm_pow : ((m : ℝ) + 1) ^ 2 ≤ ‖z_zero hv0 hve m‖ ^ (n + 1) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have h1 : ((m : ℝ) + 1) ^ 2 ≤ ((m : ℝ) + 1) ^ (n + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : ((m : ℝ) + 1) ^ (n + 1) ≤ ‖z_zero hv0 hve m‖ ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) hrm_ge (n + 1)
      exact le_trans h1 h2
    dsimp [mlRes, C]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
    have hrew : ‖1 - (v : ℂ) * z_zero hv0 hve m‖ /
        (v * ‖1 + z_zero hv0 hve m‖ * ‖z_zero hv0 hve m‖ ^ (n + 1)) =
        (‖1 - (v : ℂ) * z_zero hv0 hve m‖ / ‖1 + z_zero hv0 hve m‖) / v / ‖z_zero hv0 hve m‖ ^ (n + 1) := by
      ring
    rw [hrew]
    have h1 : (‖1 - (v : ℂ) * z_zero hv0 hve m‖ / ‖1 + z_zero hv0 hve m‖) / v ≤
        6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) / v :=
      div_le_div_of_nonneg_right (le_of_lt hpref) (le_of_lt hv0)
    exact div_le_div₀ (by positivity) h1 (by positivity) hrm_pow

set_option maxHeartbeats 600000 in
private lemma mittagleffler_rect_eq {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1)
    {n : ℕ} (hn : 1 ≤ n) {M : ℕ} (hM : 1 ≤ M) {L : ℝ}
    (hL_gt : (∑ m ∈ Finset.range M, |alpha_zero hv0 hve m|) + 2 < L) :
    2 * (Real.pi : ℂ) * Complex.I *
      ((((Q n).eval v : ℝ) : ℂ) + 2 * ∑ m ∈ Finset.range M, ((mlRes v n (z_zero hv0 hve m)).re : ℂ)) =
    rectIntegral (mlIntegrand v n) L (2 * (M : ℝ) * Real.pi) := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
  set Y : ℝ := 2 * (M : ℝ) * Real.pi
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hL0_pos : 0 < (∑ m ∈ Finset.range M, |alpha_zero hv0 hve m|) + 2 := by
    have : 0 ≤ ∑ m ∈ Finset.range M, |alpha_zero hv0 hve m| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hL_pos : 0 < L := lt_trans hL0_pos hL_gt
  have hα_lt : ∀ m ∈ Finset.range M, |alpha_zero hv0 hve m| < L := by
    intro m hm
    have hle : |alpha_zero hv0 hve m| ≤ ∑ k ∈ Finset.range M, |alpha_zero hv0 hve k| :=
      Finset.single_le_sum (f := fun k => |alpha_zero hv0 hve k|) (fun _ _ => abs_nonneg _) hm
    linarith
  have hβ_lt : ∀ m ∈ Finset.range M, beta_zero hv0 hve m < Y := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hlt := (beta_zero_mem hv0 hve m).2
    have hm_le : (2 * (m : ℝ) + 1) ≤ 2 * (M : ℝ) := by
      have : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm
      linarith
    dsimp [Y]; nlinarith [Real.pi_pos]
  -- Construct the desingularized function `H z` on `ℂ`
  let S0_fn : ℂ → ℂ := fun z =>
    (v : ℂ)⁻¹ * (z ^ (n + 2))⁻¹ - 2 * (z ^ (n + 1))⁻¹ -
      ∑ k ∈ Finset.Icc 1 n, (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹
  let P_fn : ℂ → ℂ := fun z =>
    ∑ m ∈ Finset.range M,
      (mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
       starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
         (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹)
  let H : ℂ → ℂ := fun z => mlIntegrand v n z + S0_fn z - P_fn z
  -- Finite set of singularities inside the open rectangle
  let singSet : Set ℂ :=
    {0} ∪ (⋃ m ∈ Finset.range M, {z_zero hv0 hve m, starRingEnd ℂ (z_zero hv0 hve m)})
  have hsing_cnt : singSet.Countable := by
    apply Set.Countable.union (Set.countable_singleton 0)
    exact Set.Countable.biUnion (Finset.countable_toSet _) (fun _ _ =>
      (Set.countable_singleton _).union (Set.countable_singleton _))
  -- Helper: every `z ∈ [-L, L] × [-Y, Y] \ singSet` has `z ≠ 0` and `1 + v*z*exp z ≠ 0`
  have hgood : ∀ z : ℂ, z ∈ Set.uIcc (-L) L ×ℂ Set.uIcc (-Y) Y → z ∉ singSet →
      z ≠ 0 ∧ 1 + (v : ℂ) * z * Complex.exp z ≠ 0 ∧
        ∀ m ∈ Finset.range M, z ≠ z_zero hv0 hve m ∧ z ≠ starRingEnd ℂ (z_zero hv0 hve m) := by
    intro z hz hns
    have hz0 : z ≠ 0 := fun h0 => hns (Or.inl h0)
    have hzm : ∀ m ∈ Finset.range M, z ≠ z_zero hv0 hve m ∧ z ≠ starRingEnd ℂ (z_zero hv0 hve m) := by
      intro m hm
      constructor
      · intro hEq; exact hns (Or.inr (Set.mem_biUnion hm (Or.inl hEq)))
      · intro hEq; exact hns (Or.inr (Set.mem_biUnion hm (Or.inr hEq)))
    have hDz : 1 + (v : ℂ) * z * Complex.exp z ≠ 0 := by
      intro hroot
      obtain ⟨m, hm | hm⟩ := eq_z_zero_or_conj hv0 hve hroot
      · by_cases hmM : m < M
        · exact (hzm m (Finset.mem_range.mpr hmM)).1 hm
        · have hle : z.im ≤ Y := by
            have := hz.2; rw [Set.uIcc_of_le (by linarith)] at this; exact this.2
          have hgt : Y < z.im := by
            rw [hm]
            have him : (z_zero hv0 hve m).im = beta_zero hv0 hve m := by simp [z_zero, z_of]
            rw [him]
            have hMle : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ m by omega)
            have := (beta_zero_mem hv0 hve m).1
            dsimp [Y]; nlinarith [Real.pi_pos]
          linarith
      · by_cases hmM : m < M
        · exact (hzm m (Finset.mem_range.mpr hmM)).2 hm
        · have hge : -Y ≤ z.im := by
            have := hz.2; rw [Set.uIcc_of_le (by linarith)] at this; exact this.1
          have hlt : z.im < -Y := by
            rw [hm]
            have him : (starRingEnd ℂ (z_zero hv0 hve m)).im = -beta_zero hv0 hve m := by
              simp [z_zero, z_of]
            rw [him]
            have hMle : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show M ≤ m by omega)
            have := (beta_zero_mem hv0 hve m).1
            dsimp [Y]; nlinarith [Real.pi_pos]
          linarith
    exact ⟨hz0, hDz, hzm⟩
  -- Every `z ∈ singSet` has a limit of `H` along `𝓝[≠] z`!
  have hex_lim : ∀ w ∈ singSet, ∃ val : ℂ, Tendsto H (𝓝[≠] w) (𝓝 val) := by
    intro w hw
    rcases hw with rfl | hw_u
    · -- `w = 0`: `mlIntegrand + S0_fn` has limit by `hasLimit_at_zero`, and `P_fn` is continuous at `0`!
      obtain ⟨L0', hL0'⟩ := hasLimit_at_zero hv0 hn
      have hP_cont : ContinuousAt P_fn 0 := by
        dsimp [P_fn]
        apply continuousAt_finsetSum
        intro m _
        have h1 : (0 : ℂ) - z_zero hv0 hve m ≠ 0 := by
          rw [zero_sub, neg_ne_zero]; exact z_zero_ne_zero hv0 hve m
        have h2 : (0 : ℂ) - starRingEnd ℂ (z_zero hv0 hve m) ≠ 0 := by
          rw [zero_sub, neg_ne_zero]
          intro h; exact z_zero_ne_zero hv0 hve m ((map_eq_zero _).mp h)
        exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h1)).add
          (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h2))
      exact ⟨L0' - P_fn 0, hL0'.sub (hP_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩
    · rw [Set.mem_iUnion₂] at hw_u
      obtain ⟨m0, hm0, hwm0 | hwm0⟩ := hw_u
      · subst hwm0
        set w0 := z_zero hv0 hve m0
        obtain ⟨Lw, hLw⟩ := hasLimit_sub_pole_at_zero hv0 n (z_zero_is_root hv0 hve m0)
          (z_zero_ne_zero hv0 hve m0) (one_add_z_zero_ne_zero hv0 hve m0)
        have hS0_cont : ContinuousAt S0_fn w0 := by
          have hw0_ne : w0 ≠ 0 := z_zero_ne_zero hv0 hve m0
          dsimp [S0_fn]
          refine ((continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne))).sub
            (continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne)))).sub ?_
          apply continuousAt_finsetSum; intro k _
          exact continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne))
        let restP : ℂ → ℂ := fun z =>
          starRingEnd ℂ (mlRes v n w0) * (z - starRingEnd ℂ w0)⁻¹ +
          ∑ m ∈ (Finset.range M).erase m0,
            (mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
             starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
               (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹)
        have hrest_cont : ContinuousAt restP w0 := by
          dsimp [restP]
          refine (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
            (sub_ne_zero.mpr (z_zero_ne_conj hv0 hve m0 m0)))).add ?_
          apply continuousAt_finsetSum; intro m hm
          have hne : m ≠ m0 := (Finset.mem_erase.mp hm).1
          have h1 : w0 - z_zero hv0 hve m ≠ 0 :=
            sub_ne_zero.mpr (fun h => hne (z_zero_injective hv0 hve h).symm)
          have h2 : w0 - starRingEnd ℂ (z_zero hv0 hve m) ≠ 0 :=
            sub_ne_zero.mpr (z_zero_ne_conj hv0 hve m0 m)
          exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h1)).add
            (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h2))
        have hH_eq : H = fun z => (mlIntegrand v n z - mlRes v n w0 * (z - w0)⁻¹) + S0_fn z - restP z := by
          ext z
          dsimp [H, P_fn, restP]
          rw [← Finset.add_sum_erase _ _ hm0]
          ring
        rw [hH_eq]
        exact ⟨Lw + S0_fn w0 - restP w0,
          (hLw.add (hS0_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
            (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩
      · subst hwm0
        set w0 := starRingEnd ℂ (z_zero hv0 hve m0)
        have hw0_ne : w0 ≠ 0 := by
          dsimp [w0]; intro h; exact z_zero_ne_zero hv0 hve m0 ((map_eq_zero _).mp h)
        have hw0_1ne : 1 + w0 ≠ 0 := by
          dsimp [w0]
          have : 1 + starRingEnd ℂ (z_zero hv0 hve m0) = starRingEnd ℂ (1 + z_zero hv0 hve m0) := by simp
          rw [this]; intro h; exact one_add_z_zero_ne_zero hv0 hve m0 ((map_eq_zero _).mp h)
        obtain ⟨Lw, hLw⟩ := hasLimit_sub_pole_at_zero hv0 n (conj_z_zero_is_root hv0 hve m0)
          hw0_ne hw0_1ne
        have hres_conj : mlRes v n w0 = starRingEnd ℂ (mlRes v n (z_zero hv0 hve m0)) := by
          dsimp [mlRes, w0]
          simp only [map_div₀, map_sub, map_one, map_mul, map_add, map_pow, Complex.conj_ofReal]
        rw [hres_conj] at hLw
        have hS0_cont : ContinuousAt S0_fn w0 := by
          dsimp [S0_fn]
          refine ((continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne))).sub
            (continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne)))).sub ?_
          apply continuousAt_finsetSum; intro k _
          exact continuousAt_const.mul ((continuousAt_id.pow _).inv₀ (pow_ne_zero _ hw0_ne))
        let restP : ℂ → ℂ := fun z =>
          mlRes v n (z_zero hv0 hve m0) * (z - z_zero hv0 hve m0)⁻¹ +
          ∑ m ∈ (Finset.range M).erase m0,
            (mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
             starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
               (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹)
        have hrest_cont : ContinuousAt restP w0 := by
          dsimp [restP]
          refine (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
            (sub_ne_zero.mpr (Ne.symm (z_zero_ne_conj hv0 hve m0 m0))))).add ?_
          apply continuousAt_finsetSum; intro m hm
          have hne : m ≠ m0 := (Finset.mem_erase.mp hm).1
          have h1 : w0 - z_zero hv0 hve m ≠ 0 :=
            sub_ne_zero.mpr (Ne.symm (z_zero_ne_conj hv0 hve m m0))
          have h2 : w0 - starRingEnd ℂ (z_zero hv0 hve m) ≠ 0 := by
            apply sub_ne_zero.mpr
            intro hEq; apply hne
            have := congrArg (starRingEnd ℂ) hEq
            simp only [w0, RingHomCompTriple.comp_apply, RingHom.id_apply] at this
            exact (z_zero_injective hv0 hve this).symm
          exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h1)).add
            (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ h2))
        have hH_eq : H = fun z =>
            (mlIntegrand v n z - starRingEnd ℂ (mlRes v n (z_zero hv0 hve m0)) * (z - w0)⁻¹) +
            S0_fn z - restP z := by
          ext z
          dsimp [H, P_fn, restP, w0]
          rw [← Finset.add_sum_erase _ _ hm0]
          ring
        rw [hH_eq]
        exact ⟨Lw + S0_fn w0 - restP w0,
          (hLw.add (hS0_cont.tendsto.mono_left nhdsWithin_le_nhds)).sub
            (hrest_cont.tendsto.mono_left nhdsWithin_le_nhds)⟩
  -- Define continuous extension `H_ext` matching `H` off `singSet`
  classical
  let H_ext : ℂ → ℂ := fun z =>
    if hz : z ∈ singSet then (hex_lim z hz).choose else H z
  -- `H` is differentiable at every point of `[-L, L] × [-Y, Y] \ singSet`
  have hH_diff_at : ∀ z ∈ Set.uIcc (-L) L ×ℂ Set.uIcc (-Y) Y, z ∉ singSet →
      DifferentiableAt ℂ H z := by
    intro z hz hns
    obtain ⟨hz0, hDz, hzm⟩ := hgood z hz hns
    have hml_d : DifferentiableAt ℂ (mlIntegrand v n) z := by
      unfold mlIntegrand
      refine ((differentiableAt_id.const_mul _).sub (differentiableAt_const _)).div ?_ ?_
      · exact (((differentiableAt_id.const_mul _).mul
          ((differentiableAt_const _).add ((differentiableAt_id.const_mul _).mul Complex.differentiableAt_exp))).mul
          (differentiableAt_id.pow _))
      · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hvC hz0) hDz) (pow_ne_zero _ hz0)
    have hS0_d : DifferentiableAt ℂ S0_fn z := by
      dsimp [S0_fn]
      refine (((differentiableAt_id.pow _).inv (pow_ne_zero _ hz0)).const_mul _ |>.sub
        (((differentiableAt_id.pow _).inv (pow_ne_zero _ hz0)).const_mul _)).sub ?_
      apply DifferentiableAt.fun_sum; intro k _
      exact ((differentiableAt_id.pow _).inv (pow_ne_zero _ hz0)).const_mul _
    have hP_d : DifferentiableAt ℂ P_fn z := by
      dsimp [P_fn]
      apply DifferentiableAt.fun_sum; intro m hm
      obtain ⟨h1, h2⟩ := hzm m hm
      have hd1 : DifferentiableAt ℂ (fun w : ℂ => mlRes v n (z_zero hv0 hve m) * (w - z_zero hv0 hve m)⁻¹) z :=
        ((differentiableAt_id (x := z)).sub_const (z_zero hv0 hve m)).inv (sub_ne_zero.mpr h1) |>.const_mul _
      have hd2 : DifferentiableAt ℂ (fun w : ℂ => starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
          (w - starRingEnd ℂ (z_zero hv0 hve m))⁻¹) z :=
        ((differentiableAt_id (x := z)).sub_const (starRingEnd ℂ (z_zero hv0 hve m))).inv (sub_ne_zero.mpr h2) |>.const_mul _
      exact hd1.add hd2
    exact (hml_d.add hS0_d).sub hP_d
  -- `singSet` is finite (discrete), so `H_ext =ᶠ[𝓝[≠] z] H` for every `z`!
  have hsing_fin : singSet.Finite := by
    apply Set.Finite.union (Set.finite_singleton 0)
    exact (Finset.finite_toSet _).biUnion (fun _ _ =>
      (Set.finite_singleton _).union (Set.finite_singleton _))
  have hH_ext_eq_nhds : ∀ z : ℂ, H_ext =ᶠ[𝓝[≠] z] H := by
    intro z
    have hclosed : IsClosed (singSet \ {z}) := (hsing_fin.sdiff).isClosed
    have hopen : IsOpen (singSet \ {z})ᶜ := hclosed.isOpen_compl
    have hmem : z ∈ (singSet \ {z})ᶜ := by simp
    filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hmem), self_mem_nhdsWithin] with w hw hne
    have hns : w ∉ singSet := fun hs => hw ⟨hs, hne⟩
    dsimp [H_ext]; rw [dif_neg hns]
  -- `H_ext` is continuous on the closed rectangle `[-L, L] × [-Y, Y]`!
  have hH_ext_cont : ContinuousOn H_ext (Set.uIcc (-L) L ×ℂ Set.uIcc (-Y) Y) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    by_cases hzs : z ∈ singSet
    · rw [continuousAt_iff_punctured_nhds]
      have hlim := (hex_lim z hzs).choose_spec
      have hval : H_ext z = (hex_lim z hzs).choose := by dsimp [H_ext]; rw [dif_pos hzs]
      rw [hval]
      exact hlim.congr' (hH_ext_eq_nhds z).symm
    · have hdiff := hH_diff_at z hz hzs
      rw [continuousAt_iff_punctured_nhds]
      have hval : H_ext z = H z := by dsimp [H_ext]; rw [dif_neg hzs]
      rw [hval]
      exact (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hH_ext_eq_nhds z).symm
  -- `H_ext` is differentiable off `singSet` in the open rectangle
  have hH_ext_diff : ∀ z ∈ Set.Ioo (min (-L) L) (max (-L) L) ×ℂ Set.Ioo (min (-Y) Y) (max (-Y) Y) \ singSet,
      DifferentiableAt ℂ H_ext z := by
    intro z ⟨hz_open, hns⟩
    have hz_rect : z ∈ Set.uIcc (-L) L ×ℂ Set.uIcc (-Y) Y :=
      ⟨Set.Ioo_subset_Icc_self hz_open.1, Set.Ioo_subset_Icc_self hz_open.2⟩
    have hdiff := hH_diff_at z hz_rect hns
    have heq : H_ext =ᶠ[𝓝 z] H := by
      have hopen : IsOpen singSetᶜ := hsing_fin.isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds hns] with w hw
      dsimp [H_ext]; rw [dif_neg hw]
    exact hdiff.congr_of_eventuallyEq heq
  -- Apply Mathlib's Cauchy-Goursat rectangle theorem!
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    H_ext ((-L : ℂ) + (-Y : ℂ) * Complex.I) ((L : ℂ) + (Y : ℂ) * Complex.I)
    singSet hsing_cnt
    (by simpa [Complex.add_re, Complex.add_im] using hH_ext_cont)
    (by simpa [Complex.add_re, Complex.add_im] using hH_ext_diff)
  -- On all 4 boundary edges, `z ∉ singSet`, so `H_ext z = H z`!
  have hns_edge : ∀ z : ℂ, (|z.re| = L ∨ |z.im| = Y) → z ∉ singSet := by
    intro z hbd hs
    rcases hs with rfl | hu
    · simp at hbd; rcases hbd with h | h <;> linarith
    · rw [Set.mem_iUnion₂] at hu
      obtain ⟨m, hm, rfl | rfl⟩ := hu
      · have hre : |(z_zero hv0 hve m).re| = |alpha_zero hv0 hve m| := by simp [z_zero, z_of, alpha_zero]
        have him : |(z_zero hv0 hve m).im| = beta_zero hv0 hve m := by
          simp [z_zero, z_of, abs_of_pos (beta_zero_pos hv0 hve m)]
        rcases hbd with h | h
        · linarith [hα_lt m hm]
        · linarith [hβ_lt m hm]
      · have hre : |(starRingEnd ℂ (z_zero hv0 hve m)).re| = |alpha_zero hv0 hve m| := by
          simp [z_zero, z_of, alpha_zero]
        have him : |(starRingEnd ℂ (z_zero hv0 hve m)).im| = beta_zero hv0 hve m := by
          simp [z_zero, z_of, abs_of_pos (beta_zero_pos hv0 hve m)]
        rcases hbd with h | h
        · linarith [hα_lt m hm]
        · linarith [hβ_lt m hm]
  have hH_rect_zero : rectIntegral H L Y = 0 := by
    have hbot : (∫ x : ℝ in (-L)..L, H_ext ((x : ℂ) + (-Y : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-L)..L, H ((x : ℂ) + (-Y : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro x _
      dsimp [H_ext]; rw [dif_neg (hns_edge _ (Or.inr (by simp [abs_of_pos hY_pos])))]
    have htop : (∫ x : ℝ in (-L)..L, H_ext ((x : ℂ) + (Y : ℂ) * Complex.I)) =
        ∫ x : ℝ in (-L)..L, H ((x : ℂ) + (Y : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro x _
      dsimp [H_ext]; rw [dif_neg (hns_edge _ (Or.inr (by simp [abs_of_pos hY_pos])))]
    have hright : (∫ y : ℝ in (-Y)..Y, H_ext ((L : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-Y)..Y, H ((L : ℂ) + (y : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro y _
      dsimp [H_ext]; rw [dif_neg (hns_edge _ (Or.inl (by simp [abs_of_pos hL_pos])))]
    have hleft : (∫ y : ℝ in (-Y)..Y, H_ext ((-L : ℂ) + (y : ℂ) * Complex.I)) =
        ∫ y : ℝ in (-Y)..Y, H ((-L : ℂ) + (y : ℂ) * Complex.I) := by
      apply intervalIntegral.integral_congr; intro y _
      dsimp [H_ext]; rw [dif_neg (hns_edge _ (Or.inl (by simp [abs_of_pos hL_pos])))]
    unfold rectIntegral
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, zero_add, smul_eq_mul] at hcauchy
    rw [← hbot, ← htop, ← hright, ← hleft]
    simpa using hcauchy
  -- Check `RectEdgeCont` for `mlIntegrand`, `S0_fn`, `P_fn`, and expand `rectIntegral H L Y = 0`!
  have hedge_of_cont : ∀ f : ℂ → ℂ,
      (∀ z ∈ Set.uIcc (-L) L ×ℂ Set.uIcc (-Y) Y, z ∉ singSet → ContinuousAt f z) →
      RectEdgeCont f L Y := by
    intro f hf
    have h1 : ∀ (a b : ℝ), a ∈ Set.uIcc (-L) L → b ∈ Set.uIcc (-Y) Y →
        (|a| = L ∨ |b| = Y) → ContinuousAt f ((a : ℂ) + (b : ℂ) * Complex.I) := by
      intro a b ha hb hbd
      apply hf
      · exact ⟨by simpa using ha, by simpa using hb⟩
      · exact hns_edge _ (by simpa using hbd)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      have hfx : ContinuousAt f ((x : ℂ) + (-Y : ℂ) * Complex.I) := by
        simpa [Complex.ofReal_neg] using h1 x (-Y) hx Set.left_mem_uIcc (Or.inr (by simp [abs_of_pos hY_pos]))
      have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) + (-Y : ℂ) * Complex.I) x :=
        Complex.continuous_ofReal.continuousAt.add continuousAt_const
      exact (ContinuousAt.comp (g := f) (f := fun t : ℝ => (t : ℂ) + (-Y : ℂ) * Complex.I) hfx hcont).continuousWithinAt
    · intro x hx
      have hfx : ContinuousAt f ((x : ℂ) + (Y : ℂ) * Complex.I) :=
        h1 x Y hx Set.right_mem_uIcc (Or.inr (by simp [abs_of_pos hY_pos]))
      have hcont : ContinuousAt (fun t : ℝ => (t : ℂ) + (Y : ℂ) * Complex.I) x :=
        Complex.continuous_ofReal.continuousAt.add continuousAt_const
      exact (ContinuousAt.comp (g := f) (f := fun t : ℝ => (t : ℂ) + (Y : ℂ) * Complex.I) hfx hcont).continuousWithinAt
    · intro y hy
      have hfy : ContinuousAt f ((L : ℂ) + (y : ℂ) * Complex.I) :=
        h1 L y Set.right_mem_uIcc hy (Or.inl (by simp [abs_of_pos hL_pos]))
      have hcont : ContinuousAt (fun t : ℝ => (L : ℂ) + (t : ℂ) * Complex.I) y :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (ContinuousAt.comp (g := f) (f := fun t : ℝ => (L : ℂ) + (t : ℂ) * Complex.I) hfy hcont).continuousWithinAt
    · intro y hy
      have hfy : ContinuousAt f ((-L : ℂ) + (y : ℂ) * Complex.I) := by
        simpa [Complex.ofReal_neg] using h1 (-L) y Set.left_mem_uIcc hy (Or.inl (by simp [abs_of_pos hL_pos]))
      have hcont : ContinuousAt (fun t : ℝ => (-L : ℂ) + (t : ℂ) * Complex.I) y :=
        continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
      exact (ContinuousAt.comp (g := f) (f := fun t : ℝ => (-L : ℂ) + (t : ℂ) * Complex.I) hfy hcont).continuousWithinAt
  have hEC_ml : RectEdgeCont (mlIntegrand v n) L Y := hedge_of_cont _ (fun z hz hns => by
    obtain ⟨hz0, hDz, _⟩ := hgood z hz hns
    unfold mlIntegrand
    exact ((continuousAt_const.mul continuousAt_id).sub continuousAt_const).div
      (((continuousAt_const.mul continuousAt_id).mul
        (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).mul Complex.continuous_exp.continuousAt))).mul
        (continuousAt_id.pow _))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero hvC hz0) hDz) (pow_ne_zero _ hz0)))
  have hEC_invpow : ∀ r : ℕ, RectEdgeCont (fun z : ℂ => (z ^ r)⁻¹) L Y := fun r =>
    hedge_of_cont _ (fun z hz hns =>
      (continuousAt_id.pow r).inv₀ (pow_ne_zero r (hgood z hz hns).1))
  have hEC_S0_sum : RectEdgeCont
      (fun z : ℂ => ∑ k ∈ Finset.Icc 1 n, (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹) L Y :=
    rectEdgeCont_sum (Finset.Icc 1 n)
      (fun k z => (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹)
      (fun k _ => rectEdgeCont_const_mul (hEC_invpow (n + 1 - k)))
  have hEC_S0_head : RectEdgeCont
      (fun z : ℂ => (v : ℂ)⁻¹ * (z ^ (n + 2))⁻¹ - 2 * (z ^ (n + 1))⁻¹) L Y :=
    rectEdgeCont_sub
      (rectEdgeCont_const_mul (hEC_invpow (n + 2)))
      (rectEdgeCont_const_mul (hEC_invpow (n + 1)))
  have hEC_S0 : RectEdgeCont S0_fn L Y :=
    rectEdgeCont_sub hEC_S0_head hEC_S0_sum
  have hEC_pole : ∀ m ∈ Finset.range M,
      RectEdgeCont (fun z => mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
        starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
          (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹) L Y := fun m hm =>
    rectEdgeCont_add
      (rectEdgeCont_const_mul (hedge_of_cont _ (fun z hz hns =>
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ((hgood z hz hns).2.2 m hm).1))))
      (rectEdgeCont_const_mul (hedge_of_cont _ (fun z hz hns =>
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ((hgood z hz hns).2.2 m hm).2))))
  have hEC_P : RectEdgeCont P_fn L Y :=
    rectEdgeCont_sum (Finset.range M)
      (fun m z => mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
        starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
          (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹)
      hEC_pole
  -- Compute `rectIntegral S0_fn L Y = - 2*π*I * (Q n).eval v`
  have hrect_S0 : rectIntegral S0_fn L Y = -(2 * (Real.pi : ℂ) * Complex.I * (((Q n).eval v : ℝ) : ℂ)) := by
    dsimp [S0_fn]
    rw [rectIntegral_sub hEC_S0_head hEC_S0_sum,
        rectIntegral_sub (rectEdgeCont_const_mul (hEC_invpow (n + 2)))
          (rectEdgeCont_const_mul (hEC_invpow (n + 1))),
        rectIntegral_const_mul, rectIntegral_const_mul,
        rectIntegral_inv_pow_ge_two hL_pos hY_pos (by omega),
        rectIntegral_inv_pow_ge_two hL_pos hY_pos (by omega),
        mul_zero, mul_zero, sub_zero, zero_sub,
        rectIntegral_sum (Finset.Icc 1 n)
          (fun k z => (((Q k).eval v : ℝ) : ℂ) * (z ^ (n + 1 - k))⁻¹)
          (fun k _ => rectEdgeCont_const_mul (hEC_invpow (n + 1 - k)))]
    rw [Finset.sum_eq_single n]
    · rw [rectIntegral_const_mul]
      have h1 : (fun z : ℂ => (z ^ (n + 1 - n))⁻¹) = fun z : ℂ => (z - 0)⁻¹ := by
        ext z; simp [show n + 1 - n = 1 by omega]
      rw [h1, rectIntegral_inv_sub (by simp; linarith) (by simp; linarith)
            (by simp; linarith) (by simp; linarith)]
      ring
    · intro k hk hne
      rw [Finset.mem_Icc] at hk
      rw [rectIntegral_const_mul, rectIntegral_inv_pow_ge_two hL_pos hY_pos (by omega), mul_zero]
    · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot
  -- Compute `rectIntegral P_fn L Y = 2*π*I * (2 * ∑_{m<M} Re(res m))`
  have hrect_P : rectIntegral P_fn L Y =
      2 * (Real.pi : ℂ) * Complex.I *
        (2 * ∑ m ∈ Finset.range M, ((mlRes v n (z_zero hv0 hve m)).re : ℂ)) := by
    dsimp [P_fn]
    rw [rectIntegral_sum (Finset.range M)
          (fun m z => mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹ +
            starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
              (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹)
          hEC_pole, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have ha := hα_lt m hm
    have hb := hβ_lt m hm
    have hbp := beta_zero_pos hv0 hve m
    have ha_b := abs_lt.mp ha
    have hEC1 : RectEdgeCont (fun z => mlRes v n (z_zero hv0 hve m) * (z - z_zero hv0 hve m)⁻¹) L Y :=
      rectEdgeCont_const_mul (hedge_of_cont (fun z => (z - z_zero hv0 hve m)⁻¹) (fun z hz hns =>
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ((hgood z hz hns).2.2 m hm).1)))
    have hEC2 : RectEdgeCont (fun z => starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) *
        (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹) L Y :=
      rectEdgeCont_const_mul (hedge_of_cont (fun z => (z - starRingEnd ℂ (z_zero hv0 hve m))⁻¹) (fun z hz hns =>
        (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr ((hgood z hz hns).2.2 m hm).2)))
    rw [rectIntegral_add hEC1 hEC2,
        rectIntegral_const_mul, rectIntegral_const_mul,
        rectIntegral_inv_sub (by simpa [z_zero, z_of, alpha_zero] using ha_b.1)
          (by simpa [z_zero, z_of, alpha_zero] using ha_b.2)
          (by simp [z_zero, z_of]; linarith) (by simp [z_zero, z_of]; linarith),
        rectIntegral_inv_sub (by simpa [z_zero, z_of, alpha_zero] using ha_b.1)
          (by simpa [z_zero, z_of, alpha_zero] using ha_b.2)
          (by simp [z_zero, z_of]; linarith) (by simp [z_zero, z_of]; linarith)]
    have hadd_conj : mlRes v n (z_zero hv0 hve m) + starRingEnd ℂ (mlRes v n (z_zero hv0 hve m)) =
        2 * ((mlRes v n (z_zero hv0 hve m)).re : ℂ) := by
      rw [Complex.add_conj]; push_cast; rfl
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hadd_conj
  -- Combine!
  have hexp : rectIntegral H L Y =
      rectIntegral (mlIntegrand v n) L Y + rectIntegral S0_fn L Y - rectIntegral P_fn L Y := by
    dsimp [H]
    rw [rectIntegral_sub (rectEdgeCont_add hEC_ml hEC_S0) hEC_P, rectIntegral_add hEC_ml hEC_S0]
  rw [hH_rect_zero, hrect_S0, hrect_P] at hexp
  dsimp [Y] at hexp ⊢
  linear_combination hexp

private lemma mittagleffler_partial_bound {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1)
    {n : ℕ} (hn : 1 ≤ n) {M : ℕ} (hM : 1 ≤ M) :
    |(Q n).eval v + 2 * ∑ m ∈ Finset.range M, (mlRes v n (z_zero hv0 hve m)).re| ≤
      4 * (1 + 1 / (v * (2 * Real.pi))) / (2 * (M : ℝ) * Real.pi) ^ n := by
  set Y : ℝ := 2 * (M : ℝ) * Real.pi
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hY_pos : 0 < Y := by dsimp [Y]; positivity
  have hY_ge : 2 * Real.pi ≤ Y := by dsimp [Y]; nlinarith [Real.pi_pos]
  let L0 : ℝ := (∑ m ∈ Finset.range M, |alpha_zero hv0 hve m|) + 2
  have hL0_pos : 0 < L0 := by
    have : 0 ≤ ∑ m ∈ Finset.range M, |alpha_zero hv0 hve m| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [L0]; linarith
  -- Now bound `‖rectIntegral (mlIntegrand v n) L Y‖` as `L → ∞`!
  -- Horizontal edges: each `≤ 4 * (1 + 1 / (v * 2π)) * π / Y^n`
  have hhoriz_bd : ∀ (L : ℝ), 0 ≤ L → ∀ (s : ℝ), (s = 1 ∨ s = -1) →
      ‖∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I)‖ ≤
        4 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) := by
    intro L hL s hs
    have hpw : ∀ x ∈ Set.Ioc (-L) L,
        ‖mlIntegrand v n ((x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I)‖ ≤
          (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * (x ^ 2 + Y ^ 2)⁻¹ := by
      intro x _
      set z : ℂ := (x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I
      have hnz_sq : ‖z‖ ^ 2 = x ^ 2 + Y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
        rcases hs with rfl | rfl <;> ring
      have hnz_geY : Y ≤ ‖z‖ := by
        have : Y ^ 2 ≤ ‖z‖ ^ 2 := by rw [hnz_sq]; nlinarith [sq_nonneg x]
        nlinarith [norm_nonneg z]
      have hnz_pos : 0 < ‖z‖ := lt_of_lt_of_le hY_pos hnz_geY
      have hD_ge := norm_denom_horiz_ge hv0 hve hM x s hs
      have hnum_le : ‖(v : ℂ) * z - 1‖ ≤ v * ‖z‖ + 1 := by
        have := norm_sub_le ((v : ℂ) * z) (1 : ℂ)
        rw [norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0)] at this
        exact this
      have hratio_num : (v * ‖z‖ + 1) / (v * ‖z‖) ≤ 1 + 1 / (v * (2 * Real.pi)) := by
        rw [add_div, div_self (by positivity)]
        have : 1 / (v * ‖z‖) ≤ 1 / (v * (2 * Real.pi)) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith
      have hpow_ge : (x ^ 2 + Y ^ 2) * Y ^ (n - 1) ≤ ‖z‖ ^ (n + 1) := by
        have h1 : ‖z‖ ^ (n + 1) = ‖z‖ ^ 2 * ‖z‖ ^ (n - 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h1, hnz_sq]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hY_pos) hnz_geY (n - 1)) (by positivity)
      dsimp [mlIntegrand]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
      have h1 : ‖(v : ℂ) * z - 1‖ /
          (v * ‖z‖ * ‖1 + (v : ℂ) * z * Complex.exp z‖ * ‖z‖ ^ (n + 1)) ≤
          (v * ‖z‖ + 1) / (v * ‖z‖ * (1 / 4) * ((x ^ 2 + Y ^ 2) * Y ^ (n - 1))) := by
        apply div_le_div₀ (by positivity) hnum_le (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD_ge (by positivity)) hpow_ge
          (by positivity) (by positivity)
      have h2 : (v * ‖z‖ + 1) / (v * ‖z‖ * (1 / 4) * ((x ^ 2 + Y ^ 2) * Y ^ (n - 1))) =
          (4 * ((v * ‖z‖ + 1) / (v * ‖z‖)) / Y ^ (n - 1)) * (x ^ 2 + Y ^ 2)⁻¹ := by
        have hvz : v * ‖z‖ ≠ 0 := by positivity
        have hxy : x ^ 2 + Y ^ 2 ≠ 0 := by positivity
        have hYn : Y ^ (n - 1) ≠ 0 := by positivity
        field_simp
      rw [h2] at h1
      have h3 : (4 * ((v * ‖z‖ + 1) / (v * ‖z‖)) / Y ^ (n - 1)) * (x ^ 2 + Y ^ 2)⁻¹ ≤
          (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * (x ^ 2 + Y ^ 2)⁻¹ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith
      exact le_trans h1 h3
    have hint_rhs : IntervalIntegrable
        (fun x : ℝ => (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * (x ^ 2 + Y ^ 2)⁻¹)
        volume (-L) L := by
      apply ContinuousOn.intervalIntegrable
      intro x _
      have hden : x ^ 2 + Y ^ 2 ≠ 0 := by positivity
      exact (continuousAt_const.mul (((continuousAt_id.pow 2).add continuousAt_const).inv₀ hden)).continuousWithinAt
    have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -L ≤ L)
      (ae_of_all _ hpw) hint_rhs
    rw [intervalIntegral.integral_const_mul] at hnorm_le
    have hI := integral_inv_sq_add_sq_le hL hY_pos
    have hcomb : (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * (Real.pi / Y) =
        4 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) := by
      have hYn : Y ^ n = Y ^ (n - 1) * Y := by conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      rw [hYn]; field_simp
    calc ‖∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + ((s * Y : ℝ) : ℂ) * Complex.I)‖
        ≤ (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * ∫ x : ℝ in (-L)..L, (x ^ 2 + Y ^ 2)⁻¹ := hnorm_le
      _ ≤ (4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ (n - 1)) * (Real.pi / Y) :=
          mul_le_mul_of_nonneg_left hI (by positivity)
      _ = 4 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) := hcomb
  -- Show `|(Q n).eval v + 2 * ∑_{m<M} Re(res m)| ≤ 4*(1 + 1/(v*2π))/Y^n + ε` for every `ε > 0`!
  apply le_of_forall_pos_le_add
  intro ε hε
  -- Choose `L` huge enough that both vertical edge integrals are `< π * ε`
  let L : ℝ := max (max (L0 + 1) (max (2 / v + 2) (4 * v * (Y + 1) + 4)))
    (max (8 * Y * (1 + 1 / v) / (Real.pi * ε) + 2) (4 * Y * (1 + 1 / v) / (Real.pi * ε) + 2))
  have hL_gt0 : L0 < L := by
    have : L0 + 1 ≤ L := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  have hL_pos : 0 < L := lt_trans hL0_pos hL_gt0
  have hL_ge2 : 2 ≤ L := by
    have : 2 / v + 2 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    linarith [show 0 < 2 / v by positivity]
  have hLv : 2 ≤ v * L := by
    have : 2 / v + 2 ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have h1 : 2 / v < L := by linarith
    exact le_of_lt ((div_lt_iff₀ hv0).mp h1 |> fun h => by linarith)
  -- Right vertical edge (`x = L`): `‖1 + v*z*exp z‖ ≥ v*L*exp L - 1 ≥ (v*L/2)*exp L ≥ L`, `‖mlIntegrand‖ ≤ (1 + 1/v) / L`
  have hright_bd : ‖∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.pi * ε := by
    have hpw : ∀ y ∈ Set.uIoc (-Y) Y,
        ‖mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (2 * (1 + 1 / v)) / L := by
      intro y _
      set z : ℂ := (L : ℂ) + (y : ℂ) * Complex.I
      have hnz_ge : L ≤ ‖z‖ := by
        have := Complex.re_le_norm z; simpa [z] using this
      have hnz_ge1 : 1 ≤ ‖z‖ := by linarith
      have hexp_norm : ‖Complex.exp z‖ = Real.exp L := by simp [z, Complex.norm_exp]
      have hD_ge : L / 2 ≤ ‖1 + (v : ℂ) * z * Complex.exp z‖ := by
        have htri := norm_sub_norm_le ((v : ℂ) * z * Complex.exp z) (-1 : ℂ)
        have hrew : (v : ℂ) * z * Complex.exp z - (-1 : ℂ) = 1 + (v : ℂ) * z * Complex.exp z := by ring
        rw [hrew, norm_neg, norm_one, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hv0), hexp_norm] at htri
        have hexp_geL : L ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
        have hprod : 2 * L ≤ v * ‖z‖ * Real.exp L := by
          have h1 : 2 ≤ v * ‖z‖ := by nlinarith
          nlinarith
        linarith
      have hnum_le : ‖(v : ℂ) * z - 1‖ ≤ v * ‖z‖ + 1 := by
        have := norm_sub_le ((v : ℂ) * z) (1 : ℂ)
        rw [norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0)] at this
        exact this
      have hratio : (v * ‖z‖ + 1) / (v * ‖z‖) ≤ 1 + 1 / v := by
        rw [add_div, div_self (by positivity)]
        have : 1 / (v * ‖z‖) ≤ 1 / v := by
          rw [div_le_div_iff₀ (by positivity) hv0]; nlinarith
        linarith
      have hpow_ge1 : 1 ≤ ‖z‖ ^ (n + 1) := one_le_pow₀ hnz_ge1
      dsimp [mlIntegrand]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
      have h1 : ‖(v : ℂ) * z - 1‖ /
          (v * ‖z‖ * ‖1 + (v : ℂ) * z * Complex.exp z‖ * ‖z‖ ^ (n + 1)) ≤
          (v * ‖z‖ + 1) / (v * ‖z‖ * (L / 2) * 1) := by
        apply div_le_div₀ (by positivity) hnum_le (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD_ge (by positivity)) hpow_ge1
          (by positivity) (by positivity)
      have h2 : (v * ‖z‖ + 1) / (v * ‖z‖ * (L / 2) * 1) =
          (2 * ((v * ‖z‖ + 1) / (v * ‖z‖))) / L := by
        have hvz : v * ‖z‖ ≠ 0 := by positivity
        have hLne : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos))
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (by
      intro y hy; exact hpw y hy)
    have hlen : |Y - -Y| = 2 * Y := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hnb
    have hL_big : 4 * Y * (1 + 1 / v) / (Real.pi * ε) < L := by
      have : 4 * Y * (1 + 1 / v) / (Real.pi * ε) + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hfin : 2 * (1 + 1 / v) / L * (2 * Y) ≤ Real.pi * ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
      have h1 := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp hL_big
      linarith
    linarith
  -- Left vertical edge (`x = -L`): `v * (L + Y) * exp(-L) ≤ 1/2`, so `‖1 + v*z*exp z‖ ≥ 1/2`, `‖mlIntegrand‖ ≤ 2*(1+1/v) / L^2`
  have hleft_bd : ‖∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I)‖ ≤
      Real.pi * ε := by
    have hL_vY : 4 * v * (Y + 1) + 4 ≤ L :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hpw : ∀ y ∈ Set.uIoc (-Y) Y,
        ‖mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I)‖ ≤ (2 * (1 + 1 / v)) / L := by
      intro y hy
      rw [Set.uIoc_of_le (by linarith : -Y ≤ Y)] at hy
      set z : ℂ := (-L : ℂ) + (y : ℂ) * Complex.I
      have hnz_ge : L ≤ ‖z‖ := by
        have := Complex.abs_re_le_norm z
        simpa [z, abs_of_pos hL_pos] using this
      have hnz_pos : 0 < ‖z‖ := lt_of_lt_of_le hL_pos hnz_ge
      have hnz_le : ‖z‖ ≤ L + Y := by
        have h1 := norm_add_le (-L : ℂ) ((y : ℂ) * Complex.I)
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hL_pos),
            norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h1
        have hy_abs : |y| ≤ Y := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
        linarith
      have hexp_norm : ‖Complex.exp z‖ = Real.exp (-L) := by simp [z, Complex.norm_exp]
      have hsmall : v * ‖z‖ * Real.exp (-L) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos L)]
        have hexp_sq : L ^ 2 / 2 ≤ Real.exp L := by
          have h3 := Real.sum_le_exp_of_nonneg (le_of_lt hL_pos) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
          norm_num at h3; nlinarith
        have hprod : 2 * v * (L + Y) ≤ L ^ 2 / 2 := by
          -- `L ≥ 4*v*(Y+1) + 4` → `L^2 ≥ 4*v*(Y+1)*L + 4*L ≥ 4*v*L + 4*v*Y` (since `L ≥ 1`)
          nlinarith
        nlinarith
      have hD_ge : 1 / 2 ≤ ‖1 + (v : ℂ) * z * Complex.exp z‖ := by
        have htri := norm_sub_norm_le (1 : ℂ) (-((v : ℂ) * z * Complex.exp z))
        have hrew : (1 : ℂ) - -((v : ℂ) * z * Complex.exp z) = 1 + (v : ℂ) * z * Complex.exp z := by ring
        rw [hrew, norm_one, norm_neg, norm_mul, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (le_of_lt hv0), hexp_norm] at htri
        linarith
      have hnum_le : ‖(v : ℂ) * z - 1‖ ≤ v * ‖z‖ + 1 := by
        have := norm_sub_le ((v : ℂ) * z) (1 : ℂ)
        rw [norm_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0)] at this
        exact this
      have hratio : (v * ‖z‖ + 1) / (v * ‖z‖) ≤ 1 + 1 / v := by
        rw [add_div, div_self (by positivity)]
        have : 1 / (v * ‖z‖) ≤ 1 / v := by
          rw [div_le_div_iff₀ (by positivity) hv0]; nlinarith
        linarith
      have hpow_geL : L ≤ ‖z‖ ^ (n + 1) := by
        have h1 : L ^ 1 ≤ L ^ (n + 1) := pow_le_pow_right₀ (by linarith) (by omega)
        have h2 : L ^ (n + 1) ≤ ‖z‖ ^ (n + 1) := pow_le_pow_left₀ (le_of_lt hL_pos) hnz_ge (n + 1)
        linarith [pow_one L]
      dsimp [mlIntegrand]
      rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
      have h1 : ‖(v : ℂ) * z - 1‖ /
          (v * ‖z‖ * ‖1 + (v : ℂ) * z * Complex.exp z‖ * ‖z‖ ^ (n + 1)) ≤
          (v * ‖z‖ + 1) / (v * ‖z‖ * (1 / 2) * L) := by
        apply div_le_div₀ (by positivity) hnum_le (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hD_ge (by positivity)) hpow_geL
          (by positivity) (by positivity)
      have h2 : (v * ‖z‖ + 1) / (v * ‖z‖ * (1 / 2) * L) =
          (2 * ((v * ‖z‖ + 1) / (v * ‖z‖))) / L := by
        have hvz : v * ‖z‖ ≠ 0 := by positivity
        have hLne : L ≠ 0 := ne_of_gt hL_pos
        field_simp
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right (by linarith) (le_of_lt hL_pos))
    have hnb := intervalIntegral.norm_integral_le_of_norm_le_const (by
      intro y hy; exact hpw y hy)
    have hlen : |Y - -Y| = 2 * Y := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hnb
    have hL_big : 4 * Y * (1 + 1 / v) / (Real.pi * ε) < L := by
      have : 4 * Y * (1 + 1 / v) / (Real.pi * ε) + 2 ≤ L :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have hfin : 2 * (1 + 1 / v) / L * (2 * Y) ≤ Real.pi * ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
      have h1 := (div_lt_iff₀ (mul_pos Real.pi_pos hε)).mp hL_big
      linarith
    linarith
  -- Combine all 4 edges with `mittagleffler_rect_eq hv0 hve hn hM hL_gt0`!
  have hnorm_rect : ‖rectIntegral (mlIntegrand v n) L Y‖ ≤
      8 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) + 2 * (Real.pi * ε) := by
    unfold rectIntegral
    have h1 := hhoriz_bd L (le_of_lt hL_pos) (-1) (Or.inr rfl)
    have h2 := hhoriz_bd L (le_of_lt hL_pos) 1 (Or.inl rfl)
    have h1_rew : (fun x : ℝ => mlIntegrand v n ((x : ℂ) + ((-1 * Y : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ => mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I) := by
      ext x; congr 2; push_cast; ring
    have h2_rew : (fun x : ℝ => mlIntegrand v n ((x : ℂ) + ((1 * Y : ℝ) : ℂ) * Complex.I)) =
        fun x : ℝ => mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I) := by
      ext x; congr 2; push_cast; ring
    rw [h1_rew] at h1
    rw [h2_rew] at h2
    calc ‖(∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I)) -
          (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I)) +
          Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I))‖
        ≤ ‖(∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I)) +
            Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I))‖ :=
          norm_sub_le _ _
      _ ≤ (‖(∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I)) -
            (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I))‖ +
          ‖Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I))‖) +
          ‖Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I))‖ := by
          linarith [norm_add_le
            ((∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I)) -
             (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I)))
            (Complex.I * (∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I)))]
      _ ≤ (‖∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I)‖ +
          ‖∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I)‖) +
          ‖∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((L : ℂ) + (y : ℂ) * Complex.I)‖ +
          ‖∫ y : ℝ in (-Y)..Y, mlIntegrand v n ((-L : ℂ) + (y : ℂ) * Complex.I)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_I, one_mul]
          linarith [norm_sub_le
            (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (-Y : ℂ) * Complex.I))
            (∫ x : ℝ in (-L)..L, mlIntegrand v n ((x : ℂ) + (Y : ℂ) * Complex.I))]
      _ ≤ 8 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) + 2 * (Real.pi * ε) := by
          linarith
  have hnorm_lhs : ‖2 * (Real.pi : ℂ) * Complex.I *
      ((((Q n).eval v : ℝ) : ℂ) + 2 * ∑ m ∈ Finset.range M, ((mlRes v n (z_zero hv0 hve m)).re : ℂ))‖ =
      (2 * Real.pi) * |(Q n).eval v + 2 * ∑ m ∈ Finset.range M, (mlRes v n (z_zero hv0 hve m)).re| := by
    have hcast : ((((Q n).eval v : ℝ) : ℂ) + 2 * ∑ m ∈ Finset.range M, ((mlRes v n (z_zero hv0 hve m)).re : ℂ)) =
        (((Q n).eval v + 2 * ∑ m ∈ Finset.range M, (mlRes v n (z_zero hv0 hve m)).re : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg (le_of_lt Real.pi_pos), Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  rw [← mittagleffler_rect_eq hv0 hve hn hM hL_gt0, hnorm_lhs] at hnorm_rect
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hdiv := (le_div_iff₀' h2pi_pos).mpr hnorm_rect
  have hsimp : (8 * (1 + 1 / (v * (2 * Real.pi))) * (Real.pi / Y ^ n) + 2 * (Real.pi * ε)) /
      (2 * Real.pi) = 4 * (1 + 1 / (v * (2 * Real.pi))) / Y ^ n + ε := by
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    have hYn_ne : Y ^ n ≠ 0 := ne_of_gt (pow_pos hY_pos n)
    field_simp; ring
  linarith

/-- **Lemma 2.2**: Exact Mittag-Leffler expansion for `v ∈ (0, e)` and `n ≥ 1`. -/
theorem mittagleffler_Q {v : ℝ} (hv0 : 0 < v) (hve : v < Real.exp 1) {n : ℕ} (hn : 1 ≤ n) :
    Summable (fun m : ℕ => ‖mlRes v n (z_zero hv0 hve m)‖) ∧
    (Q n).eval v = -2 * ∑' m : ℕ, (mlRes v n (z_zero hv0 hve m)).re := by
  have hsumm : Summable (fun m : ℕ => ‖mlRes v n (z_zero hv0 hve m)‖) :=
    mittagleffler_summable hv0 hve hn
  -- Step 3: Take `M → ∞` using `Summable` of `Re(mlRes m)`!
  have hsumm_re : Summable (fun m : ℕ => (mlRes v n (z_zero hv0 hve m)).re) :=
    Summable.of_norm_bounded (g := fun m => ‖mlRes v n (z_zero hv0 hve m)‖) hsumm
      (fun m => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
  refine ⟨hsumm, ?_⟩
  have htend1 : Tendsto (fun M : ℕ => (Q n).eval v + 2 * ∑ m ∈ Finset.range M,
      (mlRes v n (z_zero hv0 hve m)).re) atTop
      (𝓝 ((Q n).eval v + 2 * ∑' m : ℕ, (mlRes v n (z_zero hv0 hve m)).re)) :=
    tendsto_const_nhds.add (hsumm_re.hasSum.tendsto_sum_nat.const_mul 2)
  have htend0 : Tendsto (fun M : ℕ => (Q n).eval v + 2 * ∑ m ∈ Finset.range M,
      (mlRes v n (z_zero hv0 hve m)).re) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let C : ℝ := 4 * (1 + 1 / (v * (2 * Real.pi)))
    have hC_pos : 0 < C := by positivity
    refine ⟨max 1 (Nat.ceil (C / (2 * Real.pi * ε)) + 1), fun M hM => ?_⟩
    have hM1 : 1 ≤ M := le_trans (le_max_left _ _) hM
    have hM_big : C / (2 * Real.pi * ε) < (M : ℝ) := by
      have h1 : Nat.ceil (C / (2 * Real.pi * ε)) + 1 ≤ M := le_trans (le_max_right _ _) hM
      have h2 : C / (2 * Real.pi * ε) ≤ (Nat.ceil (C / (2 * Real.pi * ε)) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (C / (2 * Real.pi * ε)) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    rw [Real.dist_eq, sub_zero]
    calc |(Q n).eval v + 2 * ∑ m ∈ Finset.range M, (mlRes v n (z_zero hv0 hve m)).re|
        ≤ C / (2 * (M : ℝ) * Real.pi) ^ n := mittagleffler_partial_bound hv0 hve hn hM1
      _ ≤ C / (2 * (M : ℝ) * Real.pi) := by
          apply div_le_div_of_nonneg_left (le_of_lt hC_pos) (by positivity)
          have hge1 : 1 ≤ 2 * (M : ℝ) * Real.pi := by
            have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
            nlinarith [Real.pi_gt_three]
          simpa using pow_le_pow_right₀ hge1 hn
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ (by positivity)).mp hM_big
          linarith
  have heq0 := tendsto_nhds_unique htend1 htend0
  linarith

/-! ### Section 4: Lemmas 4.1 - 4.3 (Phase Points, Stitch, Tail, Amplitude & `part234_main`) -/

/-- For every `β ∈ (0, π)`, `0 < f_strip β < exp 1`. -/
lemma f_strip_lt_exp_one {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    f_strip β < Real.exp 1 := by
  have hsin : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hsb : Real.sin β / β < 1 := (div_lt_one h0).mpr (Real.sin_lt h0)
  by_cases hhalf : β ≤ Real.pi / 2
  · have ha := (alpha_of_bounds_first_quad h0 hhalf).1
    have hexp : Real.exp (β * Real.cos β / Real.sin β) < Real.exp 1 := by
      apply Real.exp_lt_exp.mpr
      unfold alpha_of at ha
      linarith
    unfold f_strip
    have hnn : 0 ≤ Real.sin β / β := by positivity
    nlinarith [Real.exp_pos 1]
  · push Not at hhalf
    have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hhalf (by linarith [Real.pi_pos])
    have hexp : Real.exp (β * Real.cos β / Real.sin β) < 1 := by
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h0 hcos_neg) hsin
    unfold f_strip
    have h1 : Real.sin β / β * Real.exp (β * Real.cos β / Real.sin β) < 1 := by
      have hpos : 0 < Real.sin β / β := div_pos hsin h0
      nlinarith
    linarith [Real.exp_one_gt_two]

/-- Phase angle `ψ(β) = arg((1 + z_of β) / (1 - f_strip β * z_of β))` for `β ∈ (0, π)`. -/
noncomputable def psi_of (β : ℝ) : ℝ :=
  Complex.arg ((1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β))

/-- Total phase `Φ_n(β) = (n + 1) * (π - β) + ψ(β)`. -/
noncomputable def Phi_of (n : ℕ) (β : ℝ) : ℝ :=
  ((n : ℝ) + 1) * (Real.pi - β) + psi_of β

/-- Leading-mode amplitude `A_n(β) = 2 * ‖1 - v * z_0‖ / (v * ‖1 + z_0‖ * ‖z_0‖^(n + 1))`. -/
noncomputable def A_of (n : ℕ) (β : ℝ) : ℝ :=
  2 * ‖1 - (f_strip β : ℂ) * z_of β‖ /
    (f_strip β * ‖1 + z_of β‖ * ‖z_of β‖ ^ (n + 1))

lemma beta_zero_eq_self {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    beta_zero (f_strip_pos h0 (Real.sin_pos_of_pos_of_lt_pi h0 hpi)) (f_strip_lt_exp_one h0 hpi) 0 = β :=
  (beta_zero_unique _ _ 0 (by simp [h0, hpi]) rfl).symm

lemma z_zero_eq_z_of {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    z_zero (f_strip_pos h0 (Real.sin_pos_of_pos_of_lt_pi h0 hpi)) (f_strip_lt_exp_one h0 hpi) 0 = z_of β := by
  unfold z_zero
  rw [beta_zero_eq_self h0 hpi]

/-- For every `β ∈ (0, π)`, `Im((1 + z_of β) / (1 - v * z_of β)) > 0`, hence `0 < psi_of β < π`. -/
lemma im_phase_quot_pos {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    0 < ((1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β)).im := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hv0 := f_strip_pos h0 hsin
  have hve := f_strip_lt_exp_one h0 hpi
  have hden_ne : 1 - (f_strip β : ℂ) * z_of β ≠ 0 := by
    have hge := norm_one_sub_v_z0_ge hv0 hve
    rw [z_zero_eq_z_of h0 hpi] at hge
    intro h0'; rw [h0', norm_zero] at hge; linarith
  rw [Complex.div_im]
  have hnsq : 0 < Complex.normSq (1 - (f_strip β : ℂ) * z_of β) :=
    Complex.normSq_pos.mpr hden_ne
  have hnum : (1 + z_of β).im * (1 - (f_strip β : ℂ) * z_of β).re -
      (1 + z_of β).re * (1 - (f_strip β : ℂ) * z_of β).im = (1 + f_strip β) * β := by
    simp only [z_of, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  rw [← sub_div, hnum]
  positivity

lemma psi_of_bounds {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    0 < psi_of β ∧ psi_of β < Real.pi := by
  have him := im_phase_quot_pos h0 hpi
  set c := (1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β)
  have hc_ne : c ≠ 0 := by intro h0'; rw [h0', Complex.zero_im] at him; linarith
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
  have harg_eq : Complex.arg c = Real.arccos (c.re / ‖c‖) := Complex.arg_of_im_pos him
  have hre_lt : |c.re| < ‖c‖ := by
    have hsq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have h1 : c.re ^ 2 < ‖c‖ ^ 2 := by nlinarith
    have h2 : |c.re| ^ 2 < ‖c‖ ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg c.re]
  have hdiv_lt1 : c.re / ‖c‖ < 1 := (div_lt_one hnorm_pos).mpr (lt_of_le_of_lt (le_abs_self _) hre_lt)
  have hdiv_gt : -1 < c.re / ‖c‖ := by
    rw [lt_div_iff₀ hnorm_pos]
    have := (abs_lt.mp hre_lt).1
    linarith
  unfold psi_of
  rw [harg_eq]
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (le_of_lt hdiv_gt) hdiv_lt1 le_rfl
  · rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl hdiv_gt (le_of_lt hdiv_lt1)

/-- For `β ∈ (2π/3, π)`, `Re((1 + z_of β) / (1 - v * z_of β)) > 0`, hence `psi_of β < π / 2`. -/
lemma psi_of_lt_pi_div_two {β : ℝ} (hlo : 2 * Real.pi / 3 < β) (hpi : β < Real.pi) :
    psi_of β < Real.pi / 2 := by
  have h0 : 0 < β := by linarith [Real.pi_pos]
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hv0 := f_strip_pos h0 hsin
  have hve := f_strip_lt_exp_one h0 hpi
  have him := im_phase_quot_pos h0 hpi
  have hden_ne : 1 - (f_strip β : ℂ) * z_of β ≠ 0 := by
    have hge := norm_one_sub_v_z0_ge hv0 hve
    rw [z_zero_eq_z_of h0 hpi] at hge
    intro h0'; rw [h0', norm_zero] at hge; linarith
  -- Show `Re((1 + z_of β) / (1 - v * z_of β)) > 0`
  have hre_pos : 0 < ((1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β)).re := by
    rw [Complex.div_re]
    have hnsq : 0 < Complex.normSq (1 - (f_strip β : ℂ) * z_of β) :=
      Complex.normSq_pos.mpr hden_ne
    have hnum : (1 + z_of β).re * (1 - (f_strip β : ℂ) * z_of β).re +
        (1 + z_of β).im * (1 - (f_strip β : ℂ) * z_of β).im =
        (1 - f_strip β) * alpha_of β + (1 - f_strip β * ‖z_of β‖ ^ 2) := by
      have hsq : ‖z_of β‖ ^ 2 = alpha_of β ^ 2 + β ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [z_of, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one,
          sub_zero, add_zero, zero_add]
        ring
      rw [hsq]
      simp only [z_of, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
      ring
    rw [← add_div, hnum]
    apply div_pos _ hnsq
    -- `t = -cos β > 1/2` since `β ∈ (2π/3, π)`
    have ht_gt : 1 / 2 < -Real.cos β := by
      have hcos_lt : Real.cos β < Real.cos (2 * Real.pi / 3) :=
        Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith, le_of_lt hpi⟩ hlo
      have hc23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      linarith
    have ha_pos : 0 < alpha_of β := by
      unfold alpha_of
      have heq : -(β * Real.cos β / Real.sin β) = β * (-Real.cos β) / Real.sin β := by ring
      rw [heq]; positivity
    -- `v < 1` since `β > π/2`
    have hv_lt1 : f_strip β < 1 := by
      unfold f_strip
      have h1 : Real.sin β / β < 1 := (div_lt_one h0).mpr (Real.sin_lt h0)
      have h2 : Real.exp (β * Real.cos β / Real.sin β) < 1 := by
        rw [Real.exp_lt_one_iff]
        unfold alpha_of at ha_pos; linarith
      have hnn : 0 ≤ Real.sin β / β := by positivity
      nlinarith
    -- `v * ‖z_of β‖^2 = ‖z_of β‖ * exp(-alpha_of β) < (β / sin β) / (2 * alpha_of β) = 1 / (2 * (-cos β)) < 1`
    have hvr2_lt1 : f_strip β * ‖z_of β‖ ^ 2 < 1 := by
      have hv_r := norm_z_of_mul_exp_alpha h0 hsin
      have hrew : f_strip β * ‖z_of β‖ ^ 2 = ‖z_of β‖ * Real.exp (-alpha_of β) := by
        rw [Real.exp_neg]
        have hf_ne : f_strip β ≠ 0 := ne_of_gt hv0
        have he_ne : Real.exp (alpha_of β) ≠ 0 := ne_of_gt (Real.exp_pos _)
        have h1 : f_strip β * ‖z_of β‖ * Real.exp (alpha_of β) = 1 := by
          calc f_strip β * ‖z_of β‖ * Real.exp (alpha_of β)
              = f_strip β * (‖z_of β‖ * Real.exp (alpha_of β)) := by ring
            _ = f_strip β * (1 / f_strip β) := by rw [hv_r]
            _ = 1 := by field_simp
        field_simp
        calc f_strip β * ‖z_of β‖ ^ 2 * Real.exp (alpha_of β)
            = (f_strip β * ‖z_of β‖ * Real.exp (alpha_of β)) * ‖z_of β‖ := by ring
          _ = 1 * ‖z_of β‖ := by rw [h1]
          _ = ‖z_of β‖ := one_mul _
      rw [hrew, norm_z_of h0 hsin, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      have hexp_gt : 2 * alpha_of β < Real.exp (alpha_of β) := by
        have h3 := Real.sum_le_exp_of_nonneg (le_of_lt ha_pos) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
        norm_num at h3
        nlinarith [sq_nonneg (alpha_of β - 1)]
      have hcomp : β / Real.sin β < 2 * alpha_of β := by
        unfold alpha_of
        rw [div_lt_iff₀ hsin]
        have h1 : 2 * -(β * Real.cos β / Real.sin β) * Real.sin β = 2 * β * (-Real.cos β) := by
          have hs_ne : Real.sin β ≠ 0 := ne_of_gt hsin
          field_simp
        rw [h1]
        nlinarith
      linarith
    nlinarith
  set c := (1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β)
  have hnorm_pos : 0 < ‖c‖ := norm_pos_iff.mpr (by intro h0'; rw [h0', Complex.zero_im] at him; linarith)
  have hdiv_le1 : c.re / ‖c‖ ≤ 1 := (div_le_one hnorm_pos).mpr (Complex.re_le_norm c)
  unfold psi_of
  rw [Complex.arg_of_im_pos him, ← Real.arccos_zero]
  exact Real.arccos_lt_arccos (by linarith) (div_pos hre_pos hnorm_pos) hdiv_le1

lemma continuousOn_Phi_of (n : ℕ) : ContinuousOn (Phi_of n) (Set.Ioo (0 : ℝ) Real.pi) := by
  intro β hβ
  have hsin : Real.sin β ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
  have hf_cont : ContinuousAt f_strip β := (hasDerivAt_f_strip (ne_of_gt hβ.1) hsin).continuousAt
  have hz_cont : ContinuousAt z_of β := by
    unfold z_of alpha_of
    refine ContinuousAt.add ?_ (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    exact Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.mul Real.continuous_cos.continuousAt).div Real.continuous_sin.continuousAt hsin).neg)
  have hden_ne : 1 - (f_strip β : ℂ) * z_of β ≠ 0 := by
    have hv0 := f_strip_pos hβ.1 (Real.sin_pos_of_pos_of_lt_pi hβ.1 hβ.2)
    have hve := f_strip_lt_exp_one hβ.1 hβ.2
    have hge := norm_one_sub_v_z0_ge hv0 hve
    rw [z_zero_eq_z_of hβ.1 hβ.2] at hge
    intro h0'; rw [h0', norm_zero] at hge; linarith
  have hc_cont : ContinuousAt (fun t => (1 + z_of t) / (1 - (f_strip t : ℂ) * z_of t)) β :=
    (continuousAt_const.add hz_cont).div
      (continuousAt_const.sub ((Complex.continuous_ofReal.continuousAt.comp hf_cont).mul hz_cont))
      hden_ne
  have hslit : (1 + z_of β) / (1 - (f_strip β : ℂ) * z_of β) ∈ Complex.slitPlane :=
    Or.inr (ne_of_gt (im_phase_quot_pos hβ.1 hβ.2))
  have hpsi_cont : ContinuousAt psi_of β :=
    ContinuousAt.comp (g := Complex.arg) (f := fun t => (1 + z_of t) / (1 - (f_strip t : ℂ) * z_of t))
      (Complex.continuousAt_arg hslit) hc_cont
  unfold Phi_of
  exact ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).add hpsi_cont).continuousWithinAt

/-- Exact phase identity for the leading term of `mittagleffler_Q`:
`-2 * (mlRes (f_strip β) n (z_of β)).re = -A_of n β * cos (Phi_of n β)`. -/
lemma leading_term_phase (n : ℕ) {β : ℝ} (h0 : 0 < β) (hpi : β < Real.pi) :
    -2 * (mlRes (f_strip β) n (z_of β)).re = -A_of n β * Real.cos (Phi_of n β) := by
  have hsin := Real.sin_pos_of_pos_of_lt_pi h0 hpi
  have hv0 := f_strip_pos h0 hsin
  have hve := f_strip_lt_exp_one h0 hpi
  set v := f_strip β
  set z0 := z_of β
  set c := (1 + z0) / (1 - (v : ℂ) * z0)
  have h1z_ne : 1 + z0 ≠ 0 := by
    dsimp [z0]; rw [← z_zero_eq_z_of h0 hpi]; exact one_add_z_zero_ne_zero hv0 hve 0
  have h1mv_ne : 1 - (v : ℂ) * z0 ≠ 0 := by
    have hge := norm_one_sub_v_z0_ge hv0 hve
    rw [z_zero_eq_z_of h0 hpi] at hge
    intro h0'; rw [h0', norm_zero] at hge; linarith
  have hc_ne : c ≠ 0 := div_ne_zero h1z_ne h1mv_ne
  have hz0_polar : z0 = ((‖z0‖ : ℝ) : ℂ) * Complex.exp (((Real.pi - β : ℝ) : ℂ) * Complex.I) := by
    rw [norm_z_of h0 hsin]; exact z_of_polar (ne_of_gt hsin)
  have hz0_pow : z0 ^ (n + 1) =
      ((‖z0‖ ^ (n + 1) : ℝ) : ℂ) *
        Complex.exp ((((n : ℝ) + 1) * (Real.pi - β) : ℝ) * Complex.I) := by
    conv_lhs => rw [hz0_polar]
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2; ring
  have hc_polar : (‖c‖ : ℂ) * Complex.exp ((psi_of β : ℂ) * Complex.I) = c :=
    Complex.norm_mul_exp_arg_mul_I c
  have hnorm_c : ‖c‖ = ‖1 + z0‖ / ‖1 - (v : ℂ) * z0‖ := by dsimp [c]; rw [norm_div]
  have hml_eq : mlRes v n z0 =
      ((A_of n β / 2 : ℝ) : ℂ) * Complex.exp ((-(Phi_of n β : ℝ) : ℂ) * Complex.I) := by
    have hinv_c : (1 - (v : ℂ) * z0) / (1 + z0) =
        ((‖1 - (v : ℂ) * z0‖ / ‖1 + z0‖ : ℝ) : ℂ) * Complex.exp ((-(psi_of β : ℝ) : ℂ) * Complex.I) := by
      have h1 : (1 - (v : ℂ) * z0) / (1 + z0) = c⁻¹ := by dsimp [c]; rw [inv_div]
      rw [h1, ← hc_polar, mul_inv, hnorm_c]
      have h1z_pos : (‖1 + z0‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h1z_ne)
      have h1mv_pos : (‖1 - (v : ℂ) * z0‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h1mv_ne)
      push_cast
      rw [show (-(psi_of β : ℝ) : ℂ) * Complex.I = -((psi_of β : ℂ) * Complex.I) by ring,
          Complex.exp_neg]
      field_simp
    have hml_rew : mlRes v n z0 =
        ((1 - (v : ℂ) * z0) / (1 + z0)) / ((v : ℂ) * z0 ^ (n + 1)) := by
      dsimp [mlRes]; rw [div_div]; congr 1; ring
    rw [hml_rew, hinv_c, hz0_pow]
    have hexp_comb :
        Complex.exp ((-(psi_of β : ℝ) : ℂ) * Complex.I) /
          Complex.exp ((((n : ℝ) + 1) * (Real.pi - β) : ℝ) * Complex.I) =
        Complex.exp ((-(Phi_of n β : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1; unfold Phi_of; push_cast; ring
    have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hv0)
    have hrnC : ((‖z0‖ ^ (n + 1) : ℝ) : ℂ) ≠ 0 := by
      have : 0 < ‖z0‖ := lt_trans zero_lt_one (norm_z_of_gt_one h0 hsin)
      exact_mod_cast (ne_of_gt (pow_pos this (n + 1)))
    have h1zC : (‖1 + z0‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h1z_ne)
    calc ((‖1 - (v : ℂ) * z0‖ / ‖1 + z0‖ : ℝ) : ℂ) * Complex.exp ((-(psi_of β : ℝ) : ℂ) * Complex.I) /
          ((v : ℂ) * (((‖z0‖ ^ (n + 1) : ℝ) : ℂ) *
            Complex.exp ((((n : ℝ) + 1) * (Real.pi - β) : ℝ) * Complex.I)))
        = (((‖1 - (v : ℂ) * z0‖ / ‖1 + z0‖ : ℝ) : ℂ) / ((v : ℂ) * ((‖z0‖ ^ (n + 1) : ℝ) : ℂ))) *
            (Complex.exp ((-(psi_of β : ℝ) : ℂ) * Complex.I) /
              Complex.exp ((((n : ℝ) + 1) * (Real.pi - β) : ℝ) * Complex.I)) := by ring
      _ = ((A_of n β / 2 : ℝ) : ℂ) * Complex.exp ((-(Phi_of n β : ℝ) : ℂ) * Complex.I) := by
            rw [hexp_comb]; congr 1
            unfold A_of; dsimp [v, z0]; push_cast; field_simp
  rw [hml_eq]
  have hexp_re : (Complex.exp ((-(Phi_of n β : ℝ) : ℂ) * Complex.I)).re = Real.cos (Phi_of n β) := by
    rw [show (-(Phi_of n β : ℝ) : ℂ) * Complex.I = (((-Phi_of n β : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hexp_re, zero_mul, sub_zero]
  ring

/-- Existence of phase point `β_i ∈ (π - (i+1)*π/(n+1), π - i*π/(n+1))` with `Phi_of n β_i = (i+1)*π`. -/
lemma exists_phase_point {n i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ∃ β ∈ Set.Ioo (Real.pi - ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
        (Real.pi - (i : ℝ) * Real.pi / ((n : ℝ) + 1)),
      Phi_of n β = ((i : ℝ) + 1) * Real.pi := by
  let a : ℝ := Real.pi - ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1)
  let b : ℝ := Real.pi - (i : ℝ) * Real.pi / ((n : ℝ) + 1)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have ha_pos : 0 < a := by
    dsimp [a]; rw [sub_pos, div_lt_iff₀ hn1]
    have : (i : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (show i + 1 < n + 1 by omega)
    nlinarith [Real.pi_pos]
  have hb_lt_pi : b < Real.pi := by
    dsimp [b]; have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
    have : 0 < (i : ℝ) * Real.pi / ((n : ℝ) + 1) := by positivity
    linarith
  have hab : a < b := by
    dsimp [a, b]
    have : (i : ℝ) * Real.pi / ((n : ℝ) + 1) < ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) :=
      div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hn1
    linarith
  have hPhi_a : ((i : ℝ) + 1) * Real.pi < Phi_of n a := by
    unfold Phi_of
    have hsub : ((n : ℝ) + 1) * (Real.pi - a) = ((i : ℝ) + 1) * Real.pi := by
      dsimp [a]; field_simp; ring
    rw [hsub]
    linarith [(psi_of_bounds ha_pos (lt_trans hab hb_lt_pi)).1]
  have hPhi_b : Phi_of n b < ((i : ℝ) + 1) * Real.pi := by
    unfold Phi_of
    have hsub : ((n : ℝ) + 1) * (Real.pi - b) = (i : ℝ) * Real.pi := by
      dsimp [b]; field_simp; ring
    rw [hsub]
    linarith [(psi_of_bounds (lt_trans ha_pos hab) hb_lt_pi).2]
  have hcont : ContinuousOn (Phi_of n) (Set.Icc a b) :=
    (continuousOn_Phi_of n).mono (fun x hx => ⟨lt_of_lt_of_le ha_pos hx.1, lt_of_le_of_lt hx.2 hb_lt_pi⟩)
  obtain ⟨β, hβ_icc, hβ_eq⟩ := intermediate_value_Icc' (le_of_lt hab) hcont
    ⟨le_of_lt hPhi_b, le_of_lt hPhi_a⟩
  have hβ_gt : a < β := lt_of_le_of_ne hβ_icc.1 (fun h => by subst h; linarith)
  have hβ_lt : β < b := lt_of_le_of_ne hβ_icc.2 (fun h => by subst h; linarith)
  exact ⟨β, ⟨hβ_gt, hβ_lt⟩, hβ_eq⟩

/-- Elementary Stirling lower bound: `(n / e)^n ≤ n!` for all `n : ℕ`. -/
lemma pow_div_exp_le_factorial (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, pow_one, Nat.factorial_one]
      exact (div_le_one (Real.exp_pos 1)).mpr (le_of_lt (by linarith [Real.exp_one_gt_two]))
    | succ m =>
      set k := m + 1
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have hpow_le : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (k : ℝ))]
        have h2 := pow_le_pow_left₀ (by positivity) h1 k
        rw [← Real.exp_nat_mul] at h2
        have h3 : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
        rwa [h3] at h2
      have hstep : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [pow_succ, show (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k * (((k + 1 : ℕ) : ℝ) / Real.exp 1) =
            ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k *
              ((1 + 1 / (k : ℝ)) ^ k / Real.exp 1) by
          have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
          have he_ne : Real.exp 1 ≠ 0 := ne_of_gt he_pos
          have h1 : 1 + 1 / (k : ℝ) = ((k + 1 : ℕ) : ℝ) / (k : ℝ) := by push_cast; field_simp
          rw [h1, div_pow, div_pow, div_pow]
          field_simp]
        have hle1 : (1 + 1 / (k : ℝ)) ^ k / Real.exp 1 ≤ 1 := (div_le_one he_pos).mpr hpow_le
        have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
        nlinarith
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      rw [hfac]
      exact le_trans hstep (mul_le_mul_of_nonneg_left ih (by positivity))

/-- Elementary telescoping sum bound: `∑' m : ℕ, 1 / ((m + 1 : ℝ) ^ 4) ≤ 5 / 4`. -/
lemma tsum_inv_pow_four_le : (∑' m : ℕ, (1 : ℝ) / ((m : ℝ) + 1) ^ 4) ≤ 5 / 4 := by
  have hsumm : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 4) := by
    have hp := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4)).comp_injective Nat.succ_injective
    have hconv : (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 4) = fun m : ℕ => (((m.succ : ℕ) : ℝ) ^ (4 : ℝ))⁻¹ := by
      ext m; push_cast; rw [one_div]; norm_cast
    rw [hconv]; exact hp
  apply Real.tsum_le_of_sum_range_le (fun _ => by positivity)
  intro N
  cases N with
  | zero => simp; norm_num
  | succ N' =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    have hsum_tele : ∑ k ∈ Finset.range N', (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
        1 - 1 / ((N' : ℝ) + 1) := by
      induction N' with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast; ring
    have htele : ∑ k ∈ Finset.range N', (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) ^ 4 ≤
        (1 / 4 : ℝ) * ∑ k ∈ Finset.range N', (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      have hp1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hp2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have h1 : (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) =
          1 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp; ring
      rw [h1]
      have h2 : (1 / 4 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
          1 / (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp
      rw [h2]
      apply one_div_le_one_div_of_le (by positivity)
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      have hdiff : ((k : ℝ) + 1 + 1) ^ 4 - 4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) =
          (k : ℝ) ^ 4 + 8 * (k : ℝ) ^ 3 + 20 * (k : ℝ) ^ 2 + 20 * (k : ℝ) + 8 := by ring
      have hnn : 0 ≤ (k : ℝ) ^ 4 + 8 * (k : ℝ) ^ 3 + 20 * (k : ℝ) ^ 2 + 20 * (k : ℝ) + 8 := by positivity
      linarith
    rw [hsum_tele] at htele
    have hpos : (0 : ℝ) ≤ 1 / ((N' : ℝ) + 1) := by positivity
    linarith

/-- Helper: elementary `f_strip (π - δ)` lower bound & `‖z_of (π - δ)‖` upper bound on `(0, π/3)`. -/
lemma f_strip_pi_sub_ge {δ : ℝ} (hδ0 : 0 < δ) (hδ3 : δ < Real.pi / 3) :
    (δ / Real.pi) * Real.exp (1 - Real.pi / δ) ≤ f_strip (Real.pi - δ) ∧
    ‖z_of (Real.pi - δ)‖ ≤ Real.pi / δ := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hsin_pos : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hcos_pos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hβ_pos : 0 < Real.pi - δ := by linarith
  -- `sin δ / (π - δ) ≥ δ / π` (since `sin δ > δ - δ^3/6` and `δ^2 / 6 ≤ δ / π` on `(0, π/3)`)
  have hratio : δ / Real.pi ≤ Real.sin δ / (Real.pi - δ) := by
    rw [div_le_div_iff₀ Real.pi_pos hβ_pos]
    have hsin_gt : δ - δ ^ 3 / 6 < Real.sin δ := Real.sin_gt_sub_cube hδ0
    have hδ_le : δ < 6 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]; nlinarith
    have h1 : δ * (Real.pi - δ) ≤ Real.pi * (δ - δ ^ 3 / 6) := by
      have hdiff : Real.pi * (δ - δ ^ 3 / 6) - δ * (Real.pi - δ) = δ ^ 2 * (1 - Real.pi * δ / 6) := by ring
      have hfac : 0 ≤ 1 - Real.pi * δ / 6 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg δ) hfac]
    nlinarith
  -- `-(π - δ) * cos δ / sin δ ≥ 1 - π / δ` (since `δ * cos δ < sin δ`, i.e. `cos δ / sin δ < 1 / δ`)
  have hcot : Real.cos δ / Real.sin δ ≤ 1 / δ := by
    have ha := (alpha_of_bounds_first_quad hδ0 (by linarith)).1
    unfold alpha_of at ha
    have h1 : δ * Real.cos δ / Real.sin δ < 1 := by linarith
    have h2 : δ * Real.cos δ < Real.sin δ := (div_lt_one hsin_pos).mp h1
    rw [div_le_div_iff₀ hsin_pos hδ0]
    linarith
  have hexp_ge : Real.exp (1 - Real.pi / δ) ≤ Real.exp ((Real.pi - δ) * Real.cos (Real.pi - δ) / Real.sin (Real.pi - δ)) := by
    apply Real.exp_le_exp.mpr
    rw [Real.cos_pi_sub, Real.sin_pi_sub]
    have h1 : (Real.pi - δ) * (Real.cos δ / Real.sin δ) ≤ (Real.pi - δ) * (1 / δ) :=
      mul_le_mul_of_nonneg_left hcot (le_of_lt hβ_pos)
    have h2 : (Real.pi - δ) * (1 / δ) = Real.pi / δ - 1 := by field_simp
    have h3 : (Real.pi - δ) * -Real.cos δ / Real.sin δ = -((Real.pi - δ) * (Real.cos δ / Real.sin δ)) := by ring
    linarith
  constructor
  · unfold f_strip
    rw [Real.sin_pi_sub] at hexp_ge ⊢
    exact mul_le_mul hratio hexp_ge (le_of_lt (Real.exp_pos _)) (by positivity)
  · rw [norm_z_of hβ_pos (by rwa [Real.sin_pi_sub]), Real.sin_pi_sub]
    rw [div_le_div_iff₀ hsin_pos hδ0]
    have := (div_le_div_iff₀ Real.pi_pos hβ_pos).mp hratio
    linarith

private lemma part234_stitch {n : ℕ} (hn : 30 ≤ n) {β : ℝ}
    (hδK1_pos : 0 < Real.pi - β) (hδK1_lt : Real.pi - β < Real.pi / 3)
    (hδK1_gt : ((Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ)) : ℝ) + 3 / 2) * Real.pi / ((n : ℝ) + 1) <
      Real.pi - β) :
    let K := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
    Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) *
      Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) < f_strip β := by
  intro K
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_ge : (547 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hK_le : (K : ℝ) ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_ge3 : 3 ≤ K := by
    have h1 : (3 : ℝ) < (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
    exact Nat.le_floor (le_of_lt h1)
  have hKR_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
  have hlb1 := (f_strip_pi_sub_ge hδK1_pos hδK1_lt).1
  rw [sub_sub_cancel] at hlb1
  -- `x ↦ x * exp(1 - 1/x)` is strictly increasing on `(0, ∞)`
  set x₁ : ℝ := ((K : ℝ) + 3 / 2) / ((n : ℝ) + 1)
  set x₂ : ℝ := (Real.pi - β) / Real.pi
  have hx1_pos : 0 < x₁ := by dsimp [x₁]; positivity
  have hx12 : x₁ < x₂ := by
    dsimp [x₁, x₂]
    rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hδK1_gt
    change ((K : ℝ) + 3 / 2) * Real.pi < (Real.pi - β) * ((n : ℝ) + 1) at h
    linarith
  have hx2_pos : 0 < x₂ := lt_trans hx1_pos hx12
  have hexp_mono : Real.exp (1 - 1 / x₁) < Real.exp (1 - 1 / x₂) := by
    apply Real.exp_lt_exp.mpr
    have : 1 / x₂ < 1 / x₁ := one_div_lt_one_div_of_lt hx1_pos hx12
    linarith
  have hv2_gt : x₁ * Real.exp (1 - 1 / x₁) < f_strip β := by
    have h1 : x₁ * Real.exp (1 - 1 / x₁) < x₂ * Real.exp (1 - 1 / x₂) :=
      mul_lt_mul'' hx12 hexp_mono (le_of_lt hx1_pos) (le_of_lt (Real.exp_pos _))
    have h2 : 1 / x₂ = Real.pi / (Real.pi - β) := by dsimp [x₂]; rw [one_div_div]
    rw [h2] at h1
    dsimp [x₂] at h1 ⊢
    linarith
  -- Now prove `v1_ub ≤ x₁ * exp (1 - 1 / x₁)`!
  have h1x1 : 1 / x₁ = ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := by dsimp [x₁]; rw [one_div_div]
  rw [h1x1] at hv2_gt
  -- Exponent difference: `(1 - (n+1)/(K+3/2)) - (-(n - K - 1)/(K + 1)) = (n/2 - K - 1) / ((K+1)*(K+3/2)) ≥ 3/5`
  have hexp_diff : (3 / 5 : ℝ) ≤
      (1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) - (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) := by
    have heq : (1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) - (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) =
        ((n : ℝ) / 2 - (K : ℝ) - 1) / (((K : ℝ) + 1) * ((K : ℝ) + 3 / 2)) := by
      have h1 : (K : ℝ) + 3 / 2 ≠ 0 := by positivity
      have h2 : (K : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [heq, le_div_iff₀ (by positivity)]
    -- Suffices `5 * n ≥ 6 * K^2 + 25 * K + 19`!
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hK_sq : (K : ℝ) ^ 2 ≤ (55 / 100 : ℝ) ^ 2 * (n : ℝ) := by nlinarith
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (547 / 100 : ℝ) := by
      rw [le_div_iff₀ (by norm_num)]; nlinarith
    nlinarith
  have hexp_ratio : (178 / 100 : ℝ) ≤
      Real.exp (1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) /
        Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) := by
    rw [← Real.exp_sub]
    have h1 : Real.exp (3 / 5 : ℝ) ≤
        Real.exp ((1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) - (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1)))) :=
      Real.exp_le_exp.mpr hexp_diff
    have h2 : (178 / 100 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
      norm_num at h3 ⊢; linarith
    linarith
  -- Prefactor ratio: `sqrt 2 * K / (n - K) ≤ (178/100) * ((K + 3/2) / (n + 1))`
  have hnK_pos : 0 < (n : ℝ) - (K : ℝ) := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hK_le_n9 : (K : ℝ) ≤ (n : ℝ) / 9 := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hsqrt2 : Real.sqrt 2 < 142 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpref_le : Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) ≤ (178 / 100 : ℝ) * x₁ := by
    dsimp [x₁]
    rw [div_le_iff₀ hnK_pos]
    have h1 : (178 / 100 : ℝ) * (((K : ℝ) + 3 / 2) / ((n : ℝ) + 1)) * ((n : ℝ) - (K : ℝ)) =
        (178 / 100 : ℝ) * ((K : ℝ) + 3 / 2) * (((n : ℝ) - (K : ℝ)) / ((n : ℝ) + 1)) := by ring
    rw [h1]
    have hfrac : (5 / 6 : ℝ) ≤ ((n : ℝ) - (K : ℝ)) / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hcomb : Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) *
      Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) ≤
      x₁ * Real.exp (1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) := by
    have he1 := Real.exp_pos (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1)))
    have hmul := (le_div_iff₀ he1).mp hexp_ratio
    have hstep1 : Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) *
        Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) ≤
        ((178 / 100 : ℝ) * x₁) * Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right hpref_le (le_of_lt he1)
    have hstep2 : ((178 / 100 : ℝ) * x₁) * Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) =
        x₁ * ((178 / 100 : ℝ) * Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1)))) := by ring
    have hstep3 : x₁ * ((178 / 100 : ℝ) * Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1)))) ≤
        x₁ * Real.exp (1 - ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) :=
      mul_le_mul_of_nonneg_left hmul (le_of_lt hx1_pos)
    linarith
  linarith

private lemma part234_tail_cn_props {n : ℕ} (hn : 30 ≤ n) :
    let K := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
    let c_n : ℝ := 3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2
    1 ≤ (((n + 1) / 4 : ℕ) : ℝ) * (c_n / (1 + c_n)) ∧
    (16 : ℝ) < (1 + c_n) ^ (((n : ℝ) + 1) / 2) := by
  intro K c_n
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_ge : (547 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hK_le : (K : ℝ) ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_gt : (55 / 100 : ℝ) * Real.sqrt (n : ℝ) - 1 < (K : ℝ) := by
    have := Nat.lt_floor_add_one ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
    change (55 / 100 : ℝ) * Real.sqrt (n : ℝ) < (K : ℝ) + 1 at this
    linarith
  have hcn_pos : 0 < c_n := by dsimp [c_n]; positivity
  let r_exp : ℕ := (n + 1) / 4
  have hr_exp_ge : ((n : ℝ) + 1) / 5 ≤ (r_exp : ℝ) := by
    have h1 : n + 1 ≤ 4 * r_exp + 3 := by dsimp [r_exp]; omega
    have h2 : (n : ℝ) + 1 ≤ 4 * (r_exp : ℝ) + 3 := by exact_mod_cast h1
    linarith
  have hK32_gt : (55 / 100 : ℝ) * Real.sqrt (n : ℝ) + 1 / 2 < (K : ℝ) + 3 / 2 := by linarith
  have hK32_sq_ge : (3025 / 10000 : ℝ) * ((n : ℝ) + 1) < ((K : ℝ) + 3 / 2) ^ 2 := by
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hcn_le : c_n ≤ 7 / 10 := by
    dsimp [c_n]
    rw [div_le_iff₀ (by positivity)]
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi2 : 3 * Real.pi ^ 2 < 30 := by nlinarith [Real.pi_pos]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hK32_le : (K : ℝ) + 3 / 2 ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) + 3 / 2 := by linarith
    have h1 : ((K : ℝ) + 3 / 2) ^ 2 ≤ ((55 / 100 : ℝ) * Real.sqrt (n : ℝ) + 3 / 2) ^ 2 := by
      have := mul_self_le_mul_self (by positivity) hK32_le
      simpa [sq] using this
    have hmul : 3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 ≤
        30 * ((55 / 100 : ℝ) * Real.sqrt (n : ℝ) + 3 / 2) ^ 2 :=
      mul_le_mul (le_of_lt hpi2) h1 (by positivity) (by norm_num)
    have hquad : 30 * ((55 / 100 : ℝ) * Real.sqrt (n : ℝ) + 3 / 2) ^ 2 ≤
        (7 / 10 : ℝ) * ((n : ℝ) + 1) ^ 2 := by
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (547 / 100 : ℝ) := by
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      nlinarith
    linarith
  have hrcn_ge1 : 1 ≤ (r_exp : ℝ) * (c_n / (1 + c_n)) := by
    have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
    have h1 : 1 + c_n ≤ 17 / 10 := by linarith
    have h2 : c_n / (17 / 10) ≤ c_n / (1 + c_n) :=
      div_le_div_of_nonneg_left (le_of_lt hcn_pos) (by positivity) h1
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) / 5 * (c_n / (17 / 10)) := by
      dsimp [c_n]
      have hrew : ((n : ℝ) + 1) / 5 * (3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2 / (17 / 10)) =
          (3 * Real.pi ^ 2 / (85 / 10)) * (((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1)) := by
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      rw [hrew]
      have hfrac : (3025 / 10000 : ℝ) < ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) :=
        (lt_div_iff₀ (by positivity)).mpr hK32_sq_ge
      nlinarith
    exact le_trans h3 (mul_le_mul hr_exp_ge h2 (by positivity) (by positivity))
  have hu_gt3 : (3 : ℝ) < (((n : ℝ) + 1) / 2) * (c_n / (1 + c_n)) := by
    set x := ((n : ℝ) + 1) * c_n
    have hx_gt : (88 / 10 : ℝ) < x := by
      dsimp [x, c_n]
      have hrew : ((n : ℝ) + 1) * (3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2) =
          3 * Real.pi ^ 2 * (((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1)) := by
        have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rw [hrew]
      have hpi_gt : 3.14 < Real.pi := Real.pi_gt_d2
      have hfrac : (3025 / 10000 : ℝ) < ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) :=
        (lt_div_iff₀ (by positivity)).mpr hK32_sq_ge
      nlinarith
    have hrew : (((n : ℝ) + 1) / 2) * (c_n / (1 + c_n)) = x / (2 * (1 + x / ((n : ℝ) + 1))) := by
      dsimp [x]
      have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hrew, lt_div_iff₀ (by positivity)]
    have hdiv_le : x / ((n : ℝ) + 1) ≤ x / 31 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    nlinarith
  have hpow_cn_gt : (16 : ℝ) < (1 + c_n) ^ (((n : ℝ) + 1) / 2) := by
    have h1 : Real.exp (c_n / (1 + c_n)) ≤ 1 + c_n := by
      have hadd := Real.add_one_le_exp (-(c_n / (1 + c_n)))
      have hrew : -(c_n / (1 + c_n)) + 1 = (1 + c_n)⁻¹ := by
        have hne : 1 + c_n ≠ 0 := by positivity
        field_simp; ring
      rw [hrew, Real.exp_neg] at hadd
      exact (inv_le_inv₀ (by positivity : (0 : ℝ) < 1 + c_n) (Real.exp_pos _)).mp hadd
    have h2 : Real.exp ((((n : ℝ) + 1) / 2) * (c_n / (1 + c_n))) ≤
        (1 + c_n) ^ (((n : ℝ) + 1) / 2) := by
      have := Real.rpow_le_rpow (le_of_lt (Real.exp_pos _)) h1 (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2)
      rw [← Real.exp_mul] at this
      simpa [mul_comm] using this
    have hexp3 : (16 : ℝ) < Real.exp 3 := by
      have h5 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h5
      norm_num at h5; linarith
    have h3 : Real.exp 3 < Real.exp ((((n : ℝ) + 1) / 2) * (c_n / (1 + c_n))) :=
      Real.exp_lt_exp.mpr hu_gt3
    linarith
  exact ⟨hrcn_ge1, hpow_cn_gt⟩

set_option maxHeartbeats 600000 in
private lemma part234_tail_bound {n : ℕ} (hn : 30 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hr0_bound : ‖z_of β‖ < ((n : ℝ) + 1) / ((Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ)) : ℝ) + 3 / 2)) :
    let v := f_strip β
    let hv0 := f_strip_pos hβ0 (Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi)
    let hve := f_strip_lt_exp_one hβ0 hβpi
    2 * |∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re| < (1 / 2 : ℝ) * A_of n β := by
  intro v hv0 hve
  set K := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
  have hsin := Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi
  have hsumm : Summable (fun m : ℕ => ‖mlRes v n (z_zero hv0 hve m)‖) :=
    mittagleffler_summable hv0 hve (by omega)
  have hsumm_re : Summable (fun m : ℕ => (mlRes v n (z_zero hv0 hve m)).re) :=
    Summable.of_norm_bounded (g := fun m => ‖mlRes v n (z_zero hv0 hve m)‖) hsumm
      (fun m => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
  have hA_pos : 0 < A_of n β := by
    unfold A_of
    have h1mv : 0 < ‖1 - (v : ℂ) * z_of β‖ := by
      have h := norm_one_sub_v_z0_ge hv0 hve; rw [z_zero_eq_z_of hβ0 hβpi] at h; linarith
    have h1z : 0 < ‖1 + z_of β‖ := by
      rw [← z_zero_eq_z_of hβ0 hβpi]; exact norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
    have hr0 : 0 < ‖z_of β‖ := lt_trans zero_lt_one (norm_z_of_gt_one hβ0 hsin)
    positivity
  set c_n : ℝ := 3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2
  have hcn_pos : 0 < c_n := by dsimp [c_n]; positivity
  have hr0_lt : ‖z_zero hv0 hve 0‖ < ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := by
    rw [z_zero_eq_z_of hβ0 hβpi]; exact hr0_bound
  have hr0_pos : 0 < ‖z_zero hv0 hve 0‖ := lt_trans zero_lt_one (norm_z_zero_gt_one hv0 hve 0)
  let r_exp : ℕ := (n + 1) / 4
  obtain ⟨hrcn_ge1, hpow_cn_gt⟩ := part234_tail_cn_props hn
  change 1 ≤ (r_exp : ℝ) * (c_n / (1 + c_n)) at hrcn_ge1
  change (16 : ℝ) < (1 + c_n) ^ (((n : ℝ) + 1) / 2) at hpow_cn_gt
  -- Pointwise bound for every `m : ℕ`: `‖mlRes (m + 1)‖ ≤ (3 * A_of n β / 16) * (1 / (m + 1)^4)`
  have hpw_tail : ∀ m : ℕ, ‖mlRes v n (z_zero hv0 hve (m + 1))‖ ≤
      (3 * A_of n β / 16) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 4) := by
    intro m
    have hm1 : 1 ≤ m + 1 := by omega
    have hpref := prefactor_ratio_lt_six hv0 hve hm1
    have hsep := norm_z_zero_sq_sub_ge hv0 hve hm1
    have hrm_pos : 0 < ‖z_zero hv0 hve (m + 1)‖ :=
      lt_trans zero_lt_one (norm_z_zero_gt_one hv0 hve (m + 1))
    -- Ratio `(‖z_m‖ / ‖z_0‖)^2 ≥ 1 + c_n * (m + 1)^2`
    have hratio_sq : 1 + c_n * ((m : ℝ) + 1) ^ 2 ≤
        (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) ^ 2 := by
      have h1 : 1 + 3 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / ‖z_zero hv0 hve 0‖ ^ 2 ≤
          (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) ^ 2 := by
        rw [div_pow, one_add_div (by positivity), div_le_div_iff_of_pos_right (by positivity)]
        linarith
      have h2 : c_n * ((m : ℝ) + 1) ^ 2 ≤
          3 * ((m + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2 / ‖z_zero hv0 hve 0‖ ^ 2 := by
        have hsq_lt : ‖z_zero hv0 hve 0‖ ^ 2 < (((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) ^ 2 := by
          have := mul_self_lt_mul_self (le_of_lt hr0_pos) hr0_lt
          simpa [sq] using this
        have hinv : (((K : ℝ) + 3 / 2) / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ‖z_zero hv0 hve 0‖ ^ 2 := by
          rw [div_pow, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
              div_le_iff₀ (by positivity), one_mul]
          have hle := le_of_lt hsq_lt
          rw [div_pow] at hle
          have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ ((K : ℝ) + 3 / 2) ^ 2)
          have hne1 : ((K : ℝ) + 3 / 2) ^ 2 ≠ 0 := by positivity
          rw [mul_div_assoc', mul_div_cancel_left₀ _ hne1] at hmul
          linarith
        dsimp [c_n]
        push_cast
        have hrew : 3 * Real.pi ^ 2 * ((K : ℝ) + 3 / 2) ^ 2 / ((n : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 =
            3 * ((m : ℝ) + 1) ^ 2 * Real.pi ^ 2 * (((K : ℝ) + 3 / 2) / ((n : ℝ) + 1)) ^ 2 := by
          rw [div_pow]; ring
        rw [one_div] at hinv
        rw [hrew, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      linarith
    -- `(1 + c_n * (m + 1)^2)^((n + 1)/2) ≥ 16 * (m + 1)^4`
    have hpow_ge : 16 * ((m : ℝ) + 1) ^ 4 ≤
        (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) ^ (n + 1) := by
      have hbase_ge : (1 + c_n * ((m : ℝ) + 1) ^ 2) ^ (((n : ℝ) + 1) / 2) ≤
          (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) ^ (n + 1) := by
        have h1 := Real.rpow_le_rpow (by positivity) hratio_sq (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / 2)
        rw [← Real.rpow_natCast (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) 2,
            ← Real.rpow_mul (by positivity),
            show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast] at h1
        exact h1
      have hfactor : 1 + c_n * ((m : ℝ) + 1) ^ 2 =
          (1 + c_n) * (1 + (c_n / (1 + c_n)) * (((m : ℝ) + 1) ^ 2 - 1)) := by
        have hne : 1 + c_n ≠ 0 := by positivity
        field_simp; ring
      have hm2_nn : 0 ≤ ((m : ℝ) + 1) ^ 2 - 1 := by
        have hrew : ((m : ℝ) + 1) ^ 2 - 1 = (m : ℝ) ^ 2 + 2 * (m : ℝ) := by ring
        rw [hrew]; positivity
      have hsecond : ((m : ℝ) + 1) ^ 4 ≤
          (1 + (c_n / (1 + c_n)) * (((m : ℝ) + 1) ^ 2 - 1)) ^ (((n : ℝ) + 1) / 2) := by
        set t := (c_n / (1 + c_n)) * (((m : ℝ) + 1) ^ 2 - 1)
        have ht_nn : 0 ≤ t := mul_nonneg (by positivity) hm2_nn
        have h2r_le : ((2 * r_exp : ℕ) : ℝ) ≤ ((n : ℝ) + 1) / 2 := by
          have h1 : 4 * r_exp ≤ n + 1 := by dsimp [r_exp]; omega
          have h2 : (4 * r_exp : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast h1
          push_cast; linarith
        have hpow1 : (1 + t) ^ (2 * r_exp) ≤ (1 + t) ^ (((n : ℝ) + 1) / 2) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) h2r_le
        have hbern : (1 + (r_exp : ℝ) * t) ^ 2 ≤ (1 + t) ^ (2 * r_exp) := by
          rw [mul_comm 2 r_exp, pow_mul]
          have h1 : ∀ k : ℕ, 1 + (k : ℝ) * t ≤ (1 + t) ^ k := by
            intro k
            induction k with
            | zero => simp
            | succ k ih =>
              rw [pow_succ, Nat.cast_succ]
              have hmul : (1 + (k : ℝ) * t) * (1 + t) ≤ (1 + t) ^ k * (1 + t) :=
                mul_le_mul_of_nonneg_right ih (by linarith)
              have hkt : 0 ≤ (k : ℝ) * t ^ 2 := by positivity
              linarith
          exact pow_le_pow_left₀ (by positivity) (h1 r_exp) 2
        have hge_m2 : ((m : ℝ) + 1) ^ 2 ≤ 1 + (r_exp : ℝ) * t := by
          dsimp [t]
          have hrew : (r_exp : ℝ) * (c_n / (1 + c_n) * (((m : ℝ) + 1) ^ 2 - 1)) =
              ((r_exp : ℝ) * (c_n / (1 + c_n))) * (((m : ℝ) + 1) ^ 2 - 1) := by ring
          rw [hrew]
          have hstep : 1 * (((m : ℝ) + 1) ^ 2 - 1) ≤
              ((r_exp : ℝ) * (c_n / (1 + c_n))) * (((m : ℝ) + 1) ^ 2 - 1) :=
            mul_le_mul_of_nonneg_right hrcn_ge1 hm2_nn
          linarith
        have hsq_m2 : ((m : ℝ) + 1) ^ 4 ≤ (1 + (r_exp : ℝ) * t) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hge_m2 2
          simpa [← pow_mul] using h1
        exact le_trans (le_trans hsq_m2 hbern) hpow1
      have hprod : 16 * ((m : ℝ) + 1) ^ 4 ≤
          (1 + c_n * ((m : ℝ) + 1) ^ 2) ^ (((n : ℝ) + 1) / 2) := by
        rw [hfactor, Real.mul_rpow (by positivity) (by
          have : 0 ≤ (c_n / (1 + c_n)) * (((m : ℝ) + 1) ^ 2 - 1) :=
            mul_nonneg (by positivity) hm2_nn
          linarith)]
        exact mul_le_mul (le_of_lt hpow_cn_gt) hsecond (by positivity) (by positivity)
      exact le_trans hprod hbase_ge
    -- Combine `hpref` and `hpow_ge`!
    dsimp [mlRes]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hv0), norm_pow]
    have hrew_m : ‖1 - (v : ℂ) * z_zero hv0 hve (m + 1)‖ /
        (v * ‖1 + z_zero hv0 hve (m + 1)‖ * ‖z_zero hv0 hve (m + 1)‖ ^ (n + 1)) =
        (‖1 - (v : ℂ) * z_zero hv0 hve (m + 1)‖ / ‖1 + z_zero hv0 hve (m + 1)‖) /
        (v * ‖z_zero hv0 hve 0‖ ^ (n + 1)) /
        (‖z_zero hv0 hve (m + 1)‖ / ‖z_zero hv0 hve 0‖) ^ (n + 1) := by
      rw [div_pow]
      have h1zm : ‖1 + z_zero hv0 hve (m + 1)‖ ≠ 0 :=
        norm_ne_zero_iff.mpr (one_add_z_zero_ne_zero hv0 hve (m + 1))
      have hr0n : ‖z_zero hv0 hve 0‖ ^ (n + 1) ≠ 0 := by positivity
      have hrmn : ‖z_zero hv0 hve (m + 1)‖ ^ (n + 1) ≠ 0 := by positivity
      have hv_ne : v ≠ 0 := ne_of_gt hv0
      field_simp
    rw [hrew_m]
    have hA_eq : 3 * A_of n β =
        6 * (‖1 - (v : ℂ) * z_zero hv0 hve 0‖ / ‖1 + z_zero hv0 hve 0‖) /
          (v * ‖z_zero hv0 hve 0‖ ^ (n + 1)) := by
      unfold A_of
      rw [z_zero_eq_z_of hβ0 hβpi]
      have h1z : ‖1 + z_of β‖ ≠ 0 := by
        rw [← z_zero_eq_z_of hβ0 hβpi]; exact norm_ne_zero_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
      have hrn : ‖z_of β‖ ^ (n + 1) ≠ 0 := by
        have := lt_trans zero_lt_one (norm_z_of_gt_one hβ0 hsin); positivity
      have hv_ne : v ≠ 0 := ne_of_gt hv0
      dsimp [v]
      field_simp; ring
    have hnum_le : (‖1 - (v : ℂ) * z_zero hv0 hve (m + 1)‖ / ‖1 + z_zero hv0 hve (m + 1)‖) /
        (v * ‖z_zero hv0 hve 0‖ ^ (n + 1)) ≤ 3 * A_of n β := by
      rw [hA_eq]
      exact div_le_div_of_nonneg_right (le_of_lt hpref) (by positivity)
    have h1 := div_le_div₀ (by positivity) hnum_le (by positivity) hpow_ge
    calc _ ≤ 3 * A_of n β / (16 * ((m : ℝ) + 1) ^ 4) := h1
      _ = 3 * A_of n β / 16 * (1 / ((m : ℝ) + 1) ^ 4) := by field_simp
  -- Sum over `m : ℕ`!
  have hsumm_shift : Summable (fun m : ℕ => ‖mlRes v n (z_zero hv0 hve (m + 1))‖) :=
    (summable_nat_add_iff 1).mpr hsumm
  have hsumm_rhs : Summable (fun m : ℕ => (3 * A_of n β / 16) * ((1 : ℝ) / ((m : ℝ) + 1) ^ 4)) := by
    have hp := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 4)).comp_injective Nat.succ_injective
    have hp' : Summable (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1) ^ 4) := by
      refine hp.congr (fun m => ?_)
      rw [one_div]; norm_cast
    exact hp'.mul_left _
  have habs_le : |∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re| ≤
      ∑' m : ℕ, ‖mlRes v n (z_zero hv0 hve (m + 1))‖ := by
    have h1 : |∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re| ≤
        ∑' m : ℕ, |(mlRes v n (z_zero hv0 hve (m + 1))).re| := by
      have hnt := norm_tsum_le_tsum_norm (((summable_nat_add_iff 1).mpr hsumm_re).norm)
      simpa only [Real.norm_eq_abs] using hnt
    have h2 : ∑' m : ℕ, |(mlRes v n (z_zero hv0 hve (m + 1))).re| ≤
        ∑' m : ℕ, ‖mlRes v n (z_zero hv0 hve (m + 1))‖ :=
      Summable.tsum_le_tsum (fun m => Complex.abs_re_le_norm _)
        (((summable_nat_add_iff 1).mpr hsumm_re).abs) hsumm_shift
    exact le_trans h1 h2
  have htsum_le : ∑' m : ℕ, ‖mlRes v n (z_zero hv0 hve (m + 1))‖ ≤
      (3 * A_of n β / 16) * (5 / 4) := by
    have h1 := Summable.tsum_le_tsum hpw_tail hsumm_shift hsumm_rhs
    rw [tsum_mul_left] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_left tsum_inv_pow_four_le (by positivity))
  -- `2 * (3 * A / 16 * 5 / 4) = (15 / 32) * A < (1 / 2) * A`!
  linarith

private lemma part234_amp_bound {n : ℕ} (hn : 30 ≤ n) {β : ℝ} (hβ0 : 0 < β) (hβpi : β < Real.pi)
    (hr0_bound : ‖z_of β‖ < ((n : ℝ) + 1) / ((Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ)) : ℝ) + 3 / 2)) :
    4 < (n.factorial : ℝ) * A_of n β := by
  set K := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_ge : (547 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hK_le : (K : ℝ) ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_ge3 : 3 ≤ K := by
    have h1 : (3 : ℝ) < (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
    exact Nat.le_floor (le_of_lt h1)
  have hKR_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
  have hsin := Real.sin_pos_of_pos_of_lt_pi hβ0 hβpi
  have hv0 := f_strip_pos hβ0 hsin
  have hve := f_strip_lt_exp_one hβ0 hβpi
  set v := f_strip β
  have hstirl := pow_div_exp_le_factorial n
  have hr0_lt : ‖z_of β‖ < ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := hr0_bound
  have hr0_pos : 0 < ‖z_of β‖ := lt_trans zero_lt_one (norm_z_of_gt_one hβ0 hsin)
  -- `n / (e * ‖z_of β‖) > 3 / 2`
  have hbase_gt : (3 / 2 : ℝ) < (n : ℝ) / (Real.exp 1 * ‖z_of β‖) := by
    rw [lt_div_iff₀ (mul_pos (Real.exp_pos 1) hr0_pos)]
    have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have h1 : (3 / 2 : ℝ) * Real.exp 1 * ‖z_of β‖ <
        (3 / 2 : ℝ) * 2.72 * (((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) := by
      have ha : (3 / 2 : ℝ) * Real.exp 1 < (3 / 2 : ℝ) * 2.72 := by linarith
      exact mul_lt_mul'' ha hr0_lt (by positivity) (le_of_lt hr0_pos)
    have h2 : (3 / 2 : ℝ) * 2.72 * (((n : ℝ) + 1) / ((K : ℝ) + 3 / 2)) ≤ (n : ℝ) := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hfac_div : ((3 / 2 : ℝ) ^ n) < (n.factorial : ℝ) / ‖z_of β‖ ^ n := by
    have h1 : ((3 / 2 : ℝ) ^ n) < ((n : ℝ) / (Real.exp 1 * ‖z_of β‖)) ^ n :=
      pow_lt_pow_left₀ hbase_gt (by norm_num) (by omega)
    have h2 : ((n : ℝ) / (Real.exp 1 * ‖z_of β‖)) ^ n =
        ((n : ℝ) / Real.exp 1) ^ n / ‖z_of β‖ ^ n := by
      rw [div_pow, mul_pow, div_pow, div_div]
    rw [h2] at h1
    have h3 : ((n : ℝ) / Real.exp 1) ^ n / ‖z_of β‖ ^ n ≤ (n.factorial : ℝ) / ‖z_of β‖ ^ n :=
      div_le_div_of_nonneg_right hstirl (by positivity)
    linarith
  -- Rewrite `A_of n β = 2 * ‖1 - v * z_0‖ * (exp (alpha_of β) / ‖1 + z_0‖) / ‖z_0‖^n`
  have hA_rew : A_of n β =
      2 * ‖1 - (v : ℂ) * z_of β‖ * (Real.exp (alpha_of β) / ‖1 + z_of β‖) / ‖z_of β‖ ^ n := by
    unfold A_of
    have hvr := norm_z_of_mul_exp_alpha hβ0 hsin
    have hv_ne : v ≠ 0 := ne_of_gt hv0
    have hr_ne : ‖z_of β‖ ≠ 0 := ne_of_gt hr0_pos
    have h1z_ne : ‖1 + z_of β‖ ≠ 0 := by
      rw [← z_zero_eq_z_of hβ0 hβpi]; exact norm_ne_zero_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
    have he_ne : Real.exp (alpha_of β) ≠ 0 := ne_of_gt (Real.exp_pos _)
    have hprod : v * ‖z_of β‖ = (Real.exp (alpha_of β))⁻¹ := by
      have : v * ‖z_of β‖ * Real.exp (alpha_of β) = 1 := by
        calc v * ‖z_of β‖ * Real.exp (alpha_of β) = v * (‖z_of β‖ * Real.exp (alpha_of β)) := by ring
          _ = v * (1 / v) := by rw [hvr]
          _ = 1 := by field_simp
      field_simp; linarith
    rw [pow_succ ‖z_of β‖ n]
    have hrew : v * ‖1 + z_of β‖ * (‖z_of β‖ ^ n * ‖z_of β‖) =
        (v * ‖z_of β‖) * ‖1 + z_of β‖ * ‖z_of β‖ ^ n := by ring
    rw [hrew, hprod]
    dsimp [v]
    field_simp
  -- `exp (alpha_of β) / ‖1 + z_of β‖ > 1 / 9`
  have hexp_ratio_gt : (1 / 9 : ℝ) < Real.exp (alpha_of β) / ‖1 + z_of β‖ := by
    have h1z_pos : 0 < ‖1 + z_of β‖ := by
      rw [← z_zero_eq_z_of hβ0 hβpi]; exact norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
    rw [div_lt_div_iff₀ (by norm_num) h1z_pos, one_mul]
    by_cases ha : alpha_of β ≤ 0
    · have hβ_le : β ≤ Real.pi / 2 := by
        by_contra hgt; push Not at hgt
        have hcos_neg : Real.cos β < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [hβpi, Real.pi_pos])
        have : 0 < alpha_of β := by
          unfold alpha_of
          have : β * Real.cos β / Real.sin β < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ0 hcos_neg) hsin
          linarith
        linarith
      have ha_gt : -1 < alpha_of β := (alpha_of_bounds_first_quad hβ0 hβ_le).1
      have hexp_gt : 1 / 3 < Real.exp (alpha_of β) := by
        have h1 : Real.exp (-1) < Real.exp (alpha_of β) := Real.exp_lt_exp.mpr ha_gt
        have h2 : 1 / 3 < Real.exp (-1) := by
          rw [Real.exp_neg, one_div, inv_lt_inv₀ (by norm_num) (Real.exp_pos 1)]
          exact Real.exp_one_lt_three
        linarith
      have h1z_lt : ‖1 + z_of β‖ < 3 := by
        have htri : ‖1 + z_of β‖ ≤ 1 + ‖z_of β‖ := by simpa using norm_add_le (1 : ℂ) (z_of β)
        have hsq : ‖z_of β‖ ^ 2 = alpha_of β ^ 2 + β ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [z_of, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_add]
          ring
        have hr_lt2 : ‖z_of β‖ < 2 := by
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith [norm_nonneg (z_of β)]
        linarith
      linarith
    · push Not at ha
      have h1z_le : ‖1 + z_of β‖ ≤ 1 + alpha_of β + Real.pi := by
        have htri : ‖1 + z_of β‖ ≤ 1 + ‖z_of β‖ := by simpa using norm_add_le (1 : ℂ) (z_of β)
        have hsq : ‖z_of β‖ ^ 2 = alpha_of β ^ 2 + β ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [z_of, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, mul_one,
            sub_zero, add_zero, zero_add]
          ring
        have hr_le : ‖z_of β‖ ≤ alpha_of β + β := by nlinarith [norm_nonneg (z_of β)]
        linarith [hβpi]
      have hexp_ge : 1 + alpha_of β ≤ Real.exp (alpha_of β) := by linarith [Real.add_one_le_exp (alpha_of β)]
      linarith [Real.pi_lt_four]
  have h1mv_ge : (2 / 3 : ℝ) ≤ ‖1 - (v : ℂ) * z_of β‖ := by
    have h := norm_one_sub_v_z0_ge hv0 hve; rwa [z_zero_eq_z_of hβ0 hβpi] at h
  have h32_30 : (30 : ℝ) < (3 / 2 : ℝ) ^ n := by
    have h1 : (3 / 2 : ℝ) ^ 30 ≤ (3 / 2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
    have h2 : (30 : ℝ) < (3 / 2 : ℝ) ^ 30 := by norm_num
    linarith
  rw [hA_rew]
  have hrew_f : (n.factorial : ℝ) *
      (2 * ‖1 - (v : ℂ) * z_of β‖ * (Real.exp (alpha_of β) / ‖1 + z_of β‖) / ‖z_of β‖ ^ n) =
      ((n.factorial : ℝ) / ‖z_of β‖ ^ n) *
        (2 * ‖1 - (v : ℂ) * z_of β‖ * (Real.exp (alpha_of β) / ‖1 + z_of β‖)) := by ring
  rw [hrew_f]
  have hfac2 : (4 / 27 : ℝ) < 2 * ‖1 - (v : ℂ) * z_of β‖ * (Real.exp (alpha_of β) / ‖1 + z_of β‖) := by
    nlinarith
  nlinarith

set_option maxHeartbeats 400000 in
/-- **MAIN EXPORTED THEOREM FOR PARTS 2, 3, 4 (`n ≥ 30`)**:
Produces strictly increasing Regime 2 test points `v2 (K + 1) < ... < v2 (n - 1)` in `(0, e)`
that stitch strictly above Part 1's upper bound on `v1_pt n K` and satisfy
`1 < (-1)^i * n! * (Q n).eval (v2 i)` for all `K + 1 ≤ i ≤ n - 1`! -/
theorem part234_main (n : ℕ) (hn : 30 ≤ n) :
    let K := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
    ∃ v2 : ℕ → ℝ,
      Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) *
        Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) < v2 (K + 1) ∧
      (∀ i, K + 1 ≤ i → i ≤ n - 1 → 0 < v2 i ∧ v2 i < Real.exp 1) ∧
      (∀ i j, K + 1 ≤ i → i < j → j ≤ n - 1 → v2 i < v2 j) ∧
      (∀ i, K + 1 ≤ i → i ≤ n - 1 →
        1 < (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval (v2 i)) := by
  intro K
  have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsqn_ge : (547 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
  have hK_le : (K : ℝ) ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
  have hK_gt : (55 / 100 : ℝ) * Real.sqrt (n : ℝ) - 1 < (K : ℝ) := by
    have := Nat.lt_floor_add_one ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
    change (55 / 100 : ℝ) * Real.sqrt (n : ℝ) < (K : ℝ) + 1 at this
    linarith
  have hK_ge3 : 3 ≤ K := by
    have h1 : (3 : ℝ) < (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := by nlinarith
    exact Nat.le_floor (le_of_lt h1)
  have hKR_ge3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
  -- Upper bound `(K + 2) / (n + 1) < 1 / 3` (since `K ≤ 0.55 * sqrt n`)
  have hK2_lt : ((K : ℝ) + 2) / ((n : ℝ) + 1) < 1 / 3 := by
    rw [div_lt_iff₀ (by positivity)]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith
  have hK_lt_n : K + 1 ≤ n - 1 := by
    have h1 : (K : ℝ) + 2 < ((n : ℝ) + 1) / 3 := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hK2_lt; linarith
    have h2 : (K : ℝ) + 2 ≤ (n : ℝ) := by linarith
    have h3 : K + 2 ≤ n := by exact_mod_cast h2
    omega
  -- Define canonical phase points `β2 i` via `Classical.choose` on `exists_phase_point`
  let β2 : ℕ → ℝ := fun i =>
    if h : 1 ≤ i ∧ i ≤ n - 1 then (exists_phase_point h.1 h.2).choose else Real.pi / 2
  have hβ2_mem : ∀ i, 1 ≤ i → i ≤ n - 1 →
      β2 i ∈ Set.Ioo (Real.pi - ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1))
          (Real.pi - (i : ℝ) * Real.pi / ((n : ℝ) + 1)) ∧
      Phi_of n (β2 i) = ((i : ℝ) + 1) * Real.pi := fun i hi1 hi2 => by
    dsimp [β2]; rw [dif_pos ⟨hi1, hi2⟩]
    exact (exists_phase_point hi1 hi2).choose_spec
  have hβ2_in0pi : ∀ i, 1 ≤ i → i ≤ n - 1 → 0 < β2 i ∧ β2 i < Real.pi := fun i hi1 hi2 => by
    have hm := (hβ2_mem i hi1 hi2).1
    have hlo : 0 < Real.pi - ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) := by
      rw [sub_pos, div_lt_iff₀ (by positivity)]
      have : (i : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast (show i + 1 < n + 1 by omega)
      nlinarith [Real.pi_pos]
    have hhi : Real.pi - (i : ℝ) * Real.pi / ((n : ℝ) + 1) < Real.pi := by
      have : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi1
      have : 0 < (i : ℝ) * Real.pi / ((n : ℝ) + 1) := by positivity
      linarith
    exact ⟨lt_trans hlo hm.1, lt_trans hm.2 hhi⟩
  -- Define `v2 i = f_strip (β2 i)`
  let v2 : ℕ → ℝ := fun i => f_strip (β2 i)
  -- Key lower bound on `δ_{K+1} = π - β2 (K + 1)`
  have hβK1_gt : 2 * Real.pi / 3 < β2 (K + 1) := by
    have hm := (hβ2_mem (K + 1) (by omega) hK_lt_n).1.1
    push_cast at hm
    have h1 : ((K : ℝ) + 2) * Real.pi / ((n : ℝ) + 1) < Real.pi / 3 := by
      have h2 := mul_lt_mul_of_pos_right hK2_lt Real.pi_pos
      have h3 : ((K : ℝ) + 2) / ((n : ℝ) + 1) * Real.pi = ((K : ℝ) + 2) * Real.pi / ((n : ℝ) + 1) := by ring
      linarith
    have hK2 : (K : ℝ) + 1 + 1 = (K : ℝ) + 2 := by ring
    rw [hK2] at hm
    linarith
  have hδK1_gt : ((K : ℝ) + 3 / 2) * Real.pi / ((n : ℝ) + 1) < Real.pi - β2 (K + 1) := by
    have hPhi := (hβ2_mem (K + 1) (by omega) hK_lt_n).2
    have hpsi := psi_of_lt_pi_div_two hβK1_gt (hβ2_in0pi (K + 1) (by omega) hK_lt_n).2
    unfold Phi_of at hPhi
    push_cast at hPhi
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hδK1_lt : Real.pi - β2 (K + 1) < Real.pi / 3 := by linarith
  have hδK1_pos : 0 < Real.pi - β2 (K + 1) := by linarith [(hβ2_in0pi (K + 1) (by omega) hK_lt_n).2]
  -- Stitch bound: `v1_ub < v2 (K + 1)`!
  have hstitch : Real.sqrt 2 * (K : ℝ) / ((n : ℝ) - (K : ℝ)) *
      Real.exp (-(((n : ℝ) - (K : ℝ) - 1) / ((K : ℝ) + 1))) < v2 (K + 1) :=
    part234_stitch hn hδK1_pos hδK1_lt hδK1_gt
  -- Uniform upper bound `‖z_of (β2 i)‖ < (n + 1) / (K + 3/2)` for all `K + 1 ≤ i ≤ n - 1`
  have hnorm_z0_lt : ∀ i, K + 1 ≤ i → i ≤ n - 1 →
      ‖z_of (β2 i)‖ < ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := by
    intro i hi1 hi2
    have hbi := hβ2_in0pi i (by omega) hi2
    have hβ_le : β2 i ≤ β2 (K + 1) := by
      rcases eq_or_lt_of_le hi1 with rfl | hlt
      · exact le_rfl
      · have h1 := (hβ2_mem i (by omega) hi2).1.2
        have h2 := (hβ2_mem (K + 1) (by omega) hK_lt_n).1.1
        have h3 : (K : ℝ) + 1 + 1 ≤ (i : ℝ) := by exact_mod_cast (show K + 2 ≤ i by omega)
        have h4 : ((K : ℝ) + 1 + 1) * Real.pi / ((n : ℝ) + 1) ≤ (i : ℝ) * Real.pi / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
        push_cast at h2
        linarith
    by_cases h23 : β2 i ≤ 2 * Real.pi / 3
    · -- On `(0, 2π/3]`: `‖z_of β‖ = β / sin β ≤ (2π/3) / (√3/2) < 5 < (n+1)/(K+3/2)`
      have hr_le : ‖z_of (β2 i)‖ ≤ 5 := by
        rw [norm_z_of hbi.1 (Real.sin_pos_of_pos_of_lt_pi hbi.1 hbi.2)]
        by_cases hhalf : β2 i ≤ Real.pi / 2
        · -- On `(0, π/2]`: `sin β ≥ (2/π) * β` (or `sin β > β - β^3/6` → wait: `sin β ≥ β / 2` since `β ≤ π/2 < √3`!)
          have hsin_ge : β2 i / 2 ≤ Real.sin (β2 i) := by
            have hsin_lb := Real.sin_gt_sub_cube hbi.1
            have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
            have hsq : β2 i ^ 2 ≤ 3 := by nlinarith [hbi.1]
            have hcube : β2 i ^ 3 ≤ 3 * β2 i := by
              have := mul_le_mul_of_nonneg_left hsq (le_of_lt hbi.1)
              linarith [show β2 i * β2 i ^ 2 = β2 i ^ 3 by ring]
            linarith
          rw [div_le_iff₀ (Real.sin_pos_of_pos_of_lt_pi hbi.1 hbi.2)]
          linarith
        · push Not at hhalf
          have hsin_ge : Real.sqrt 3 / 2 ≤ Real.sin (β2 i) := by
            rw [← Real.sin_pi_sub, ← Real.sin_pi_div_three]
            exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith) (by linarith)
          have hsqrt3 : (17 / 10 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          rw [div_le_iff₀ (Real.sin_pos_of_pos_of_lt_pi hbi.1 hbi.2)]
          have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
          nlinarith
      have h5_lt : (5 : ℝ) < ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := by
        rw [lt_div_iff₀ (by positivity)]
        have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
        nlinarith
      linarith
    · push Not at h23
      set δ := Real.pi - β2 i
      have hδ_pos : 0 < δ := by dsimp [δ]; linarith [hbi.2]
      have hδ_lt3 : δ < Real.pi / 3 := by dsimp [δ]; linarith
      have hδ_ge : Real.pi - β2 (K + 1) ≤ δ := by dsimp [δ]; linarith
      have hle1 := (f_strip_pi_sub_ge hδ_pos hδ_lt3).2
      rw [show Real.pi - δ = β2 i by dsimp [δ]; ring] at hle1
      have hlt2 : Real.pi / δ < ((n : ℝ) + 1) / ((K : ℝ) + 3 / 2) := by
        rw [div_lt_div_iff₀ hδ_pos (by positivity)]
        have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mp hδK1_gt
        nlinarith
      linarith
  -- Construct the final witness `v2` and verify all 4 properties!
  refine ⟨v2, hstitch, ?_, ?_, ?_⟩
  · -- Property 2: `0 < v2 i < exp 1`
    intro i hi1 hi2
    have hbi := hβ2_in0pi i (by omega) hi2
    exact ⟨f_strip_pos hbi.1 (Real.sin_pos_of_pos_of_lt_pi hbi.1 hbi.2),
           f_strip_lt_exp_one hbi.1 hbi.2⟩
  · -- Property 3: strict monotonicity `v2 i < v2 j` for `i < j`
    intro i j hi1 hij hj2
    have hbi := hβ2_in0pi i (by omega) (by omega)
    have hbj := hβ2_in0pi j (by omega) hj2
    have hβ_gt : β2 j < β2 i := by
      have h1 := (hβ2_mem j (by omega) hj2).1.2
      have h2 := (hβ2_mem i (by omega) (by omega)).1.1
      have h3 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
      have h4 : ((i : ℝ) + 1) * Real.pi / ((n : ℝ) + 1) ≤ (j : ℝ) * Real.pi / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) (by positivity)
      linarith
    have hbj_mem : β2 j ∈ Set.Ioo (2 * ((0 : ℕ) : ℝ) * Real.pi) ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) := by
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, mul_zero, zero_mul]; exact hbj.1
      · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; exact hbj.2
    have hbi_mem : β2 i ∈ Set.Ioo (2 * ((0 : ℕ) : ℝ) * Real.pi) ((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) := by
      refine ⟨?_, ?_⟩
      · simp only [Nat.cast_zero, mul_zero, zero_mul]; exact hbi.1
      · simp only [Nat.cast_zero, mul_zero, zero_add, one_mul]; exact hbi.2
    exact f_strip_strictAntiOn_strip 0 hbj_mem hbi_mem hβ_gt
  · -- Property 4: `1 < (-1)^i * n! * (Q n).eval (v2 i)`!
    intro i hi1 hi2
    have hbi := hβ2_in0pi i (by omega) hi2
    have hsin := Real.sin_pos_of_pos_of_lt_pi hbi.1 hbi.2
    have hv0 := f_strip_pos hbi.1 hsin
    have hve := f_strip_lt_exp_one hbi.1 hbi.2
    set β := β2 i
    set v := f_strip β
    obtain ⟨hsumm, hml_eq⟩ := mittagleffler_Q hv0 hve (n := n) (by omega)
    have hsumm_re : Summable (fun m : ℕ => (mlRes v n (z_zero hv0 hve m)).re) :=
      Summable.of_norm_bounded (g := fun m => ‖mlRes v n (z_zero hv0 hve m)‖) hsumm
        (fun m => by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm _)
    rw [hsumm_re.tsum_eq_zero_add] at hml_eq
    -- Leading term: `-2 * (mlRes v n (z_zero 0)).re = (-1)^i * A_of n β`!
    have hlead : -2 * (mlRes v n (z_zero hv0 hve 0)).re = (-1 : ℝ) ^ i * A_of n β := by
      rw [z_zero_eq_z_of hbi.1 hbi.2, leading_term_phase n hbi.1 hbi.2,
          (hβ2_mem i (by omega) hi2).2]
      have hcos : Real.cos (((i : ℝ) + 1) * Real.pi) = -((-1 : ℝ) ^ i) := by
        have h1 : (((i : ℝ) + 1) * Real.pi) = ((i + 1 : ℕ) : ℝ) * Real.pi := by push_cast; rfl
        rw [h1, Real.cos_nat_mul_pi, pow_succ]; ring
      rw [hcos]; ring
    -- Tail bound: `2 * |∑' m, (mlRes (m + 1)).re| < (1 / 2) * A_of n β`!
    have hA_pos : 0 < A_of n β := by
      unfold A_of
      have h1mv : 0 < ‖1 - (v : ℂ) * z_of β‖ := by
        have h := norm_one_sub_v_z0_ge hv0 hve; rw [z_zero_eq_z_of hbi.1 hbi.2] at h; linarith
      have h1z : 0 < ‖1 + z_of β‖ := by
        rw [← z_zero_eq_z_of hbi.1 hbi.2]; exact norm_pos_iff.mpr (one_add_z_zero_ne_zero hv0 hve 0)
      have hr0 : 0 < ‖z_of β‖ := lt_trans zero_lt_one (norm_z_of_gt_one hbi.1 hsin)
      positivity
    have htail_lt : 2 * |∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re| < (1 / 2 : ℝ) * A_of n β :=
      part234_tail_bound hn hbi.1 hbi.2 (hnorm_z0_lt i hi1 hi2)
    have hamp_gt : 4 < (n.factorial : ℝ) * A_of n β :=
      part234_amp_bound hn hbi.1 hbi.2 (hnorm_z0_lt i hi1 hi2)
    -- Assemble `1 < (-1)^i * n! * (Q n).eval v`!
    have hQ_sign : (1 / 2 : ℝ) * A_of n β < (-1 : ℝ) ^ i * (Q n).eval v := by
      rw [hml_eq, mul_add]
      have h1 : (-1 : ℝ) ^ i * (-2 * (mlRes v n (z_zero hv0 hve 0)).re +
          -2 * ∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re) =
          A_of n β + (-1 : ℝ) ^ i * (-2 * ∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re) := by
        rw [mul_add, hlead, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [h1]
      have h2 : |(-1 : ℝ) ^ i * (-2 * ∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re)| =
          2 * |∑' m : ℕ, (mlRes v n (z_zero hv0 hve (m + 1))).re| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      have h3 := (abs_lt.mp (by rwa [h2] : _ < (1 / 2 : ℝ) * A_of n β)).1
      linarith
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hmul := mul_lt_mul_of_pos_left hQ_sign hfac_pos
    have hrew : (n.factorial : ℝ) * ((-1 : ℝ) ^ i * (Q n).eval v) =
        (-1 : ℝ) ^ i * (n.factorial : ℝ) * (Q n).eval v := by ring
    rw [hrew] at hmul
    linarith



/-- Exact cutoff matching `arxiv2502_part01.lean`'s `K_cut`. -/
noncomputable def K_cut (n : ℕ) : ℕ :=
  Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))

/-- Exact `Regime2Hypothesis` theorem matching `arxiv2502_part01.lean` byte-for-byte! -/
theorem regime2_hypothesis :
    ∀ n : ℕ, 30 ≤ n →
      ∃ v2 : Fin (n - 1 - K_cut n) → ℝ,
        StrictMono v2 ∧
        (∀ h : 0 < n - 1 - K_cut n,
          Real.sqrt 2 * (K_cut n : ℝ) / ((n - K_cut n : ℕ) : ℝ) *
            Real.exp (-((n - K_cut n - 1 : ℕ) : ℝ) / ((K_cut n + 1 : ℕ) : ℝ)) < v2 ⟨0, h⟩) ∧
        (∀ j : Fin (n - 1 - K_cut n),
          1 < (-1 : ℝ) ^ (K_cut n + 1 + j.val) * (n.factorial : ℝ) * (Q n).eval (v2 j)) := by
  intro n hn
  unfold K_cut
  obtain ⟨v2, hstitch, _, hmono, hQ⟩ := part234_main n hn
  set K : ℕ := Nat.floor ((55 : ℝ) / 100 * Real.sqrt (n : ℝ))
  have hK_le_n : K + 2 ≤ n := by
    have hnR : (30 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsqn_ge : (547 / 100 : ℝ) < Real.sqrt (n : ℝ) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num; linarith
    have hK_le : (K : ℝ) ≤ (55 / 100 : ℝ) * Real.sqrt (n : ℝ) := Nat.floor_le (by positivity)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt (by positivity)
    have hR : (K : ℝ) + 2 ≤ (n : ℝ) := by nlinarith
    exact_mod_cast hR
  refine ⟨fun j => v2 (K + 1 + j.val), ?_, ?_, ?_⟩
  · intro a b hab
    exact hmono (K + 1 + a.val) (K + 1 + b.val) (by omega) (by omega) (by omega)
  · intro h
    have h1 : ((n - K : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    have h2 : ((n - K - 1 : ℕ) : ℝ) = (n : ℝ) - (K : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; rfl
    rw [h1, h2, h3, neg_div]
    exact hstitch
  · intro j
    exact hQ (K + 1 + j.val) (by omega) (by omega)

end OMA.Arxiv250217274Part234

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_17274.main :=
  OMA.Arxiv250217274Proof.main_of_regime2 OMA.Arxiv250217274Part234.regime2_hypothesis
