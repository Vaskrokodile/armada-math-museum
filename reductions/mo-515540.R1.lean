import OMAStatements.S_mo_515540
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.R_mo_515540_R1

open OMA.S_mo_515540

/-!
# Reduction of `mo-515540` (Logarithmic Remainder Term `< 1` Infinitely Often)

We prove an analytic Lambert-root and Fejér exponential-sum reduction (`H1 → H2 → main`):
1. **Strict Monotonicity (`div_log_strictMono`):** `x / Real.log x` is strictly increasing on `[3, ∞)`.
2. **Exact Exponential Reformulation (`logarithmicRemainderTerm_lt_one_iff_exp`):** For all `n ≥ 3`,
   `logarithmicRemainderTerm n < 1 ↔ ∃ q : ℕ, 1 ≤ q ∧ (n : ℝ) ^ q ≤ Real.exp n ∧
   Real.exp n < (n : ℝ) ^ q * Real.exp (1 / q)`, eliminating `Int.floor` and `Real.log`.
3. **Uniqueness per `q`-Level (`unique_hit_per_q`):** For every `q`, at most one integer `n ≥ 8`
   with `⌊n / log n⌋ = q` satisfies `logarithmicRemainderTerm n < 1`.
4. **Existence, Uniqueness, and Shrinking-Target Sandwich for the Lambert Root `t_q`:**
   For every `q ≥ 3`, there exists a unique real `t_q ≥ 3` solving `t_q = q * Real.log t_q`
   (`existsUnique_lambert_root`). Formalizing the analysis of `@sarrazola` (note #488175):
   - Sufficiency (`ceil_hit_of_fract_gt`): `1 - 1 / q < Int.fract t_q` forces
     `logarithmicRemainderTerm (Nat.ceil t_q) < 1`.
   - Necessity (`small_gap_of_hit`): for `q ≥ 5`, any hit `n ≥ 8` at level `q` forces
     `n = Nat.ceil t_q` and `(Nat.ceil t_q : ℝ) - t_q < 2 / q`.
5. **Fejér Exponential-Sum Reduction (`H1 → H2 → main`):**
   - `H1` (provable classical Fourier bound): the Fejér kernel `K_{2q^2}(x + 1/(2q))` is `< 1/2`
     whenever `Int.fract x ≤ 1 - 1 / q`.
   - `H2` (open shrinking-target exponential-sum non-concentration for `t_q`, formalizing the
     analytic barrier noted by `@bepolabs` #448802 and `@sarrazola` #488175).
-/

/-- `1 < Real.log 3` (since `e < 3`). -/
lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

/-- `2 < Real.log 8` (since `e^2 < 8`). -/
lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]
    norm_num
  rw [h2]
  nlinarith

/-- For `x ≥ 3`, `1 < Real.log x`. -/
lemma one_lt_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x :=
  lt_of_lt_of_le one_lt_log_three (Real.log_le_log (by norm_num) hx)

/-- Strict monotonicity of `x ↦ x / Real.log x` on `[3, ∞)`. -/
lemma div_log_strictMono {x y : ℝ} (hx : 3 ≤ x) (hxy : x < y) :
    x / Real.log x < y / Real.log y := by
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have hlogx_gt1 : 1 < Real.log x := one_lt_log_of_three_le hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogy_pos : 0 < Real.log y := by
    have : 1 < Real.log y := one_lt_log_of_three_le (by linarith)
    linarith
  have hratio_pos : 0 < y / x := div_pos hy_pos hx_pos
  have hratio_ne : y / x ≠ 1 := by
    intro h
    have : y = x := (div_eq_one_iff_eq (ne_of_gt hx_pos)).mp h
    linarith
  have hlog_lt : Real.log (y / x) < y / x - 1 := Real.log_lt_sub_one_of_pos hratio_pos hratio_ne
  rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hx_pos)] at hlog_lt
  have hmul : x * (Real.log y - Real.log x) < y - x := by
    have h1 := mul_lt_mul_of_pos_left hlog_lt hx_pos
    have h2 : x * (y / x - 1) = y - x := by
      field_simp
    linarith
  have hyx_pos : 0 < y - x := by linarith
  have hmul2 : y - x < (y - x) * Real.log x := by
    nlinarith
  have hcross : x * Real.log y < y * Real.log x := by linarith
  rw [div_lt_div_iff₀ hlogx_pos hlogy_pos]
  exact hcross

/-- Exact `Int.floor`-free and `Real.log`-free exponential reformulation for `n ≥ 3`. -/
lemma logarithmicRemainderTerm_lt_one_iff_exp {n : ℕ} (hn : 3 ≤ n) :
    logarithmicRemainderTerm n < 1 ↔
      ∃ q : ℕ, 1 ≤ q ∧ (n : ℝ) ^ q ≤ Real.exp (n : ℝ) ∧
        Real.exp (n : ℝ) < (n : ℝ) ^ q * Real.exp (1 / (q : ℝ)) := by
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log (n : ℝ) := one_lt_log_of_three_le hn_real
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hexp_pow : ∀ q : ℕ, Real.exp ((q : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ q := by
    intro q
    rw [Real.exp_nat_mul, Real.exp_log hn_pos]
  constructor
  · intro hlt
    have hdiv_ge1 : (1 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      have hlog_lt_n : Real.log (n : ℝ) < (n : ℝ) := by
        have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
        linarith
      rw [one_le_div hlog_pos]
      linarith
    set k : ℤ := Int.floor ((n : ℝ) / Real.log (n : ℝ))
    have hk_ge1 : (1 : ℤ) ≤ k := Int.le_floor.mpr (by exact_mod_cast hdiv_ge1)
    let q : ℕ := k.toNat
    have hq_ge1 : 1 ≤ q := by omega
    have hq_cast : (q : ℝ) = (k : ℝ) := by
      have : (q : ℤ) = k := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_le : (q : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [hq_cast]
      exact Int.floor_le _
    have hql_le_n : (q : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := (le_div_iff₀ hlog_pos).mp hq_le
    have hrem : (q : ℝ) * ((n : ℝ) - (q : ℝ) * Real.log (n : ℝ)) < 1 := by
      simpa [logarithmicRemainderTerm, k, hq_cast] using hlt
    have hn_lt : (n : ℝ) < (q : ℝ) * Real.log (n : ℝ) + 1 / (q : ℝ) := by
      have h1 : (n : ℝ) - (q : ℝ) * Real.log (n : ℝ) < 1 / (q : ℝ) := by
        rw [lt_div_iff₀ hq_pos]
        linarith
      linarith
    refine ⟨q, hq_ge1, ?_, ?_⟩
    · rw [← hexp_pow q]
      exact Real.exp_le_exp.mpr hql_le_n
    · rw [← hexp_pow q, ← Real.exp_add]
      exact Real.exp_lt_exp.mpr hn_lt
  · rintro ⟨q, hq_ge1, hlb, hub⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hql_le_n : (q : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) := by
      rw [← hexp_pow q] at hlb
      exact Real.exp_le_exp.mp hlb
    have hn_lt : (n : ℝ) < (q : ℝ) * Real.log (n : ℝ) + 1 / (q : ℝ) := by
      rw [← hexp_pow q, ← Real.exp_add] at hub
      exact Real.exp_lt_exp.mp hub
    have hinv_le1 : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast hq_ge1
    have hdiv_ge : (q : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) :=
      (le_div_iff₀ hlog_pos).mpr hql_le_n
    have hdiv_lt : (n : ℝ) / Real.log (n : ℝ) < (q : ℝ) + 1 := by
      rw [div_lt_iff₀ hlog_pos]
      nlinarith
    have hfloor : Int.floor ((n : ℝ) / Real.log (n : ℝ)) = (q : ℤ) := by
      rw [Int.floor_eq_iff]
      exact ⟨by exact_mod_cast hdiv_ge, by exact_mod_cast hdiv_lt⟩
    dsimp only [logarithmicRemainderTerm]
    rw [hfloor]
    push_cast
    have h1 : (n : ℝ) - (q : ℝ) * Real.log (n : ℝ) < 1 / (q : ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hq_pos
    rwa [mul_one_div_cancel (ne_of_gt hq_pos)] at h2

/-- Uniqueness per `q`-level: at most one integer `n ≥ 8` with `⌊n / log n⌋ = q` can satisfy
`logarithmicRemainderTerm n < 1`. -/
lemma unique_hit_per_q {n₁ n₂ : ℕ} (hn₁ : 8 ≤ n₁) (h12 : n₁ < n₂)
    (hq : Int.floor ((n₁ : ℝ) / Real.log (n₁ : ℝ)) = Int.floor ((n₂ : ℝ) / Real.log (n₂ : ℝ))) :
    1 ≤ logarithmicRemainderTerm n₂ := by
  have hn₁_real : (8 : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn₂_real : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast h12
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by linarith
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by linarith
  have hlog1_gt2 : 2 < Real.log (n₁ : ℝ) :=
    lt_of_lt_of_le two_lt_log_eight (Real.log_le_log (by norm_num) hn₁_real)
  have hlog1_pos : 0 < Real.log (n₁ : ℝ) := by linarith
  set q : ℤ := Int.floor ((n₂ : ℝ) / Real.log (n₂ : ℝ))
  have hq_eq1 : Int.floor ((n₁ : ℝ) / Real.log (n₁ : ℝ)) = q := hq
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by
    have h8 : (2 : ℝ) ≤ (n₁ : ℝ) / Real.log (n₁ : ℝ) := by
      have hdiv8 : (8 : ℝ) / Real.log 8 ≤ (n₁ : ℝ) / Real.log (n₁ : ℝ) := by
        rcases eq_or_lt_of_le hn₁_real with h | h
        · rw [← h]
        · exact le_of_lt (div_log_strictMono (by norm_num) h)
      have hlog8_lt4 : Real.log 8 < 4 := by
        have h1 : Real.log 8 ≤ 8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
        have h2 : Real.log 8 = 3 * Real.log 2 := by
          have : (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
          rw [this, Real.log_pow]
          norm_num
        have hlog2_lt1 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        linarith
      have h8_ge2 : (2 : ℝ) ≤ (8 : ℝ) / Real.log 8 := by
        rw [le_div_iff₀ (by linarith [two_lt_log_eight])]
        linarith
      linarith
    have hq_int : (2 : ℤ) ≤ q := by
      rw [← hq_eq1]
      exact Int.le_floor.mpr (by exact_mod_cast h8)
    exact_mod_cast hq_int
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq_le1 : (q : ℝ) ≤ (n₁ : ℝ) / Real.log (n₁ : ℝ) := by
    rw [← hq_eq1]
    exact Int.floor_le _
  have hql1_le : (q : ℝ) * Real.log (n₁ : ℝ) ≤ (n₁ : ℝ) := (le_div_iff₀ hlog1_pos).mp hq_le1
  have hratio_pos : 0 < (n₂ : ℝ) / (n₁ : ℝ) := div_pos hn₂_pos hn₁_pos
  have hlog_diff : Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ) ≤ ((n₂ : ℝ) - (n₁ : ℝ)) / (n₁ : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hratio_pos
    rw [Real.log_div (ne_of_gt hn₂_pos) (ne_of_gt hn₁_pos)] at h1
    have h2 : (n₂ : ℝ) / (n₁ : ℝ) - 1 = ((n₂ : ℝ) - (n₁ : ℝ)) / (n₁ : ℝ) := by field_simp
    linarith
  have hq_div_le : (q : ℝ) / (n₁ : ℝ) ≤ 1 / Real.log (n₁ : ℝ) := by
    rw [div_le_div_iff₀ hn₁_pos hlog1_pos]
    linarith
  have hinv_lt : 1 / Real.log (n₁ : ℝ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hlog1_pos (by norm_num)]
    linarith
  have hrem_ge : (1 / 2 : ℝ) ≤ (n₂ : ℝ) - (q : ℝ) * Real.log (n₂ : ℝ) := by
    have h1 : (q : ℝ) * (Real.log (n₂ : ℝ) - Real.log (n₁ : ℝ)) ≤
        ((q : ℝ) / (n₁ : ℝ)) * ((n₂ : ℝ) - (n₁ : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hlog_diff (le_of_lt hq_pos)
      have heq : (q : ℝ) * (((n₂ : ℝ) - (n₁ : ℝ)) / (n₁ : ℝ)) =
          ((q : ℝ) / (n₁ : ℝ)) * ((n₂ : ℝ) - (n₁ : ℝ)) := by ring
      linarith
    have h2 : ((q : ℝ) / (n₁ : ℝ)) * ((n₂ : ℝ) - (n₁ : ℝ)) ≤
        (1 / 2 : ℝ) * ((n₂ : ℝ) - (n₁ : ℝ)) := by
      have : (q : ℝ) / (n₁ : ℝ) ≤ 1 / 2 := by linarith
      nlinarith
    linarith
  dsimp only [logarithmicRemainderTerm]
  change 1 ≤ (q : ℝ) * ((n₂ : ℝ) - (q : ℝ) * Real.log (n₂ : ℝ))
  nlinarith

/-- Existence and uniqueness of the Lambert root `t_q ≥ 3` solving `t_q = q * Real.log t_q`
for every `q ≥ 3`. -/
lemma existsUnique_lambert_root {q : ℕ} (hq : 3 ≤ q) :
    ∃! t : ℝ, 3 ≤ t ∧ t = (q : ℝ) * Real.log t := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let B : ℝ := Real.exp (3 * (q : ℝ))
  have h3_le_B : (3 : ℝ) ≤ B := by
    have h1 : 3 * (q : ℝ) + 1 ≤ Real.exp (3 * (q : ℝ)) := Real.add_one_le_exp _
    linarith
  let g : ℝ → ℝ := fun t => t - (q : ℝ) * Real.log t
  have hcont : ContinuousOn g (Set.Icc 3 B) := by
    refine continuousOn_id.sub (continuousOn_const.mul ?_)
    refine Real.continuousOn_log.mono ?_
    intro t ht
    have : 3 ≤ t := ht.1
    exact ne_of_gt (by linarith)
  have hg3 : g 3 ≤ 0 := by
    dsimp only [g]
    have h1 : 1 < Real.log 3 := one_lt_log_three
    nlinarith
  have hgB : 0 ≤ g B := by
    dsimp only [g, B]
    rw [Real.log_exp]
    have hexpq : (q : ℝ) + 1 ≤ Real.exp (q : ℝ) := Real.add_one_le_exp (q : ℝ)
    have hexp3 : Real.exp (3 * (q : ℝ)) = Real.exp (q : ℝ) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hexp3]
    have hpow : ((q : ℝ) + 1) ^ 3 ≤ Real.exp (q : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hexpq 3
    have hpoly : (q : ℝ) * (3 * (q : ℝ)) ≤ ((q : ℝ) + 1) ^ 3 := by
      have hdiff : ((q : ℝ) + 1) ^ 3 - (q : ℝ) * (3 * (q : ℝ)) =
          (q : ℝ) ^ 3 + 3 * (q : ℝ) + 1 := by ring
      have hpos : (0 : ℝ) ≤ (q : ℝ) ^ 3 + 3 * (q : ℝ) + 1 := by positivity
      linarith
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 3) (g B) := ⟨hg3, hgB⟩
  obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc h3_le_B hcont h0_mem
  have ht_eq : t = (q : ℝ) * Real.log t := sub_eq_zero.mp hgt
  refine ⟨t, ⟨ht_mem.1, ht_eq⟩, ?_⟩
  rintro s ⟨hs3, hs_eq⟩
  have hlogt_pos : 0 < Real.log t := by linarith [one_lt_log_of_three_le ht_mem.1]
  have hlogs_pos : 0 < Real.log s := by linarith [one_lt_log_of_three_le hs3]
  have hdiv_eq : s / Real.log s = t / Real.log t := by
    rw [div_eq_iff (ne_of_gt hlogs_pos)]
    have ht_div : t / Real.log t = (q : ℝ) := (div_eq_iff (ne_of_gt hlogt_pos)).mpr ht_eq
    rw [ht_div]
    exact hs_eq
  rcases lt_trichotomy s t with hlt | heq | hgt'
  · exact absurd hdiv_eq (ne_of_lt (div_log_strictMono hs3 hlt))
  · exact heq
  · exact absurd hdiv_eq.symm (ne_of_lt (div_log_strictMono ht_mem.1 hgt'))

/-- Sufficient shrinking-target condition (formalizing `@sarrazola` note #488175):
if `t ≥ 3` solves `t = q * Real.log t` (`q ≥ 3`) and `1 - 1 / q < Int.fract t`,
then `n = Nat.ceil t` satisfies `q < n` and `logarithmicRemainderTerm n < 1`. -/
lemma ceil_hit_of_fract_gt {q : ℕ} (hq : 3 ≤ q) {t : ℝ} (ht3 : 3 ≤ t)
    (ht_eq : t = (q : ℝ) * Real.log t) (hfract : 1 - 1 / (q : ℝ) < Int.fract t) :
    q < Nat.ceil t ∧ 1 < Nat.ceil t ∧ logarithmicRemainderTerm (Nat.ceil t) < 1 := by
  have hq_real : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have ht_pos : 0 < t := by linarith
  have hlogt_gt1 : 1 < Real.log t := one_lt_log_of_three_le ht3
  have ht_gt_q : (q : ℝ) < t := by nlinarith
  set n : ℕ := Nat.ceil t
  have ht_le_n : t ≤ (n : ℝ) := Nat.le_ceil t
  have hq_lt_n : q < n := by
    have : (q : ℝ) < (n : ℝ) := lt_of_lt_of_le ht_gt_q ht_le_n
    exact_mod_cast this
  have h1_lt_n : 1 < n := by omega
  have hfract_pos : 0 < Int.fract t := by
    have : 1 / (q : ℝ) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]
      linarith
    linarith
  have hfloor_nonneg : 0 ≤ Int.floor t := Int.floor_nonneg.mpr (by linarith)
  have hfloor_lt_t : (Int.floor t : ℝ) < t := by
    have : Int.fract t = t - (Int.floor t : ℝ) := rfl
    linarith
  have ht_lt_succ : t < (Int.floor t : ℝ) + 1 := Int.lt_floor_add_one t
  have hn_eq : (n : ℝ) = (Int.floor t : ℝ) + 1 := by
    have hnat_eq : n = (Int.floor t).toNat + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      have hcast : ((Int.floor t).toNat : ℝ) = (Int.floor t : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfloor_nonneg
      constructor
      · push_cast
        rw [hcast]
        linarith
      · push_cast
        rw [hcast]
        linarith
    rw [hnat_eq]
    push_cast
    have hcast : ((Int.floor t).toNat : ℝ) = (Int.floor t : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hfloor_nonneg
    rw [hcast]
  have hgap_lt : (n : ℝ) - t < 1 / (q : ℝ) := by
    have : Int.fract t = t - (Int.floor t : ℝ) := rfl
    linarith
  have hlogn_ge : Real.log t ≤ Real.log (n : ℝ) := Real.log_le_log ht_pos ht_le_n
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := lt_of_lt_of_le hlogt_gt1 hlogn_ge
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hdiv_ge : (q : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have ht_div : (q : ℝ) = t / Real.log t := by
      rw [eq_div_iff (by linarith)]
      linarith
    rw [ht_div]
    rcases eq_or_lt_of_le ht_le_n with h | h
    · rw [h]
    · exact le_of_lt (div_log_strictMono ht3 h)
  have hrem_le_gap : (n : ℝ) - (q : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) - t := by
    have : (q : ℝ) * Real.log t ≤ (q : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left hlogn_ge (le_of_lt hq_pos)
    linarith
  have hdiv_lt : (n : ℝ) / Real.log (n : ℝ) < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hlogn_pos]
    have hinv_le1 : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      linarith
    nlinarith
  have hfloor_q : Int.floor ((n : ℝ) / Real.log (n : ℝ)) = (q : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hdiv_ge, by exact_mod_cast hdiv_lt⟩
  have hrem_lt1 : logarithmicRemainderTerm n < 1 := by
    dsimp only [logarithmicRemainderTerm]
    rw [hfloor_q]
    push_cast
    have h1 : (n : ℝ) - (q : ℝ) * Real.log (n : ℝ) < 1 / (q : ℝ) := lt_of_le_of_lt hrem_le_gap hgap_lt
    have h2 := mul_lt_mul_of_pos_left h1 hq_pos
    rwa [mul_one_div_cancel (ne_of_gt hq_pos)] at h2
  exact ⟨hq_lt_n, h1_lt_n, hrem_lt1⟩

/-- Necessary shrinking-target condition (formalizing `@sarrazola` note #488175):
for `q ≥ 5` with Lambert root `t_q ≥ 3`, any integer hit `n ≥ 8` at level `q` must be
`n = Nat.ceil t_q` and satisfy `(Nat.ceil t_q : ℝ) - t_q < 2 / q`. -/
lemma small_gap_of_hit {q n : ℕ} (hq : 5 ≤ q) (hn : 8 ≤ n) {t : ℝ} (ht3 : 3 ≤ t)
    (ht_eq : t = (q : ℝ) * Real.log t)
    (hfloor : Int.floor ((n : ℝ) / Real.log (n : ℝ)) = (q : ℤ))
    (hhit : logarithmicRemainderTerm n < 1) :
    n = Nat.ceil t ∧ (Nat.ceil t : ℝ) - t < 2 / (q : ℝ) := by
  have hq_real : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hn_real : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := by linarith [one_lt_log_of_three_le ht3]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith [one_lt_log_of_three_le (by linarith : (3 : ℝ) ≤ n)]
  have hq_le_div : (q : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have := Int.floor_le ((n : ℝ) / Real.log (n : ℝ))
    rw [hfloor] at this
    exact_mod_cast this
  have ht_div : t / Real.log t = (q : ℝ) := (div_eq_iff (ne_of_gt hlogt_pos)).mpr ht_eq
  have ht_le_n : t ≤ (n : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hdiv := div_log_strictMono (by linarith : (3 : ℝ) ≤ n) hlt
    linarith
  have h8_lt_t : (8 : ℝ) < t := by
    by_contra hle
    push Not at hle
    have hdiv8 : (8 : ℝ) / Real.log 8 < 4 := by
      rw [div_lt_iff₀ (by linarith [two_lt_log_eight])]
      linarith [two_lt_log_eight]
    have ht_le_div8 : t / Real.log t ≤ (8 : ℝ) / Real.log 8 := by
      rcases eq_or_lt_of_le hle with h | h
      · rw [h]
      · exact le_of_lt (div_log_strictMono ht3 h)
    linarith
  have hlogt_gt2 : 2 < Real.log t :=
    lt_trans two_lt_log_eight (Real.log_lt_log (by norm_num) h8_lt_t)
  have hrem_lt : (q : ℝ) * ((n : ℝ) - (q : ℝ) * Real.log (n : ℝ)) < 1 := by
    simpa [logarithmicRemainderTerm, hfloor] using hhit
  have hlog_diff : Real.log (n : ℝ) - Real.log t ≤ ((n : ℝ) - t) / t := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hn_pos ht_pos)
    rw [Real.log_div (ne_of_gt hn_pos) (ne_of_gt ht_pos)] at h1
    have h2 : (n : ℝ) / t - 1 = ((n : ℝ) - t) / t := by field_simp
    linarith
  have hgap_lb : ((n : ℝ) - t) * (1 / 2) ≤ (n : ℝ) - (q : ℝ) * Real.log (n : ℝ) := by
    have hqt : (q : ℝ) / t = 1 / Real.log t := by
      conv_lhs => rw [ht_eq]
      field_simp
    have hinv_lt : (q : ℝ) / t < 1 / 2 := by
      rw [hqt, div_lt_div_iff₀ hlogt_pos (by norm_num)]
      linarith
    have h1 : (q : ℝ) * (Real.log (n : ℝ) - Real.log t) ≤ ((q : ℝ) / t) * ((n : ℝ) - t) := by
      have := mul_le_mul_of_nonneg_left hlog_diff (le_of_lt hq_pos)
      have heq : (q : ℝ) * (((n : ℝ) - t) / t) = ((q : ℝ) / t) * ((n : ℝ) - t) := by ring
      linarith
    have h2 : ((q : ℝ) / t) * ((n : ℝ) - t) ≤ (1 / 2 : ℝ) * ((n : ℝ) - t) := by nlinarith
    linarith
  have hgap_lt : (n : ℝ) - t < 2 / (q : ℝ) := by
    have h1 : (q : ℝ) * (((n : ℝ) - t) * (1 / 2)) < 1 := by nlinarith
    rw [lt_div_iff₀ hq_pos]
    linarith
  have hn_lt_succ : (n : ℝ) < t + 1 := by
    have h2q : 2 / (q : ℝ) < 1 := by
      rw [div_lt_one hq_pos]
      linarith
    linarith
  have hn_eq_ceil : n = Nat.ceil t := by
    symm
    rw [Nat.ceil_eq_iff (by omega)]
    have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    exact ⟨by linarith, ht_le_n⟩
  refine ⟨hn_eq_ceil, ?_⟩
  rwa [← hn_eq_ceil]

/-- Hypothesis `H1` (Provable Fejér Kernel Off-Peak Bound):
for every `q ≥ 3` and every real `x`, if `Int.fract x ≤ 1 - 1 / q` (so `x + 1 / (2q)` stays
at distance at least `1 / (2q)` from `ℤ`), then the Fejér kernel of order `H = 2 * q^2`
satisfies `K_H(x + 1 / (2q)) < 1 / 2`. -/
def H1 : Prop :=
  ∀ (q : ℕ), 3 ≤ q → ∀ x : ℝ, Int.fract x ≤ 1 - 1 / (q : ℝ) →
    1 + 2 * ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
      (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
        Real.cos (2 * Real.pi * (h : ℝ) * (x + 1 / (2 * (q : ℝ)))) < 1 / 2

/-- Hypothesis `H2` (Open Shrinking-Target Exponential-Sum Non-Concentration for Lambert Roots `t_q`):
for every `Q ≥ 3`, there exists `M ≥ Q` such that the Fejér-weighted cosine sum over `q ∈ [Q, M]`
at the unique Lambert roots `t_q = q * Real.log t_q` does not fall below `- (M - Q + 1) / 4`. -/
def H2 : Prop :=
  ∀ Q : ℕ, 3 ≤ Q → ∃ M : ℕ, Q ≤ M ∧
    ∀ t : ℕ → ℝ, (∀ q, Q ≤ q → q ≤ M → 3 ≤ t q ∧ t q = (q : ℝ) * Real.log (t q)) →
      -(((M - Q + 1 : ℕ) : ℝ) / 4) ≤
        ∑ q ∈ Finset.Icc Q M,
          ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
            (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
              Real.cos (2 * Real.pi * (h : ℝ) * (t q + 1 / (2 * (q : ℝ))))

/-- Main reduction theorem: Fejér kernel off-peak bound `H1` and exponential-sum
non-concentration `H2` together imply `OMA.S_mo_515540.main`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_515540.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro N
  let Q : ℕ := max 3 (N + 1)
  have hQ3 : 3 ≤ Q := le_max_left 3 (N + 1)
  obtain ⟨M, hQM, hM⟩ := h2 Q hQ3
  let t : ℕ → ℝ := fun q =>
    if hq : 3 ≤ q then (existsUnique_lambert_root hq).exists.choose else 3
  have ht_spec : ∀ q, Q ≤ q → q ≤ M → 3 ≤ t q ∧ t q = (q : ℝ) * Real.log (t q) := by
    intro q hQq _
    have hq3 : 3 ≤ q := le_trans hQ3 hQq
    simpa [t, hq3] using (existsUnique_lambert_root hq3).exists.choose_spec
  have hsum_lb := hM t ht_spec
  have hex_q : ∃ q ∈ Finset.Icc Q M, 1 - 1 / (q : ℝ) < Int.fract (t q) := by
    by_contra hall
    push Not at hall
    have hterm : ∀ q ∈ Finset.Icc Q M,
        ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
          (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
            Real.cos (2 * Real.pi * (h : ℝ) * (t q + 1 / (2 * (q : ℝ)))) < -(1 / 4 : ℝ) := by
      intro q hq
      have hq3 : 3 ≤ q := le_trans hQ3 (Finset.mem_Icc.mp hq).1
      have hK := h1 q hq3 (t q) (hall q hq)
      linarith
    have hne : (Finset.Icc Q M).Nonempty := ⟨Q, Finset.mem_Icc.mpr ⟨le_refl Q, hQM⟩⟩
    have hsum_lt :
        ∑ q ∈ Finset.Icc Q M,
          ∑ h ∈ Finset.Icc (1 : ℕ) (2 * q ^ 2),
            (1 - (h : ℝ) / ((2 * q ^ 2 + 1 : ℕ) : ℝ)) *
              Real.cos (2 * Real.pi * (h : ℝ) * (t q + 1 / (2 * (q : ℝ)))) <
        ∑ _q ∈ Finset.Icc Q M, (-(1 / 4 : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne hterm
    have hconst : ∑ _q ∈ Finset.Icc Q M, (-(1 / 4 : ℝ)) = -(((M - Q + 1 : ℕ) : ℝ) / 4) := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : M + 1 - Q = M - Q + 1 := by omega
      rw [hcard]
      ring
    linarith
  obtain ⟨q, hq_mem, hfract⟩ := hex_q
  have hQq : Q ≤ q := (Finset.mem_Icc.mp hq_mem).1
  have hqM : q ≤ M := (Finset.mem_Icc.mp hq_mem).2
  have hq3 : 3 ≤ q := le_trans hQ3 hQq
  obtain ⟨ht3, ht_eq⟩ := ht_spec q hQq hqM
  obtain ⟨hq_lt_n, h1_lt_n, hrem_lt1⟩ := ceil_hit_of_fract_gt hq3 ht3 ht_eq hfract
  refine ⟨Nat.ceil (t q), ⟨h1_lt_n, hrem_lt1⟩, ?_⟩
  have hN_lt_q : N < q := lt_of_lt_of_le (Nat.lt_succ_self N) (le_trans (le_max_right 3 (N + 1)) hQq)
  exact lt_trans hN_lt_q hq_lt_n

end OMA.R_mo_515540_R1
