import OMAStatements.S_aist_optimal_komlos_constant

-- Reduction aist-optimal-komlos-constant.R1 of Optimal constant in the Komlós vector-balancing theorem
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The lower bound `K* ≥ 1 + √2` (Kunisky, arXiv:2111.02974) is proved here in full, with his binary-tree
matrices. The upper bound `K* < 6.9013` is split along Section 2.3 of Akbas and Sra, arXiv:2609.27172v2,
for the product-cosine density `p_C(x) = ∏ₖ C⁻¹ cos²(π xₖ / (2C))` on the open cube `(-C, C)^d`:

* `H1` is their Lemma 2.5 (signing from integrated translation loss) for `p_C`: if every input vector `u`
  has `D(u) = (1/12) ∫₀⁶ (6 - t) ‖p_C - p_C(· - t u)‖₁ dt ≤ 1`, some signed sum lies in the open cube.
* `H2` is their Proposition 2.6 (Gaussian comparison): `‖p_C - p_C(· - h)‖₁ ≤ 4 Φ(π ‖h‖₂ / (2C)) - 2`
  when `‖h‖_∞ ≤ C`, written with `4 Φ(a) - 2 = (4 / √(2π)) ∫₀ᵃ exp(-s²/2) ds`.
* `H3` is the scalar inequality `G(π / C₀) ≤ 1` of their (2.14) at `C₀ = 6.90129`. Their constant
  `C_cos ∈ (6.9012574, 6.9012575)` solves `G(π / C) = 1`; at `C₀` the left side is about `1 - 3.98·10⁻⁶`.

`main` derives `Balances 6.90129` from `H1`, `H2`, `H3`, using `‖t u‖_∞ ≤ 6 < C₀` for `t ≤ 6` and
`‖u‖₂ ≤ 1`, and the monotonicity of `Φ`.
-/

namespace OMA.R_aist_optimal_komlos_constant_R1

open MeasureTheory

/-- Akbas–Sra, Lemma 2.5, for the product-cosine density on `(-C, C)^d`: a bounded integrated
translation loss for every input vector gives a signed sum inside the open cube. -/
def H1 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ (d n : ℕ) (v : Fin n → Fin d → ℝ),
    (∀ j, (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * ∫ x : Fin d → ℝ,
      |(∏ k, if |x k| < C then Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C else 0) -
        ∏ k, if |(x - t • v j) k| < C then
          Real.cos (Real.pi * (x - t • v j) k / (2 * C)) ^ 2 / C else 0| ≤ 1) →
    ∃ ε : Fin n → ℝ, (∀ j, ε j = 1 ∨ ε j = -1) ∧ ∀ i, |∑ j, ε j * v j i| < C

/-- Akbas–Sra, Proposition 2.6: the `L¹` distance between the product-cosine density and its
translate by `h` (with `‖h‖_∞ ≤ C`) is at most `4 Φ(π ‖h‖₂ / (2C)) - 2`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∀ (d : ℕ) (h : Fin d → ℝ), (∀ k, |h k| ≤ C) →
    ∫ x : Fin d → ℝ,
      |(∏ k, if |x k| < C then Real.cos (Real.pi * x k / (2 * C)) ^ 2 / C else 0) -
        ∏ k, if |(x - h) k| < C then Real.cos (Real.pi * (x - h) k / (2 * C)) ^ 2 / C else 0| ≤
      4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * Real.sqrt (∑ k, h k ^ 2) / (2 * C)), Real.exp (-(s ^ 2) / 2)

/-- Akbas–Sra, (2.14): `G(π / C₀) ≤ 1` at `C₀ = 6.90129`, where
`G(k) = (1/12) ∫₀⁶ (6 - t) (4 Φ(k t / 2) - 2) dt`. -/
def H3 : Prop :=
  (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
    ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) ≤ 1

open Finset

/-! ### The lower bound: Kunisky's tree matrices -/

/-- The matrix of a binary tree of depth `d`: `2^d` rows (the leaves), columns of Euclidean norm at
most one, and every signing has a row whose signed sum is at least `(1 + √2)(1 - 2^(-d/2))`. -/
lemma tree (d : ℕ) : ∃ (ι κ : Type) (_ : Fintype ι) (_ : Fintype κ),
    Fintype.card κ = 2 ^ d ∧ ∃ v : ι → κ → ℝ, (∀ i, ∑ j, v i j ^ 2 ≤ 1) ∧
      ∀ ε : ι → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) →
        ∃ j, (1 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹ ^ d) ≤ ∑ i, ε i * v i j := by
  induction d with
  | zero =>
    refine ⟨Empty, Unit, inferInstance, inferInstance, by simp, fun i => i.elim,
      fun i => i.elim, ?_⟩
    intro ε _
    exact ⟨(), by simp⟩
  | succ d ih =>
    obtain ⟨ι, κ, hι, hκ, hcard, v, hv, hsign⟩ := ih
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 2 := by positivity
    set r : ℝ := (Real.sqrt 2)⁻¹ with hr
    have hr2 : r ^ 2 = 1 / 2 := by rw [hr, inv_pow, hs]; norm_num
    have key : (1 + Real.sqrt 2) * (1 - r) = r := by
      rw [hr]; field_simp; nlinarith [hs]
    let w : Option (Bool × ι) → Bool × κ → ℝ := fun i j =>
      match i with
      | none => if j.1 then r ^ (d + 1) else -r ^ (d + 1)
      | some p => if p.1 = j.1 then v p.2 j.2 else 0
    refine ⟨Option (Bool × ι), Bool × κ, inferInstance, inferInstance, ?_, w, ?_, ?_⟩
    · rw [Fintype.card_prod, hcard, Fintype.card_bool, pow_succ]; ring
    · intro i
      rcases i with _ | ⟨b, i⟩
      · have hw : ∀ j : Bool × κ, w none j ^ 2 = (1 / 2) ^ (d + 1) := by
          intro j
          have : (r ^ (d + 1)) ^ 2 = (1 / 2) ^ (d + 1) := by
            rw [← pow_mul, mul_comm, pow_mul, hr2]
          simp only [w]
          split_ifs <;> simp [this]
        rw [Finset.sum_congr rfl (fun j _ => hw j), Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, hcard, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        rw [← pow_succ', ← mul_pow]
        norm_num
      · rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases b <;> simp [w, hv i]
    · intro ε hε
      obtain ⟨j, hj⟩ := hsign (fun i => ε (some (decide (ε none = 1), i))) (fun i => hε _)
      refine ⟨(decide (ε none = 1), j), ?_⟩
      have hroot : ε none * w none (decide (ε none = 1), j) = r ^ (d + 1) := by
        rcases hε none with h | h
        · simp [w, h]
        · have : ¬ ((-1 : ℝ) = 1) := by norm_num
          simp [w, h, this]
      have hrest : ∑ p : Bool × ι, ε (some p) * w (some p) (decide (ε none = 1), j) =
          ∑ i, ε (some (decide (ε none = 1), i)) * v i j := by
        rw [Fintype.sum_prod_type, Fintype.sum_bool]
        cases decide (ε none = 1) <;> simp [w]
      rw [Fintype.sum_option, hroot, hrest]
      have hstep : (1 + Real.sqrt 2) * (1 - r ^ (d + 1)) =
          (1 + Real.sqrt 2) * (1 - r ^ d) + r ^ (d + 1) := by
        rw [pow_succ]; linear_combination r ^ d * key
      rw [hstep]
      linarith

/-- Kunisky's lower bound: no constant below `1 + √2` balances every family. -/
lemma lower (K : ℝ) (hK : K < 1 + Real.sqrt 2) :
    ¬ OMA.S_aist_optimal_komlos_constant.Balances K := by
  intro hB
  have hpos : 0 < 1 + Real.sqrt 2 := by positivity
  have hr1 : (Real.sqrt 2)⁻¹ < 1 := by
    have : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact inv_lt_one_of_one_lt₀ this
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hK) hpos) hr1
  obtain ⟨ι, κ, hι, hκ, -, v, hv, hsign⟩ := tree d
  obtain ⟨ε, hε, hbd⟩ := hB (Fintype.card κ) (Fintype.card ι)
    (fun i j => v ((Fintype.equivFin ι).symm i) ((Fintype.equivFin κ).symm j)) (fun i => by
      rw [Equiv.sum_comp (Fintype.equivFin κ).symm
        (fun j => v ((Fintype.equivFin ι).symm i) j ^ 2)]
      exact hv _)
  obtain ⟨j, hj⟩ := hsign (fun i => ε (Fintype.equivFin ι i)) (fun i => hε _)
  have h1 := hbd (Fintype.equivFin κ j)
  have h2 : ∑ i, ε i * v ((Fintype.equivFin ι).symm i)
      ((Fintype.equivFin κ).symm (Fintype.equivFin κ j)) =
      ∑ i, ε (Fintype.equivFin ι i) * v i j := by
    rw [Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp (Fintype.equivFin ι)
      (fun i => ε i * v ((Fintype.equivFin ι).symm i) j)]
    simp
  rw [h2] at h1
  have h3 := (lt_div_iff₀ hpos).1 hd
  have h4 := (abs_le.1 h1).2
  nlinarith

/-! ### The upper bound from `H1`, `H2`, `H3` -/

lemma gauss_mono {a b : ℝ} (hab : a ≤ b) :
    ∫ s in (0 : ℝ)..a, Real.exp (-(s ^ 2) / 2) ≤ ∫ s in (0 : ℝ)..b, Real.exp (-(s ^ 2) / 2) := by
  have hc : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 2) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 a)
    (hc.intervalIntegrable a b)]
  have : 0 ≤ ∫ s in a..b, Real.exp (-(s ^ 2) / 2) :=
    intervalIntegral.integral_nonneg hab (fun _ _ => (Real.exp_pos _).le)
  linarith

lemma gauss_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ ∫ s in (0 : ℝ)..a, Real.exp (-(s ^ 2) / 2) :=
  intervalIntegral.integral_nonneg ha (fun _ _ => (Real.exp_pos _).le)

/-- The integrated translation loss of any `F` obeying the Gaussian comparison is at most `G(π / C)`. -/
lemma loss_le {m : ℕ} (F : (Fin m → ℝ) → ℝ) {C : ℝ} (hC0 : 0 < C) (hC6 : 6 ≤ C)
    (hF : ∀ h : Fin m → ℝ, (∀ k, |h k| ≤ C) → ∫ x, |F x - F (x - h)| ≤
      4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * Real.sqrt (∑ k, h k ^ 2) / (2 * C)), Real.exp (-(s ^ 2) / 2))
    (u : Fin m → ℝ) (hu : ∑ k, u k ^ 2 ≤ 1) :
    (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * ∫ x, |F x - F (x - t • u)| ≤
      (1 / 12 : ℝ) * ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C)), Real.exp (-(s ^ 2) / 2)) := by
  have hc : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 2) := by fun_prop
  have hprim : Continuous fun b : ℝ => ∫ s in (0 : ℝ)..b, Real.exp (-(s ^ 2) / 2) :=
    intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
  have hg : Continuous fun t : ℝ => (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C)), Real.exp (-(s ^ 2) / 2)) := by
    have : Continuous fun t : ℝ => Real.pi * t / (2 * C) := by fun_prop
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul (hprim.comp this))
  have hgnn : ∀ t ∈ Set.uIcc (0 : ℝ) 6, 0 ≤ (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C)), Real.exp (-(s ^ 2) / 2)) := by
    intro t ht
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact mul_nonneg (by linarith [ht.2]) (mul_nonneg (by positivity) (gauss_nonneg (by
      have := ht.1; positivity)))
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 6, (6 - t) * ∫ x, |F x - F (x - t • u)| ≤
      (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C)), Real.exp (-(s ^ 2) / 2)) := by
    intro t ht
    obtain ⟨ht0, ht6⟩ := ht
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have hh : ∀ k, |(t • u) k| ≤ C := by
      intro k
      have hk : u k ^ 2 ≤ 1 :=
        le_trans (Finset.single_le_sum (fun i _ => sq_nonneg (u i)) (Finset.mem_univ k)) hu
      have huk : |u k| ≤ 1 := (sq_le_one_iff_abs_le_one (u k)).1 hk
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg ht0]
      nlinarith [abs_nonneg (u k)]
    refine (hF _ hh).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply gauss_mono
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    have hsum : ∑ k, (t • u) k ^ 2 = t ^ 2 * ∑ k, u k ^ 2 := by
      simp [Pi.smul_apply, mul_pow, Finset.mul_sum]
    rw [hsum]
    calc Real.sqrt (t ^ 2 * ∑ k, u k ^ 2) ≤ Real.sqrt (t ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
      _ = t := Real.sqrt_sq ht0
  by_cases hint : IntervalIntegrable (fun t => (6 - t) * ∫ x, |F x - F (x - t • u)|) volume 0 6
  · have := intervalIntegral.integral_mono_on (by norm_num) hint (hg.intervalIntegrable 0 6) hpt
    linarith
  · rw [intervalIntegral.integral_undef hint]
    have h0 : 0 ≤ ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
        ∫ s in (0 : ℝ)..(Real.pi * t / (2 * C)), Real.exp (-(s ^ 2) / 2)) :=
      intervalIntegral.integral_nonneg (by norm_num) (fun t ht => hgnn t (by
        rw [Set.uIcc_of_le (by norm_num)]; exact ht))
    linarith

lemma upper (h1 : H1) (h2 : H2) (h3 : H3) :
    OMA.S_aist_optimal_komlos_constant.Balances (690129 / 100000) := by
  intro m n v hv
  have hC : (0 : ℝ) < 690129 / 100000 := by norm_num
  obtain ⟨ε, hε, hs⟩ := h1 _ hC m n v (fun j => (loss_le
    (fun x : Fin m → ℝ => ∏ k, if |x k| < 690129 / 100000 then
      Real.cos (Real.pi * x k / (2 * (690129 / 100000))) ^ 2 / (690129 / 100000) else 0)
    hC (by norm_num) (fun h hh => h2 _ hC m h hh) (v j) (hv j)).trans h3)
  exact ⟨ε, hε, fun i => (hs i).le⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_aist_optimal_komlos_constant.main := by
  intro h1 h2 h3
  exact ⟨⟨690129 / 100000, by norm_num, upper h1 h2 h3⟩, fun K hK => lower K hK⟩

end OMA.R_aist_optimal_komlos_constant_R1
