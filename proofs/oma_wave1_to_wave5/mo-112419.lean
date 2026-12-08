import OMAStatements.S_mo_112419
import Mathlib

open OMA.S_mo_112419

private def ePNat : ℕ ≃ ℕ+ where
  toFun k := ⟨k + 1, Nat.succ_pos k⟩
  invFun m := m.1 - 1
  left_inv k := Nat.add_sub_cancel k 1
  right_inv m := Subtype.ext (Nat.sub_add_cancel m.2)

private lemma ePNat_val (k : ℕ) : (ePNat k : ℕ) = k + 1 := rfl

private lemma summable_prod_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun p : ℕ × ℕ => r ^ p.1 * r ^ p.2) := by
  have hgeom : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 hr1
  refine summable_of_sum_le (fun p => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)) (c := (1 - r)⁻¹ * (1 - r)⁻¹) (fun s => ?_)
  let A := s.image Prod.fst
  let B := s.image Prod.snd
  calc ∑ p ∈ s, r ^ p.1 * r ^ p.2
      ≤ ∑ p ∈ A ×ˢ B, r ^ p.1 * r ^ p.2 := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun p _ _ => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _))
        exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    _ = (∑ a ∈ A, r ^ a) * (∑ b ∈ B, r ^ b) := by
        rw [Finset.sum_product, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
    _ ≤ (1 - r)⁻¹ * (1 - r)⁻¹ := by
        have hA : ∑ a ∈ A, r ^ a ≤ (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeom.sum_le_tsum A (fun n _ => pow_nonneg hr0 n)
        have hB : ∑ b ∈ B, r ^ b ≤ (1 - r)⁻¹ := by
          rw [← tsum_geometric_of_lt_one hr0 hr1]
          exact hgeom.sum_le_tsum B (fun n _ => pow_nonneg hr0 n)
        exact mul_le_mul hA hB (Finset.sum_nonneg (fun b _ => pow_nonneg hr0 b)) (inv_nonneg.mpr (by linarith))

private lemma summable_pnat_mul_pow_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ+ => (m : ℝ) * r ^ (m : ℕ)) := by
  have hprod : Summable (fun p : ℕ × ℕ => r ^ p.1 * r ^ p.2) := summable_prod_pow hr0 hr1
  have hnat : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r ^ k) := by
    refine summable_of_sum_le (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))
      (c := ∑' p : ℕ × ℕ, r ^ p.1 * r ^ p.2) (fun s => ?_)
    let T : Finset (ℕ × ℕ) := s.biUnion (fun k => (Finset.range (k + 1)).image (fun i => (i, k - i)))
    have hle : ∑ k ∈ s, ((k + 1 : ℕ) : ℝ) * r ^ k ≤ ∑ p ∈ T, r ^ p.1 * r ^ p.2 := by
      have hdisj : Set.PairwiseDisjoint (s : Set ℕ) (fun k => (Finset.range (k + 1)).image (fun i => (i, k - i))) := by
        intro k1 _ k2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨i1, hi1, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨i2, hi2, hpeq⟩
        have h1 : i1 < k1 + 1 := Finset.mem_range.mp hi1
        have h2 : i2 < k2 + 1 := Finset.mem_range.mp hi2
        have hp1' : i2 = i1 := congrArg Prod.fst hpeq
        have hp2' : k2 - i2 = k1 - i1 := congrArg Prod.snd hpeq
        omega
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hinj : Set.InjOn (fun i : ℕ => (i, k - i)) ↑(Finset.range (k + 1)) := by
        intro i _ j _ h
        exact congrArg Prod.fst h
      rw [Finset.sum_image (fun i hi j hj h => hinj hi hj h)]
      have hterm : ∀ i ∈ Finset.range (k + 1), r ^ i * r ^ (k - i) = r ^ k := by
        intro i hi
        rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact hle.trans (hprod.sum_le_tsum T (fun p _ => mul_nonneg (pow_nonneg hr0 _) (pow_nonneg hr0 _)))
  rw [← ePNat.summable_iff]
  have hmul : Summable (fun k : ℕ => r * (((k + 1 : ℕ) : ℝ) * r ^ k)) := hnat.mul_left r
  refine hmul.congr (fun k => ?_)
  change r * (((k + 1 : ℕ) : ℝ) * r ^ k) = ((ePNat k : ℕ) : ℝ) * r ^ (ePNat k : ℕ)
  rw [ePNat_val, pow_succ']
  ring

private lemma tsum_pnat_mul_pow {x : ℝ} (hx : |x| < 1) :
    ∑' m : ℕ+, (m : ℝ) * x ^ (m : ℕ) = x / (1 - x) ^ 2 := by
  have hprod_norm : Summable (fun p : ℕ × ℕ => ‖x ^ p.1 * x ^ p.2‖) := by
    have h := summable_prod_pow (abs_nonneg x) hx
    refine h.congr (fun p => ?_)
    rw [norm_mul, norm_pow, norm_pow, Real.norm_eq_abs]
  have hprod : Summable (fun p : ℕ × ℕ => x ^ p.1 * x ^ p.2) := hprod_norm.of_norm
  let eFib : (Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k}) ≃ ℕ × ℕ :=
    Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ => p.1 + p.2)
  have hsig : Summable (fun s : Σ k : ℕ, {p : ℕ × ℕ // p.1 + p.2 = k} => x ^ s.2.1.1 * x ^ s.2.1.2) :=
    eFib.summable_iff.mpr hprod
  have hinner : ∀ k : ℕ,
      Summable (fun p : {p : ℕ × ℕ // p.1 + p.2 = k} => x ^ p.1.1 * x ^ p.1.2) ∧
      (∑' p : {p : ℕ × ℕ // p.1 + p.2 = k}, x ^ p.1.1 * x ^ p.1.2) = ((k + 1 : ℕ) : ℝ) * x ^ k := by
    intro k
    let e : Fin (k + 1) ≃ {p : ℕ × ℕ // p.1 + p.2 = k} :=
      { toFun := fun i => ⟨(i.1, k - i.1), Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)⟩
        invFun := fun p => ⟨p.1.1, by have := p.2; omega⟩
        left_inv := fun i => Fin.ext rfl
        right_inv := fun p => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · dsimp; have := p.2; omega }
    refine ⟨e.summable_iff.mp (hasSum_fintype _).summable, ?_⟩
    rw [← e.tsum_eq, tsum_fintype]
    have hterm : ∀ i : Fin (k + 1), x ^ (e i).1.1 * x ^ (e i).1.2 = x ^ k := by
      intro i
      rw [← pow_add, (e i).2]
    simp_rw [hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsum_nat : ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * x ^ k = (1 - x)⁻¹ * (1 - x)⁻¹ := by
    have h1 : (∑' p : ℕ × ℕ, x ^ p.1 * x ^ p.2) = (1 - x)⁻¹ * (1 - x)⁻¹ := by
      rw [hprod.tsum_prod]
      simp_rw [tsum_mul_left, tsum_geometric_of_abs_lt_one hx, tsum_mul_right, tsum_geometric_of_abs_lt_one hx]
    have h2 : (∑' p : ℕ × ℕ, x ^ p.1 * x ^ p.2) =
        ∑' k : ℕ, ∑' p : {p : ℕ × ℕ // p.1 + p.2 = k}, x ^ p.1.1 * x ^ p.1.2 := by
      rw [← eFib.tsum_eq]
      exact hsig.tsum_sigma' (fun k => (hinner k).1)
    rw [← h1, h2]
    congr 1
    ext k
    exact (hinner k).2.symm
  rw [← ePNat.tsum_eq]
  have heq : (fun k : ℕ => ((ePNat k : ℕ) : ℝ) * x ^ (ePNat k : ℕ)) =
      (fun k : ℕ => x * (((k + 1 : ℕ) : ℝ) * x ^ k)) := by
    ext k
    rw [ePNat_val, pow_succ']
    ring
  rw [heq, tsum_mul_left, hsum_nat]
  have h1x : 1 - x ≠ 0 := by
    have := (abs_lt.mp hx).2
    linarith
  field_simp [h1x]

private lemma lambert_totient (x : ℝ) (hx : |x| < 1) :
    ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x / (1 - x) ^ 2 := by
  let f : ℕ+ × ℕ+ → ℝ := fun p => (Nat.totient p.1 : ℝ) * x ^ ((p.1 : ℕ) * (p.2 : ℕ))
  have habs_summ : Summable (fun m : ℕ+ => (m : ℝ) * |x| ^ (m : ℕ)) :=
    summable_pnat_mul_pow_nonneg (abs_nonneg x) hx
  have hf_norm : Summable (fun p : ℕ+ × ℕ+ => ‖f p‖) := by
    refine summable_of_sum_le (fun p => norm_nonneg _) (c := ∑' m : ℕ+, (m : ℝ) * |x| ^ (m : ℕ)) (fun s => ?_)
    let S := s.image (fun p : ℕ+ × ℕ+ => p.1 * p.2)
    have hsplit : ∑ p ∈ s, ‖f p‖ = ∑ m ∈ S, ∑ p ∈ s.filter (fun p => p.1 * p.2 = m), ‖f p‖ := by
      rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp)]
    rw [hsplit]
    calc ∑ m ∈ S, ∑ p ∈ s.filter (fun p => p.1 * p.2 = m), ‖f p‖
        ≤ ∑ m ∈ S, (m : ℝ) * |x| ^ (m : ℕ) := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          have hterm : ∀ p ∈ s.filter (fun p => p.1 * p.2 = m),
              ‖f p‖ = (Nat.totient (p.1 : ℕ) : ℝ) * |x| ^ (m : ℕ) := by
            intro p hp
            have hpm : (p.1 : ℕ) * (p.2 : ℕ) = (m : ℕ) := congrArg PNat.val (Finset.mem_filter.mp hp).2
            dsimp [f]
            rw [abs_mul, Nat.abs_cast, abs_pow, hpm]
          rw [Finset.sum_congr rfl hterm]
          have hinj : Set.InjOn (fun p : ℕ+ × ℕ+ => (p.1 : ℕ)) ↑(s.filter (fun p => p.1 * p.2 = m)) := by
            intro p hp q hq heq
            dsimp at heq
            have hp' : (p.1 : ℕ) * (p.2 : ℕ) = (m : ℕ) := congrArg PNat.val (Finset.mem_filter.mp hp).2
            have hq' : (q.1 : ℕ) * (q.2 : ℕ) = (m : ℕ) := congrArg PNat.val (Finset.mem_filter.mp hq).2
            have h1 : p.1 = q.1 := Subtype.ext heq
            have h2 : (p.2 : ℕ) = (q.2 : ℕ) := by
              rw [← heq] at hq'
              exact Nat.eq_of_mul_eq_mul_left p.1.pos (hp'.trans hq'.symm)
            exact Prod.ext h1 (Subtype.ext h2)
          have hsub : (s.filter (fun p => p.1 * p.2 = m)).image (fun p : ℕ+ × ℕ+ => (p.1 : ℕ)) ⊆ (m : ℕ).divisors := by
            intro d hd
            rcases Finset.mem_image.mp hd with ⟨p, hp, rfl⟩
            have hpm : (p.1 : ℕ) * (p.2 : ℕ) = (m : ℕ) := congrArg PNat.val (Finset.mem_filter.mp hp).2
            exact Nat.mem_divisors.mpr ⟨⟨p.2, hpm.symm⟩, m.ne_zero⟩
          calc ∑ p ∈ s.filter (fun p => p.1 * p.2 = m), (Nat.totient (p.1 : ℕ) : ℝ) * |x| ^ (m : ℕ)
              = ∑ d ∈ (s.filter (fun p => p.1 * p.2 = m)).image (fun p : ℕ+ × ℕ+ => (p.1 : ℕ)),
                  (Nat.totient d : ℝ) * |x| ^ (m : ℕ) := by
                rw [Finset.sum_image (fun p hp q hq h => hinj hp hq h)]
            _ ≤ ∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ) * |x| ^ (m : ℕ) := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg x) _))
            _ = (m : ℝ) * |x| ^ (m : ℕ) := by
                rw [← Finset.sum_mul]
                have htot : (∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ)) = (m : ℝ) := by
                  exact_mod_cast Nat.sum_totient (m : ℕ)
                rw [htot]
      _ ≤ ∑' m : ℕ+, (m : ℝ) * |x| ^ (m : ℕ) :=
          habs_summ.sum_le_tsum S (fun m _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (abs_nonneg x) _))
  have hf : Summable f := hf_norm.of_norm
  have hLHS : ∑' p : ℕ+ × ℕ+, f p = ∑' n : ℕ+, (Nat.totient n : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
    rw [hf.tsum_prod]
    congr 1
    ext n
    have hxn : |x ^ (n : ℕ)| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg x) hx n.ne_zero
    rw [← ePNat.tsum_eq]
    have heq : (fun k : ℕ => f (n, ePNat k)) =
        (fun k : ℕ => ((Nat.totient n : ℝ) * x ^ (n : ℕ)) * (x ^ (n : ℕ)) ^ k) := by
      ext k
      dsimp only [f]
      rw [ePNat_val, mul_add, mul_one, pow_add, pow_mul]
      ring
    rw [heq, tsum_mul_left, tsum_geometric_of_abs_lt_one hxn, div_eq_mul_inv]
  have hRHS : ∑' p : ℕ+ × ℕ+, f p = x / (1 - x) ^ 2 := by
    let eFib : (Σ m : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = m}) ≃ ℕ+ × ℕ+ :=
      Equiv.sigmaFiberEquiv (fun p : ℕ+ × ℕ+ => p.1 * p.2)
    have hsig : Summable (fun s : Σ m : ℕ+, {p : ℕ+ × ℕ+ // p.1 * p.2 = m} => f s.2.1) :=
      eFib.summable_iff.mpr hf
    have hinner : ∀ m : ℕ+,
        Summable (fun p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m} => f p.1) ∧
        (∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m}, f p.1) = (m : ℝ) * x ^ (m : ℕ) := by
      intro m
      let e : {d : ℕ // d ∈ (m : ℕ).divisors} ≃ {p : ℕ+ × ℕ+ // p.1 * p.2 = m} :=
        { toFun := fun d =>
            have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
            have hd_dvd : d.1 ∣ (m : ℕ) := Nat.dvd_of_mem_divisors d.2
            have hq_pos : 0 < (m : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd m.pos hd_dvd) hd_pos
            ⟨(⟨d.1, hd_pos⟩, ⟨(m : ℕ) / d.1, hq_pos⟩), Subtype.ext (Nat.mul_div_cancel' hd_dvd)⟩
          invFun := fun p =>
            have hpm : (p.1.1 : ℕ) * (p.1.2 : ℕ) = (m : ℕ) := congrArg PNat.val p.2
            ⟨(p.1.1 : ℕ), Nat.mem_divisors.mpr ⟨⟨p.1.2, hpm.symm⟩, m.ne_zero⟩⟩
          left_inv := fun d => Subtype.ext rfl
          right_inv := fun p => by
            apply Subtype.ext
            apply Prod.ext
            · exact Subtype.ext rfl
            · apply Subtype.ext
              have hpm : (p.1.1 : ℕ) * (p.1.2 : ℕ) = (m : ℕ) := congrArg PNat.val p.2
              change (m : ℕ) / (p.1.1 : ℕ) = (p.1.2 : ℕ)
              rw [← hpm, Nat.mul_div_cancel_left _ p.1.1.pos] }
      refine ⟨e.summable_iff.mp (hasSum_fintype _).summable, ?_⟩
      rw [← e.tsum_eq, tsum_fintype]
      have hterm : ∀ d : {d : ℕ // d ∈ (m : ℕ).divisors},
          f (e d).1 = (Nat.totient d.1 : ℝ) * x ^ (m : ℕ) := by
        intro d
        have hpm : ((e d).1.1 : ℕ) * ((e d).1.2 : ℕ) = (m : ℕ) := congrArg PNat.val (e d).2
        dsimp only [f]
        rw [hpm]
        rfl
      simp_rw [hterm]
      rw [Finset.univ_eq_attach, Finset.sum_attach (m : ℕ).divisors (fun d => (Nat.totient d : ℝ) * x ^ (m : ℕ))]
      rw [← Finset.sum_mul]
      have htot : (∑ d ∈ (m : ℕ).divisors, (Nat.totient d : ℝ)) = (m : ℝ) := by
        exact_mod_cast Nat.sum_totient (m : ℕ)
      rw [htot]
    have h1 : (∑' p : ℕ+ × ℕ+, f p) = ∑' m : ℕ+, ∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m}, f p.1 := by
      rw [← eFib.tsum_eq]
      exact hsig.tsum_sigma' (fun m => (hinner m).1)
    rw [h1]
    have hcongr : (fun m : ℕ+ => ∑' p : {p : ℕ+ × ℕ+ // p.1 * p.2 = m}, f p.1) =
        (fun m : ℕ+ => (m : ℝ) * x ^ (m : ℕ)) := by
      ext m
      exact (hinner m).2
    rw [hcongr]
    exact tsum_pnat_mul_pow hx
  exact hLHS.symm.trans hRHS

theorem OMA.solution : type_of% @OMA.S_mo_112419.main := by
  refine ⟨lambert_totient, ?_⟩
  have hhalf := lambert_totient (1 / 2 : ℝ) (by norm_num)
  have hterm : ∀ n : ℕ+,
      (Nat.totient n : ℝ) / (2 ^ (n : ℕ) - 1) =
      (Nat.totient n : ℝ) * (1 / 2 : ℝ) ^ (n : ℕ) / (1 - (1 / 2 : ℝ) ^ (n : ℕ)) := by
    intro n
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℕ) := by positivity
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (n : ℕ) := one_lt_pow₀ (by norm_num) n.ne_zero
    have hden1 : (2 : ℝ) ^ (n : ℕ) - 1 ≠ 0 := by linarith
    have hden2 : (1 : ℝ) - (1 / 2 : ℝ) ^ (n : ℕ) ≠ 0 := by
      have : (1 / 2 : ℝ) ^ (n : ℕ) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) n.ne_zero
      linarith
    rw [one_div, inv_pow]
    field_simp [hden1, hden2, h2pos.ne']
  simp_rw [hterm]
  rw [hhalf]
  norm_num