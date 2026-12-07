import OMAReductions.R_wp_kusner_conjecture_R2
import Mathlib

open OMA.S_wp_kusner_conjecture
open OMA.R_wp_kusner_conjecture_R2
open scoped Classical BigOperators

private lemma l1dist_pos_of_ne {d : ℕ} {x y : Fin d → ℝ} (h : x ≠ y) :
    0 < l1dist x y := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  have hk_pos : 0 < |x k - y k| := abs_pos.mpr (sub_ne_zero.mpr hk)
  have hk_le : |x k - y k| ≤ ∑ j : Fin d, |x j - y j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (x j - y j)) (Finset.mem_univ k)
  exact lt_of_lt_of_le hk_pos hk_le

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 := by
  intro d S hS i
  by_cases hcard : S.card ≤ 2
  · omega
  obtain ⟨r, hr⟩ := hS
  have h1lt : 1 < S.card := by omega
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp h1lt
  have hr_pos : 0 < r := by
    rw [← hr x₀ hx₀ y₀ hy₀ hxy₀]
    exact l1dist_pos_of_ne hxy₀
  let U : Finset ℝ := S.image (fun x => x i)
  have hu₀_ne : U.Nonempty := ⟨x₀ i, Finset.mem_image_of_mem _ hx₀⟩
  let u₀ : ℝ := U.min' hu₀_ne
  have hu₀_mem : u₀ ∈ U := Finset.min'_mem U hu₀_ne
  have hu₀_le : ∀ x ∈ S, u₀ ≤ x i := fun x hx =>
    Finset.min'_le U (x i) (Finset.mem_image_of_mem _ hx)
  let J : Fin d → Finset ℝ := fun j => (S.image (fun x => x j)).erase (x₀ j)
  let Idx := Bool ⊕ (Σ j : {j : Fin d // j ∈ Finset.univ.erase i}, {c : ℝ // c ∈ J j.1})
  let L : (↥S → ℝ) →ₗ[ℝ] (Idx → ℝ) :=
    { toFun := fun v idx => match idx with
        | Sum.inl true => ∑ x : ↥S, v x
        | Sum.inl false => ∑ x : ↥S with x.1 i = u₀, v x
        | Sum.inr ⟨⟨j, _⟩, ⟨c, _⟩⟩ => ∑ x : ↥S with x.1 j = c, v x
      map_add' := by
        intro v w
        ext idx
        rcases idx with (b | ⟨⟨j, _⟩, ⟨c, _⟩⟩)
        · cases b <;> simp [Finset.sum_add_distrib]
        · simp [Finset.sum_add_distrib]
      map_smul' := by
        intro a v
        ext idx
        rcases idx with (b | ⟨⟨j, _⟩, ⟨c, _⟩⟩)
        · cases b <;> simp [Finset.mul_sum]
        · simp [Finset.mul_sum] }
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum0 : ∑ x : ↥S, v x = 0 := congr_fun hv (Sum.inl true)
    have hmin0 : ∑ x : ↥S with x.1 i = u₀, v x = 0 := congr_fun hv (Sum.inl false)
    have hcut : ∀ (j : Fin d) (hj : j ∈ Finset.univ.erase i) (c : ℝ) (hc : c ∈ J j),
        ∑ x : ↥S with x.1 j = c, v x = 0 :=
      fun j hj c hc => congr_fun hv (Sum.inr ⟨⟨j, hj⟩, ⟨c, hc⟩⟩)
    have hcut_all : ∀ (j : Fin d), j ∈ Finset.univ.erase i → ∀ c : ℝ,
        ∑ x : ↥S with x.1 j = c, v x = 0 := by
      intro j hj c
      by_cases hc_img : c ∈ S.image (fun x => x j)
      · by_cases hcx₀ : c = x₀ j
        · subst hcx₀
          have hfib : ∑ x : ↥S, v x =
              ∑ c' ∈ S.image (fun x => x j), ∑ x : ↥S with x.1 j = c', v x :=
            (Finset.sum_fiberwise_of_maps_to
              (s := (Finset.univ : Finset ↥S))
              (t := S.image (fun x : Fin d → ℝ => x j))
              (g := fun x : ↥S => x.1 j)
              (fun x _ => Finset.mem_image_of_mem (fun x : Fin d → ℝ => x j) x.2)
              (f := v)).symm
          rw [hsum0] at hfib
          have hx₀_mem : x₀ j ∈ S.image (fun x => x j) := Finset.mem_image_of_mem _ hx₀
          rw [← Finset.add_sum_erase _ _ hx₀_mem] at hfib
          have hrest : ∑ c' ∈ J j, ∑ x : ↥S with x.1 j = c', v x = 0 :=
            Finset.sum_eq_zero (fun c' hc' => hcut j hj c' hc')
          change 0 = (∑ x : ↥S with x.1 j = x₀ j, v x) +
            ∑ c' ∈ J j, ∑ x : ↥S with x.1 j = c', v x at hfib
          linarith
        · exact hcut j hj c (Finset.mem_erase.mpr ⟨hcx₀, hc_img⟩)
      · have hfilt : (Finset.univ.filter (fun x : ↥S => x.1 j = c)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hxc
          exact hc_img (hxc ▸ Finset.mem_image_of_mem _ x.2)
        rw [hfilt, Finset.sum_empty]
    have hother_zero : ∀ j ∈ Finset.univ.erase i, ∀ x : ↥S,
        ∑ y : ↥S, |x.1 j - y.1 j| * v y = 0 := by
      intro j hj x
      have hfib : ∑ y : ↥S, |x.1 j - y.1 j| * v y =
          ∑ c ∈ S.image (fun z => z j), ∑ y : ↥S with y.1 j = c, |x.1 j - y.1 j| * v y :=
        (Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset ↥S))
          (t := S.image (fun z : Fin d → ℝ => z j))
          (g := fun y : ↥S => y.1 j)
          (fun y _ => Finset.mem_image_of_mem (fun z : Fin d → ℝ => z j) y.2)
          (f := fun y : ↥S => |x.1 j - y.1 j| * v y)).symm
      rw [hfib]
      apply Finset.sum_eq_zero
      intro c _
      have hconst : ∑ y : ↥S with y.1 j = c, |x.1 j - y.1 j| * v y =
          |x.1 j - c| * ∑ y : ↥S with y.1 j = c, v y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        rw [(Finset.mem_filter.mp hy).2]
      rw [hconst, hcut_all j hj c, mul_zero]
    have heig : ∀ x : ↥S, ∑ y : ↥S, |x.1 i - y.1 i| * v y = -r * v x := by
      intro x
      have h1 : ∑ y : ↥S, l1dist x.1 y.1 * v y = -r * v x := by
        rw [← Finset.add_sum_erase Finset.univ (fun y : ↥S => l1dist x.1 y.1 * v y) (Finset.mem_univ x)]
        have hxx : l1dist x.1 x.1 = 0 := by
          simp [l1dist]
        have hxy : ∑ y ∈ Finset.univ.erase x, l1dist x.1 y.1 * v y =
            r * ∑ y ∈ Finset.univ.erase x, v y := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y hy
          have hne : x.1 ≠ y.1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h.symm)
          rw [hr x.1 x.2 y.1 y.2 hne]
        have herase : ∑ y ∈ Finset.univ.erase x, v y = -v x := by
          have hadd := Finset.add_sum_erase Finset.univ v (Finset.mem_univ x)
          linarith
        rw [hxx, zero_mul, zero_add, hxy, herase]
        ring
      have h2 : ∑ y : ↥S, l1dist x.1 y.1 * v y = ∑ y : ↥S, |x.1 i - y.1 i| * v y := by
        simp_rw [l1dist, Finset.sum_mul]
        rw [Finset.sum_comm]
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin d => ∑ y : ↥S, |x.1 j - y.1 j| * v y) (Finset.mem_univ i)]
        have hrest : ∑ j ∈ Finset.univ.erase i, ∑ y : ↥S, |x.1 j - y.1 j| * v y = 0 :=
          Finset.sum_eq_zero (fun j hj => hother_zero j hj x)
        rw [hrest, add_zero]
      linarith
    have hconst_level : ∀ x y : ↥S, x.1 i = y.1 i → v x = v y := by
      intro x y hxy
      have hx := heig x
      have hy := heig y
      rw [hxy] at hx
      have hr0 : r ≠ 0 := ne_of_gt hr_pos
      nlinarith
    have hv_min : ∀ x : ↥S, x.1 i = u₀ → v x = 0 := by
      intro x hx
      have hsum_eq : ∑ y : ↥S with y.1 i = u₀, v y =
          ((Finset.univ.filter (fun y : ↥S => y.1 i = u₀)).card : ℝ) * v x := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro y hy
        exact hconst_level y x ((Finset.mem_filter.mp hy).2.trans hx.symm)
      rw [hmin0] at hsum_eq
      have hpos : 0 < (Finset.univ.filter (fun y : ↥S => y.1 i = u₀)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
      have hposR : (0 : ℝ) < ((Finset.univ.filter (fun y : ↥S => y.1 i = u₀)).card : ℝ) :=
        Nat.cast_pos.mpr hpos
      nlinarith
    have hind : ∀ n : ℕ, ∀ u ∈ U, (U.filter (· < u)).card = n →
        ∀ x : ↥S, x.1 i = u → v x = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hn x hx
        by_cases hu0 : u = u₀
        · exact hv_min x (hx.trans hu0)
        · have hu_gt : u₀ < u := lt_of_le_of_ne (hu₀_le x.1 x.2 |>.trans_eq hx) (Ne.symm hu0)
          obtain ⟨x_min, hx_min_mem, hx_min_val⟩ := Finset.mem_image.mp hu₀_mem
          let xm : ↥S := ⟨x_min, hx_min_mem⟩
          have hxm0 : v xm = 0 := hv_min xm hx_min_val
          have hlt_zero : ∀ y : ↥S, y.1 i < u → v y = 0 := by
            intro y hy_lt
            have hyU : y.1 i ∈ U := Finset.mem_image_of_mem _ y.2
            have hsub : U.filter (· < y.1 i) ⊂ U.filter (· < u) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨y.1 i, Finset.mem_filter.mpr ⟨hyU, hy_lt⟩, ?_⟩
                simp [lt_irrefl]
              · intro z hz
                obtain ⟨hzU, hzy⟩ := Finset.mem_filter.mp hz
                exact Finset.mem_filter.mpr ⟨hzU, hzy.trans hy_lt⟩
            have hcard_lt : (U.filter (· < y.1 i)).card < n := by
              rw [← hn]
              exact Finset.card_lt_card hsub
            exact ih _ hcard_lt (y.1 i) hyU rfl y rfl
          have hdiff : -r * v x = ∑ y : ↥S, (|u - y.1 i| - |u₀ - y.1 i|) * v y := by
            have h1 := heig x
            have h2 := heig xm
            rw [hx] at h1
            have hxm_i : xm.1 i = u₀ := hx_min_val
            rw [hxm_i, hxm0, mul_zero] at h2
            have hsub : ∑ y : ↥S, (|u - y.1 i| * v y - |u₀ - y.1 i| * v y) = -r * v x := by
              rw [Finset.sum_sub_distrib, h1, h2, sub_zero]
            rw [← hsub]
            apply Finset.sum_congr rfl
            intro y _
            ring
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ↥S => y.1 i < u)] at hdiff
          have hpart1 : ∑ y : ↥S with y.1 i < u, (|u - y.1 i| - |u₀ - y.1 i|) * v y = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            rw [hlt_zero y (Finset.mem_filter.mp hy).2, mul_zero]
          have hpart2 : ∑ y : ↥S with ¬ (y.1 i < u), (|u - y.1 i| - |u₀ - y.1 i|) * v y =
              -(u - u₀) * ∑ y : ↥S with ¬ (y.1 i < u), v y := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro y hy
            have hy_ge : u ≤ y.1 i := le_of_not_gt (Finset.mem_filter.mp hy).2
            have hy_ge0 : u₀ ≤ y.1 i := le_of_lt (lt_of_lt_of_le hu_gt hy_ge)
            rw [abs_of_nonpos (sub_nonpos.mpr hy_ge), abs_of_nonpos (sub_nonpos.mpr hy_ge0)]
            ring
          have hsum_ge : ∑ y : ↥S with ¬ (y.1 i < u), v y = 0 := by
            have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : ↥S => y.1 i < u) v
            have hlt_sum : ∑ y : ↥S with y.1 i < u, v y = 0 :=
              Finset.sum_eq_zero (fun y hy => hlt_zero y (Finset.mem_filter.mp hy).2)
            rw [hsum0, hlt_sum, zero_add] at hsplit
            exact hsplit
          rw [hpart1, zero_add, hpart2, hsum_ge, mul_zero] at hdiff
          have hr0 : r ≠ 0 := ne_of_gt hr_pos
          nlinarith
    ext x
    exact hind _ (x.1 i) (Finset.mem_image_of_mem _ x.2) rfl x rfl
  have hfin : Module.finrank ℝ (↥S → ℝ) ≤ Module.finrank ℝ (Idx → ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hL_inj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hfin
  have hcard_idx : Fintype.card Idx = 2 + ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1) := by
    dsimp [Idx]
    rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_sigma]
    congr 1
    simp only [Fintype.card_coe]
    rw [Finset.sum_coe_sort (Finset.univ.erase i) (fun j => (J j).card)]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hx₀)
  omega
