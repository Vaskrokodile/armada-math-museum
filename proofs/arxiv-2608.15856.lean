import OMAStatements.S_arxiv_2608_15856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main := by
  classical
  intro k A _ _ _ 𝒜 _ _ h0
  let S₀ : Set A := ⋃ n : ℕ, ⋃ (_ : 0 < n), (𝒜 n : Set A)
  let I : Ideal A := Ideal.span S₀
  have hIFG : I.FG := IsNoetherian.noetherian I
  obtain ⟨S, hS⟩ := hIFG
  have hmem_S₀ : ∀ g ∈ S, ∃ c : A →₀ A, (c.support : Set A) ⊆ S₀ ∧
      (c.sum fun mi r => r * mi) = g := by
    intro g hg
    have hgI : g ∈ I := hS ▸ Ideal.subset_span hg
    exact Submodule.mem_span_set.mp hgI
  let G₀ : Finset A := S.attach.biUnion fun ⟨g, hg⟩ => (hmem_S₀ g hg).choose.support
  have hG₀_sub : ∀ g ∈ G₀, ∃ d : ℕ, 0 < d ∧ g ∈ 𝒜 d := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨⟨s, hs⟩, _, hgs⟩
    have hsup := (hmem_S₀ s hs).choose_spec.1
    have hgS₀ : g ∈ S₀ := hsup hgs
    simpa [S₀] using hgS₀
  have hI_eq : I = Ideal.span (G₀ : Set A) := by
    refine le_antisymm ?_ ?_
    · rw [← hS, Ideal.span_le]
      intro s hs
      have hspec := (hmem_S₀ s hs).choose_spec
      rw [← hspec.2]
      refine Ideal.sum_mem _ fun mi hmi => ?_
      have hmiG : mi ∈ G₀ := Finset.mem_biUnion.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, hmi⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hmiG)
    · rw [Ideal.span_le]
      intro g hg
      obtain ⟨d, hd, hgd⟩ := hG₀_sub g hg
      exact Ideal.subset_span (Set.mem_iUnion.mpr ⟨d, Set.mem_iUnion.mpr ⟨hd, hgd⟩⟩)
  let deg : A → ℕ := fun g => if h : g ∈ G₀ then (hG₀_sub g h).choose else 0
  have hdeg_pos : ∀ g ∈ G₀, 0 < deg g := fun g hg => by
    simp only [deg, dif_pos hg]
    exact (hG₀_sub g hg).choose_spec.1
  have hdeg_mem : ∀ g ∈ G₀, g ∈ 𝒜 (deg g) := fun g hg => by
    simp only [deg, dif_pos hg]
    exact (hG₀_sub g hg).choose_spec.2
  have hdecomp_comp : ∀ (n : ℕ), 0 < n → ∀ x ∈ 𝒜 n,
      ∃ f : A → A, ∑ g ∈ G₀, (if deg g ≤ n then (DirectSum.decompose 𝒜 (f g) (n - deg g) : A) * g else 0) = x := by
    intro n hn x hx
    have hxI : x ∈ I := Ideal.subset_span (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, hx⟩⟩)
    rw [hI_eq] at hxI
    obtain ⟨f, _, hfx⟩ := Submodule.mem_span_finset.mp hxI
    refine ⟨f, ?_⟩
    have hproj : ∀ g ∈ G₀,
        (DirectSum.decompose 𝒜 (f g * g) n : A) =
        if deg g ≤ n then (DirectSum.decompose 𝒜 (f g) (n - deg g) : A) * g else 0 := by
      intro g hg
      have hfg : f g * g = ∑ j ∈ (DirectSum.decompose 𝒜 (f g)).support,
          (DirectSum.decompose 𝒜 (f g) j : A) * g := by
        conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 (f g), Finset.sum_mul]
      rw [hfg, map_sum, DirectSum.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
      have hterm : ∀ j : ℕ,
          (DirectSum.decompose 𝒜 ((DirectSum.decompose 𝒜 (f g) j : A) * g) n : A) =
          if j + deg g = n then (DirectSum.decompose 𝒜 (f g) j : A) * g else 0 := by
        intro j
        have hmem : (DirectSum.decompose 𝒜 (f g) j : A) * g ∈ 𝒜 (j + deg g) :=
          SetLike.GradedMul.mul_mem (SetLike.coe_mem _) (hdeg_mem g hg)
        split_ifs with heq
        · rw [heq] at hmem
          exact DirectSum.decompose_of_mem_same 𝒜 hmem
        · exact DirectSum.decompose_of_mem_ne 𝒜 hmem (Ne.symm heq)
      simp_rw [hterm]
      split_ifs with hle
      · by_cases hsup : n - deg g ∈ (DirectSum.decompose 𝒜 (f g)).support
        · rw [Finset.sum_eq_single (n - deg g)]
          · simp [Nat.sub_add_cancel hle]
          · intro b _ hb
            rw [if_neg (by omega)]
          · intro habs; exact (habs hsup).elim
        · have hz : (DirectSum.decompose 𝒜 (f g) (n - deg g) : A) = 0 := by
            have := DFinsupp.notMem_support_iff.mp hsup
            simp [this]
          rw [hz, zero_mul]
          refine Finset.sum_eq_zero fun b hb => ?_
          rw [if_neg]
          intro heq
          apply hsup
          rwa [show n - deg g = b by omega]
      · refine Finset.sum_eq_zero fun b _ => ?_
        rw [if_neg (by omega)]
    calc ∑ g ∈ G₀, (if deg g ≤ n then (DirectSum.decompose 𝒜 (f g) (n - deg g) : A) * g else 0)
        = ∑ g ∈ G₀, (DirectSum.decompose 𝒜 (f g * g) n : A) :=
          Finset.sum_congr rfl fun g hg => (hproj g hg).symm
      _ = (DirectSum.decompose 𝒜 (∑ g ∈ G₀, f g * g) n : A) := by
          rw [map_sum, DirectSum.finset_sum_apply, AddSubmonoidClass.coe_finset_sum]
      _ = (DirectSum.decompose 𝒜 x n : A) := by
          have : ∑ g ∈ G₀, f g • g = x := hfx
          simpa [smul_eq_mul] using congrArg (fun y => (DirectSum.decompose 𝒜 y n : A)) this
      _ = x := DirectSum.decompose_of_mem_same 𝒜 hx
  let R : Subalgebra k A := Algebra.adjoin k (G₀ : Set A)
  have hmem_R : ∀ n : ℕ, ∀ x ∈ 𝒜 n, x ∈ R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx
      cases n with
      | zero =>
        have hx0 : x ∈ (𝒜 0 : Set A) := hx
        rw [h0] at hx0
        obtain ⟨c, rfl⟩ := hx0
        exact R.algebraMap_mem c
      | succ m =>
        obtain ⟨f, hfx⟩ := hdecomp_comp (m + 1) (Nat.succ_pos m) x hx
        rw [← hfx]
        refine R.sum_mem fun g hg => ?_
        split_ifs with hle
        · refine R.mul_mem ?_ (Algebra.subset_adjoin hg)
          have hlt : m + 1 - deg g < m + 1 := Nat.sub_lt (Nat.succ_pos m) (hdeg_pos g hg)
          exact ih (m + 1 - deg g) hlt _ (SetLike.coe_mem _)
        · exact R.zero_mem
  have htop : R = ⊤ := by
    rw [eq_top_iff]
    intro a _
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact R.sum_mem fun n _ => hmem_R n _ (SetLike.coe_mem _)
  refine ⟨⟨⟨G₀, htop⟩⟩, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      have hsub : 𝒜 0 = LinearMap.range (Algebra.linearMap k A) := by
        ext x
        change x ∈ (𝒜 0 : Set A) ↔ _
        rw [h0]
        rfl
      rw [hsub]
      exact Module.Finite.range (Algebra.linearMap k A)
    | succ m =>
      let M : Submodule k A := ⨆ g ∈ G₀,
        if h : deg g ≤ m + 1 then Submodule.map (LinearMap.mulRight k g) (𝒜 (m + 1 - deg g)) else ⊥
      have hM_fg : M.FG := by
        refine Submodule.fg_biSup G₀ _ fun g hg => ?_
        split_ifs with hle
        · have hlt : m + 1 - deg g < m + 1 := Nat.sub_lt (Nat.succ_pos m) (hdeg_pos g hg)
          have hfg_sub : (𝒜 (m + 1 - deg g)).FG := Module.Finite.iff_fg.mp (ih _ hlt)
          exact hfg_sub.map (LinearMap.mulRight k g)
        · exact Submodule.fg_bot
      have hle_M : 𝒜 (m + 1) ≤ M := by
        intro x hx
        obtain ⟨f, hfx⟩ := hdecomp_comp (m + 1) (Nat.succ_pos m) x hx
        rw [← hfx]
        refine M.sum_mem fun g hg => ?_
        split_ifs with hle
        · refine Submodule.mem_biSup hg ?_
          rw [dif_pos hle]
          exact ⟨_, SetLike.coe_mem _, rfl⟩
        · exact M.zero_mem
      haveI : Module.Finite k M := Module.Finite.iff_fg.mpr hM_fg
      exact Module.Finite.of_injective (Submodule.inclusion hle_M) (Submodule.inclusion_injective hle_M)
