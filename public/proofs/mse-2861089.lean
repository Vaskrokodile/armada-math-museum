import OMAStatements.S_mse_2861089
import Mathlib

private lemma ramsey_aux {V : Type} [DecidableEq V] (colour : V → V → Bool)
    (hsym : ∀ x y, colour x y = colour y x) :
    ∀ n a b : ℕ, a + b = n → ∀ s : Finset V, (a + b).choose a ≤ s.card →
      (∃ t ⊆ s, a + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour true t) ∨
      (∃ t ⊆ s, b + 1 ≤ t.card ∧ OMA.S_mse_2861089.monochromatic colour false t) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hab s hs
    cases a with
    | zero =>
      simp only [Nat.zero_add, Nat.choose_zero_right] at hs
      rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨v, hv⟩
      left
      refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
      intro x hx y hy hne
      simp only [Finset.mem_singleton] at hx hy
      exact absurd (hx.trans hy.symm) hne
    | succ a' =>
      cases b with
      | zero =>
        simp only [Nat.add_zero, Nat.choose_self] at hs
        rcases Finset.card_pos.mp (by omega : 0 < s.card) with ⟨v, hv⟩
        right
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp, ?_⟩
        intro x hx y hy hne
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hne
      | succ b' =>
        have hs_pos : 0 < s.card := by
          have hch : 0 < (a' + 1 + (b' + 1)).choose (a' + 1) := Nat.choose_pos (by omega)
          omega
        rcases Finset.card_pos.mp hs_pos with ⟨v, hv⟩
        let s' := s.erase v
        let sT := s'.filter fun w => colour v w = true
        let sF := s'.filter fun w => colour v w = false
        have hpart : sT.card + sF.card = s'.card := by
          have hdisj : Disjoint sT sF := by
            rw [Finset.disjoint_left]
            intro w hwT hwF
            simp only [sT, sF, Finset.mem_filter] at hwT hwF
            rw [hwT.2] at hwF
            exact absurd hwF.2 (by decide)
          have hunion : sT ∪ sF = s' := by
            ext w
            simp only [sT, sF, Finset.mem_union, Finset.mem_filter]
            cases colour v w <;> simp
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hs'_card : s'.card = s.card - 1 := Finset.card_erase_of_mem hv
        have hpascal : (a' + 1 + (b' + 1)).choose (a' + 1) =
            (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) := by
          rw [show a' + 1 + (b' + 1) = (a' + 1 + b') + 1 by omega, Nat.choose_succ_succ]
          rw [show a' + 1 + b' = a' + (b' + 1) by omega]
        have hsum_le : (a' + (b' + 1)).choose a' + (a' + 1 + b').choose (a' + 1) ≤ sT.card + sF.card + 1 := by
          omega
        by_cases hT : (a' + (b' + 1)).choose a' ≤ sT.card
        · rcases ih (a' + (b' + 1)) (by omega) a' (b' + 1) rfl sT hT with
            ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
          · left
            have hv_notin : v ∉ t := fun hvt => by
              have := hts hvt
              simp [sT, s'] at this
            refine ⟨insert v t, Finset.insert_subset_iff.mpr ⟨hv, hts.trans (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _))⟩, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv_notin]; omega
            · intro x hx y hy hne
              simp only [Finset.mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp (hts hy)).2
              · rw [hsym]; exact (Finset.mem_filter.mp (hts hx)).2
              · exact htm x hx y hy hne
          · right
            exact ⟨t, hts.trans (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _)), htc, htm⟩
        · have hF : (a' + 1 + b').choose (a' + 1) ≤ sF.card := by omega
          rcases ih (a' + 1 + b') (by omega) (a' + 1) b' rfl sF hF with
            ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
          · left
            exact ⟨t, hts.trans (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _)), htc, htm⟩
          · right
            have hv_notin : v ∉ t := fun hvt => by
              have := hts hvt
              simp [sF, s'] at this
            refine ⟨insert v t, Finset.insert_subset_iff.mpr ⟨hv, hts.trans (Finset.filter_subset _ _ |>.trans (Finset.erase_subset _ _))⟩, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv_notin]; omega
            · intro x hx y hy hne
              simp only [Finset.mem_insert] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · exact absurd rfl hne
              · exact (Finset.mem_filter.mp (hts hy)).2
              · rw [hsym]; exact (Finset.mem_filter.mp (hts hx)).2
              · exact htm x hx y hy hne

theorem OMA.solution : type_of% @OMA.S_mse_2861089.main := by
  intro V _ colour hsym
  refine ⟨fun a b s hs => ramsey_aux colour hsym (a + b) a b rfl s hs, fun n s hs => ?_⟩
  have hle : (n + n).choose n ≤ 4 ^ n := by
    calc (n + n).choose n ≤ ∑ k ∈ Finset.range (2 * n + 1), (2 * n).choose k := by
          rw [show n + n = 2 * n by omega]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ (2 * n) := Nat.sum_range_choose (2 * n)
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  rcases ramsey_aux colour hsym (n + n) n n rfl s (hle.trans hs) with
    ⟨t, hts, htc, htm⟩ | ⟨t, hts, htc, htm⟩
  · exact ⟨true, t, hts, htc, htm⟩
  · exact ⟨false, t, hts, htc, htm⟩
