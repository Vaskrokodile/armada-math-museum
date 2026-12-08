import OMAStatements.S_mo_85443
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-85443
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>mod=2;pair_eq=>const</ACT><OBS><OK=1><SOLVED=1>mod=2;pair
-/

open OMA.S_mo_85443

theorem OMA.solution : type_of% @OMA.S_mo_85443.main := by
  intro c
  have hadd_zero : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  have hself : ∀ x : ZMod 2, x + x = 0 := by decide
  constructor
  · intro h f
    fin_cases f
    · rfl
    · have h23 := h 2 3 (by decide)
      simp [Fin.sum_univ_four] at h23
      exact (hadd_zero _ _ h23).symm
    · have h13 := h 1 3 (by decide)
      simp [Fin.sum_univ_four] at h13
      exact (hadd_zero _ _ h13).symm
    · have h12 := h 1 2 (by decide)
      simp [Fin.sum_univ_four] at h12
      exact (hadd_zero _ _ h12).symm
  · intro hc i j hij
    have hrew : (∑ f : Fin 4, if f ≠ i ∧ f ≠ j then c f else 0) =
        ∑ f : Fin 4, if f ≠ i ∧ f ≠ j then c 0 else 0 := by
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs
      · exact hc f
      · rfl
    rw [hrew]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, hself] at hij ⊢
