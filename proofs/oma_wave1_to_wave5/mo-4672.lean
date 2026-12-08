import OMAStatements.S_mo_4672
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_phys_25m): <ACT><TOOL=POLY_CHECK>union=p-a,p+a;bd=2d</ACT><EOS>

open OMA.S_mo_4672

theorem OMA.solution : type_of% @OMA.S_mo_4672.main := by
  intro p a hdeg
  let p₁ : Polynomial ℝ := p - Polynomial.C a
  let p₂ : Polynomial ℝ := p + Polynomial.C a
  have hd1 : p₁.natDegree = p.natDegree := Polynomial.natDegree_sub_C
  have hd2 : p₂.natDegree = p.natDegree := Polynomial.natDegree_add_C
  have hp1 : p₁ ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd1
    omega
  have hp2 : p₂ ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hd2
    omega
  have hsub : {x : ℝ | |p.eval x| = a} ⊆ ((p₁.roots.toFinset ∪ p₂.roots.toFinset : Finset ℝ) : Set ℝ) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Multiset.mem_toFinset,
      Polynomial.mem_roots hp1, Polynomial.mem_roots hp2, Polynomial.IsRoot.def,
      p₁, p₂, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C]
    rcases eq_or_eq_neg_of_abs_eq hx with h | h
    · left; linarith
    · right; linarith
  calc
    Set.ncard {x : ℝ | |p.eval x| = a}
      ≤ Set.ncard ((p₁.roots.toFinset ∪ p₂.roots.toFinset : Finset ℝ) : Set ℝ) :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (p₁.roots.toFinset ∪ p₂.roots.toFinset).card := Set.ncard_coe_finset _
    _ ≤ p₁.roots.toFinset.card + p₂.roots.toFinset.card := Finset.card_union_le _ _
    _ ≤ p₁.roots.card + p₂.roots.card :=
        Nat.add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
    _ ≤ p₁.natDegree + p₂.natDegree :=
        Nat.add_le_add (Polynomial.card_roots' p₁) (Polynomial.card_roots' p₂)
    _ = 2 * p.natDegree := by omega
