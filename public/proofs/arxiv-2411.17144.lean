import OMAStatements.S_arxiv_2411_17144
import Mathlib

open scoped BigOperators
open LaurentPolynomial

private lemma telescope_T (i : ℤ) (p : ℕ) :
    ((1 : LaurentPolynomial ℤ) - T 1) * ∑ j ∈ Finset.range p, T ((j : ℤ) - i) =
      T (-i) - T ((p : ℤ) - i) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : ((1 : LaurentPolynomial ℤ) - T 1) * T ((p : ℤ) - i) =
        T ((p : ℤ) - i) - T (((p + 1 : ℕ) : ℤ) - i) := by
      rw [sub_mul, one_mul, ← T_add]
      push_cast
      have : 1 + ((p : ℤ) - i) = (p : ℤ) + 1 - i := by ring
      rw [this]
    rw [h1]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_17144.main := by
  intro M parts N _ _
  have hinner : ∀ i ∈ Finset.range N,
      (T M : LaurentPolynomial ℤ) * (((1 : LaurentPolynomial ℤ) - T 1) *
        ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - (i : ℤ))) =
      T (M - (i : ℤ)) - T (M + (parts i : ℤ) - (i : ℤ)) := by
    intro i _
    rw [telescope_T (i : ℤ) (parts i), mul_sub, ← T_add, ← T_add]
    have h1 : M + -(i : ℤ) = M - (i : ℤ) := by ring
    have h2 : M + ((parts i : ℤ) - (i : ℤ)) = M + (parts i : ℤ) - (i : ℤ) := by ring
    rw [h1, h2]
  have hsum : (T M : LaurentPolynomial ℤ) * ((1 - T 1) *
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) =
      ∑ i ∈ Finset.range N, (T (M - (i : ℤ)) - T (M + (parts i : ℤ) - (i : ℤ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hinner
  calc (T M : LaurentPolynomial ℤ) + (1 - T (-1)) *
        ∑ i ∈ Finset.range N, (T (M + (parts i : ℤ) - i) - T (M - i))
      = T M - (1 - T (-1)) *
        ∑ i ∈ Finset.range N, (T (M - (i : ℤ)) - T (M + (parts i : ℤ) - (i : ℤ))) := by
        have hneg : ∑ i ∈ Finset.range N, ((T (M + (parts i : ℤ) - (i : ℤ)) : LaurentPolynomial ℤ) - T (M - (i : ℤ))) =
            - ∑ i ∈ Finset.range N, ((T (M - (i : ℤ)) : LaurentPolynomial ℤ) - T (M + (parts i : ℤ) - (i : ℤ))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hneg]
        ring
    _ = T M - (1 - T (-1)) * ((T M : LaurentPolynomial ℤ) * ((1 - T 1) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i))) := by
        rw [hsum]
    _ = T M * (1 - (1 - T 1) * (1 - T (-1)) *
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range (parts i), T ((j : ℤ) - i)) := by
        ring
