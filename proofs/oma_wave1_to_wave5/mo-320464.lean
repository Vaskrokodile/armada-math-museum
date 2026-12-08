import OMAStatements.S_mo_320464
import Mathlib

-- Armada V6 Pure-Math Discovery (spec_alg_25m): <ACT><TOOL=POLY_CHECK>irred=1;linear=X-r;roots<=1</ACT><EOS>

open OMA.S_mo_320464
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  have hdx : X - C x ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  rcases hdx with ⟨q, hq⟩
  have hnu : ¬ IsUnit (X - C x : Polynomial ℤ) := by
    intro hu
    have hdeg : (X - C x : Polynomial ℤ).natDegree = 0 :=
      Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  have huq : IsUnit q := (hp.isUnit_or_isUnit hq).resolve_left hnu
  rcases Polynomial.isUnit_iff.mp huq with ⟨u, hu, rfl⟩
  have hev : (y - x) * u = 0 := by
    have := hy.2
    rw [hq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_C] at this
    exact this
  have hu0 : u ≠ 0 := hu.ne_zero
  rcases mul_eq_zero.mp hev with hsub | h0
  · linarith
  · exact absurd h0 hu0
