import OMAStatements.S_mo_67270
import Mathlib

-- Armada V6 Pure-Math Discovery (flagship_150m): <ACT>2,2,3,3,2,2,2,2,3,0,0,0,3,0,2,3,0,2,2,2,2,2,0,2

open OMA.S_mo_67270

private def idx (p : Fin 4 × Fin 2) : Fin 8 := ⟨2 * p.1.val + p.2.val, by omega⟩

private def A8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ 0,  0,  1,  1,  1, -1,  1,  1;
      0,  0,  1,  1, -1,  1,  1,  1;
      1,  1,  0,  0,  1,  0,  1,  0;
      1,  1,  0,  0, -1,  0,  0,  0;
      1,  0,  1, -1,  0,  0,  1,  1;
     -1,  0,  1, -1,  0,  0,  0,  0;
      1,  1,  1,  1,  1,  1,  0,  0;
      1,  1,  1,  1,  0,  0,  0,  0 ]

private def B16 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![ -6,  -2,   0,  -8,   8,  -8,  -4,  12;
      10,  -2,   0,  24,  -8,   8,  12, -20;
      -5,   1,   0, -12,   4,   4,  -6,  18;
       1,   3,   0,  -4,  -4,  -4,  -2,   6;
       4,  -4,   0,   0,   0,   0,   8,  -8;
      -4,   4,   0,   0,   0,   0,   8,  -8;
      -8,   8,  16, -16,   0,   0, -16,  16;
      20,  -4, -16,  32,   0,   0,  24, -40 ]

private def Aint (p q : Fin 4 × Fin 2) : ℤ := A8 (idx p) (idx q)
private def Bint (p q : Fin 4 × Fin 2) : ℤ := B16 (idx p) (idx q)

private def A : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  Matrix.of fun p q => (Aint p q : ℚ)

private def B : Matrix (Fin 4 × Fin 2) (Fin 4 × Fin 2) ℚ :=
  Matrix.of fun p q => (Bint p q : ℚ) / 16

private lemma hdiag_int : ∀ i : Fin 4, ∀ r s : Fin 2, Aint (i, r) (i, s) = 0 := by
  decide

private lemma hdet_int : ∀ i j : Fin 4,
    Aint (i, 0) (j, 0) * Aint (i, 1) (j, 1) - Aint (i, 0) (j, 1) * Aint (i, 1) (j, 0) = 0 := by
  decide

private lemma hmul_int : ∀ p q : Fin 4 × Fin 2,
    ∑ k : Fin 4 × Fin 2, Aint p k * Bint k q = if p = q then 16 else 0 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_67270.main := by
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i r s
    simp [A, hdiag_int i r s]
  · intro i j
    have h := hdet_int i j
    have hq : ((Aint (i, 0) (j, 0) : ℚ) * (Aint (i, 1) (j, 1) : ℚ) -
        (Aint (i, 0) (j, 1) : ℚ) * (Aint (i, 1) (j, 0) : ℚ)) = 0 := by
      exact_mod_cast h
    change Matrix.det (Matrix.of fun r s : Fin 2 => (Aint (i, r) (j, s) : ℚ)) = 0
    rw [Matrix.det_fin_two]
    exact hq
  · ext p q
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hmul_int p q
    have hsum : (∑ k : Fin 4 × Fin 2, (Aint p k : ℚ) * ((Bint k q : ℚ) / 16)) =
        ((∑ k : Fin 4 × Fin 2, Aint p k * Bint k q : ℤ) : ℚ) / 16 := by
      push_cast
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    change (∑ k : Fin 4 × Fin 2, (Aint p k : ℚ) * ((Bint k q : ℚ) / 16)) = if p = q then 1 else 0
    rw [hsum, h]
    split_ifs <;> norm_num
