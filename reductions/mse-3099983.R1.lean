import OMAStatements.S_mse_3099983

/-!
# Normalizing a square-additive grid at its largest corner

Divide every cell by the largest cell, which is a nonzero square. The last
row and last column now give square labels below one. Their intersections
have values `x + y - 1`. Thus the search has four labels on each side and
sixteen interior cells. This is the squared reciprocal form of the criterion
in Left to Solve note #700376. The second step handles the rational-to-natural
conversion for rectangles of arbitrary size, including grids with a zero cell.
-/

namespace OMA.R_mse_3099983_R1

open Finset OMA.S_mse_3099983

/-- Find a four-by-four rectangle in the normalized rational coordinates. -/
def H1 : Prop :=
  ∃ X Y : Finset ℚ, X.card = 4 ∧ Y.card = 4 ∧
    (∀ x ∈ X, x < 1 ∧ IsSquare x) ∧ (∀ y ∈ Y, y < 1 ∧ IsSquare y) ∧
    ∀ x ∈ X, ∀ y ∈ Y, IsSquare (x + y - 1)

/-- Clear denominators and translate the two sides of a rational grid. -/
def H2 : Prop :=
  ∀ A B : Finset ℚ, A.Nonempty → B.Nonempty →
    (∀ a ∈ A, ∀ b ∈ B, IsSquare (a + b)) →
    ∃ U V : Finset ℕ, U.card = A.card ∧ V.card = B.card ∧ SquareAdditive U V

/-- The four-by-four search retains every natural-number solution, even if a cell is zero. -/
theorem normalize_grid (A B : Finset ℕ) (ca : A.card = 5) (cb : B.card = 5)
    (grid : SquareAdditive A B) : H1 := by
  have ha : A.Nonempty := card_pos.mp (by omega)
  have hb : B.Nonempty := card_pos.mp (by omega)
  let r := A.max' ha
  let c := B.max' hb
  have hr : r ∈ A := A.max'_mem ha
  have hc : c ∈ B := B.max'_mem hb
  have her : (A.erase r).card = 4 := by rw [card_erase_of_mem hr, ca]
  have hec : (B.erase c).card = 4 := by rw [card_erase_of_mem hc, cb]
  have hrpos : 0 < r := by
    obtain ⟨a, h⟩ := card_pos.mp (show 0 < (A.erase r).card by omega)
    exact Nat.zero_lt_of_lt (lt_max'_of_mem_erase_max' A ha h)
  let k : ℚ := (r : ℚ) + c
  have hk : 0 < k := by dsimp [k]; positivity
  have sq {a b : ℕ} (aA : a ∈ A) (bB : b ∈ B) : IsSquare ((a : ℚ) + b) := by
    obtain ⟨u, hu⟩ := grid a aA b bB
    exact ⟨u, by exact_mod_cast hu⟩
  have sk : IsSquare k := sq hr hc
  let label (d a : ℕ) : ℚ := ((a : ℚ) + d) / k
  have inj (d : ℕ) : Function.Injective (label d) := by
    intro a b h
    have eq : (a : ℚ) + d = b + d := (div_left_inj' hk.ne').mp h
    exact_mod_cast (add_right_cancel eq)
  refine ⟨(A.erase r).image (label c), (B.erase c).image (label r),
    (card_image_of_injective _ (inj c)).trans her, (card_image_of_injective _ (inj r)).trans hec,
    ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, h, rfl⟩ := mem_image.mp hx
    have lt : (a : ℚ) < r := by exact_mod_cast lt_max'_of_mem_erase_max' A ha h
    exact ⟨(div_lt_one hk).mpr (by dsimp [k]; linarith), (sq (mem_of_mem_erase h) hc).div sk⟩
  · intro y hy
    obtain ⟨b, h, rfl⟩ := mem_image.mp hy
    have lt : (b : ℚ) < c := by exact_mod_cast lt_max'_of_mem_erase_max' B hb h
    refine ⟨(div_lt_one hk).mpr (by dsimp [k]; linarith), ?_⟩
    simpa [label, add_comm] using (sq hr (mem_of_mem_erase h)).div sk
  · intro x hx y hy
    obtain ⟨a, ha', rfl⟩ := mem_image.mp hx
    obtain ⟨b, hb', rfl⟩ := mem_image.mp hy
    have cell : label c a + label r b - 1 = ((a : ℚ) + b) / k := by
      dsimp only [label]
      field_simp [hk.ne']
      dsimp [k]
      ring
    rw [cell]
    exact (sq (mem_of_mem_erase ha') (mem_of_mem_erase hb')).div sk

theorem main : H1 → H2 → type_of% @OMA.S_mse_3099983.main := by
  rintro ⟨X, Y, hx, hy, sx, sy, hxy⟩ liftGrid
  let A := insert 1 X
  let B := (insert 1 Y).image (fun y => y - 1)
  have nx : 1 ∉ X := fun h => (lt_irrefl _) (sx 1 h).1
  have ny : 1 ∉ Y := fun h => (lt_irrefl _) (sy 1 h).1
  have ca : A.card = 5 := by simp [A, nx, hx]
  have cb : B.card = 5 := by
    rw [show B.card = (insert 1 Y).card from card_image_of_injective _ sub_left_injective]
    simp [ny, hy]
  obtain ⟨U, V, hu, hv, grid⟩ := liftGrid A B (card_pos.mp (by omega))
    (card_pos.mp (by omega)) (by
      intro x hx b hb
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · norm_num
      · simpa using (sy y hy).2
      · simpa using (sx x hx).2
      · simpa [sub_eq_add_neg, add_assoc] using hxy x hx y hy)
  exact ⟨U, V, hu.trans ca, hv.trans cb, grid⟩

end OMA.R_mse_3099983_R1
