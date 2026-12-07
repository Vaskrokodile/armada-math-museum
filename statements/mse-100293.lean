import Mathlib

/-!
# Larger tiling polyominoes for scaled L triominoes

Source: https://math.stackexchange.com/questions/100293
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For every positive size n, an L made of three n-by-n blocks and its
half-turn partition a 3n-by-2n rectangle. The rectangle is larger
than the tile and tiles the square lattice by translations.
-/

namespace OMA.S_mse_100293

def inL (n x y : ℤ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ((x < 2*n ∧ y < n) ∨ (x < n ∧ y < 2*n))

def inRectangle (n x y : ℤ) : Prop :=
  0 ≤ x ∧ x < 3*n ∧ 0 ≤ y ∧ y < 2*n

theorem main : ∀ (n : ℤ) (hn : 0 < n),
    (∀ x y : ℤ, inRectangle n x y ↔
      (inL n x y ∧ ¬ inL n (3*n-1-x) (2*n-1-y)) ∨
      (inL n (3*n-1-x) (2*n-1-y) ∧ ¬ inL n x y)) ∧
    (∀ x y : ℤ, ∃! q : ℤ × ℤ, inRectangle n (x-3*n*q.1) (y-2*n*q.2)) := by
  sorry

end OMA.S_mse_100293
