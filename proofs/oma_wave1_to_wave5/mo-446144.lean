import OMAStatements.S_mo_446144
import Mathlib

/-!
Wave 4 Mega-Armada V6+ Genuine Discovery Translation (Shard 1)
discovered_by_model: spec_nt_25m
raw_decoded_dsl: <ACT><TOOL=GROUP_SEMI>nonneg=1;submul=cross>=0</ACT><OBS><OK=1><SOLVED=1>nonneg
-/

open OMA.S_mo_446144

theorem OMA.solution : type_of% @OMA.S_mo_446144.main := by
  intro R _ f g hf hg
  rcases hf with ⟨hf0, hfdef, hftri, hfmul⟩
  rcases hg with ⟨hg0, hgdef, hgtri, hgmul⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    linarith [hf0 x, hg0 x]
  · intro x
    constructor
    · intro h
      have hfx : f x = 0 := by linarith [hf0 x, hg0 x]
      exact (hfdef x).mp hfx
    · intro hx
      dsimp only
      rw [(hfdef x).mpr hx, (hgdef x).mpr hx, add_zero]
  · intro x y
    linarith [hftri x y, hgtri x y]
  · intro x y
    have h1 := hfmul x y
    have h2 := hgmul x y
    have h3 : 0 ≤ f x * g y := mul_nonneg (hf0 x) (hg0 y)
    have h4 : 0 ≤ g x * f y := mul_nonneg (hg0 x) (hf0 y)
    nlinarith
