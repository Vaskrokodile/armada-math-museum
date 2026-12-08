import OMAStatements.S_mo_331213
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-331213
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>diff=phi*p2*u1^2;nn=1</ACT><EOS>
-/

open OMA.S_mo_331213

theorem OMA.solution : type_of% @OMA.S_mo_331213.main := by
  intro p₁ p₂ u₁ φ φ₁ hφ hp₂
  have h : 0 ≤ φ * p₂ * u₁ ^ 2 := by positivity
  linarith
