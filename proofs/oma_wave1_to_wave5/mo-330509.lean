import OMAStatements.S_mo_330509
import Mathlib

/-!
Wave 4 Mega-Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-330509
- discovered_by_model: flagship_math_150m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>handshake=sum_deg;deg=1;2E=n</OBS><EOS>
-/

open OMA.S_mo_330509

theorem OMA.solution : type_of% @OMA.S_mo_330509.main := by
  intro n G hdeg
  classical
  have h1 : ∀ v : Fin n, G.degree v = 1 := by
    intro v
    simpa [vertexDegree] using hdeg v
  have h2 : edgeCount G = G.edgeFinset.card := by
    simp [edgeCount]
  rw [h2]
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  omega
