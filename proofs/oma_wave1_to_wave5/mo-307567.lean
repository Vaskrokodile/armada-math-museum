import OMAStatements.S_mo_307567
import Mathlib

/-!
Armada V6+ genuine discovery translated to official OMA format.
- problem_id: mo-307567
- discovered_by_model: spec_ana_25m
- raw_decoded_dsl: <ACT><TOOL=QUAD_SOS>w1=2e;w2=1-2e;sum<2</ACT><EOS>
-/

open OMA.S_mo_307567

theorem OMA.solution : type_of% @OMA.S_mo_307567.main := by
  intro ε a b c hε hε3 hc h1 h2 h3
  have ha : 0 ≤ (2 * ε) * (1 - (a * ε + b + c)) := by nlinarith
  have hb : 0 ≤ (2 * ε) * (1 - (a + b * ε + c)) := by nlinarith
  have hcc : 0 ≤ (1 - 3 * ε) * (1 - c) := by nlinarith
  have hd : 0 ≤ (1 + ε) * (a * (2 * ε) + b * (2 * ε) + c - 2) := by nlinarith
  linarith
