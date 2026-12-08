import OMAStatements.S_mo_84207
import Mathlib

/-!
Armada V6+ Wave 4 genuine discovery translated to official OMA format.
- problem_id: mo-84207
- discovered_by_model: spec_phys_25m
- raw_decoded_dsl: <ACT><TOOL=FINITE_CHECK>map=odd_part;buckets=(n+1)/2;div=1
-/

open OMA.S_mo_84207

private def oddPart (k : ℕ) : ℕ :=
  if h0 : k = 0 then 0
  else if k % 2 = 0 then oddPart (k / 2)
  else k
termination_by k
decreasing_by
  omega

private lemma oddPart_spec : ∀ k : ℕ, 0 < k →
    oddPart k % 2 = 1 ∧ oddPart k ≤ k ∧ ∃ e : ℕ, k = oddPart k * 2 ^ e := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    unfold oddPart
    have hk0 : k ≠ 0 := Nat.ne_of_gt hk
    simp only [hk0, ↓reduceDIte]
    by_cases h2 : k % 2 = 0
    · simp only [h2, ↓reduceIte]
      have hdiv_pos : 0 < k / 2 := by omega
      have hdiv_lt : k / 2 < k := by omega
      rcases ih (k / 2) hdiv_lt hdiv_pos with ⟨hmod, hle, e, he⟩
      refine ⟨hmod, by omega, e + 1, ?_⟩
      calc
        k = (k / 2) * 2 := by omega
        _ = (oddPart (k / 2) * 2 ^ e) * 2 := congrArg (· * 2) he
        _ = oddPart (k / 2) * 2 ^ (e + 1) := by ring
    · simp only [h2, ↓reduceIte]
      exact ⟨by omega, le_rfl, 0, by simp⟩

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  intro n S hS hcard
  let T : Finset ℕ := (Finset.range ((n + 1) / 2)).image (fun i => 2 * i + 1)
  have hT_card : T.card < S.card := by
    calc
      T.card ≤ (Finset.range ((n + 1) / 2)).card := Finset.card_image_le
      _ = (n + 1) / 2 := Finset.card_range _
      _ < S.card := hcard
  have hmaps : ∀ x ∈ S, oddPart x ∈ T := by
    intro x hx
    have hxIcc : x ∈ Finset.Icc 1 n := hS hx
    rw [Finset.mem_Icc] at hxIcc
    rcases oddPart_spec x (by omega) with ⟨hmod, hle, _⟩
    rw [Finset.mem_image]
    refine ⟨oddPart x / 2, ?_, by omega⟩
    rw [Finset.mem_range]
    omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hT_card hmaps with
    ⟨x, hx, y, hy, hxy, heq⟩
  have hxpos : 0 < x := by have := Finset.mem_Icc.mp (hS hx); omega
  have hypos : 0 < y := by have := Finset.mem_Icc.mp (hS hy); omega
  rcases (oddPart_spec x hxpos).2.2 with ⟨ex, hex⟩
  rcases (oddPart_spec y hypos).2.2 with ⟨ey, hey⟩
  rcases le_total ex ey with hle | hle
  · refine ⟨x, hx, y, hy, hxy, 2 ^ (ey - ex), ?_⟩
    rw [hex, hey, heq, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
  · refine ⟨y, hy, x, hx, hxy.symm, 2 ^ (ex - ey), ?_⟩
    rw [hex, hey, heq, mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
