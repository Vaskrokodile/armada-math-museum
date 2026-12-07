import OMAStatements.S_mse_69325
import Mathlib

namespace Mse69325Proof

open OMA.S_mse_69325

private def dayForm : Option (ZMod 5) → ZMod 5 × ZMod 5
  | none => (4, 4)
  | some i => (![(0, 1), (2, 3), (2, 4), (3, 0), (1, 3)] : Fin 5 → ZMod 5 × ZMod 5) i

private def sched (d : Option (ZMod 5)) (p : Golfer) : ZMod 5 :=
  (dayForm d).1 * p.1 + (dayForm d).2 * p.2

private lemma card_line_y {a b rhs : ZMod 5} (hb : b ≠ 0) :
    (Finset.univ.filter fun p : Golfer => a * p.1 + b * p.2 = rhs).card = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hbi : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  have hbi' : b⁻¹ * b = 1 := inv_mul_cancel₀ hb
  refine (Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_).trans (by decide : (Finset.univ : Finset (ZMod 5)).card = 5)
  · intro p _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ hfst
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have hy : b * p₁.2 = b * p₂.2 := by
      have : a * p₁.1 + b * p₁.2 = a * p₂.1 + b * p₂.2 := hp₁.trans hp₂.symm
      rw [hfst] at this
      exact add_left_cancel this
    have hy2 : p₁.2 = p₂.2 := by
      have := congrArg (b⁻¹ * ·) hy
      simpa [← mul_assoc, hbi'] using this
    exact Prod.ext hfst hy2
  · intro x _
    refine ⟨(x, b⁻¹ * (rhs - a * x)), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc a * x + b * (b⁻¹ * (rhs - a * x))
        = a * x + (b * b⁻¹) * (rhs - a * x) := by ring
      _ = a * x + 1 * (rhs - a * x) := by rw [hbi]
      _ = rhs := by ring

private lemma card_line_x {a rhs : ZMod 5} (ha : a ≠ 0) :
    (Finset.univ.filter fun p : Golfer => a * p.1 + 0 * p.2 = rhs).card = 5 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hai : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
  have hai' : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  refine (Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_).trans (by decide : (Finset.univ : Finset (ZMod 5)).card = 5)
  · intro p _; exact Finset.mem_univ _
  · intro p₁ hp₁ p₂ hp₂ hsnd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, add_zero] at hp₁ hp₂
    have hx : a * p₁.1 = a * p₂.1 := hp₁.trans hp₂.symm
    have hx2 : p₁.1 = p₂.1 := by
      have := congrArg (a⁻¹ * ·) hx
      simpa [← mul_assoc, hai'] using this
    exact Prod.ext hx2 hsnd
  · intro y _
    refine ⟨(a⁻¹ * rhs, y), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zero_mul, add_zero]
    calc a * (a⁻¹ * rhs) = (a * a⁻¹) * rhs := by ring
      _ = 1 * rhs := by rw [hai]
      _ = rhs := one_mul rhs

private lemma sched_card : ∀ (d : Option (ZMod 5)) (b : ZMod 5),
    (Finset.univ.filter fun p : Golfer => sched d p = b).card = 5 := by
  intro d b
  rcases d with _ | d
  · exact card_line_y (by decide)
  · fin_cases d
    · exact card_line_y (by decide)
    · exact card_line_y (by decide)
    · exact card_line_y (by decide)
    · exact card_line_x (by decide)
    · exact card_line_y (by decide)

private lemma det_ne_zero : ∀ (d e : Option (ZMod 5)), d ≠ e →
    (dayForm d).1 * (dayForm e).2 - (dayForm e).1 * (dayForm d).2 ≠ 0 := by
  decide

private lemma dayForm_inj : ∀ (d e : Option (ZMod 5)), d ≠ e →
    ∀ dx dy : ZMod 5,
      (dayForm d).1 * dx + (dayForm d).2 * dy = 0 →
      (dayForm e).1 * dx + (dayForm e).2 * dy = 0 →
      dx = 0 ∧ dy = 0 := by
  intro d e hde dx dy h1 h2
  have det_nz : (dayForm d).1 * (dayForm e).2 - (dayForm e).1 * (dayForm d).2 ≠ 0 :=
    det_ne_zero d e hde
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdx_mul : ((dayForm d).1 * (dayForm e).2 - (dayForm e).1 * (dayForm d).2) * dx = 0 := by
    linear_combination (dayForm e).2 * h1 - (dayForm d).2 * h2
  have hdy_mul : ((dayForm d).1 * (dayForm e).2 - (dayForm e).1 * (dayForm d).2) * dy = 0 := by
    linear_combination (dayForm d).1 * h2 - (dayForm e).1 * h1
  exact ⟨(mul_eq_zero.mp hdx_mul).resolve_left det_nz,
         (mul_eq_zero.mp hdy_mul).resolve_left det_nz⟩

lemma sched_valid : valid sched := by
  refine ⟨sched_card, ?_⟩
  intro d e hde p q hp hq
  have hdx : (dayForm d).1 * (p.1 - q.1) + (dayForm d).2 * (p.2 - q.2) = 0 := by
    have := sub_eq_zero.mpr hp
    dsimp [sched] at this
    linear_combination this
  have hdy : (dayForm e).1 * (p.1 - q.1) + (dayForm e).2 * (p.2 - q.2) = 0 := by
    have := sub_eq_zero.mpr hq
    dsimp [sched] at this
    linear_combination this
  obtain ⟨h1, h2⟩ := dayForm_inj d e hde (p.1 - q.1) (p.2 - q.2) hdx hdy
  exact Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)

lemma card_le_six {D : Type} [Fintype D] (g : D → Golfer → ZMod 5) (hg : valid g) :
    Fintype.card D ≤ 6 := by
  let p0 : Golfer := (0, 0)
  let S : D → Finset Golfer := fun d => (Finset.univ.filter fun q => g d q = g d p0).erase p0
  have hS_card : ∀ d : D, (S d).card = 4 := by
    intro d
    have hp0 : p0 ∈ Finset.univ.filter (fun q => g d q = g d p0) := by simp
    rw [Finset.card_erase_of_mem hp0, hg.1 d (g d p0)]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset D) S := by
    intro d _ e _ hde
    rw [Function.onFun, Finset.disjoint_left]
    intro q hqd hqe
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hqd hqe
    exact hqd.1 (hg.2 d e hde q p0 hqd.2 hqe.2)
  have hS_sub : (Finset.univ : Finset D).biUnion S ⊆ Finset.univ.erase p0 := by
    intro q hq
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, S, Finset.mem_erase] at hq
    rcases hq with ⟨d, hne, _⟩
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ q⟩
  have hsum : (Finset.univ : Finset D).card * 4 = ((Finset.univ : Finset D).biUnion S).card := by
    rw [Finset.card_biUnion hS_disj]
    simp [hS_card]
  have hle : ((Finset.univ : Finset D).biUnion S).card ≤ 24 := by
    refine le_trans (Finset.card_le_card hS_sub) ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ p0)]
    decide
  rw [Finset.card_univ] at hsum
  omega

end Mse69325Proof

theorem OMA.solution : type_of% @OMA.S_mse_69325.main :=
  ⟨⟨Mse69325Proof.sched, Mse69325Proof.sched_valid⟩,
   fun g hg => Mse69325Proof.card_le_six g hg⟩
