import OMAStatements.S_mse_4932367
import Mathlib

private lemma step_lift {n : ℕ} (M : OMA.S_mse_4932367.Rule n)
    (c : OMA.S_mse_4932367.Configuration n) :
    OMA.S_mse_4932367.step (OMA.S_mse_4932367.extend M) (OMA.S_mse_4932367.lift c) =
      OMA.S_mse_4932367.lift (OMA.S_mse_4932367.step M c) := by
  rcases c with ⟨tape, head, state⟩
  cases state with
  | none =>
    rfl
  | some q =>
    dsimp [OMA.S_mse_4932367.step, OMA.S_mse_4932367.lift, OMA.S_mse_4932367.extend]
    simp [q.isLt]

private lemma run_lift {n : ℕ} (M : OMA.S_mse_4932367.Rule n)
    (c : OMA.S_mse_4932367.Configuration n) (t : ℕ) :
    OMA.S_mse_4932367.run (OMA.S_mse_4932367.extend M) (OMA.S_mse_4932367.lift c) t =
      OMA.S_mse_4932367.lift (OMA.S_mse_4932367.run M c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp [OMA.S_mse_4932367.run]
    rw [ih, step_lift]

theorem OMA.solution : type_of% @OMA.S_mse_4932367.main := by
  intro n M c t
  have h := run_lift M c t
  refine ⟨h, ?_⟩
  rw [h]
  cases hs : (OMA.S_mse_4932367.run M c t).state <;> simp [OMA.S_mse_4932367.lift, hs]
