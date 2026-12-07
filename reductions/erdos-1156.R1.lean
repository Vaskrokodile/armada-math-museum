import OMAStatements.S_erdos_1156

-- Reduction erdos-1156.R1 of Erdős Problem 1156
-- Credit: @perturbedmuffin
-- Plant h independent, uniformly chosen b-sets by deleting their internal edges.
-- The overlap sum A divided by (n choose b) is the normalized second moment
-- of the number of independent b-sets in the uniform graph.

namespace OMA.R_erdos_1156_R1

open Classical Filter OMA.S_erdos_1156

/-- The finite change-of-law bound for independent-set planting.
The one-plant likelihood ratio is the independent-set count divided by its
mean. Cauchy–Schwarz and h applications of TV contraction give this bound. -/
def H1 : Prop :=
  ∀ (n b h : ℕ), b ≤ n →
    let A := ∑ j ∈ Finset.range (b + 1),
      b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let Seeds := Fin h → {s : Finset (Fin n) // s.card = b}
    let Ω := SimpleGraph (Fin n) × Seeds
    let plant (z : Ω) := z.1.deleteEdges {e | ∃ i, ∀ v ∈ e, v ∈ (z.2 i).val}
    let freq (P : Ω → Prop) : ℝ := ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω
    16 * h ^ 2 * (A - n.choose b) ≤ n.choose b →
    ∀ E : SimpleGraph (Fin n) → Prop,
      |freq (fun z => E (plant z)) - freq (fun z => E z.1)| ≤ 1 / 8

/-- The graph-theoretic obstacle: within the explicit overlap budget, planting
must typically save an arbitrarily large fixed number of colors. -/
def H2 : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, ∃ b h : ℕ, b ≤ n ∧
    let A := ∑ j ∈ Finset.range (b + 1),
      b.choose j * (n - b).choose (b - j) * 2 ^ j.choose 2
    let Seeds := Fin h → {s : Finset (Fin n) // s.card = b}
    let Ω := SimpleGraph (Fin n) × Seeds
    let plant (z : Ω) := z.1.deleteEdges {e | ∃ i, ∀ v ∈ e, v ∈ (z.2 i).val}
    let freq (P : Ω → Prop) : ℝ := ((Finset.univ.filter P).card : ℝ) / Fintype.card Ω
    16 * h ^ 2 * (A - n.choose b) ≤ n.choose b ∧
    freq (fun z => ¬ ((chi (plant z) : ℝ) + 2 * (k : ℝ) ≤ (chi z.1 : ℝ))) ≤ 1 / 8

lemma drift_window {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (X Y : Ω → ℕ) (k : ℕ) :
    let freq := fun P : Ω → Prop => ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)
    (∀ t : ℝ, |freq (fun s => (Y s : ℝ) ≤ t) -
      freq (fun s => (X s : ℝ) ≤ t)| ≤ 1 / 8) →
    freq (fun s => ¬ ((Y s : ℝ) + 2 * (k : ℝ) ≤ (X s : ℝ))) ≤ 1 / 8 →
    ∀ a : ℝ, freq (fun s => |(X s : ℝ) - a| < (k : ℝ)) < 1 / 2 := by
  intro freq hTV hbad a
  classical
  let W := Finset.univ.filter (fun s => |(X s : ℝ) - a| < (k : ℝ))
  let L := Finset.univ.filter (fun s => (X s : ℝ) ≤ a - k)
  let M := Finset.univ.filter (fun s => (Y s : ℝ) ≤ a - k)
  let B := @Finset.filter Ω (fun s => ¬ ((Y s : ℝ) + 2 * (k : ℝ) ≤ (X s : ℝ)))
    (fun _ => Classical.propDecidable _) Finset.univ
  have hdis : Disjoint W L := by
    apply Finset.disjoint_left.mpr
    intro s hw hl
    have h1 := (abs_lt.mp (Finset.mem_filter.mp hw).2).1
    have h2 := (Finset.mem_filter.mp hl).2
    linarith
  have hsub : W ∪ L ⊆ M ∪ B := by
    intro s hs
    by_cases hb : (Y s : ℝ) + 2 * (k : ℝ) ≤ (X s : ℝ)
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hs with hw | hl
      · have hx := (abs_lt.mp (Finset.mem_filter.mp hw).2).2
        linarith
      · have hx := (Finset.mem_filter.mp hl).2
        have hk : 0 ≤ (k : ℝ) := by positivity
        linarith
    · apply Finset.mem_union_right
      exact (@Finset.mem_filter Ω _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _, hb⟩
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le M B)
  rw [Finset.card_union_of_disjoint hdis] at hc
  have hcr : (W.card : ℝ) + L.card ≤ (M.card : ℝ) + B.card := by exact_mod_cast hc
  let D : ℝ := Fintype.card Ω
  have hD : 0 < D := by dsimp [D]; positivity
  have hfreq := div_le_div_of_nonneg_right hcr hD.le
  rw [add_div, add_div] at hfreq
  have htv := (abs_le.mp (hTV (a - k))).2
  change (M.card : ℝ) / D - (L.card : ℝ) / D ≤ 1 / 8 at htv
  change (B.card : ℝ) / D ≤ 1 / 8 at hbad
  change (W.card : ℝ) / D < 1 / 2
  linarith

lemma growing_parameter {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ n in atTop, P n k) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ᶠ n in atTop, P n (g n) := by
  classical
  let g (n : ℕ) := Nat.findGreatest (P n) n
  refine ⟨g, tendsto_atTop.mpr ?_, ?_⟩
  · intro k
    filter_upwards [eventually_ge_atTop k, h k] with n hkn hn
    exact Nat.le_findGreatest hkn hn
  · filter_upwards [h 0] with n hn
    exact Nat.findGreatest_spec (Nat.zero_le n) hn

lemma product_marginal {α β : Type*} [Fintype α] [Fintype β] [Nonempty β] (P : α → Prop) :
    ((Finset.univ.filter fun z : α × β => P z.1).card : ℝ) / Fintype.card (α × β) =
      ((Finset.univ.filter P).card : ℝ) / Fintype.card α := by
  classical
  have hf : (Finset.univ.filter fun z : α × β => P z.1) =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset β) := by ext z; simp
  rw [hf, Finset.card_product, Finset.card_univ, Fintype.card_prod]
  push_cast
  exact mul_div_mul_right _ _ (by positivity)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_1156.main := by
  classical
  intro hLaw hDrop
  have hfix (k : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, probNear n a k < 1 / 2 := by
    filter_upwards [hDrop k] with n hn
    obtain ⟨b, h, hb, budget, drop⟩ := hn
    let Seeds := Fin h → {s : Finset (Fin n) // s.card = b}
    let Ω := SimpleGraph (Fin n) × Seeds
    let plant (z : Ω) := z.1.deleteEdges {e | ∃ i, ∀ v ∈ e, v ∈ (z.2 i).val}
    obtain ⟨t, _, ht⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset (Fin n))) (by simpa using hb)
    let : Nonempty Seeds := ⟨fun _ => ⟨t, ht⟩⟩
    intro a
    have hw := drift_window (fun z : Ω => chi z.1) (fun z => chi (plant z)) k
      (fun t => hLaw n b h hb budget (fun G => (chi G : ℝ) ≤ t)) drop a
    unfold probNear
    rw [← product_marginal (β := Seeds) (fun G : SimpleGraph (Fin n) => |(chi G : ℝ) - a| < (k : ℝ))]
    exact hw
  obtain ⟨g, hlim, hg⟩ := growing_parameter hfix
  exact ⟨fun n => (g n : ℝ), tendsto_natCast_atTop_atTop.comp hlim, fun f =>
    hg.mono fun n hn => hn (f n)⟩

end OMA.R_erdos_1156_R1
