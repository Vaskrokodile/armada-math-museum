import OMAReductions.R_oeis_a352568_R1

open OMA.S_oeis_a352568

private lemma mod_eq_of_dvd_edgeType (n d u v : ℕ) (hdn : d ∣ n)
    (hu : u < n) (hv : v < n) (h : d ∣ edgeType n u v) : u % d = v % d := by
  have hdist : d ∣ Nat.dist u v := by
    unfold edgeType at h
    rcases le_total (Nat.dist u v) (n - Nat.dist u v) with hle | hle
    · rwa [min_eq_left hle] at h
    · rw [min_eq_right hle] at h
      have hsub : Nat.dist u v ≤ n := by
        rw [Nat.dist_eq_max_sub_min]
        omega
      have : Nat.dist u v = n - (n - Nat.dist u v) := by omega
      rw [this]
      exact Nat.dvd_sub hdn h
  rcases le_total u v with huv | hvu
  · have hsub : Nat.dist u v = v - u := by
      rw [Nat.dist_eq_max_sub_min, max_eq_right huv, min_eq_left huv]
    rw [hsub] at hdist
    have hmod : (v - u) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdist
    have hv_eq : v = u + (v - u) := by omega
    rw [hv_eq, Nat.add_mod, hmod, add_zero, Nat.mod_mod]
  · have hsub : Nat.dist u v = u - v := by
      rw [Nat.dist_eq_max_sub_min, max_eq_left hvu, min_eq_right hvu]
    rw [hsub] at hdist
    have hmod : (u - v) % d = 0 := Nat.dvd_iff_mod_eq_zero.mp hdist
    have hu_eq : u = v + (u - v) := by omega
    rw [hu_eq, Nat.add_mod, hmod, add_zero, Nat.mod_mod]

private lemma countP_steps_add_image_card_le (n d : ℕ) (hdn : d ∣ n) :
    ∀ t : List ℕ, (∀ x ∈ t, x < n) →
    (steps n t).countP (fun s => decide (d ∣ s)) + (t.toFinset.image (· % d)).card ≤ t.length
  | [], _ => by simp [steps]
  | [_], _ => by simp [steps]
  | a :: b :: rest, ht => by
    have ih := countP_steps_add_image_card_le n d hdn (b :: rest) (fun x hx => ht x (by simp [hx]))
    have ha : a < n := ht a (by simp)
    have hb : b < n := ht b (by simp)
    have htofin : (a :: b :: rest).toFinset.image (· % d) =
        insert (a % d) ((b :: rest).toFinset.image (· % d)) := by
      simp [List.toFinset_cons, Finset.image_insert]
    rw [steps, List.countP_cons, htofin]
    have hlen : (a :: b :: rest).length = (b :: rest).length + 1 := rfl
    rw [hlen]
    by_cases hdiv : d ∣ edgeType n a b
    · have hmod : a % d = b % d := mod_eq_of_dvd_edgeType n d a b hdn ha hb hdiv
      have hmem : a % d ∈ (b :: rest).toFinset.image (· % d) := by
        rw [hmod]
        exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (by simp))
      rw [Finset.insert_eq_of_mem hmem]
      simp only [hdiv, decide_true, cond_true, ite_true]
      omega
    · have hcard : (insert (a % d) ((b :: rest).toFinset.image (· % d))).card ≤
          ((b :: rest).toFinset.image (· % d)).card + 1 := Finset.card_insert_le _ _
      simp only [hdiv, decide_false, Bool.false_eq_true, cond_false, ite_false]
      omega

private lemma realizable_imp_divisorCondition (n : ℕ) (hn : 0 < n) (L : Multiset ℕ)
    (hreal : realizable n L) : divisorCondition n L := by
  rcases hreal with ⟨w, hw, rfl⟩
  intro d hd_pos hdn
  have hbound := countP_steps_add_image_card_le n d hdn w (fun x hx => by
    rw [hw.mem_iff, List.mem_range] at hx
    exact hx)
  have hw_len : w.length = n := by
    rw [hw.length_eq, List.length_range]
  have hsub : Finset.range d ⊆ w.toFinset.image (· % d) := by
    intro r hr
    rw [Finset.mem_range] at hr
    have hdn_le : d ≤ n := Nat.le_of_dvd hn hdn
    have hrn : r < n := lt_of_lt_of_le hr hdn_le
    rw [Finset.mem_image]
    refine ⟨r, List.mem_toFinset.mpr ?_, Nat.mod_eq_of_lt hr⟩
    rw [hw.mem_iff, List.mem_range]
    exact hrn
  have hcard_ge : d ≤ (w.toFinset.image (· % d)).card := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  have hfilt : ((↑(steps n w) : Multiset ℕ).filter (fun s => d ∣ s)).card =
      (steps n w).countP (fun s => decide (d ∣ s)) := by
    rw [Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  omega

private def ins (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

private def insSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => ins x (insSort xs)

private lemma mem_ins (x y : ℕ) : ∀ l : List ℕ, y ∈ ins x l ↔ y = x ∨ y ∈ l
  | [] => by simp [ins]
  | z :: zs => by
    unfold ins
    split_ifs
    · simp [or_left_comm, or_assoc]
    · simp [mem_ins x y zs, or_left_comm, or_assoc]

private lemma perm_ins (x : ℕ) : ∀ l : List ℕ, (ins x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold ins
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_ins x ys).cons y).trans (List.Perm.swap x y ys)

private lemma perm_insSort : ∀ l : List ℕ, (insSort l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_ins x (insSort xs)).trans ((perm_insSort xs).cons x)

private lemma pairwise_ins (x : ℕ) : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (ins x l).Pairwise (· ≤ ·)
  | [], _ => by simp [ins]
  | y :: ys, h => by
    rw [List.pairwise_cons] at h
    unfold ins
    split_ifs with hxy
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, ?_⟩
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact hxy
        · exact le_trans hxy (h.1 z hmem)
      · rw [List.pairwise_cons]
        exact h
    · rw [List.pairwise_cons]
      refine ⟨fun z hz => ?_, pairwise_ins x ys h.2⟩
      rw [mem_ins] at hz
      rcases hz with rfl | hmem
      · omega
      · exact h.1 z hmem

private lemma pairwise_insSort : ∀ l : List ℕ, (insSort l).Pairwise (· ≤ ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_ins x (insSort xs) (pairwise_insSort xs)

private def isPermBool (a b : List ℕ) : Bool :=
  a.all (fun x => a.count x == b.count x) && b.all (fun x => a.count x == b.count x)

private lemma perm_of_isPermBool {a b : List ℕ} (h : isPermBool a b = true) : a.Perm b := by
  rw [List.perm_iff_count]
  intro x
  simp only [isPermBool, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  by_cases ha : x ∈ a
  · exact h.1 x ha
  · by_cases hb : x ∈ b
    · exact h.2 x hb
    · rw [List.count_eq_zero.mpr ha, List.count_eq_zero.mpr hb]

private def divCondBool (n : ℕ) (xs : List ℕ) : Bool :=
  (List.range (n + 1)).all fun d =>
    if (0 < d) && (n % d == 0) then decide (xs.countP (fun s => s % d == 0) ≤ n - d) else true

private def enumSorted : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | k + 1, lo, hi =>
    if lo ≤ hi then
      ((List.range (hi - lo + 1)).map (· + lo)).flatMap fun x =>
        (enumSorted k x hi).map (x :: ·)
    else []

private def wt1 : List (List ℕ × List ℕ) := [
  ([], [0])
]
private def wt2 : List (List ℕ × List ℕ) := [
  ([1], [0, 1])
]
private def wt3 : List (List ℕ × List ℕ) := [
  ([1, 1], [0, 1, 2])
]
private def wt4 : List (List ℕ × List ℕ) := [
  ([1, 1, 1], [0, 1, 2, 3]),
  ([1, 1, 2], [0, 1, 3, 2]),
  ([1, 2, 2], [0, 2, 1, 3])
]
private def wt5 : List (List ℕ × List ℕ) := [
  ([1, 1, 1, 1], [0, 1, 2, 3, 4]),
  ([1, 1, 1, 2], [0, 1, 2, 4, 3]),
  ([1, 1, 2, 2], [0, 1, 3, 2, 4]),
  ([1, 2, 2, 2], [0, 2, 3, 1, 4]),
  ([2, 2, 2, 2], [0, 2, 4, 1, 3])
]
private def wt6 : List (List ℕ × List ℕ) := [
  ([1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5]),
  ([1, 1, 1, 1, 2], [0, 1, 2, 3, 5, 4]),
  ([1, 1, 1, 1, 3], [0, 1, 2, 5, 4, 3]),
  ([1, 1, 1, 2, 2], [0, 1, 2, 4, 3, 5]),
  ([1, 1, 1, 2, 3], [0, 1, 2, 5, 3, 4]),
  ([1, 1, 1, 3, 3], [0, 1, 4, 3, 2, 5]),
  ([1, 1, 2, 2, 2], [0, 1, 3, 5, 4, 2]),
  ([1, 1, 2, 2, 3], [0, 1, 3, 4, 2, 5]),
  ([1, 1, 2, 3, 3], [0, 1, 4, 3, 5, 2]),
  ([1, 1, 3, 3, 3], [0, 3, 2, 5, 4, 1]),
  ([1, 2, 2, 2, 2], [0, 2, 4, 3, 1, 5]),
  ([1, 2, 2, 2, 3], [0, 1, 3, 5, 2, 4]),
  ([1, 2, 2, 3, 3], [0, 1, 4, 2, 5, 3]),
  ([1, 2, 3, 3, 3], [0, 3, 1, 4, 5, 2]),
  ([2, 2, 2, 2, 3], [0, 2, 4, 1, 3, 5]),
  ([2, 2, 2, 3, 3], [0, 2, 5, 3, 1, 4]),
  ([2, 2, 3, 3, 3], [0, 3, 1, 4, 2, 5])
]
private def wt7 : List (List ℕ × List ℕ) := [
  ([1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6]),
  ([1, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4, 6, 5]),
  ([1, 1, 1, 1, 1, 3], [0, 1, 2, 3, 6, 5, 4]),
  ([1, 1, 1, 1, 2, 2], [0, 1, 2, 3, 5, 4, 6]),
  ([1, 1, 1, 1, 2, 3], [0, 1, 2, 3, 6, 4, 5]),
  ([1, 1, 1, 1, 3, 3], [0, 1, 2, 5, 4, 3, 6]),
  ([1, 1, 1, 2, 2, 2], [0, 1, 2, 4, 6, 5, 3]),
  ([1, 1, 1, 2, 2, 3], [0, 1, 2, 4, 5, 3, 6]),
  ([1, 1, 1, 2, 3, 3], [0, 1, 2, 5, 4, 6, 3]),
  ([1, 1, 1, 3, 3, 3], [0, 1, 4, 3, 6, 5, 2]),
  ([1, 1, 2, 2, 2, 2], [0, 1, 3, 5, 6, 4, 2]),
  ([1, 1, 2, 2, 2, 3], [0, 1, 2, 4, 6, 3, 5]),
  ([1, 1, 2, 2, 3, 3], [0, 1, 2, 5, 3, 6, 4]),
  ([1, 1, 2, 3, 3, 3], [0, 1, 3, 6, 2, 5, 4]),
  ([1, 1, 3, 3, 3, 3], [0, 1, 4, 3, 6, 2, 5]),
  ([1, 2, 2, 2, 2, 2], [0, 2, 4, 5, 3, 1, 6]),
  ([1, 2, 2, 2, 2, 3], [0, 1, 3, 5, 2, 4, 6]),
  ([1, 2, 2, 2, 3, 3], [0, 1, 3, 5, 2, 6, 4]),
  ([1, 2, 2, 3, 3, 3], [0, 1, 4, 2, 5, 3, 6]),
  ([1, 2, 3, 3, 3, 3], [0, 2, 5, 1, 4, 3, 6]),
  ([1, 3, 3, 3, 3, 3], [0, 3, 4, 1, 5, 2, 6]),
  ([2, 2, 2, 2, 2, 2], [0, 2, 4, 6, 1, 3, 5]),
  ([2, 2, 2, 2, 2, 3], [0, 2, 4, 6, 1, 5, 3]),
  ([2, 2, 2, 2, 3, 3], [0, 2, 4, 1, 6, 3, 5]),
  ([2, 2, 2, 3, 3, 3], [0, 2, 4, 1, 5, 3, 6]),
  ([2, 2, 3, 3, 3, 3], [0, 2, 5, 1, 4, 6, 3]),
  ([2, 3, 3, 3, 3, 3], [0, 3, 6, 2, 4, 1, 5]),
  ([3, 3, 3, 3, 3, 3], [0, 3, 6, 2, 5, 1, 4])
]
private def wt8_1_1 : List (List ℕ × List ℕ) := [
  ([1, 1, 1, 1, 1, 1, 1], [0, 1, 2, 3, 4, 5, 6, 7]),
  ([1, 1, 1, 1, 1, 1, 2], [0, 1, 2, 3, 4, 5, 7, 6]),
  ([1, 1, 1, 1, 1, 1, 3], [0, 1, 2, 3, 4, 7, 6, 5]),
  ([1, 1, 1, 1, 1, 1, 4], [0, 1, 2, 3, 7, 6, 5, 4]),
  ([1, 1, 1, 1, 1, 2, 2], [0, 1, 2, 3, 4, 6, 5, 7]),
  ([1, 1, 1, 1, 1, 2, 3], [0, 1, 2, 3, 4, 7, 5, 6]),
  ([1, 1, 1, 1, 1, 2, 4], [0, 1, 2, 3, 7, 6, 4, 5]),
  ([1, 1, 1, 1, 1, 3, 3], [0, 1, 2, 3, 6, 5, 4, 7]),
  ([1, 1, 1, 1, 1, 3, 4], [0, 1, 2, 3, 7, 4, 5, 6]),
  ([1, 1, 1, 1, 1, 4, 4], [0, 1, 2, 6, 5, 4, 3, 7]),
  ([1, 1, 1, 1, 2, 2, 2], [0, 1, 2, 3, 5, 7, 6, 4]),
  ([1, 1, 1, 1, 2, 2, 3], [0, 1, 2, 3, 5, 6, 4, 7]),
  ([1, 1, 1, 1, 2, 2, 4], [0, 1, 2, 3, 7, 5, 4, 6]),
  ([1, 1, 1, 1, 2, 3, 3], [0, 1, 2, 3, 6, 5, 7, 4]),
  ([1, 1, 1, 1, 2, 3, 4], [0, 1, 2, 3, 7, 4, 6, 5]),
  ([1, 1, 1, 1, 2, 4, 4], [0, 1, 2, 6, 5, 7, 3, 4]),
  ([1, 1, 1, 1, 3, 3, 3], [0, 1, 2, 5, 4, 7, 6, 3]),
  ([1, 1, 1, 1, 3, 3, 4], [0, 1, 2, 7, 3, 6, 5, 4]),
  ([1, 1, 1, 1, 3, 4, 4], [0, 1, 2, 6, 5, 4, 7, 3]),
  ([1, 1, 1, 1, 4, 4, 4], [0, 1, 5, 4, 3, 7, 6, 2]),
  ([1, 1, 1, 2, 2, 2, 2], [0, 1, 2, 4, 6, 7, 5, 3]),
  ([1, 1, 1, 2, 2, 2, 3], [0, 1, 2, 3, 5, 7, 4, 6]),
  ([1, 1, 1, 2, 2, 2, 4], [0, 1, 2, 4, 6, 5, 3, 7]),
  ([1, 1, 1, 2, 2, 3, 3], [0, 1, 2, 3, 6, 4, 7, 5]),
  ([1, 1, 1, 2, 2, 3, 4], [0, 1, 2, 4, 5, 7, 3, 6]),
  ([1, 1, 1, 2, 2, 4, 4], [0, 1, 2, 6, 4, 3, 7, 5]),
  ([1, 1, 1, 2, 3, 3, 3], [0, 1, 2, 5, 3, 6, 7, 4]),
  ([1, 1, 1, 2, 3, 3, 4], [0, 1, 2, 4, 7, 3, 6, 5]),
  ([1, 1, 1, 2, 3, 4, 4], [0, 1, 2, 6, 3, 7, 5, 4]),
  ([1, 1, 1, 2, 4, 4, 4], [0, 1, 5, 4, 2, 6, 7, 3]),
  ([1, 1, 1, 3, 3, 3, 3], [0, 1, 4, 3, 6, 5, 2, 7]),
  ([1, 1, 1, 3, 3, 3, 4], [0, 1, 2, 5, 4, 7, 3, 6]),
  ([1, 1, 1, 3, 3, 4, 4], [0, 1, 2, 6, 3, 7, 4, 5]),
  ([1, 1, 1, 3, 4, 4, 4], [0, 1, 5, 2, 6, 7, 3, 4]),
  ([1, 1, 1, 4, 4, 4, 4], [0, 4, 3, 7, 6, 2, 1, 5]),
  ([1, 1, 2, 2, 2, 2, 2], [0, 1, 3, 5, 7, 6, 4, 2]),
  ([1, 1, 2, 2, 2, 2, 3], [0, 1, 2, 4, 6, 3, 5, 7]),
  ([1, 1, 2, 2, 2, 2, 4], [0, 1, 3, 5, 7, 6, 2, 4]),
  ([1, 1, 2, 2, 2, 3, 3], [0, 1, 2, 4, 7, 5, 3, 6]),
  ([1, 1, 2, 2, 2, 3, 4], [0, 1, 2, 4, 6, 3, 7, 5]),
  ([1, 1, 2, 2, 2, 4, 4], [0, 1, 3, 7, 5, 4, 2, 6]),
  ([1, 1, 2, 2, 3, 3, 3], [0, 1, 2, 5, 3, 6, 4, 7]),
  ([1, 1, 2, 2, 3, 3, 4], [0, 1, 2, 5, 3, 7, 4, 6]),
  ([1, 1, 2, 2, 3, 4, 4], [0, 1, 2, 6, 4, 7, 3, 5]),
  ([1, 1, 2, 2, 4, 4, 4], [0, 1, 5, 3, 7, 6, 2, 4]),
  ([1, 1, 2, 3, 3, 3, 3], [0, 1, 3, 6, 5, 2, 7, 4]),
  ([1, 1, 2, 3, 3, 3, 4], [0, 1, 3, 6, 2, 5, 4, 7]),
  ([1, 1, 2, 3, 3, 4, 4], [0, 1, 3, 7, 4, 5, 2, 6]),
  ([1, 1, 2, 3, 4, 4, 4], [0, 1, 5, 2, 6, 4, 3, 7]),
  ([1, 1, 2, 4, 4, 4, 4], [0, 4, 3, 7, 1, 5, 6, 2]),
  ([1, 1, 3, 3, 3, 3, 3], [0, 1, 4, 7, 2, 5, 6, 3]),
  ([1, 1, 3, 3, 3, 3, 4], [0, 1, 4, 5, 2, 7, 3, 6]),
  ([1, 1, 3, 3, 3, 4, 4], [0, 1, 4, 5, 2, 6, 3, 7]),
  ([1, 1, 3, 3, 4, 4, 4], [0, 1, 5, 4, 7, 3, 6, 2]),
  ([1, 1, 3, 4, 4, 4, 4], [0, 4, 1, 5, 6, 2, 3, 7])
]
private def wt8_1_2 : List (List ℕ × List ℕ) := [
  ([1, 2, 2, 2, 2, 2, 2], [0, 2, 4, 6, 5, 3, 1, 7]),
  ([1, 2, 2, 2, 2, 2, 3], [0, 1, 3, 5, 7, 2, 4, 6]),
  ([1, 2, 2, 2, 2, 2, 4], [0, 2, 4, 6, 5, 3, 7, 1]),
  ([1, 2, 2, 2, 2, 3, 3], [0, 1, 3, 6, 4, 2, 5, 7]),
  ([1, 2, 2, 2, 2, 3, 4], [0, 1, 3, 5, 7, 2, 6, 4]),
  ([1, 2, 2, 2, 2, 4, 4], [0, 2, 4, 6, 5, 1, 3, 7]),
  ([1, 2, 2, 2, 3, 3, 3], [0, 1, 3, 5, 2, 7, 4, 6]),
  ([1, 2, 2, 2, 3, 3, 4], [0, 1, 3, 5, 2, 6, 4, 7]),
  ([1, 2, 2, 2, 3, 4, 4], [0, 1, 3, 7, 5, 2, 6, 4]),
  ([1, 2, 2, 2, 4, 4, 4], [0, 2, 6, 4, 3, 7, 1, 5]),
  ([1, 2, 2, 3, 3, 3, 3], [0, 1, 3, 6, 4, 7, 2, 5]),
  ([1, 2, 2, 3, 3, 3, 4], [0, 1, 3, 6, 2, 5, 7, 4]),
  ([1, 2, 2, 3, 3, 4, 4], [0, 1, 3, 7, 4, 6, 2, 5]),
  ([1, 2, 2, 3, 4, 4, 4], [0, 1, 5, 3, 7, 2, 6, 4]),
  ([1, 2, 2, 4, 4, 4, 4], [0, 4, 2, 6, 5, 1, 3, 7]),
  ([1, 2, 3, 3, 3, 3, 3], [0, 1, 4, 7, 2, 5, 3, 6]),
  ([1, 2, 3, 3, 3, 3, 4], [0, 1, 4, 6, 3, 7, 2, 5]),
  ([1, 2, 3, 3, 3, 4, 4], [0, 1, 4, 7, 3, 5, 2, 6]),
  ([1, 2, 3, 3, 4, 4, 4], [0, 1, 5, 2, 6, 4, 7, 3]),
  ([1, 2, 3, 4, 4, 4, 4], [0, 4, 1, 5, 3, 7, 6, 2])
]
private def wt8_1_3 : List (List ℕ × List ℕ) := [
  ([1, 3, 3, 3, 3, 3, 3], [0, 3, 6, 1, 4, 5, 2, 7]),
  ([1, 3, 3, 3, 3, 3, 4], [0, 3, 4, 7, 2, 5, 1, 6]),
  ([1, 3, 3, 3, 3, 4, 4], [0, 1, 4, 7, 3, 6, 2, 5]),
  ([1, 3, 3, 3, 4, 4, 4], [0, 1, 5, 2, 6, 3, 7, 4]),
  ([1, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 2, 6, 7, 3])
]
private def wt8_2_2 : List (List ℕ × List ℕ) := [
  ([2, 2, 2, 2, 2, 2, 3], [0, 2, 4, 6, 1, 3, 5, 7]),
  ([2, 2, 2, 2, 2, 3, 3], [0, 2, 4, 1, 7, 5, 3, 6]),
  ([2, 2, 2, 2, 2, 3, 4], [0, 2, 4, 6, 1, 3, 7, 5]),
  ([2, 2, 2, 2, 3, 3, 3], [0, 2, 4, 1, 6, 3, 5, 7]),
  ([2, 2, 2, 2, 3, 3, 4], [0, 2, 4, 7, 1, 5, 3, 6]),
  ([2, 2, 2, 2, 3, 4, 4], [0, 2, 4, 6, 1, 5, 3, 7]),
  ([2, 2, 2, 3, 3, 3, 3], [0, 2, 5, 3, 6, 1, 7, 4]),
  ([2, 2, 2, 3, 3, 3, 4], [0, 2, 4, 1, 6, 3, 7, 5]),
  ([2, 2, 2, 3, 3, 4, 4], [0, 2, 4, 1, 5, 7, 3, 6]),
  ([2, 2, 2, 3, 4, 4, 4], [0, 2, 6, 4, 1, 5, 3, 7]),
  ([2, 2, 3, 3, 3, 3, 3], [0, 2, 5, 3, 6, 1, 4, 7]),
  ([2, 2, 3, 3, 3, 3, 4], [0, 2, 5, 3, 7, 4, 1, 6]),
  ([2, 2, 3, 3, 3, 4, 4], [0, 2, 4, 7, 3, 6, 1, 5]),
  ([2, 2, 3, 3, 4, 4, 4], [0, 2, 6, 1, 5, 3, 7, 4]),
  ([2, 2, 3, 4, 4, 4, 4], [0, 4, 2, 6, 1, 5, 3, 7])
]
private def wt8_2_3 : List (List ℕ × List ℕ) := [
  ([2, 3, 3, 3, 3, 3, 3], [0, 3, 5, 2, 7, 4, 1, 6]),
  ([2, 3, 3, 3, 3, 3, 4], [0, 3, 5, 2, 6, 1, 4, 7]),
  ([2, 3, 3, 3, 3, 4, 4], [0, 2, 5, 1, 4, 7, 3, 6]),
  ([2, 3, 3, 3, 4, 4, 4], [0, 2, 6, 3, 7, 4, 1, 5]),
  ([2, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 3, 7, 2, 6])
]
private def wt8_3_3 : List (List ℕ × List ℕ) := [
  ([3, 3, 3, 3, 3, 3, 3], [0, 3, 6, 1, 4, 7, 2, 5]),
  ([3, 3, 3, 3, 3, 3, 4], [0, 3, 6, 1, 5, 2, 7, 4]),
  ([3, 3, 3, 3, 3, 4, 4], [0, 3, 6, 2, 5, 1, 4, 7]),
  ([3, 3, 3, 3, 4, 4, 4], [0, 3, 7, 4, 1, 5, 2, 6]),
  ([3, 3, 3, 4, 4, 4, 4], [0, 4, 1, 5, 2, 6, 3, 7])
]

private def lookupList (tbl : List (List ℕ × List ℕ)) (xs : List ℕ) : List ℕ :=
  match tbl.find? (fun p => p.1 == xs) with
  | some p => p.2
  | none => []

private def findWitness (n : ℕ) (xs : List ℕ) : List ℕ :=
  match n with
  | 1 => lookupList wt1 xs
  | 2 => lookupList wt2 xs
  | 3 => lookupList wt3 xs
  | 4 => lookupList wt4 xs
  | 5 => lookupList wt5 xs
  | 6 => lookupList wt6 xs
  | 7 => lookupList wt7 xs
  | 8 =>
    match xs with
    | 1 :: 1 :: _ => lookupList wt8_1_1 xs
    | 1 :: 2 :: _ => lookupList wt8_1_2 xs
    | 1 :: 3 :: _ => lookupList wt8_1_3 xs
    | 2 :: 2 :: _ => lookupList wt8_2_2 xs
    | 2 :: 3 :: _ => lookupList wt8_2_3 xs
    | 3 :: 3 :: _ => lookupList wt8_3_3 xs
    | _ => []
  | _ => []


private def checkN (n : ℕ) : Bool :=
  ((enumSorted (n - 1) 1 (n / 2)).filter (divCondBool n)).all fun xs =>
    let w := findWitness n xs
    isPermBool w (List.range n) && isPermBool (steps n w) xs

private lemma mem_enumSorted : ∀ (k lo hi : ℕ) (xs : List ℕ),
    xs.length = k → xs.Pairwise (· ≤ ·) → (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) →
    xs ∈ enumSorted k lo hi
  | 0, _, _, xs, hlen, _, _ => by
    cases xs with
    | nil => simp [enumSorted]
    | cons _ _ => simp at hlen
  | k + 1, lo, hi, xs, hlen, hpair, hbd => by
    cases xs with
    | nil => simp at hlen
    | cons a rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have ha : lo ≤ a ∧ a ≤ hi := hbd a (by simp)
      have hle : lo ≤ hi := le_trans ha.1 ha.2
      rw [List.pairwise_cons] at hpair
      have hrest : rest ∈ enumSorted k a hi :=
        mem_enumSorted k a hi rest hlen hpair.2 fun x hx =>
          ⟨hpair.1 x hx, (hbd x (by simp [hx])).2⟩
      simp only [enumSorted, hle, ↓reduceIte, List.mem_flatMap, List.mem_map]
      refine ⟨a, ⟨a - lo, ?_, ?_⟩, rest, hrest, rfl⟩
      · rw [List.mem_range]; omega
      · omega

private lemma checkN_1 : checkN 1 = true := by decide
private lemma checkN_2 : checkN 2 = true := by decide
private lemma checkN_3 : checkN 3 = true := by decide
private lemma checkN_4 : checkN 4 = true := by decide
private lemma checkN_5 : checkN 5 = true := by decide
private lemma checkN_6 : checkN 6 = true := by decide
private lemma checkN_7 : checkN 7 = true := by decide
private lemma checkN_8 : checkN 8 = true := by decide

private lemma checkN_ok (n : ℕ) (hn : 0 < n) (hn8 : n ≤ 8) : checkN n = true := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkN_1
  · exact checkN_2
  · exact checkN_3
  · exact checkN_4
  · exact checkN_5
  · exact checkN_6
  · exact checkN_7
  · exact checkN_8

private lemma divisorCondition_imp_realizable (n : ℕ) (hn : 0 < n) (hn8 : n ≤ 8)
    (L : Multiset ℕ) (hcard : L.card = n - 1) (htype : ∀ s ∈ L, 1 ≤ s ∧ s ≤ n / 2)
    (hdiv : divisorCondition n L) : realizable n L := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep L
  change (↑l : Multiset ℕ) = L at hl
  rw [← hl] at hcard htype hdiv ⊢
  let xs : List ℕ := insSort l
  have hperm_xs : xs.Perm l := perm_insSort l
  have hcoe_xs : (↑xs : Multiset ℕ) = (↑l : Multiset ℕ) := Multiset.coe_eq_coe.mpr hperm_xs
  have hlen : xs.length = n - 1 := by
    rw [← Multiset.coe_card, hcoe_xs, hcard]
  have hpair : xs.Pairwise (· ≤ ·) := pairwise_insSort l
  have hbd : ∀ s ∈ xs, 1 ≤ s ∧ s ≤ n / 2 := by
    intro s hs
    exact htype s (Multiset.mem_coe.mpr (hperm_xs.mem_iff.mp hs))
  have hdiv_xs : divisorCondition n (↑xs : Multiset ℕ) := by
    rwa [hcoe_xs]
  have hmem_enum : xs ∈ enumSorted (n - 1) 1 (n / 2) :=
    mem_enumSorted (n - 1) 1 (n / 2) xs hlen hpair hbd
  have hdiv_bool : divCondBool n xs = true := by
    simp only [divCondBool, List.all_eq_true, List.mem_range]
    intro d _
    split_ifs with h
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      have hdn : d ∣ n := Nat.dvd_of_mod_eq_zero h.2
      have hle := hdiv_xs d h.1 hdn
      rw [Multiset.filter_coe, Multiset.coe_card, ← List.countP_eq_length_filter] at hle
      have hcp : xs.countP (fun s => s % d == 0) = xs.countP (fun s => decide (d ∣ s)) := by
        apply List.countP_congr
        intro s _
        simp [Nat.dvd_iff_mod_eq_zero]
      rw [hcp]
      exact decide_eq_true hle
    · rfl
  have hmem_filt : xs ∈ (enumSorted (n - 1) 1 (n / 2)).filter (divCondBool n) :=
    List.mem_filter.mpr ⟨hmem_enum, hdiv_bool⟩
  have hok := List.all_eq_true.mp (checkN_ok n hn hn8) xs hmem_filt
  simp only [Bool.and_eq_true] at hok
  refine ⟨findWitness n xs, perm_of_isPermBool hok.1, ?_⟩
  rw [← hcoe_xs]
  exact Multiset.coe_eq_coe.mpr (perm_of_isPermBool hok.2)

theorem OMA.solution : OMA.R_oeis_a352568_R1.H1 := by
  intro n hn hn8 L hcard htype
  exact ⟨realizable_imp_divisorCondition n hn L,
    divisorCondition_imp_realizable n hn hn8 L hcard htype⟩
