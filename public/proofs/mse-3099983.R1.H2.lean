import OMAReductions.R_mse_3099983_R1
import Mathlib

private def toNatScale (D : ℕ) (q : ℚ) : ℕ :=
  Int.toNat (q.num * ((D / q.den : ℕ) : ℤ) * (D : ℤ))

private lemma rat_mul_den_eq_num (q : ℚ) : q * (q.den : ℚ) = (q.num : ℚ) := by
  have hden_pos : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  calc
    q * (q.den : ℚ) = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) :=
      congrArg (· * (q.den : ℚ)) (Rat.num_div_den q).symm
    _ = (q.num : ℚ) := div_mul_cancel₀ _ hden_pos.ne'

private lemma toNatScale_cast_eq {D : ℕ} {q : ℚ} (hq : 0 ≤ q) (hd : q.den ∣ D) :
    ((toNatScale D q : ℕ) : ℚ) = q * (D : ℚ) ^ 2 := by
  have hden_pos : (0 : ℚ) < q.den := by exact_mod_cast q.pos
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := rat_mul_den_eq_num q
  have hnum_nonneg_rat : (0 : ℚ) ≤ q.num := hq_mul ▸ mul_nonneg hq hden_pos.le
  have hnum_nonneg : (0 : ℤ) ≤ q.num := by exact_mod_cast hnum_nonneg_rat
  have hprod_nonneg : 0 ≤ q.num * ((D / q.den : ℕ) : ℤ) * (D : ℤ) := by positivity
  unfold toNatScale
  rw [← Int.cast_natCast (Int.toNat _), Int.toNat_of_nonneg hprod_nonneg,
      Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  have hdiv : ((D / q.den : ℕ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  have hdiv' : ((D / q.den : ℕ) : ℚ) = (D : ℚ) / (q.den : ℚ) :=
    (eq_div_iff hden_pos.ne').mpr hdiv
  rw [hdiv', ← hq_mul]
  field_simp [hden_pos.ne']

private lemma isSquare_of_natCast_eq_mul_self (n : ℕ) (q : ℚ) (h : (n : ℚ) = q * q) :
    IsSquare n := by
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := rat_mul_den_eq_num q
  have hrat : (n : ℚ) * (q.den : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (q.num : ℚ) := by
    calc
      (n : ℚ) * (q.den : ℚ) * (q.den : ℚ)
          = (q * q) * (q.den : ℚ) * (q.den : ℚ) := by rw [h]
      _ = (q * (q.den : ℚ)) * (q * (q.den : ℚ)) := by ring
      _ = (q.num : ℚ) * (q.num : ℚ) := by rw [hq_mul]
  have hint : (n : ℤ) * (q.den : ℤ) * (q.den : ℤ) = q.num * q.num := by
    exact_mod_cast hrat
  have hnat : n * q.den * q.den = q.num.natAbs * q.num.natAbs := by
    have := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul] using this
  have hdvd : q.den ∣ q.num.natAbs * q.num.natAbs := ⟨n * q.den, by linarith⟩
  have hcop : Nat.Coprime q.den (q.num.natAbs * q.num.natAbs) :=
    q.reduced.symm.mul_right q.reduced.symm
  have hd_one : q.den = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  rw [hd_one, mul_one, mul_one] at hnat
  exact ⟨q.num.natAbs, hnat⟩

theorem OMA.solution : OMA.R_mse_3099983_R1.H2 := by
  intro A B hA hB hsq
  let a₀ : ℚ := A.min' hA
  have ha₀ : a₀ ∈ A := A.min'_mem hA
  let A' : Finset ℚ := A.image (fun a => a - a₀)
  let B' : Finset ℚ := B.image (fun b => b + a₀)
  have hA'_card : A'.card = A.card := Finset.card_image_of_injective A sub_left_injective
  have hB'_card : B'.card = B.card := Finset.card_image_of_injective B (add_left_injective a₀)
  have hA'_nonneg : ∀ x ∈ A', (0 : ℚ) ≤ x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact sub_nonneg.mpr (A.min'_le a ha)
  have hB'_nonneg : ∀ y ∈ B', (0 : ℚ) ≤ y := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    rcases hsq a₀ ha₀ b hb with ⟨r, hr⟩
    rw [add_comm, hr]
    exact mul_self_nonneg r
  have hsq' : ∀ x ∈ A', ∀ y ∈ B', IsSquare (x + y) := by
    intro x hx y hy
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
    have heq : (a - a₀) + (b + a₀) = a + b := by ring
    rw [heq]
    exact hsq a ha b hb
  let D : ℕ := ∏ q ∈ A' ∪ B', q.den
  have hD_pos : 0 < D := Finset.prod_pos (fun q _ => q.pos)
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  have hden_dvd_A' : ∀ x ∈ A', x.den ∣ D := fun x hx =>
    Finset.dvd_prod_of_mem (fun q : ℚ => q.den) (Finset.mem_union_left B' hx)
  have hden_dvd_B' : ∀ y ∈ B', y.den ∣ D := fun y hy =>
    Finset.dvd_prod_of_mem (fun q : ℚ => q.den) (Finset.mem_union_right A' hy)
  let U : Finset ℕ := A'.image (toNatScale D)
  let V : Finset ℕ := B'.image (toNatScale D)
  have hU_inj : Set.InjOn (toNatScale D) (A' : Set ℚ) := by
    intro x hx y hy hxy
    have hcast : ((toNatScale D x : ℕ) : ℚ) = ((toNatScale D y : ℕ) : ℚ) := by
      exact_mod_cast hxy
    rw [toNatScale_cast_eq (hA'_nonneg x hx) (hden_dvd_A' x hx),
        toNatScale_cast_eq (hA'_nonneg y hy) (hden_dvd_A' y hy)] at hcast
    exact mul_right_cancel₀ (pow_ne_zero 2 hD_ne) hcast
  have hV_inj : Set.InjOn (toNatScale D) (B' : Set ℚ) := by
    intro x hx y hy hxy
    have hcast : ((toNatScale D x : ℕ) : ℚ) = ((toNatScale D y : ℕ) : ℚ) := by
      exact_mod_cast hxy
    rw [toNatScale_cast_eq (hB'_nonneg x hx) (hden_dvd_B' x hx),
        toNatScale_cast_eq (hB'_nonneg y hy) (hden_dvd_B' y hy)] at hcast
    exact mul_right_cancel₀ (pow_ne_zero 2 hD_ne) hcast
  refine ⟨U, V, ?_, ?_, ?_⟩
  · exact (Finset.card_image_of_injOn hU_inj).trans hA'_card
  · exact (Finset.card_image_of_injOn hV_inj).trans hB'_card
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨y, hy, rfl⟩
    rcases hsq' x hx y hy with ⟨r, hr⟩
    refine isSquare_of_natCast_eq_mul_self (toNatScale D x + toNatScale D y) (r * (D : ℚ)) ?_
    rw [Nat.cast_add, toNatScale_cast_eq (hA'_nonneg x hx) (hden_dvd_A' x hx),
        toNatScale_cast_eq (hB'_nonneg y hy) (hden_dvd_B' y hy)]
    calc
      x * (D : ℚ) ^ 2 + y * (D : ℚ) ^ 2 = (x + y) * (D : ℚ) ^ 2 := by ring
      _ = (r * r) * (D : ℚ) ^ 2 := by rw [hr]
      _ = (r * (D : ℚ)) * (r * (D : ℚ)) := by ring
