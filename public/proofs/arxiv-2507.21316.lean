import OMAStatements.S_arxiv_2507_21316

namespace OMA.Arxiv250721316Proof

open OMA.S_arxiv_2507_21316

noncomputable section

private structure Q (R : Type*) where
  a0 : R
  a1 : R
  a2 : R
  a3 : R
  deriving DecidableEq

private lemma Q.ext {R : Type*} {x y : Q R} (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1)
    (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; subst h0 h1 h2 h3; rfl

private def addQ {R : Type*} [Add R] (x y : Q R) : Q R :=
  ⟨x.a0 + y.a0, x.a1 + y.a1, x.a2 + y.a2, x.a3 + y.a3⟩

private def negQ {R : Type*} [Neg R] (x : Q R) : Q R :=
  ⟨-x.a0, -x.a1, -x.a2, -x.a3⟩

private def subQ {R : Type*} [Sub R] (x y : Q R) : Q R :=
  ⟨x.a0 - y.a0, x.a1 - y.a1, x.a2 - y.a2, x.a3 - y.a3⟩

private def mulQ {R : Type*} [Ring R] (x y : Q R) : Q R :=
  ⟨(x.a0 * y.a0 - x.a1 * y.a1) - (x.a2 * (y.a2 - y.a3) + x.a3 * y.a3),
   x.a0 * y.a1 + x.a1 * y.a0 - x.a1 * y.a1 + x.a2 * y.a3 - x.a3 * y.a2,
   (x.a0 * y.a2 - x.a1 * y.a3) + (x.a2 * (y.a0 - y.a1) + x.a3 * y.a1),
   x.a0 * y.a3 + x.a1 * y.a2 - x.a1 * y.a3 - x.a2 * y.a1 + x.a3 * y.a0⟩

private def zeroQ {R : Type*} [CommRing R] : Q R := ⟨0, 0, 0, 0⟩
private def oneQ {R : Type*} [CommRing R] : Q R := ⟨1, 0, 0, 0⟩
private def natCastQ {R : Type*} [CommRing R] (n : ℕ) : Q R := ⟨n, 0, 0, 0⟩
private def intCastQ {R : Type*} [CommRing R] (k : ℤ) : Q R := ⟨k, 0, 0, 0⟩

private def nsmulQ {R : Type*} [CommRing R] (n : ℕ) (x : Q R) : Q R :=
  ⟨n * x.a0, n * x.a1, n * x.a2, n * x.a3⟩

private def zsmulQ {R : Type*} [CommRing R] (k : ℤ) (x : Q R) : Q R :=
  ⟨k * x.a0, k * x.a1, k * x.a2, k * x.a3⟩

private lemma addQ_assoc {R : Type*} [CommRing R] (x y z : Q R) :
    addQ (addQ x y) z = addQ x (addQ y z) := by apply Q.ext <;> dsimp [addQ] <;> ring

private lemma zero_addQ {R : Type*} [CommRing R] (x : Q R) :
    addQ zeroQ x = x := by apply Q.ext <;> dsimp [addQ, zeroQ] <;> ring

private lemma addQ_zero {R : Type*} [CommRing R] (x : Q R) :
    addQ x zeroQ = x := by apply Q.ext <;> dsimp [addQ, zeroQ] <;> ring

private lemma negQ_add {R : Type*} [CommRing R] (x : Q R) :
    addQ (negQ x) x = zeroQ := by apply Q.ext <;> dsimp [addQ, negQ, zeroQ] <;> ring

private lemma addQ_comm {R : Type*} [CommRing R] (x y : Q R) :
    addQ x y = addQ y x := by apply Q.ext <;> dsimp [addQ] <;> ring

private lemma subQ_eq {R : Type*} [CommRing R] (x y : Q R) :
    subQ x y = addQ x (negQ y) := by apply Q.ext <;> dsimp [subQ, addQ, negQ] <;> ring

private lemma nsmulQ_zero {R : Type*} [CommRing R] (x : Q R) :
    nsmulQ 0 x = zeroQ := by apply Q.ext <;> dsimp [nsmulQ, zeroQ] <;> simp

private lemma nsmulQ_succ {R : Type*} [CommRing R] (n : ℕ) (x : Q R) :
    nsmulQ (n + 1) x = addQ (nsmulQ n x) x := by
  apply Q.ext <;> dsimp [nsmulQ, addQ] <;> push_cast <;> ring

private lemma zsmulQ_zero {R : Type*} [CommRing R] (x : Q R) :
    zsmulQ 0 x = zeroQ := by apply Q.ext <;> dsimp [zsmulQ, zeroQ] <;> simp

private lemma zsmulQ_succ {R : Type*} [CommRing R] (n : ℕ) (x : Q R) :
    zsmulQ (Int.ofNat n.succ) x = addQ (zsmulQ (Int.ofNat n) x) x := by
  apply Q.ext <;> dsimp [zsmulQ, addQ] <;> push_cast <;> ring

private lemma zsmulQ_neg {R : Type*} [CommRing R] (n : ℕ) (x : Q R) :
    zsmulQ (Int.negSucc n) x = negQ (zsmulQ (↑n.succ) x) := by
  apply Q.ext <;> dsimp [zsmulQ, negQ] <;> push_cast <;> ring

private lemma mulQ_assoc {R : Type*} [CommRing R] (x y z : Q R) :
    mulQ (mulQ x y) z = mulQ x (mulQ y z) := by apply Q.ext <;> dsimp [mulQ] <;> ring

private lemma zero_mulQ {R : Type*} [CommRing R] (x : Q R) :
    mulQ zeroQ x = zeroQ := by apply Q.ext <;> dsimp [mulQ, zeroQ] <;> ring

private lemma mulQ_zero {R : Type*} [CommRing R] (x : Q R) :
    mulQ x zeroQ = zeroQ := by apply Q.ext <;> dsimp [mulQ, zeroQ] <;> ring

private lemma one_mulQ {R : Type*} [CommRing R] (x : Q R) :
    mulQ oneQ x = x := by apply Q.ext <;> dsimp [mulQ, oneQ] <;> ring

private lemma mulQ_one {R : Type*} [CommRing R] (x : Q R) :
    mulQ x oneQ = x := by apply Q.ext <;> dsimp [mulQ, oneQ] <;> ring

private lemma left_distribQ {R : Type*} [CommRing R] (x y z : Q R) :
    mulQ x (addQ y z) = addQ (mulQ x y) (mulQ x z) := by
  apply Q.ext <;> dsimp [mulQ, addQ] <;> ring

private lemma right_distribQ {R : Type*} [CommRing R] (x y z : Q R) :
    mulQ (addQ x y) z = addQ (mulQ x z) (mulQ y z) := by
  apply Q.ext <;> dsimp [mulQ, addQ] <;> ring

private lemma natCastQ_zero {R : Type*} [CommRing R] :
    natCastQ (0 : ℕ) = (zeroQ : Q R) := by apply Q.ext <;> dsimp [natCastQ, zeroQ] <;> simp

private lemma natCastQ_succ {R : Type*} [CommRing R] (n : ℕ) :
    natCastQ (n + 1) = addQ (natCastQ n : Q R) oneQ := by
  apply Q.ext <;> dsimp [natCastQ, addQ, oneQ] <;> push_cast <;> ring

private lemma intCastQ_ofNat {R : Type*} [CommRing R] (n : ℕ) :
    intCastQ (Int.ofNat n) = (natCastQ n : Q R) := by
  apply Q.ext <;> dsimp [intCastQ, natCastQ] <;> simp

private lemma intCastQ_negSucc {R : Type*} [CommRing R] (n : ℕ) :
    intCastQ (Int.negSucc n) = negQ (natCastQ (n + 1) : Q R) := by
  apply Q.ext <;> dsimp [intCastQ, negQ, natCastQ] <;> push_cast <;> ring

private instance {R : Type*} [CommRing R] : Ring (Q R) where
  zero := zeroQ
  one := oneQ
  add := addQ
  neg := negQ
  sub := subQ
  mul := mulQ
  nsmul := nsmulQ
  zsmul := zsmulQ
  natCast := natCastQ
  intCast := intCastQ
  add_assoc := addQ_assoc
  zero_add := zero_addQ
  add_zero := addQ_zero
  neg_add_cancel := negQ_add
  add_comm := addQ_comm
  sub_eq_add_neg := subQ_eq
  nsmul_zero := nsmulQ_zero
  nsmul_succ := nsmulQ_succ
  zsmul_zero' := zsmulQ_zero
  zsmul_succ' := zsmulQ_succ
  zsmul_neg' := zsmulQ_neg
  mul_assoc := mulQ_assoc
  zero_mul := zero_mulQ
  mul_zero := mulQ_zero
  one_mul := one_mulQ
  mul_one := mulQ_one
  left_distrib := left_distribQ
  right_distrib := right_distribQ
  natCast_zero := natCastQ_zero
  natCast_succ := natCastQ_succ
  intCast_ofNat := intCastQ_ofNat
  intCast_negSucc := intCastQ_negSucc

private lemma Q.mul_def {R : Type*} [CommRing R] (x y : Q R) : x * y = mulQ x y := rfl
private lemma Q.add_def {R : Type*} [CommRing R] (x y : Q R) : x + y = addQ x y := rfl
private lemma Q.zero_def {R : Type*} [CommRing R] : (0 : Q R) = zeroQ := rfl
private lemma Q.one_def {R : Type*} [CommRing R] : (1 : Q R) = oneQ := rfl

private def normQ (x : Q ℤ) : ℤ :=
  (x.a0 ^ 2 - x.a0 * x.a1 + x.a1 ^ 2) + (x.a2 ^ 2 - x.a2 * x.a3 + x.a3 ^ 2)

private lemma normQ_mul (x y : Q ℤ) : normQ (x * y) = normQ x * normQ y := by
  rw [Q.mul_def]
  dsimp [normQ, mulQ]
  ring

private lemma normQ_eq_zero_iff (x : Q ℤ) : normQ x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h2 : 2 * normQ x = 0 := by omega
    dsimp [normQ] at h2
    have hsq : x.a0 ^ 2 + x.a1 ^ 2 + (x.a0 - x.a1) ^ 2 +
        (x.a2 ^ 2 + x.a3 ^ 2 + (x.a2 - x.a3) ^ 2) = 0 := by linarith
    have h0 : x.a0 = 0 := by nlinarith
    have h1 : x.a1 = 0 := by nlinarith
    have h2' : x.a2 = 0 := by nlinarith
    have h3 : x.a3 = 0 := by nlinarith
    rw [Q.zero_def]
    apply Q.ext <;> assumption
  · rintro rfl
    rw [Q.zero_def]
    simp [normQ, zeroQ]

private def piG (g : G) : Q ℤ :=
  let sgn : ℤ := if g.snd.val < 2 then 1 else -1
  let v : Q ℤ :=
    if g.snd.val % 2 = 0 then
      if g.fst = 0 then ⟨1, 0, 0, 0⟩
      else if g.fst = 1 then ⟨0, 1, 0, 0⟩
      else ⟨-1, -1, 0, 0⟩
    else
      if g.fst = 0 then ⟨0, 0, 1, 0⟩
      else if g.fst = 1 then ⟨0, 0, 0, 1⟩
      else ⟨0, 0, -1, -1⟩
  ⟨sgn * v.a0, sgn * v.a1, sgn * v.a2, sgn * v.a3⟩

private def piHom : G →* Q ℤ where
  toFun := piG
  map_one' := rfl
  map_mul' := by
    intro g h
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

private def redQ : Q ℤ →+* Q (ZMod 2) where
  toFun x := ⟨x.a0, x.a1, x.a2, x.a3⟩
  map_one' := by rw [Q.one_def, Q.one_def]; apply Q.ext <;> simp [oneQ]
  map_mul' := by
    intro x y
    rw [Q.mul_def, Q.mul_def]
    apply Q.ext <;> dsimp [mulQ] <;> push_cast <;> ring
  map_zero' := by rw [Q.zero_def, Q.zero_def]; apply Q.ext <;> simp [zeroQ]
  map_add' := by
    intro x y
    rw [Q.add_def, Q.add_def]
    apply Q.ext <;> dsimp [addQ] <;> push_cast <;> ring

private def liftZ : MonoidAlgebra ℤ G →+* Q ℤ :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom (Q ℤ)) piHom
    (fun k g => by
      change (⟨k, 0, 0, 0⟩ : Q ℤ) * piHom g = piHom g * ⟨k, 0, 0, 0⟩
      rw [Q.mul_def, Q.mul_def]
      apply Q.ext <;> dsimp [mulQ] <;> ring)

private def castF : ZMod 2 →+* Q (ZMod 2) where
  toFun k := ⟨k, 0, 0, 0⟩
  map_one' := rfl
  map_mul' := by
    intro x y
    rw [Q.mul_def]
    apply Q.ext <;> dsimp [mulQ] <;> ring
  map_zero' := rfl
  map_add' := by
    intro x y
    rw [Q.add_def]
    apply Q.ext <;> dsimp [addQ] <;> ring

private def liftF : MonoidAlgebra (ZMod 2) G →+* Q (ZMod 2) :=
  MonoidAlgebra.liftNCRingHom castF (MonoidHom.comp redQ.toMonoidHom piHom)
    (fun k g => by
      dsimp [castF]
      change (⟨k, 0, 0, 0⟩ : Q (ZMod 2)) * _ = _ * ⟨k, 0, 0, 0⟩
      rw [Q.mul_def, Q.mul_def]
      apply Q.ext <;> dsimp [mulQ] <;> ring)

private lemma redQ_liftZ (a : MonoidAlgebra ℤ G) : redQ (liftZ a) = liftF (red a) := by
  have hhom : redQ.comp liftZ = liftF.comp red := by
    apply MonoidAlgebra.ringHom_ext
    · intro k
      simp only [RingHom.comp_apply, liftZ, liftF, red, MonoidAlgebra.mapRingHom_single,
        MonoidAlgebra.liftNCRingHom_single, map_one, mul_one, eq_intCast]
      apply Q.ext <;> simp [redQ, castF]
    · intro g
      simp only [RingHom.comp_apply, liftZ, liftF, red, MonoidAlgebra.mapRingHom_single,
        MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
        MonoidHom.coe_comp, Function.comp_apply, RingHom.coe_monoidHom_mk]
      rfl
  exact RingHom.congr_fun hhom a

private def yIdem : A :=
  MonoidAlgebra.single ⟨0, 1⟩ 1 +
  MonoidAlgebra.single ⟨0, 3⟩ 1 +
  MonoidAlgebra.single ⟨1, 0⟩ 1 +
  MonoidAlgebra.single ⟨1, 1⟩ 1 +
  MonoidAlgebra.single ⟨2, 3⟩ 1

private lemma yIdem_sq : yIdem * yIdem = yIdem := by
  dsimp [yIdem]
  simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, one_mul]
  ext g
  simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, MonoidAlgebra.coeff_single_apply]
  rcases g with ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

private lemma liftF_yIdem : liftF yIdem = ⟨0, 1, 1, 0⟩ := by
  simp only [yIdem, liftF, map_add, MonoidAlgebra.liftNCRingHom_single, map_one, one_mul,
    MonoidHom.coe_comp, Function.comp_apply, RingHom.coe_monoidHom_mk]
  rw [Q.add_def, Q.add_def, Q.add_def, Q.add_def]
  apply Q.ext <;> dsimp [addQ, redQ, piHom, piG] <;> decide

private lemma not_allIdempotentsLift : ¬ allIdempotentsLift := by
  intro h
  obtain ⟨a, k, hk, ha, hred⟩ := h yIdem yIdem_sq
  have haQ : liftZ a * (liftZ a - (k : Q ℤ)) = 0 := by
    have h1 : liftZ (a * a) = liftZ (k • a) := congrArg liftZ ha
    rw [map_mul] at h1
    have hsm : liftZ (k • a) = (k : Q ℤ) * liftZ a := by
      have : k • a = (k : MonoidAlgebra ℤ G) * a := by rw [zsmul_eq_mul]
      rw [this, map_mul, map_intCast]
    rw [hsm] at h1
    rw [mul_sub, h1, (Int.cast_commute k (liftZ a)).symm.eq, sub_self]
  have hn : normQ (liftZ a) * normQ (liftZ a - (k : Q ℤ)) = 0 := by
    rw [← normQ_mul, haQ, Q.zero_def]
    simp [normQ, zeroQ]
  rcases mul_eq_zero.mp hn with h0 | h0
  · have hz : liftZ a = 0 := (normQ_eq_zero_iff _).mp h0
    have hr := redQ_liftZ a
    rw [hz, map_zero, hred, liftF_yIdem] at hr
    have := congrArg Q.a1 hr
    revert this; decide
  · have hz : liftZ a = (k : Q ℤ) := sub_eq_zero.mp ((normQ_eq_zero_iff _).mp h0)
    have hr := redQ_liftZ a
    rw [hz, hred, liftF_yIdem] at hr
    have h1 := congrArg Q.a1 hr
    change ((0 : ℤ) : ZMod 2) = 1 at h1
    revert h1; decide

private lemma r_cube : r * r * r = (1 : G) := by decide

private def rho1 : G →* Matrix (Fin 1) (Fin 1) ℤ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

private lemma one_zero_mem : (1, 0) ∈ positiveImage := by
  refine AddSubmonoid.subset_closure ⟨1, rho1, ?_⟩
  dsimp [integralClass, species, rho1]
  have h1 : ((1 : Matrix (Fin 1) (Fin 1) ℤ).map (fun x : ℤ => (x : F))) = 1 := by
    ext i j; fin_cases i; fin_cases j; simp
  rw [h1, Matrix.toLin'_one, sub_self]
  simp

private def Rmat : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]
private def Smat : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

private def rho2 : G →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun g := (if g.fst = 0 then 1 else if g.fst = 1 then Rmat else Rmat * Rmat) *
    (if g.snd.val % 2 = 0 then 1 else Smat)
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> decide
  map_mul' := by
    intro g h
    rcases g with ⟨a, b⟩
    rcases h with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> decide

private lemma zero_two_mem : (0, 2) ∈ positiveImage := by
  refine AddSubmonoid.subset_closure ⟨2, rho2, ?_⟩
  dsimp [integralClass, species]
  have hM : (rho2 r).map (Int.castRingHom F) = !![0, 1; 1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp [rho2, r, Rmat, Smat] <;> decide
  rw [hM]
  set M : Matrix (Fin 2) (Fin 2) F := !![0, 1; 1, 1]
  have hM1 : (M - 1) * M = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have hM2 : M * (M - 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  set T : Module.End F (Fin 2 → F) := Matrix.toLin' M
  have hTsub : T - 1 = Matrix.toLin' (M - 1) := by
    dsimp [T]
    rw [map_sub, Matrix.toLin'_one]
  have hT1 : (T - 1) ∘ₗ T = LinearMap.id := by
    rw [hTsub, ← Matrix.toLin'_mul, hM1, Matrix.toLin'_one]
  have hT2 : T ∘ₗ (T - 1) = LinearMap.id := by
    rw [hTsub, ← Matrix.toLin'_mul, hM2, Matrix.toLin'_one]
  have hker : (T - 1).ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 := congrArg (fun f : Module.End F (Fin 2 → F) => f x) hT2
    simpa [LinearMap.mem_ker.mp hx] using h0.symm
  have hrange : (T - 1).range = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨T y, ?_⟩
    have h0 := congrArg (fun f : Module.End F (Fin 2 → F) => f y) hT1
    simpa using h0
  rw [hker, hrange]
  simp

private lemma orbit_div_three {W : Type*} [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (J : W →ₗ[F] W) (hJ : ∀ w : W, J (J w) + J w + w = 0) :
    ∀ k : ℕ, ∀ T : Finset W, T.card = k → (0 : W) ∉ T → (∀ w ∈ T, J w ∈ T) → 3 ∣ T.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro T hk h0 hcl
    rcases T.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
    · simp
    have hw0 : w ≠ 0 := fun h => h0 (h ▸ hw)
    have h2 : ∀ x : W, x + x = 0 := by
      intro x
      have : (1 + 1 : F) • x = 0 := by
        have h11 : (1 + 1 : F) = 0 := by decide
        rw [h11, zero_smul]
      simpa [add_smul, one_smul] using this
    have hJ3 : ∀ x : W, J (J (J x)) = x := by
      intro x
      have h1 := hJ x
      have h2' := hJ (J x)
      have hsum : (J (J (J x)) + J (J x) + J x) + (J (J x) + J x + x) = 0 := by rw [h2', h1, add_zero]
      have hcancel : J (J (J x)) + x = (J (J (J x)) + J (J x) + J x) + (J (J x) + J x + x) := by
        calc J (J (J x)) + x
            = J (J (J x)) + (J (J x) + J (J x)) + (J x + J x) + x := by rw [h2, h2, add_zero, add_zero]
          _ = (J (J (J x)) + J (J x) + J x) + (J (J x) + J x + x) := by abel
      rw [hsum] at hcancel
      calc J (J (J x))
          = J (J (J x)) + (x + x) := by rw [h2, add_zero]
        _ = (J (J (J x)) + x) + x := by abel
        _ = 0 + x := by rw [hcancel]
        _ = x := zero_add x
    have hJw : J w ∈ T := hcl w hw
    have hJJw : J (J w) ∈ T := hcl (J w) hJw
    have hne1 : w ≠ J w := by
      intro heq
      have h1 := hJ w
      have hJw' : J w = w := heq.symm
      rw [hJw', hJw'] at h1
      have : w = 0 := by
        calc w = w + (w + w) := by rw [h2, add_zero]
          _ = w + w + w := by abel
          _ = 0 := h1
      exact hw0 this
    have hne2 : w ≠ J (J w) := by
      intro heq
      have h1 := hJ w
      rw [← heq, add_comm w (J w)] at h1
      have hJw0 : J w = 0 := by
        calc J w = J w + (w + w) := by rw [h2, add_zero]
          _ = J w + w + w := by abel
          _ = 0 := h1
      have : w = 0 := by rw [← hJ3 w, hJw0, map_zero, map_zero]
      exact hw0 this
    have hne3 : J w ≠ J (J w) := by
      intro heq
      have := congrArg J heq
      rw [hJ3 w] at this
      exact hne2 this.symm
    let C : Finset W := {w, J w, J (J w)}
    have hCsub : C ⊆ T := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hCcard : C.card = 3 := by
      simp [C, Finset.card_insert_of_notMem, hne1, hne2, hne3]
    let T' := T \ C
    have h0' : (0 : W) ∉ T' := fun h => h0 (Finset.sdiff_subset h)
    have hJinj : Function.Injective J := by
      intro x y hxy
      have := congrArg (fun z => J (J z)) hxy
      simpa [hJ3] using this
    have hcl' : ∀ x ∈ T', J x ∈ T' := by
      intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      refine ⟨hcl x hx.1, ?_⟩
      intro hJx
      apply hx.2
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hJx ⊢
      rcases hJx with hJx | hJx | hJx
      · right; right; exact hJinj (by rw [hJx, hJ3])
      · left; exact hJinj hJx
      · right; left; exact hJinj hJx
    have hcard' : T'.card + 3 = T.card := by
      have := Finset.card_sdiff_add_card_inter T C
      rw [Finset.inter_eq_right.mpr hCsub, hCcard] at this
      exact this
    have hlt : T'.card < k := by omega
    have hdvd : 3 ∣ T'.card := ih T'.card hlt T' rfl h0' hcl'
    rw [← hcard']
    exact dvd_add hdvd (dvd_refl 3)

private lemma even_finrank_range {n : ℕ} (T : Module.End F (Fin n → F)) (hT3 : T * T * T = 1) :
    Even (Module.finrank F ↥(T - 1).range) := by
  let W := (T - 1).range
  have hinv : ∀ y ∈ W, T y ∈ W := by
    intro y hy
    obtain ⟨x, rfl⟩ := LinearMap.mem_range.mp hy
    refine LinearMap.mem_range.mpr ⟨T x, ?_⟩
    simp [Module.End.mul_apply, LinearMap.sub_apply]
  let J : W →ₗ[F] W :=
    { toFun := fun w => ⟨T w.1, hinv w.1 w.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  have hJ : ∀ w : W, J (J w) + J w + w = 0 := by
    intro w
    ext
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp w.2
    have h2 : ∀ z : Fin n → F, -z = z := by
      intro z
      have h11 : (-1 : F) = 1 := by decide
      calc -z = (-1 : F) • z := by simp
        _ = (1 : F) • z := by rw [h11]
        _ = z := one_smul F z
    change T (T w.1) + T w.1 + w.1 = 0
    rw [← hx]
    have hT3x : T (T (T x)) = x := by
      have := congrArg (fun f : Module.End F (Fin n → F) => f x) hT3
      simpa [Module.End.mul_apply] using this
    simp only [sub_eq_add_neg, map_add, map_neg, LinearMap.sub_apply, LinearMap.one_apply, hT3x, h2]
    calc (T (T x) + T x) + (T (T x) + T x) + (T x + x) + (T x + x)
        = (T (T x) + T (T x)) + (T x + T x) + (T x + T x) + (x + x) := by abel
      _ = 0 := by
        have hz : ∀ u : Fin n → F, u + u = 0 := by
          intro u
          have : u + -u = 0 := add_neg_cancel u
          rwa [h2 u] at this
        simp [hz]
  classical
  haveI : Fintype W := Fintype.ofFinite W
  have hdvd : 3 ∣ ((Finset.univ : Finset W).erase 0).card :=
    orbit_div_three J hJ _ rfl (Finset.notMem_erase 0 _) (fun w hw => by
      rw [Finset.mem_erase] at hw ⊢
      refine ⟨fun hJw0 => hw.1 ?_, Finset.mem_univ _⟩
      have h0 := hJ w
      rw [hJw0, map_zero, zero_add, zero_add] at h0
      exact h0)
  have hcardW : Fintype.card W = 2 ^ Module.finrank F W := by
    have e : W ≃ (Fin (Module.finrank F W) → F) := (Module.finBasis F W).equivFun.toEquiv
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hcardE : ((Finset.univ : Finset W).erase 0).card = 2 ^ Module.finrank F W - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcardW]
  rw [hcardE] at hdvd
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨k, hk⟩ := hodd
  rw [hk, pow_add, pow_mul, pow_one, show (2 ^ 2 : ℕ) = 4 from rfl] at hdvd
  have hpow : (4 ^ k * 2 - 1) % 3 = 1 := by
    have h4k : 4 ^ k % 3 = 1 := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
    have hpos : 1 ≤ 4 ^ k * 2 := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  have h0 : (4 ^ k * 2 - 1) % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
  omega

private lemma projectiveClassCondition_holds : projectiveClassCondition := by
  intro n ρ _
  have hT3 : ρ r * ρ r * ρ r = 1 := by
    rw [← map_mul, ← map_mul, r_cube, map_one]
  have heven := even_finrank_range (ρ r) hT3
  obtain ⟨m, hm⟩ := heven
  dsimp [species]
  set u := Module.finrank F ↥(ρ r - 1).ker
  have hsplit : (u, m + m) = u • (1, 0) + m • (0, 2) := by
    ext <;> simp [two_mul]
  rw [hm, hsplit]
  exact AddSubmonoid.add_mem _
    (AddSubmonoid.nsmul_mem _ one_zero_mem u)
    (AddSubmonoid.nsmul_mem _ zero_two_mem m)

end

end OMA.Arxiv250721316Proof

open OMA.S_arxiv_2507_21316 OMA.Arxiv250721316Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2507_21316.main) := by
  intro h
  exact not_allIdempotentsLift (h.mpr projectiveClassCondition_holds)
