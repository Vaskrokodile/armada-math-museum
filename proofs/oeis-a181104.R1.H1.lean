import OMAReductions.R_oeis_a181104_R1

private def B : ℕ := 1152921504606846976

private lemma B_gt_691 : 691 < B := by decide

private lemma B_pos : 0 < B := by decide

private lemma bound_mul_690 : 1000 * 690 * 690 < B := by decide

private lemma bound_pow5 : 691 ^ 5 < B := by decide

private lemma bound_tail_eval : 1 + 690 * 500 < B := by decide

private def myPowAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | bits + 1, x, n =>
    if n == 0 then 1
    else
      let p := myPowAux bits x (n / 2)
      if n % 2 == 0 then p * p else x * p * p

private def myPow (x n : ℕ) : ℕ := myPowAux 11 x n

private lemma myPowAux_eq (bits x n : ℕ) (hn : n < 2 ^ bits) : myPowAux bits x n = x ^ n := by
  induction bits generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this
    rfl
  | succ b ih =>
    unfold myPowAux
    by_cases h0 : n = 0
    · subst h0; simp
    · have h0b : (n == 0) = false := beq_false_of_ne h0
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ b := by
        have : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
        omega
      rw [ih (n / 2) hhalf]
      by_cases hmod : n % 2 = 0
      · have hmb : (n % 2 == 0) = true := beq_iff_eq.mpr hmod
        rw [hmb]
        simp only [↓reduceIte]
        rw [← pow_add]
        congr 1
        omega
      · have hmb : (n % 2 == 0) = false := beq_false_of_ne hmod
        rw [hmb]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have h1 : x * x ^ (n / 2) * x ^ (n / 2) = x ^ (1 + n / 2 + n / 2) := by ring
        rw [h1]
        congr 1
        omega

private lemma myPow_eq (x n : ℕ) (hn : n < 2048) : myPow x n = x ^ n :=
  myPowAux_eq 11 x n (by omega)

private def pow2B : ℕ → ℕ
  | 0 => B
  | d + 1 => let p := pow2B d; p * p

private lemma pow2B_eq (d : ℕ) : pow2B d = B ^ (2 ^ d) := by
  induction d with
  | zero => simp [pow2B]
  | succ d ih =>
    simp only [pow2B, ih]
    rw [← pow_add, pow_succ]
    congr 1
    omega

private def reducePow2 : ℕ → ℕ → ℕ
  | 0, x => (x % B) % 691
  | d + 1, x =>
    if x == 0 then 0
    else
      let half := pow2B d
      reducePow2 d (x % half) + half * reducePow2 d (x / half)

private lemma div_pow_mod_split (x half : ℕ) (i d : ℕ) (hi : i < d) (hhalf : half = B ^ d) :
    ((x % half) / B ^ i) % B = (x / B ^ i) % B := by
  have hk : d = i + 1 + (d - i - 1) := by omega
  have hfac : half = B ^ i * (B * B ^ (d - i - 1)) := by
    rw [hhalf]
    conv_lhs => rw [hk]
    rw [pow_add, pow_add, pow_one, mul_assoc]
  have hbi : 0 < B ^ i := pow_pos B_pos i
  conv_rhs => rw [← Nat.mod_add_div x half]
  rw [hfac, mul_assoc (B ^ i), Nat.add_mul_div_left _ _ hbi]
  rw [mul_assoc B, Nat.add_mul_mod_self_left]

private lemma reducePow2_spec (d x : ℕ) :
    reducePow2 d x < B ^ (2 ^ d) ∧
    ∀ i < 2 ^ d, (reducePow2 d x / B ^ i) % B = ((x / B ^ i) % B) % 691 := by
  induction d generalizing x with
  | zero =>
    simp only [reducePow2, pow_zero, pow_one]
    refine ⟨lt_trans (Nat.mod_lt _ (by decide)) B_gt_691, ?_⟩
    intro i hi
    have : i = 0 := by omega
    subst this
    simp only [pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) B_gt_691)
  | succ d ih =>
    unfold reducePow2
    by_cases hx : x = 0
    · subst hx
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨pow_pos B_pos _, ?_⟩
      intro i _
      simp
    · have hxb : (x == 0) = false := beq_false_of_ne hx
      rw [hxb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hhalf_eq : pow2B d = B ^ (2 ^ d) := pow2B_eq d
      set half := pow2B d
      have hhalf_pos : 0 < half := by rw [hhalf_eq]; exact pow_pos B_pos _
      have ih_lo := ih (x % half)
      have ih_hi := ih (x / half)
      rw [← hhalf_eq] at ih_lo ih_hi
      have hpow_sq : half * half = B ^ (2 ^ (d + 1)) := by
        rw [hhalf_eq, ← pow_add, pow_succ]
        congr 1; omega
      have hlt : reducePow2 d (x % half) + half * reducePow2 d (x / half) < B ^ (2 ^ (d + 1)) := by
        rw [← hpow_sq]
        have h1 : reducePow2 d (x % half) + half * reducePow2 d (x / half) < half + half * reducePow2 d (x / half) := by omega
        have h2 : half + half * reducePow2 d (x / half) = half * (reducePow2 d (x / half) + 1) := by ring
        have h3 : half * (reducePow2 d (x / half) + 1) ≤ half * half := Nat.mul_le_mul_left half (by omega)
        omega
      refine ⟨hlt, ?_⟩
      intro i hi
      by_cases hil : i < 2 ^ d
      · have h1 := div_pow_mod_split (reducePow2 d (x % half) + half * reducePow2 d (x / half)) half i (2 ^ d) hil hhalf_eq
        have hmod_eq : (reducePow2 d (x % half) + half * reducePow2 d (x / half)) % half = reducePow2 d (x % half) := by
          rw [Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt ih_lo.1
        rw [hmod_eq] at h1
        rw [← h1, ih_lo.2 i hil, div_pow_mod_split x half i (2 ^ d) hil hhalf_eq]
      · have hj : i - 2 ^ d < 2 ^ d := by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        have hi_eq : B ^ i = half * B ^ (i - 2 ^ d) := by
          rw [hhalf_eq, ← pow_add]
          congr 1; omega
        rw [hi_eq, ← Nat.div_div_eq_div_mul]
        have hdiv_half : (reducePow2 d (x % half) + half * reducePow2 d (x / half)) / half = reducePow2 d (x / half) := by
          rw [Nat.add_mul_div_left _ _ hhalf_pos, Nat.div_eq_of_lt ih_lo.1, zero_add]
        rw [hdiv_half, ih_hi.2 (i - 2 ^ d) hj, Nat.div_div_eq_div_mul, ← hi_eq]

private lemma lt_pow_of_digits_zero (y : ℕ) (m k : ℕ) (hmk : m ≤ k)
    (hy : y < B ^ k) (hzero : ∀ i, m ≤ i → i < k → (y / B ^ i) % B = 0) :
    y < B ^ m := by
  induction k with
  | zero =>
    have : m = 0 := by omega
    subst this; exact hy
  | succ k ih =>
    by_cases hle : m ≤ k
    · apply ih hle
      · have hk := hzero k hle (Nat.lt_succ_self k)
        have hdiv_lt : y / B ^ k < B := by
          rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos k), ← pow_succ']
          exact hy
        have hdiv0 : y / B ^ k = 0 := by
          rw [← Nat.mod_eq_of_lt hdiv_lt]
          exact hk
        exact (Nat.div_eq_zero_iff_lt (pow_pos B_pos k)).mp hdiv0
      · intro i him hik
        exact hzero i him (Nat.lt_succ_of_lt hik)
    · have : m = k + 1 := by omega
      subst this; exact hy

private lemma reducePow2_1000 (x : ℕ) :
    reducePow2 10 (x % B ^ 1000) < B ^ 1000 ∧
    ∀ i < 1000, (reducePow2 10 (x % B ^ 1000) / B ^ i) % B = ((x / B ^ i) % B) % 691 := by
  have hspec := reducePow2_spec 10 (x % B ^ 1000)
  have h1024 : (2 : ℕ) ^ 10 = 1024 := by decide
  rw [h1024] at hspec
  refine ⟨lt_pow_of_digits_zero _ 1000 1024 (by omega) hspec.1 ?_, ?_⟩
  · intro i him hik
    rw [hspec.2 i hik]
    have hlt : x % B ^ 1000 < B ^ i :=
      lt_of_lt_of_le (Nat.mod_lt _ (pow_pos B_pos _)) (Nat.pow_le_pow_right B_pos him)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.zero_mod]
  · intro i hi
    rw [hspec.2 i (by omega)]
    rw [div_pow_mod_split x (B ^ 1000) i 1000 hi rfl]

private noncomputable def encToNatPoly (x : ℕ) : Polynomial ℕ :=
  ∑ i ∈ Finset.range 1000, Polynomial.monomial i ((x / B ^ i) % B)

private noncomputable def decodePoly (x : ℕ) : Polynomial (ZMod 691) :=
  (encToNatPoly x).map (Nat.castRingHom (ZMod 691))

private def ValidEnc (x : ℕ) : Prop :=
  x < B ^ 1000 ∧ ∀ i < 1000, (x / B ^ i) % B < 691

private def Agree (p q : Polynomial (ZMod 691)) : Prop :=
  ∀ i < 1000, p.coeff i = q.coeff i

private lemma agree_refl (p : Polynomial (ZMod 691)) : Agree p p := fun _ _ => rfl

private lemma agree_symm {p q : Polynomial (ZMod 691)} (h : Agree p q) : Agree q p :=
  fun i hi => (h i hi).symm

private lemma agree_trans {p q r : Polynomial (ZMod 691)} (h1 : Agree p q) (h2 : Agree q r) :
    Agree p r :=
  fun i hi => (h1 i hi).trans (h2 i hi)

private lemma agree_mul {p₁ p₂ q₁ q₂ : Polynomial (ZMod 691)}
    (h1 : Agree p₁ q₁) (h2 : Agree p₂ q₂) : Agree (p₁ * p₂) (q₁ * q₂) := by
  intro i hi
  simp only [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hsum : x.1 + x.2 = i := by simpa using hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma agree_pow {p q : Polynomial (ZMod 691)} (h : Agree p q) (d : ℕ) :
    Agree (p ^ d) (q ^ d) := by
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    rw [pow_succ, pow_succ]
    exact agree_mul ih h

private lemma encToNatPoly_coeff (x i : ℕ) :
    (encToNatPoly x).coeff i = if i < 1000 then (x / B ^ i) % B else 0 := by
  unfold encToNatPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_range]

private lemma decodePoly_coeff (x i : ℕ) (hi : i < 1000) :
    (decodePoly x).coeff i = (((x / B ^ i) % B : ℕ) : ZMod 691) := by
  unfold decodePoly
  rw [Polynomial.coeff_map, encToNatPoly_coeff, if_pos hi]
  rfl

private lemma sum_digits_mod (x m : ℕ) :
    ∑ i ∈ Finset.range m, ((x / B ^ i) % B) * B ^ i = x % B ^ m := by
  induction m generalizing x with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, Nat.div_one]
    have hterm : ∑ i ∈ Finset.range m, ((x / B ^ (i + 1)) % B) * B ^ (i + 1) =
        B * ∑ i ∈ Finset.range m, (((x / B) / B ^ i) % B) * B ^ i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hterm, ih (x / B), add_comm]
    have hsplit : x = x % B + B * ((x / B) % B ^ m) + B ^ (m + 1) * ((x / B) / B ^ m) := by
      conv_lhs => rw [← Nat.mod_add_div x B, ← Nat.mod_add_div (x / B) (B ^ m)]
      rw [pow_succ']
      ring
    have hlt : x % B + B * ((x / B) % B ^ m) < B ^ (m + 1) := by
      have h1 := Nat.mod_lt x B_pos
      have h2 := Nat.mod_lt (x / B) (pow_pos B_pos m)
      have h3 : B * ((x / B) % B ^ m) + B ≤ B * B ^ m := by
        rw [← mul_add_one]
        exact Nat.mul_le_mul_left B h2
      rw [pow_succ']
      omega
    conv_rhs => rw [hsplit, add_comm (x % B + B * ((x / B) % B ^ m)), Nat.mul_add_mod_self_left]
    exact (Nat.mod_eq_of_lt hlt).symm

private lemma encToNatPoly_eval (x : ℕ) (hx : x < B ^ 1000) :
    (encToNatPoly x).eval B = x := by
  unfold encToNatPoly
  rw [Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [sum_digits_mod x 1000]
  exact Nat.mod_eq_of_lt hx

private lemma eval_B_digits_aux (c : ℕ → ℕ) (m : ℕ) (hc : ∀ j < m, c j < B) :
    ∀ i < m, ((∑ j ∈ Finset.range m, c j * B ^ j) / B ^ i) % B = c i := by
  induction m generalizing c with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one]
    have hterm : ∑ j ∈ Finset.range m, c (j + 1) * B ^ (j + 1) =
        B * ∑ j ∈ Finset.range m, c (j + 1) * B ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ']
      ring
    rw [hterm]
    have hc0 : c 0 < B := hc 0 (Nat.zero_lt_succ m)
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one, add_comm (B * _), Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt hc0
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, add_comm (B * _),
          Nat.add_mul_div_left _ _ B_pos, Nat.div_eq_of_lt hc0, zero_add]
      exact ih (fun j => c (j + 1)) (fun j hj => hc (j + 1) (by omega)) i (by omega)

private lemma poly_eval_B_digit (P : Polynomial ℕ) (hP : ∀ j, P.coeff j < B) (i : ℕ) :
    (P.eval B / B ^ i) % B = P.coeff i := by
  set M := max (P.natDegree + 1) (i + 1)
  have hdeg : P.natDegree < M := by omega
  have hiM : i < M := by omega
  have hsum : P = ∑ j ∈ Finset.range M, Polynomial.monomial j (P.coeff j) := by
    ext k
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs with hk
    · rfl
    · have hlt : P.natDegree < k := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  have heval : P.eval B = ∑ j ∈ Finset.range M, P.coeff j * B ^ j := by
    conv_lhs => rw [hsum, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_monomial]
  rw [heval]
  exact eval_B_digits_aux P.coeff M (fun j _ => hP j) i hiM

private lemma reduce1000_poly_spec (P : Polynomial ℕ) (hP : ∀ j, P.coeff j < B) :
    ValidEnc (reducePow2 10 (P.eval B % B ^ 1000)) ∧
    Agree (decodePoly (reducePow2 10 (P.eval B % B ^ 1000)))
      (P.map (Nat.castRingHom (ZMod 691))) := by
  have hspec := reducePow2_1000 (P.eval B)
  refine ⟨⟨hspec.1, ?_⟩, ?_⟩
  · intro i hi
    rw [hspec.2 i hi]
    exact Nat.mod_lt _ (by decide)
  · intro i hi
    rw [decodePoly_coeff _ i hi, hspec.2 i hi, poly_eval_B_digit P hP i, Polynomial.coeff_map]
    simp [Nat.castRingHom]

private lemma mul_valid_coeff_lt (A C : Polynomial ℕ)
    (hA : ∀ i, A.coeff i < 691) (hC : ∀ i, C.coeff i < 691)
    (hAsupp : ∀ i ≥ 1000, A.coeff i = 0) :
    ∀ k, (A * C).coeff k < B := by
  intro k
  rw [Polynomial.coeff_mul]
  have hanti : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, A.coeff x.1 * C.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < 1000),
        A.coeff x.1 * C.coeff x.2 := by
    symm
    apply Finset.sum_filter_of_ne
    intro x _ hne
    by_contra hlt
    have hge : 1000 ≤ x.1 := by omega
    apply hne
    rw [hAsupp x.1 hge, zero_mul]
  calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, A.coeff x.1 * C.coeff x.2
      = ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < 1000),
          A.coeff x.1 * C.coeff x.2 := hanti
    _ ≤ ∑ _x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < 1000), 690 * 690 := by
        apply Finset.sum_le_sum
        intro x _
        have h1 : A.coeff x.1 ≤ 690 := Nat.le_of_lt_succ (hA x.1)
        have h2 : C.coeff x.2 ≤ 690 := Nat.le_of_lt_succ (hC x.2)
        exact Nat.mul_le_mul h1 h2
    _ = ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < 1000)).card * (690 * 690) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 1000 * (690 * 690) := by
        apply Nat.mul_le_mul_right
        have hsub : (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 < 1000) ⊆
            (Finset.range 1000).image (fun a => (a, k - a)) := by
          intro x hx
          rw [Finset.mem_filter] at hx
          have hsum : x.1 + x.2 = k := by simpa using hx.1
          rw [Finset.mem_image]
          refine ⟨x.1, Finset.mem_range.mpr hx.2, ?_⟩
          ext <;> (simp; try omega)
        exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (Finset.card_range 1000).le)
    _ < B := by rw [← mul_assoc]; exact bound_mul_690

private lemma mulMod_spec (a b : ℕ) (ha : ValidEnc a) (hb : ValidEnc b) :
    ValidEnc (reducePow2 10 ((a * b) % B ^ 1000)) ∧
    Agree (decodePoly (reducePow2 10 ((a * b) % B ^ 1000)))
      (decodePoly a * decodePoly b) := by
  let A := encToNatPoly a
  let C := encToNatPoly b
  have heval : a * b = (A * C).eval B := by
    rw [Polynomial.eval_mul, encToNatPoly_eval a ha.1, encToNatPoly_eval b hb.1]
  have hA : ∀ i, A.coeff i < 691 := by
    intro i
    dsimp [A]
    rw [encToNatPoly_coeff]
    split_ifs with hi
    · exact ha.2 i hi
    · omega
  have hC : ∀ i, C.coeff i < 691 := by
    intro i
    dsimp [C]
    rw [encToNatPoly_coeff]
    split_ifs with hi
    · exact hb.2 i hi
    · omega
  have hAsupp : ∀ i ≥ 1000, A.coeff i = 0 := by
    intro i hi
    dsimp [A]
    rw [encToNatPoly_coeff, if_neg (by omega)]
  have hlt := mul_valid_coeff_lt A C hA hC hAsupp
  have hspec := reduce1000_poly_spec (A * C) hlt
  rw [← heval] at hspec
  refine ⟨hspec.1, ?_⟩
  simpa [decodePoly, Polynomial.map_mul, A, C] using hspec.2

private lemma natPoly_coeff_le_eval_one (P : Polynomial ℕ) (j : ℕ) : P.coeff j ≤ P.eval 1 := by
  by_cases hj : j ∈ P.support
  · rw [Polynomial.eval_eq_sum]
    change P.coeff j ≤ ∑ e ∈ P.support, P.coeff e * 1 ^ e
    have := Finset.single_le_sum (f := fun e => P.coeff e * 1 ^ e)
      (fun _ _ => Nat.zero_le _) hj
    simpa using this
  · rw [Polynomial.notMem_support_iff.mp hj]
    exact Nat.zero_le _

private def prodLeafGo : ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | bk, n + 1, acc => prodLeafGo (bk * B) n (acc + 690 * (acc * bk))

private lemma prodLeafGo_eq (lo len : ℕ) (P : Polynomial ℕ) (hlo : lo + len < 2048) :
    prodLeafGo (B ^ lo) len (P.eval B) =
    (P * ∏ k ∈ Finset.Ico lo (lo + len), (1 + 690 * Polynomial.X ^ k : Polynomial ℕ)).eval B := by
  induction len generalizing lo P with
  | zero =>
    simp [prodLeafGo]
  | succ len ih =>
    unfold prodLeafGo
    have hstep : P.eval B + 690 * (P.eval B * B ^ lo) =
        (P * (1 + 690 * Polynomial.X ^ lo)).eval B := by
      simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hstep]
    have hpow : B ^ lo * B = B ^ (lo + 1) := by rw [pow_succ]
    rw [hpow]
    have ih' := ih (lo + 1) (P * (1 + 690 * Polynomial.X ^ lo)) (by omega)
    rw [ih']
    congr 1
    rw [mul_assoc]
    congr 1
    have hIco : Finset.Ico lo (lo + (len + 1)) = insert lo (Finset.Ico (lo + 1) (lo + 1 + len)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.prod_insert (by simp)]

private lemma cast_prod_one_add_690 (lo hi : ℕ) :
    (∏ k ∈ Finset.Ico lo hi, (1 + 690 * Polynomial.X ^ k : Polynomial ℕ)).map
      (Nat.castRingHom (ZMod 691)) =
    ∏ k ∈ Finset.Ico lo hi, (1 - Polynomial.X ^ k : Polynomial (ZMod 691)) := by
  rw [Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_ofNat,
    Polynomial.map_pow, Polynomial.map_X]
  have h690 : (690 : Polynomial (ZMod 691)) = -1 := by
    rw [← Polynomial.C_ofNat]
    simpa using congr_arg Polynomial.C (by decide : (690 : ZMod 691) = -1)
  rw [h690]
  ring

private lemma prodLeaf_spec (lo len : ℕ) (hlen : len ≤ 5) (hhi : lo + len < 2048) :
    let res := reducePow2 10 ((prodLeafGo (myPow B lo) len 1) % B ^ 1000)
    ValidEnc res ∧
    Agree (decodePoly res) (∏ k ∈ Finset.Ico lo (lo + len), (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) := by
  have hpow : myPow B lo = B ^ lo := myPow_eq B lo (by omega)
  set Q : Polynomial ℕ := ∏ k ∈ Finset.Ico lo (lo + len), (1 + 690 * Polynomial.X ^ k)
  have hgo : prodLeafGo (myPow B lo) len 1 = Q.eval B := by
    rw [hpow]
    simpa using prodLeafGo_eq lo len 1 hhi
  have heval1 : Q.eval 1 = 691 ^ len := by
    simp only [Q, Polynomial.eval_prod]
    simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
    rw [Finset.prod_const, Nat.card_Ico]
    congr 1; omega
  have hQlt : ∀ j, Q.coeff j < B := by
    intro j
    calc Q.coeff j ≤ Q.eval 1 := natPoly_coeff_le_eval_one Q j
      _ = 691 ^ len := heval1
      _ ≤ 691 ^ 5 := Nat.pow_le_pow_right (by decide) hlen
      _ < B := bound_pow5
  have hspec := reduce1000_poly_spec Q hQlt
  rw [← hgo] at hspec
  rw [cast_prod_one_add_690] at hspec
  exact hspec

private def prodTreeAux (B1000 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => reducePow2 10 ((prodLeafGo (myPow B lo) len 1) % B1000)
  | d + 1, lo, len =>
    if len <= 5 then reducePow2 10 ((prodLeafGo (myPow B lo) len 1) % B1000)
    else
      let half := len / 2
      reducePow2 10 ((prodTreeAux B1000 d lo half * prodTreeAux B1000 d (lo + half) (len - half)) % B1000)

private lemma prodTreeAux_spec (d lo len : ℕ) (hlen : len ≤ 5 * 2 ^ d) (hhi : lo + len < 2048) :
    ValidEnc (prodTreeAux (B ^ 1000) d lo len) ∧
    Agree (decodePoly (prodTreeAux (B ^ 1000) d lo len))
      (∏ k ∈ Finset.Ico lo (lo + len), (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) := by
  induction d generalizing lo len with
  | zero =>
    simp only [prodTreeAux]
    exact prodLeaf_spec lo len (by simpa using hlen) hhi
  | succ d ih =>
    unfold prodTreeAux
    by_cases hle : len ≤ 5
    · simp only [hle, ↓reduceIte]
      exact prodLeaf_spec lo len hle hhi
    · simp only [hle, ↓reduceIte]
      set half := len / 2
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
      have h1 : half ≤ 5 * 2 ^ d := by omega
      have h2 : len - half ≤ 5 * 2 ^ d := by omega
      have ih1 := ih lo half h1 (by omega)
      have ih2 := ih (lo + half) (len - half) h2 (by omega)
      have hm := mulMod_spec _ _ ih1.1 ih2.1
      refine ⟨hm.1, agree_trans hm.2 ?_⟩
      have hmul := agree_mul ih1.2 ih2.2
      have hsplit : Finset.Ico lo (lo + len) = Finset.Ico lo (lo + half) ∪ Finset.Ico (lo + half) (lo + len) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico lo (lo + half)) (Finset.Ico (lo + half) (lo + len)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1 hk2
        omega
      have hprod : ∏ k ∈ Finset.Ico lo (lo + len), (1 - Polynomial.X ^ k : Polynomial (ZMod 691)) =
          (∏ k ∈ Finset.Ico lo (lo + half), (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) *
          (∏ k ∈ Finset.Ico (lo + half) (lo + half + (len - half)), (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) := by
        have hlen_eq : lo + half + (len - half) = lo + len := by omega
        rw [hlen_eq, hsplit, Finset.prod_union hdisj]
      rw [hprod]
      exact hmul

private def tailPolyTree : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len == 0 then 0 else myPow B lo
  | d + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then myPow B lo
    else
      let half := len / 2
      tailPolyTree d lo half + tailPolyTree d (lo + half) (len - half)

private lemma tailPolyTree_eq (d lo len : ℕ) (hlen : len ≤ 2 ^ d) (hhi : lo + len ≤ 2048) :
    tailPolyTree d lo len = ∑ k ∈ Finset.Ico lo (lo + len), B ^ k := by
  induction d generalizing lo len with
  | zero =>
    unfold tailPolyTree
    have hle1 : len ≤ 1 := by simpa using hlen
    by_cases h0 : len = 0
    · subst h0; simp
    · have h1 : len = 1 := by omega
      subst h1
      simp only [beq_iff_eq, one_ne_zero, ↓reduceIte]
      rw [myPow_eq B lo (by omega)]
      simp
  | succ d ih =>
    unfold tailPolyTree
    by_cases h0 : len = 0
    · subst h0; simp
    · have h0b : (len == 0) = false := beq_false_of_ne h0
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [myPow_eq B lo (by omega)]
        simp
      · have h1b : (len == 1) = false := beq_false_of_ne h1
        rw [h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        set half := len / 2
        rw [ih lo half (by omega) (by omega), ih (lo + half) (len - half) (by omega) (by omega)]
        have hlen_eq : lo + half + (len - half) = lo + len := by omega
        rw [hlen_eq]
        have hsplit : Finset.Ico lo (lo + len) = Finset.Ico lo (lo + half) ∪ Finset.Ico (lo + half) (lo + len) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Ico lo (lo + half)) (Finset.Ico (lo + half) (lo + len)) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          simp only [Finset.mem_Ico] at hk1 hk2
          omega
        rw [hsplit, Finset.sum_union hdisj]

private lemma tailPoly_valid_and_agree :
    let t := 1 + 690 * tailPolyTree 9 500 500
    ValidEnc t ∧
    Agree (decodePoly t) (1 - ∑ k ∈ Finset.Ico 500 1000, (Polynomial.X ^ k : Polynomial (ZMod 691))) := by
  have htree : tailPolyTree 9 500 500 = ∑ k ∈ Finset.Ico 500 1000, B ^ k :=
    tailPolyTree_eq 9 500 500 (by decide) (by decide)
  let T : Polynomial ℕ := 1 + 690 * ∑ k ∈ Finset.Ico 500 1000, Polynomial.X ^ k
  have heval : 1 + 690 * tailPolyTree 9 500 500 = T.eval B := by
    rw [htree]
    simp only [T, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  have hTcoeff : ∀ j, T.coeff j = if j = 0 then 1 else if 500 ≤ j ∧ j < 1000 then 690 else 0 := by
    intro j
    simp only [T, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_ofNat_mul,
      Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_Ico]
    split_ifs <;> omega
  have hTltB : ∀ j, T.coeff j < B := by
    intro j
    rw [hTcoeff j]
    split_ifs <;> exact lt_trans (by decide) B_gt_691
  have hTdeg : 1 + 690 * tailPolyTree 9 500 500 < B ^ 1000 := by
    rw [htree]
    have hsum_le : ∑ k ∈ Finset.Ico 500 1000, B ^ k ≤ ∑ _k ∈ Finset.Ico 500 1000, B ^ 999 := by
      apply Finset.sum_le_sum
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact Nat.pow_le_pow_right B_pos (by omega)
    have hcard : ∑ _k ∈ Finset.Ico 500 1000, B ^ 999 = 500 * B ^ 999 := by
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have h1 : 1 ≤ B ^ 999 := Nat.one_le_pow 999 B B_pos
    calc 1 + 690 * ∑ k ∈ Finset.Ico 500 1000, B ^ k
        ≤ 1 + 690 * (500 * B ^ 999) := by omega
      _ ≤ B ^ 999 + (690 * 500) * B ^ 999 := by rw [mul_assoc]; omega
      _ = (1 + 690 * 500) * B ^ 999 := by ring
      _ < B * B ^ 999 := Nat.mul_lt_mul_of_pos_right bound_tail_eval (pow_pos B_pos 999)
      _ = B ^ 1000 := by rw [← pow_succ']
  have hvalid : ValidEnc (1 + 690 * tailPolyTree 9 500 500) := by
    refine ⟨hTdeg, ?_⟩
    intro i hi
    rw [heval, poly_eval_B_digit T hTltB i, hTcoeff i]
    split_ifs <;> decide
  refine ⟨hvalid, ?_⟩
  intro i hi
  rw [decodePoly_coeff _ i hi, heval, poly_eval_B_digit T hTltB i, hTcoeff i]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_Ico]
  have h690 : (690 : ZMod 691) = -1 := by decide
  split_ifs with h0 h500
  · omega
  · simp
  · simp [h690]
  · simp

private lemma prod_one_sub_ge_500 (m : ℕ) (hm : 500 ≤ m) :
    Agree (∏ k ∈ Finset.Ico 500 m, (1 - Polynomial.X ^ k : Polynomial (ZMod 691)))
      (1 - ∑ k ∈ Finset.Ico 500 m, (Polynomial.X ^ k : Polynomial (ZMod 691))) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h500 : m = 499
    · subst h500
      intro i _; simp
    · have ih' := ih (by omega)
      have hIco : Finset.Ico 500 (m + 1) = insert m (Finset.Ico 500 m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.prod_insert (by simp), Finset.sum_insert (by simp)]
      have hmul := agree_mul ih' (agree_refl (1 - Polynomial.X ^ m : Polynomial (ZMod 691)))
      refine agree_trans ?_ (agree_trans hmul ?_)
      · intro i _; rw [mul_comm]
      · intro i hi
        have hexp : (1 - ∑ k ∈ Finset.Ico 500 m, (Polynomial.X ^ k : Polynomial (ZMod 691))) *
            (1 - Polynomial.X ^ m) =
            1 - (Polynomial.X ^ m + ∑ k ∈ Finset.Ico 500 m, Polynomial.X ^ k) +
            (∑ k ∈ Finset.Ico 500 m, Polynomial.X ^ (k + m)) := by
          rw [sub_mul, one_mul, mul_sub, mul_one, Finset.sum_mul]
          have hpow_sum : ∑ k ∈ Finset.Ico 500 m, (Polynomial.X ^ k * Polynomial.X ^ m : Polynomial (ZMod 691)) =
              ∑ k ∈ Finset.Ico 500 m, Polynomial.X ^ (k + m) := by
            apply Finset.sum_congr rfl
            intro k _
            rw [← pow_add]
          rw [hpow_sum]
          ring
        rw [hexp, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
        have hzero : ∑ k ∈ Finset.Ico 500 m, (Polynomial.X ^ (k + m) : Polynomial (ZMod 691)).coeff i = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [Finset.mem_Ico] at hk
          rw [Polynomial.coeff_X_pow, if_neg (by omega)]
        rw [hzero, add_zero]

private def checkAllNzTree : ℕ → ℕ → ℕ → Bool
  | 0, _, x => x % B != 0
  | d + 1, idx, x =>
    if idx >= 1000 then true
    else
      let half := pow2B d
      checkAllNzTree d idx (x % half) && checkAllNzTree d (idx + 2^d) (x / half)

private lemma checkAllNzTree_spec (d idx x : ℕ)
    (h : checkAllNzTree d idx x = true) :
    ∀ i, idx ≤ i → i < idx + 2 ^ d → i < 1000 → (x / B ^ (i - idx)) % B ≠ 0 := by
  induction d generalizing idx x with
  | zero =>
    intro i hi1 hi2 _
    have hieq : i = idx := by omega
    subst hieq
    simp only [checkAllNzTree, bne_iff_ne, ne_eq] at h
    simpa using h
  | succ d ih =>
    intro i hi1 hi2 hi1000
    unfold checkAllNzTree at h
    by_cases hge : 1000 ≤ idx
    · omega
    · simp only [hge, ↓reduceIte, Bool.and_eq_true] at h
      have hhalf_eq : pow2B d = B ^ (2 ^ d) := pow2B_eq d
      by_cases hil : i < idx + 2 ^ d
      · have ih1 := ih idx (x % pow2B d) h.1 i hi1 hil hi1000
        rwa [div_pow_mod_split x (pow2B d) (i - idx) (2 ^ d) (by omega) hhalf_eq] at ih1
      · have ih2 := ih (idx + 2 ^ d) (x / pow2B d) h.2 i (by omega) (by
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega) hi1000
        have hsub : i - idx = 2 ^ d + (i - (idx + 2 ^ d)) := by omega
        rw [hsub, pow_add, ← hhalf_eq, ← Nat.div_div_eq_div_mul]
        exact ih2

private def IsUnitMod {R : Type*} [CommRing R] (m : ℕ) (q : Polynomial R) : Prop :=
  q.coeff 0 = 1 ∧ ∀ j, 0 < j → j < m → q.coeff j = 0

private lemma isUnitMod_one {R : Type*} [CommRing R] (m : ℕ) : IsUnitMod m (1 : Polynomial R) := by
  refine ⟨Polynomial.coeff_one_zero, ?_⟩
  intro j hj _
  rw [Polynomial.coeff_one, if_neg (by omega)]

private lemma isUnitMod_mul {R : Type*} [CommRing R] (m : ℕ) {q₁ q₂ : Polynomial R}
    (h1 : IsUnitMod m q₁) (h2 : IsUnitMod m q₂) : IsUnitMod m (q₁ * q₂) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.mul_coeff_zero, h1.1, h2.1, mul_one]
  · intro j hj0 hjm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = j := by simpa using hx
    by_cases hx1 : x.1 = 0
    · have hx2 : 0 < x.2 := by omega
      rw [h2.2 x.2 hx2 (by omega), mul_zero]
    · have hx1p : 0 < x.1 := by omega
      rw [h1.2 x.1 hx1p (by omega), zero_mul]

private lemma isUnitMod_pow {R : Type*} [CommRing R] (m : ℕ) {q : Polynomial R}
    (h : IsUnitMod m q) (d : ℕ) : IsUnitMod m (q ^ d) := by
  induction d with
  | zero => simpa using isUnitMod_one m
  | succ d ih =>
    rw [pow_succ]
    exact isUnitMod_mul m ih h

private lemma isUnitMod_one_sub_X_pow {R : Type*} [CommRing R] (m k : ℕ) (hk : 0 < k) (hmk : m ≤ k) :
    IsUnitMod m (1 - Polynomial.X ^ k : Polynomial R) := by
  refine ⟨?_, ?_⟩
  · rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.coeff_X_pow,
      if_neg (by omega), sub_zero]
  · intro j hj0 hjm
    simp [Polynomial.coeff_one, Polynomial.coeff_X_pow, Nat.ne_of_gt hj0, Nat.ne_of_lt (lt_of_lt_of_le hjm hmk)]

private lemma isUnitMod_prod {R : Type*} [CommRing R] (m : ℕ) (s : Finset ℕ)
    (f : ℕ → Polynomial R) (hf : ∀ k ∈ s, IsUnitMod m (f k)) :
    IsUnitMod m (∏ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isUnitMod_one m
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMod_mul m (hf a (Finset.mem_insert_self a s))
      (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))

private lemma coeff_mul_isUnitMod {R : Type*} [CommRing R] (m : ℕ) (p q : Polynomial R)
    (hq : IsUnitMod m q) (i : ℕ) (hi : i < m) : (p * q).coeff i = p.coeff i := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (i, 0)]
  · rw [hq.1, mul_one]
  · intro x hx hne
    have hsum : x.1 + x.2 = i := by simpa using hx
    have hx2 : x.2 ≠ 0 := by
      intro h0
      apply hne
      ext <;> (simp; try omega)
    rw [hq.2 x.2 (by omega) (by omega), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    simp

private lemma tau_eq_prod999_coeff (n : ℕ) (hn1 : 1 ≤ n) (hn2 : n ≤ 1000) :
    OMA.S_oeis_a181104.tau n =
    (∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial ℤ) ^ 24).coeff (n - 1) := by
  unfold OMA.S_oeis_a181104.tau
  by_cases h1000 : n = 1000
  · have hsplit : Finset.Icc 1 n = Finset.Icc 1 999 ∪ Finset.Icc 1000 n := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 999) (Finset.Icc 1000 n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hq : IsUnitMod n (∏ k ∈ Finset.Icc 1000 n, (1 - Polynomial.X ^ k : Polynomial ℤ) ^ 24) := by
      apply isUnitMod_prod
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact isUnitMod_pow n (isUnitMod_one_sub_X_pow n k (by omega) (by omega)) 24
    exact coeff_mul_isUnitMod n _ _ hq (n - 1) (by omega)
  · have hn999 : n ≤ 999 := by omega
    have hsplit : Finset.Icc 1 999 = Finset.Icc 1 n ∪ Finset.Icc (n + 1) 999 := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) 999) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have hq : IsUnitMod n (∏ k ∈ Finset.Icc (n + 1) 999, (1 - Polynomial.X ^ k : Polynomial ℤ) ^ 24) := by
      apply isUnitMod_prod
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact isUnitMod_pow n (isUnitMod_one_sub_X_pow n k (by omega) (by omega)) 24
    exact (coeff_mul_isUnitMod n _ _ hq (n - 1) (by omega)).symm

private lemma prod999_cast_eq :
    (∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial ℤ) ^ 24).map
      (Int.castRingHom (ZMod 691)) =
    (∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) ^ 24 := by
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_X]
  rw [Finset.prod_pow]

private lemma prod_Icc_1_999_split :
    (∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) =
    (∏ k ∈ Finset.Ico 1 500, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) *
    (∏ k ∈ Finset.Ico 500 1000, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) := by
  have hIcc : Finset.Icc 1 999 = Finset.Ico 1 500 ∪ Finset.Ico 500 1000 := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ico 1 500) (Finset.Ico 500 1000) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Ico] at hk1 hk2
    omega
  rw [hIcc, Finset.prod_union hdisj]

private lemma pow24_spec (n1 : ℕ) (h1 : ValidEnc n1) :
    let a2 := reducePow2 10 ((n1 * n1) % B ^ 1000)
    let a4 := reducePow2 10 ((a2 * a2) % B ^ 1000)
    let a8 := reducePow2 10 ((a4 * a4) % B ^ 1000)
    let a16 := reducePow2 10 ((a8 * a8) % B ^ 1000)
    let a24 := reducePow2 10 ((a16 * a8) % B ^ 1000)
    ValidEnc a24 ∧ Agree (decodePoly a24) ((decodePoly n1) ^ 24) := by
  let a2 := reducePow2 10 ((n1 * n1) % B ^ 1000)
  let a4 := reducePow2 10 ((a2 * a2) % B ^ 1000)
  let a8 := reducePow2 10 ((a4 * a4) % B ^ 1000)
  let a16 := reducePow2 10 ((a8 * a8) % B ^ 1000)
  let a24 := reducePow2 10 ((a16 * a8) % B ^ 1000)
  have hm2 := mulMod_spec n1 n1 h1 h1
  have hm4 := mulMod_spec a2 a2 hm2.1 hm2.1
  have hm8 := mulMod_spec a4 a4 hm4.1 hm4.1
  have hm16 := mulMod_spec a8 a8 hm8.1 hm8.1
  have hm24 := mulMod_spec a16 a8 hm16.1 hm8.1
  have ha2 : Agree (decodePoly a2) ((decodePoly n1) ^ 2) := by
    rw [sq]; exact hm2.2
  have ha4 : Agree (decodePoly a4) ((decodePoly n1) ^ 4) := by
    have hsq : (decodePoly n1) ^ 4 = (decodePoly n1) ^ 2 * (decodePoly n1) ^ 2 := by ring
    rw [hsq]; exact agree_trans hm4.2 (agree_mul ha2 ha2)
  have ha8 : Agree (decodePoly a8) ((decodePoly n1) ^ 8) := by
    have hsq : (decodePoly n1) ^ 8 = (decodePoly n1) ^ 4 * (decodePoly n1) ^ 4 := by ring
    rw [hsq]; exact agree_trans hm8.2 (agree_mul ha4 ha4)
  have ha16 : Agree (decodePoly a16) ((decodePoly n1) ^ 16) := by
    have hsq : (decodePoly n1) ^ 16 = (decodePoly n1) ^ 8 * (decodePoly n1) ^ 8 := by ring
    rw [hsq]; exact agree_trans hm16.2 (agree_mul ha8 ha8)
  have ha24 : Agree (decodePoly a24) ((decodePoly n1) ^ 24) := by
    have hmul : (decodePoly n1) ^ 24 = (decodePoly n1) ^ 16 * (decodePoly n1) ^ 8 := by ring
    rw [hmul]; exact agree_trans hm24.2 (agree_mul ha16 ha8)
  exact ⟨hm24.1, ha24⟩

private lemma final_bridge (n1_499 n1 n24 : ℕ)
    (h499 : prodTreeAux (B ^ 1000) 7 1 499 = n1_499)
    (h1 : reducePow2 10 ((n1_499 * (1 + 690 * tailPolyTree 9 500 500)) % B ^ 1000) = n1)
    (h24 :
      let a2 := reducePow2 10 ((n1 * n1) % B ^ 1000)
      let a4 := reducePow2 10 ((a2 * a2) % B ^ 1000)
      let a8 := reducePow2 10 ((a4 * a4) % B ^ 1000)
      let a16 := reducePow2 10 ((a8 * a8) % B ^ 1000)
      reducePow2 10 ((a16 * a8) % B ^ 1000) = n24)
    (hnz : checkAllNzTree 10 0 n24 = true) :
    OMA.R_oeis_a181104_R1.H1 := by
  have hspec499 := prodTreeAux_spec 7 1 499 (by decide) (by decide)
  rw [h499] at hspec499
  have htail := tailPoly_valid_and_agree
  have hm1 := mulMod_spec n1_499 (1 + 690 * tailPolyTree 9 500 500) hspec499.1 htail.1
  rw [h1] at hm1
  have hagree_n1 : Agree (decodePoly n1)
      (∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) := by
    rw [prod_Icc_1_999_split]
    have ht500 := prod_one_sub_ge_500 1000 (by decide)
    have hmul := agree_mul hspec499.2 (agree_trans htail.2 (agree_symm ht500))
    exact agree_trans hm1.2 hmul
  have hp24 := pow24_spec n1 hm1.1
  dsimp only at h24 hp24
  rw [h24] at hp24
  have ha24 : Agree (decodePoly n24)
      ((∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial (ZMod 691))) ^ 24) :=
    agree_trans hp24.2 (agree_pow hagree_n1 24)
  have hnz_all := checkAllNzTree_spec 10 0 n24 hnz
  intro n hn1 hn2
  have htau := tau_eq_prod999_coeff n hn1 hn2
  intro hzero
  have hcast_zero : ((OMA.S_oeis_a181104.tau n : ℤ) : ZMod 691) = 0 := by
    rw [hzero]; simp
  rw [htau] at hcast_zero
  have hmap_zero :
      ((∏ k ∈ Finset.Icc 1 999, (1 - Polynomial.X ^ k : Polynomial ℤ) ^ 24).map
        (Int.castRingHom (ZMod 691))).coeff (n - 1) = 0 := by
    rw [Polynomial.coeff_map]
    exact hcast_zero
  rw [prod999_cast_eq, ← ha24 (n - 1) (by omega), decodePoly_coeff n24 (n - 1) (by omega)] at hmap_zero
  have hlt691 : (n24 / B ^ (n - 1)) % B < 691 := hp24.1.2 (n - 1) (by omega)
  have hne0 : (n24 / B ^ (n - 1)) % B ≠ 0 := hnz_all (n - 1) (by omega) (by omega) (by omega)
  have hmod_ne0 : ((n24 / B ^ (n - 1)) % B : ℕ) % 691 ≠ 0 := by
    rw [Nat.mod_eq_of_lt hlt691]
    exact hne0
  have hcast_ne0 : (((n24 / B ^ (n - 1)) % B : ℕ) : ZMod 691) ≠ 0 := by
    intro hc
    apply hmod_ne0
    exact (ZMod.natCast_eq_zero_iff _ 691).mp hc |> Nat.dvd_iff_mod_eq_zero.mp
  exact hcast_ne0 hmap_zero

private def B1000 : ℕ := 63057948700178233572600261579236409495216587841434361062005234596045400062386971715011013487153040652650659611662124569297978076601845472381494196222528044449668061798689251428538914487986831535600329401626889796738961577648579328694471898474291815500866916068630439404668998077294757195581831357452405326133428015143547404821351973187446400880436568238958679127410523535881881578155863417799997188786399215889744608504412399897804646331278751518011616764872964585742018528342685276519648564762915548038269595096487824618251224177941753064436650829635989062134237474321681482729867783753712719138932507878970216124475521239907102220833628873732026066928912861836383768021912508463613950077996508583172164086743812208246257527954416894414380785218225800149467517010525459397365750489540932310358911126334010145786047963305253861649931124275580336486616069067993245054643733335780131494429761547351898915190668922564021803216851184325419447505473500858805758056461670862717131460945837099518459706587022590884809060971315837120500819736006123245196293768849752918547289136537420536633563816790335485126854386674159460640477853441317018922720166024361932696711803855337196294927720861127273018391225639216918487066794455100613561019809398759206780497686345181686230788663352759031120705225204376877815043316916173361155593848987178296397506619092923455113155984157121908993652490246755478486568400205543886476444486633994361289577250301131187915969137648242789540391562244928374962575678486033878847668174000472857964144296564295956463976676422351578718695282771773116051130711049371887086588091933761854029853399193063346608402706535948996139015228637011685891210727305556058078785145973319767729418777683284209707806020202202734777088945300448564365068064893200730096056439388646791790990496060878343877761576328377513486326794507861245653877244882681320386104302527971159392570504132714157101150797112165152479221610978198091461701982275099913125186323802617061538684043814856970278690693386585127463834338571204621902916257150936302786905543573042908551705550565939007859747009976398791266582738196722210051768836191185656204555069906837020435848604179965246649639362980982354744647048734016383789391138665040351220164850851436996359555139127705707905639960883694737982399141420239807769503134388805398016639711981582559621649717918783560656997293668849008277288542343589729624758384651828170981700237209425925701191118686016102069549833815211758628274759318423059768254682793248596142605059103132472739977191307307488638169415960226820828793201192162180683602979752314454260301140354243584872427943487458065151312098738522401556082692214375896008485048161600870281295542937056121659362595298857376437742449387968012488177794895560264614681852224722612141651649023002924702141395914985720686355975584085795862284845269663103348000842466199399626761663994495003841739878912564158506245931415858033264504764473202636733877054641925356911421463669612327219799310494371414681259698000165258506353958368249257914120058841595942139986746663701843891732802767670029424111030515172364761799093378664589867446808343477751753849630671085905173320981321302885680242286169031606274699544648569630206946910288380016177708869134129886107762678367209182839829555925357121347712922951911245958831846012574263653789606500798635990870804361387025071046175209269749601250121471530398381261732297727908262840631397097202642102874289636531667278968355738678754193595232290910490265794882437309267136919059627656855971450643955355887036834918963996057535231218520602406801211655682340371552111029385145303076125126961223954269757694860072297463090518193566296729674894637530939032798192246883553450615543941228799381219464208053827033158643102750896893627338230466710755961011680078335329793168630692668855784550922437937275809016137458553736061604889814589808662467628683887134198711402026975216431496608028977269133893095917335052644493368740891580981907645831861814496025744494335291292365741925058994929892394866228403159332876867029711099412352181829578809033677902617442396458015753201039282206114986312527463013301553388970612402301399601045636619209351975067410929810027547571718369045403043292430886630744027210214771810461575617553161954131077942989770593172776141045167888200643048349467201276797478566844454228298112331425984672541957891865315776651685893232311052006524380528738690560816619501839986768227971213822716062035660376113449685044828514084445256193695180588259589807388690731578976493370772845561630767690472009558742722478481206265097037724943263052501670525812062825021743602118748999377113467413358794901915848617424260641793729067408146026810067929833376821097991757188530204037861090225687323993713040427059592512437582335781015315940847853733583134147844287018643280334963986138844931851020031349935761267400003779612193821141919572328812673703468991919035150042056311092236335757321194880394025619325446016324830828622037886594989109605199464168344655741404035824112586289519757881542775901264196803488068636453801210893974131221365773190478329802003779992093415322964683303912763219395828176826234271066087160293254741940308840232154024158317027888618462607038505222497987926218616235826394790912411429019770959972685283272599546649416060410643658236656690443976246585634810525110405009327939307801315382204021259612180375776049777266958021503256592845202233142718926022658609354645328816054889064175562165343894229178182550378718916682424367657806999578295684699868606048800798055454617003882387412755346764754830272305078236376676203223677878425739999170394411673636817334511692916718067648147177334829191721208916477470738731172584491690229975569512509942805985859405180081431067335436336631670946893379838188760756914154697344861837239267181121437062324643495178903293672438489426866017635427359163002095328956653111539749954787285654026619115766029208814187871061457846420283681674971382734296453944670480387328573346740409892817233685738185491412018796781737296790117987351618168986664822866717022433256163990764508563258251922702508472298633584788321420343856820797816616946550132532687842403971331236753870637447204784547243088773831239535540081255263576514363060697781665156935722374340175587464656541662381115439263017031286746935415713641376972403386017886405572231766568770560636151884348804061171515769876520498326025076445668669348806786700576825744963537285773337564044029032612657475871785849014243750459468550293469796714668068258750224269941773443716985962465888028007188748640994885569079140527208262671176627162260860131847361937698489966029482024980937848769962906009092822020532089998165565578467229018603155758139188060553339169840639231696420390609527861210265105396073225525842202402418525311686100931861998641771599870093810768134121751087129811534717445168219460406353376619466748748290115408228076612410547033072025770671527480242956058654524923743789483412247037436414779833553138410538540743814899463759527367345043410924926795719563170285734617293467865279665217802874471164307435140240015922225047601965274184502349284671712505425485559832345470666896045238660071953235195208054413841105129652266237406993604871237443342083599790858786074678958700772163892326642002353273865300479061337421805186838764986862468031468535504628466670662645110750150986596190777472457340466064328258039212085432889628443736480338350038178038432640168439927085300461590102638782931276391850816169013834146478140538221292698480695621563316294180970756217991454263762156743083412766839281383347232616533936430691039305063111047537978430545117518979049588227766850737973356019698540849682557318730544822789840726111452610809241700743460067227631424233138648360594942821627621418987605969011999991202680909019452547492385249857941129592064147970496261416012520446483111129290049862710853306397253304584631321939272775860040709287517533099462714593921350476272073241982568646191524237032563171559636364481229281925224893915892463593878387613676803733324124242448150681993176596358938645746409572792373025239283299299256736932048710806921638112230944862145282044212101889730663389700383673039425310387303179698687589595195587375999667206333053398619495137505799897895532462536561732664103268794881613855047960175327723883103129579414745863510295116717773964389121000402291872033184236996220872424200387894288885002654846856325434771653951127627543598990331735551903618112836902290648664477451727680136734722040755476061517201064052146215447072310786781889282592334133670530064810300809036133839937967723868944982215157503241813093623280311620878419607712331576195989169615404091083346873281986869073995909103008846205154150470082635875461285307593623908922728369989586515890937305112454158339172661607158063989853067921641259128118930151278896528590530653000613459788383501757755678792554615580599918380097325252856357336233329343426039380244987381999827466135877150061697404645166297195523951162776329827491595289602530484580602860894269814880338454330059217331979768933058719208733131866543604371096705708280513737672060762368956294319420257222079987010104432391804747944714551397879998709419571693726648010821623999020347957343879466789406471326912068227966596295495914663250612665339215466302225432381408742207409713219180684135156246947929145414816581872463254897011677004032453139470297644004290924839110572209408542063510925217336482712716505132085367876092956555488901739864569862551830826655735339440321875909330110617998992415858954839808989026892087938988485286547685059623132693893399352424159805964450554697085042441820619382274810337933911078666659826808212750626323405955545589849931210119711234568014416654851171321569150400794300870032894872338729030988352229594353547103798417030379257118750719952867893851188047151952640284054097017941166719647974695412470372828276829889391461805530698832738754820841693513411663404461659041098943326691598438006242147766134360641440429202757291055570761231578489164746087086614377718350469768544913381956606103764891879385343690181937188265094117157826395691204156187756758743157538376732661365608348354714118065104554263157949487729459988611449453866592329212685874110117044870596581310699965807297422131450561658580351504528187337966091194528024704056696080210005939869132726798398190149861002304595411948359181718708033446272366408827504290133689436937067351222627191740043920373712258985295228113793817540929261134928041747118981461925521126559840330087082275751685657113777829272740845874051694402060706117441712141522423291594932097115220517007613056578433915497346118983563593053906084991837813242315016178304120943881698286806028204361741123434003356089042981283910611081184015848385368382558940293411906985104687256307280659408150867572116766186289021298188305894483143141275342347998672221825812848652396491016974079832919307444446814163221520493865683361018519195313443531228960884197154198604190433271412160222677217684570455606483715411046183252839468359547969541394117759562144096786914596346988879070384957618261165155062516668338021587761835110105977769499477586476228260883443982734878122441487138283365960057568950495489663159223903479696903091902669662389207423330378793056559950483024614249407927291190826089791004207128836040211012920554222979629577330442583400644254587801286005157604456371773684807435157092809440656085430392280177771776827094120029876390694747477094638705940316109415752106776310515146485718318387541140233222967033642881986168756586224591844949946527326876504670630186519456104630393634865470245769246630140653974575398510173947556559566054194995349903131675212074065482801367191416835796400380419735483477151147431090188253699174522059525767865217974752777314228381234616545312113069552115940599028997322313358932779238101150933301715341725949916726353716906658434345623139975471651805412602796647008729566722787643575531507548516014181890403865632582224082212288107517921077067754613727001412633219836403569482236019743205763742369308974528526367854403677640396731866288360172879129467588862224218179520957646207979244237872142038847661243659999823968860379792777667895884453413800232563295879366382743273500355342751250280075866449848512837620266610083486846585874675170569844484202997542304940944106630263905256632299734562832556246951226548274299584183470226497155572119267611129624022029512494328153550312825006886046807957288783462855745548968763194387103643204315889522584254505041758542035864205781537271862908636946379074005450166772294244588058076034922442265147714637495310083999260971015221833832569676513339345695515944406234614243635288350672611984894929392311559670261176041969696976886110476636977261407040572992051305883792140464569524961446373206588584676549202151649575241886207043401671811328217423805916228541492566556231425539867834271571861109018959647140071160796310289651191982553841349213482169687620174219625917818904940699955310440144736746730272613554834994765349304957151534976292118761296142509626769668825638876225102424329929020606209584848920663514434452404682298669831578526352496354753918636461589806853229723165438497374422558272942560147851690209456598895812291674004806741223637240595603278783484387185897520541867198931236361870345721329827339735902234045377724870834878685628564641370546260492376425476728686532368853486791840339623011216809855138490227956542521853985463048254961478071928472650818370845274524458764821018974871608253139463638717106980355294868369655080393457424453672873866691366934938313956286065223099063246231964729684001863526781840005706613594779099060013869532710762866715609241339706081204361887012486189867732839251512067452990713933454249555056945637462374827048120070924833211939833553320572593341756715415128357819517531734270895431297560969780229826623580026397433124652301412157720364083820964043723097398554501570508766210674106603391198569405144237670444838750512197367319736264880471604767010630697047386303891690846219012194265735922163013200701567376626052649429226421922767255893663979785666388644612079541232424643877391772966924675003047765309934740094563806826023525131187235659144420488188111576216696596380735551856453048793034116926479079694029547242900272745710734500968818564876593975414567662426243970602034743816159953057284316446469454448721358691328182783822188392097647569218158769979612082364334951194392199173589343628953823109055176404015737419789858522865899789959970855479833127487945223999747048250673709356553680845144108931717967125346060633681254846834743664385597064508651727238460731274092396824616832323003167814205907717788540835616932109275593001049031059509609864949469303966039158983541845328922390140233518063082642628480615118412241180712411322646066782479715318412836317062603735917920750917119717062664675538739284671792079829292933952246159776714655123808319798987513265233944822633173941595530231392866326961614846064753817082131955073280595833260562504427268365745393504105292249620091227372425174506268174133139584847948381236956014423918251478196506962754368744389331022615776696629551175808203754290813753843040442192942377711538680018213952623549333884872845645172100844815477107546768458943857826601397573817062817617319171462703026770559001928818865200418988047504071164982228951457874368220848235911712679662920137421639676464090369204248597891864024738162658349137497057901942153404004548925222647207088502691207960817462341980361289933890136650830766422827823458436831460129673307756887250215576593631111444567937121438610963871519957152914631549860059909513198983802589135541793868794564654794786807445949814325416327407092597113585529710640400606697192418802381554754169403082516180869315161999603109811439535105700420025082704990139149620355444395532253755631901552752022386485573934183570088644692236673022782164403287077231990267620003259993973114135880102207480827340915063600678057062193060475301297125907496880379828959877305075152706728215104550879303399123560046303916742168830046363465374671189608214161654265560075159687205787846037785723175892783424281176103846026046915837855404273754143714529749695818393034635660146220338954769328535659366939651066938320929136801074074629072872305304472976831336264197802937172405396774240433727627321297805499374665858280786037086279071798516803827701836048444490557772024968325345204484522418984479823571002860288096371502296462109453213409016685373833891611439703949225693194614587345774909824622673229862566232562090162010309439313524228867230067300911367795251550308519903493569041171967121342765633342063269311216920749424785946835148132910151041671540277138141343438825487932815717906558091073140856219745402447240209576477455237789063649891072049084872966088767349797774187776964642920058948999595774040601475559889654436916866474224106233840301150820451169715335256831199262356397591921741002745566848833918136359680915602974087252104125858784841066525418776921832314103519179685621435450951019373885105752852665246516639118057225928272422746513223281303105194615522362054825988052530197688023938097491163270083003786089137282595108284462993843815877933983684847522675516226934666317143630556227494983307931665249011164050021549383051736654307975236355482688026833416507958613326893193676555786001376493226208163504543532399534981387611465993034383123685692699826013027799568932388630405156962285648386803281059721219048533516362484464706024831109711776695023420730372480673762826096445382367490648935954117280316910534364339230122463781206660914077269992857943966052910544154037528106943705870763529320288142402985241353835535660119950734678788857512059710498985633926210799445252936978395699323847487440444769956663529500663691905023163313503112674942896975496921653790828038994010911267494935775399318373165449958838593536573238988848483160065093351183848386331710642002149010402523821288608365379736164261214492412212418637073033220155495785773951573904099524952237454237798690402618140683024868943882814223997700464787387065436205156732478671066470037605658238726395748056590920281735129766208311895119931746663482163822629919193094690423555612958910746644709376

private lemma B1000_rfl : myPow B 1000 = B1000 := rfl

private lemma B1000_eq : B1000 = B ^ 1000 :=
  B1000_rfl.symm.trans (myPow_eq B 1000 (by decide))

private def n1_499_val : ℕ := 54694051978570185103349568475113342580639985282323515781506915212046532895942107146151864957693739158978586783968913180160017992468828317696618982685565621350685235756072953442779754307433554086395037575316848312571920757385236003406448532243046113832205935557299821331515588346626124539149386953324018737271577970246428317708444529430534034580450032519831864088965968581806335219543682067358919848801999093512729356618056594083973366279054187217046418973976298328745214176954834814536709497169276527666835904716436085002560064807889983330061439195140425336178237813520061707380436384583151940632315979043863061222258660985827080577367025664394080145034885015821189830936777978782724178661563359012059106849635405992905463906511866864822824329669045842483224125100672779884470524918874233788764112065753939188083307996219006623531070395003481685377617550355220565842543522957918640840378302633245261230777156357333157177440343593462167791244463090038479031879537340658061026902226246626798629170283113520848712474573109518273443002755066738712550641804664417251909895576835985819534542410089918353980994624084958541443978070815364888796586900794655701085058064990516802189583573529975824586228146475066600703995486587947292432893053433758824274258707118449287050234505191729370812551761400963864489834358918424527325543704551946782407555619069802065634701010676985672156827528766412626958262853219430561018311898963177820322148568359543193317322290231549139444002456524399785459487724413329741174696363189879151032500540363005562143381723641374123370388461223868223955957053512027725137542046215508532887631561310688108717914472823538342831924798809203501650143061107837996216941563264259657502268081472186341955128188208858128881023492456879213509331519695154319240744302597658575674306507066783931016186988790253933646035172905554813722680524624831198901333356303532627708805691956821219955084500545109573593418383542644799545356403887941876191832357248908598784631822982490529416320363735681508565863959220154729018971124818191192811443711734450057667608343147314432862572011931973316951472970018531289441390526306862727583657093607680624577367847547115626293952203504830476361671911178476285457204248079476765394522388866269214464724105144496747882207888007136743992251157745416401154020909098208208506375534116791685470680511235209590602663829389178424773215369977487578448021229976282897694181229174551010837165516335990032344065804678761541247608733889572181051283833623866383193422051625862703733169160336311359100819805353531776432331653680625953414205672643010031483141470514953475670623830706003131303180957542601404409999953149497764978856129037993018231030996621242894014448195055404395643945246995799620508729589864151852461134016187137352517679844971913792770656900434425879022139748413879761756019686622550114028660455910854369681318536508056584171032438574083144949249979202162196793461160051792387109376667462232501548299389133403927321667014870022782843345275408686448681359346431514319740078770899336073577710561839459309542032368465148986544971098027314418372522193916565903725083711760931611357974399885199863538267310213914977070835562411878430838747991891543711234594610642872345642911674044969487022300216275619389031674502210361003196497393972561512954956111544992816704913643379434373861433811299883203866251804298877045480304854038934239785270292155681484924454211402904825580490033636329809502482579358620113611166191912344112580893680216531412964967776205505738549785739179282250763505675005938492718028491008758140659349651364715170399618961093396380924474419968542853493728909868545539850735032862797959400320796002865533522378730831524553703887740468732897767765056341010794633468739165759550906020233369170642750992044326664574494083129305370288254530845573030018355243423682520013067970276605451257737321749080225858665623998271587628446749114102111802912767825588805136177710027311910650986628640951184144263479492068220258939283076310561740395070790293205566184630317780642683885872248649301894843499626908620903471564633527078781126570652128715685557736037473330714858247409490523243552556123322193396850406795308493227540769068374594650720542979396155236682552228629668162422317934873462639334703740916472781243540661741083236901283537744057914949211622550787119932077726438216251194654592638890772751757674852065020474280551312878365486417178930277446305129012594380162648200165428166136694016727154986335328737137757765533428895195709659744666646483497228127643495321582437186355659940368278524527983915335743924773553587470717757600693676575182448742472771559504122384384766181526354691450764685712608485248082869397215645811738213644992290002753035231668166595305507057665377354605440315848799006983140087242542376095575089563942930035952868810211997471919581367297497649265280499935523413970580100796607503901507471939678668170208609122964886162240937494329508935166438769597215197961933654977205863661662861306912856785304187153475412126700927012491791752219183660498408903854349863416004045584133312434144424199712283175037841356703818363381413422341047392939317790565489154384624525257467802921028759633227321504303211851128714801083171916078548130385417456334361067198409164654352450611585823526944531071094728338554361397390095315644594057890876871421535097663779758975682814230121293006540866546547912428045777400280414755444926200095501160622202905064021126333411270171053558591557166315434397254793096219651245070148405078036291371596238049779540400246424899028456448562824390736074957388412724804990663152889355858624004673659746550160175787688153892633342826644338652905010728055784203009567110085178355623494139070371118442956789405952926459486613675718643468657758487787861324616529078062533461568662612726656271024035808667822292437066472026241326393096608147600187355767155094428980194204821773976322354196590990621641658354754056713787713201746488872751089879972952675552442721379253493758728016118578912642072984037898658100576172023951502625603494671640837186974431952610571702711566901648464533843738440473543064016210972421685373641936458607115313896476260170025357829438310137608956741720160816540449520252538179163212764402121962403549052702459469178102745289658819348577687253894922586732806811578944648420293191520682930474002600727789076041675314975119165424642808298906210332780865157266825128549108710497394334632585982983712437868549023786610059547685370651680701495205134833703076517211456771631519482463109004152179130782096837252162848174766090385960815351713709756294458836048285127045599544388024372054297784841943022709460005312010815530018769444833672447592412782548726059386128721196918959448352684374577477383121033984047927292366140450487407562541281511318843657436741054725731042346619015287793491584749416353331820105020360339964801067899253212785226529273355055287574253344040706521982817126608057135305375527061452997762631152306909590947663921613187701466895286090532990371537394559219360868530525615355379416664891765946566852773648147523109630747935471220560823402611004036726935567680384658622025760588876937550079724180669725966788122738293308853709530332968973035288907813761012594688329586005541740748218524358764957866497486404411119754268183334609259804382763970405109366710726184908377818991287892325065893627714862035718293192629507601383409230897509835667012275709875715855819455176362291750186126885402377976927904859543529647753862005481101676651243824251148252898268088041251417112713702130216219828575794686231370606352849450023846270185078092149025099286607398529665934087867840602874971358495528601836031331487943538815489329924741750816609682521611223643354041902926949144028811480006114421456880394585483499598335425432912346790267976234526442554093980487072040503868209804622060115057076597825323792602087192195980736369595404465360099289314351552935732032740193179861281924082690570249569983404948223641031092917553822358822912730256994650502844464573080090213780804429102685758781065588478778006985026427589956165639007050475853292389030442958126308389791863390892776189506177002205893802902729639473357635579168774572157395081054305608299419077857988428003504420169845839896224997885719077633373472428770519544425431939832945059588920309630213397261218966842541440329350305707942613214012522740824556520911502932505217732930473228074480514332044815195333783178899123003128830407374834131306115956091699366189361511747401766679965689041328072427755525713370573401536952678650568398604924646262099362892815741586323264935667821360298841743445842128324843629100184235648075742388656450600296722672425424833353210199958934754761136418170209449440639681772331488177433847923853235312691337688393041124804875766936059048449533784484256486839753611469647861291511131312186726086738546614481098079627118986993634147735418830096290296745906843629947912218064095621593437762726063538752629417007926806582972295687264699789486588055435996751134374799351006318555804501303659650984956608500381675188392500289518892335605189554456260560480231747897004830385472567195661728156104165297893398187427033155430890658117441103497359185770326718435775036295064551694150630143672639616022672981822776033231249086703327756645632985150389384750095896565918600698581723450745123867373978596215275395515374555276421349650365796115201234783915129120378559378477477504332732196439351496668925005876380968587724104675035269342197054181251420269223907828793736170188522652047489990854691184249387413280533990258202596397128969676331295890762200071998124768118832032330894395470174146999732075314133982672572530791064311117354140649815431033564962460965838744268619763064260786702784638569118192320405716869393239965265974684223117916187499999231347271520392999636889639458943697053193893286286537286919472623455211742491169012012886769072357312496678577611244056741954855924266536510621992965337977877635679673821109419648148890993632115522166848481749981953762280885799463972945661477305924725366607255886955153305148890482376890352911921688851232916079850400641019106659338265032953403217373513203529487299227899649386063458101147681585510133651809175584566749360019099703031855382090454679735331126301148054710291828796513280130594235399262057793381099297364245189459126739743607298854682226698782637040303340516725501363412244850693235307419025687884942262883212735842092313058499291495028492161149103049623145620466184691432949326092584805485566546691805649120316312012704368328924987755666824130122385835004068927738471793833644750661387387126989908707174591677241814723400754185240205918299369878130990290578335230782137371978284872506816798735956226922118495216246435010210144003548092401715491287761939804051848288477990087245080864854157903901796201106690165085959918387448335279656017911379612616486938089351830261358218265724611971897656183181049587671274930065693733699896254439180491261277448569788874624363317130491676273703844525630890524203228731673644017474239642041134031517894753125689007060453281640771206681285402280917904974447896346527291860840294275019909648724797763515481249202529694780720874355678442394612275191536436240672934749067492552845099458109567844412251390688485249396470770190840598859766385584923246150893594190182025486747946465988999121899922361827977849267741103783561786351922683347444476057032256393627738837425513947788396713060684168065068476364267845907978822641107730938588596797933656570689365117841288748361339776853834238787291785349048112252026793202769593585847575120756736188565241037157838458296350320685311458984940320526803692872358243262085503467191526344500083388073848981173363657181282579058702152114103324585383395104028459932587323692229002931468190279496849826045704613261781282374440904506509179773958356302326687347663301521545533201566738192555243806980309528754932812153613684144606206549554834432711212414540619667848396707090222123844150441640728141665382314967040472440494694988776637146083918548033908088313868692887697728602011352347079661814208453548863769036699590437303055722919128217071217410119827113288538710365162745508079019055843111435014028883031839248455029778511371197548886411898595283502520041480209557523408248327494699506967577681079150294872789271329762569996727179444114669152008599929091323166115255298213147208713416716371637874151704086857036565629483968745271692587366239927596590163592783467178047247059012807078296191062571499700518750252349807549883279651654319082920688318381287984129158554240962544343021325911065527308852584700811335443880890156338966381753209580219290270231419433997742036816020831543999849119583444104076125797847508421399325594401812570277091016418370564885416884709718683835540616594988151418688579025771546475965061479704784349547105719575654001940842637491347890444525497056332132329851987492201393369230016430305472649133882288867386939752331727385006943889544530428361714456142448028116710807620024982332895362138549277081751573107935570210290341603217303148203440890217249729176476245169629435384556646875352323187370391595326345852764251138424074985337599974922315426918038418481758514065818987109657938446526197908518766484687594110030387468750254804308186399516763060144879422456764988566134734229428247045152059723265567985539793099194800215033589561610561416858069271985467260682021248626846930995404334480655640761556508350051855903145705054467886492718733700802649281476599369951338316811197194002991437210465163947090002038715248726574495762455520470092276619152933295235098642449349673958055100522696161693232469505983807179917711388280837796773101938348533029462465703428024845144126406789330146746048104760771497781018382383356885129576642907875876521137696618839458580670050166851828387151145390180074168286231640636897166202340139103603831610822676054713100139483285056162317059795721873142319810878861387239870736517118989843128109341837389908838041237509618218359753290498872531404293800213651578130712160043814758532581318494443923068649168472356298248535086927175882738136404842260261280567865648775208338325684745811914634226609630914049662640492084310231971265665334225411037670977628231663675551594793838301539424986693402969171464614379364753694146014211894171804336617977788155621345251891177818336431981302108555753541614577554586872310863655828778200111482573315097958756171836383786624815057813740676748962720304275442595615141208894759739126074244505613265866697899200537061928046818340867731949734210154539804428064060082479171611308155183353875370619210270426794182423861830210341574893202187731927647230984806065415486858109579948013805997201935950803463431896090473069329286219955923600251990621529686246989078970999767957115265184905863757587659519237337503720995309908765702355326660142437872910149489581622145334963063436413100549838840908294375339169300761287523973540400041316598154483778849960128060228104946601437172151840760635846459075038109499571948837262598693565081844503470689500891613220760654874484440472148539474664399860722863971685374706603794334825766051132619679834005893311833059908453525566368998498955681177189816679456744964981716926498795475879680272914276481478747020466585228586501159324179557820396258889683772481474411189179728712391042632297628354978773235205241638057419743092419730929277150429974181033491331590817288640911899098074552551385458622470183690987752085787708238692301880498811645868509432700384753971355439736044716184881415139058943867597491513570193120097560896811797276333051373969848100835103092438530072604448457380957211877683926818258031227944950477582710859149631803691582174080265744490171247505082127500832713532578010361428076567058079274978562197654153200993771598324944904898222054299490108996741698363667035294612784885120034325492910380695238966623181701516036443744753832880624584811222640779983561243963463328591143862964276488642565241642870230739774604115576667653542943890536497400837834256042521697011330798778984368370277692742967442718349076883865366818030350923712083091573775637146461246420599906866193834414517617087093660500784583545093515948582671122227900426617323115706841707662769369318864407359581342094049744445395961405393128170998197479131595206370132801043773549662757334892036065445342000952465130243363083246720506094353702455330402897811573051320319964922251923618092551982450370342748612780545020065263110882090792307208943358157499605890344480521024654173452743207541307874643857079441802403799799327099888560089429520260354477230301729644558151072699946867760875736397685078975344981176242309078299119085297929614169610241597948357856815838400078688418375369768208443175305393799126185936957683631064521842920892099014375766427700050468502746952133064688277413642450631240390268478019214260692122956976597456406968663371907011018704284032499601150612842461634383701806467528526052162090005454634742256739819264247871817110952053818201872024418536832335013256315101692155786628666453907891655989365988452566032678979304081735553464879213508834586743188018058205481587269951240049131029440793822366065006305097971680042365303373964498820372386225176466020447514508930694456307257359008236312946946639503706808426328197219047098206924355572734193440390519763586778057027349544692059237125624535923818256997696493510995930633298570407898724969814491294089293753655872558510493030134767127220177226143403193198095423020664042759568939780716478553306865412137084595061699153936033844736055391946099199792078757505861591343834241616410291440158667175609673755468227757177969806462291460506095513780689576203663582092767496972837607394547296255418135363815298262222147552135140804782065758488103260598773553131226695042968024972059391905072859242604077474302031941476745615672102869249976383299873728838520241827704598719817828307339888177763008447636743910847114578831274881922380469275033560972123522861669859737396232314866208519468642856850462246409777538434674824844233059475538869339557832987675640746918914190056252218406339510699279210843611449112380186091084696099879411648762187065890427162558902035186715444903936001

private def n1_val : ℕ := 35367302554375353968297462710406631128442687480840595201980401790087867229930961909779947102895869310036129667127077171837686109131371114191170056808417867088328039062378310096038308829317858095916238008643976077147652781549876235667198583170875657271597716971498235213388667902016194765170156588671534176036431827029676991102910901207095310859066044059512483603382749053082067877609603806073172146658680745415897378534421528682965971859543544449623527624651862124192447608642267048712915709830148780258299319083032783184515347382429819633027620637964356340896326037044234020478115582474857649532852881954191862774363637420524626952012205727048476783832038322005806806911397904648675190313067219894439750596164849785571636025199231631323349871608064915451199839599421501809155090668643006490494097938171368767111599458351757021018170858286125583839318935175317267022250300286860579960728453555123652507962086521415237967704894399154532481154434294679285387200613856161324916003433907699259363167508811375961393974649486671392973132812750248958141313142740305937566331837551461648862122184935414493474633243130242347189829816845888792003625468435655843622620383624891456342030572775114274927657241410704003131223837980842385829255796784085819542099311529886428203091192351855931957650280210587387738902505919325447966728679219862243069859571780711488250755282645767255260906326743251679012732921620773989453040922192234667193067794819722232880728904764105593777115127068230215058878105464303541462371364619729197778674159564751292110442146426750922265389896826940283210672401210435418168590449236477316016366642337674549051622364339765975516377011111107656426419072307978091987524011443563502119646561082977582029661185531700238673322458139875137698270789118629880291416161825317633977787472343703275061116794236784228833076613516649984961825674843606697912993709994515091036653810939554572174718056058857338136744805636676940237754747105289250416698827929791727860393734083935623893587604848780379637640554965940529416191079124039364990780155875808204373368485889439454849927819388662347897615365120004487046628466140411721319038941783749007092095672726513920172692201000884876491812137173600796613412731611535377765002975243076245596148205465896065662586286218346095479771564965121817647921638027214717001524665532944782652514377459873306172326730434480859865789769028507759075894940247855362905976270788116243253744407267579411727540939115003952034095522747594579432081644922119976846871874178989578978013152500947754951460855333707467578176894428847741974977800216436977950789409639822142212381712746932942131412866314830603695958035436141127972935348664749221485935122332196182237118724882556818078917793936230011948222892199689093562565600642274778445743522531383782119895929427486383817822117949577510631527731516437175085949726134819425056032685602227506325080879713684008795932200870486052779653931773642502128279599661341323730675406163476360281565253486898970348769804940640807980718075022057576497249707625290714032076574448691037928323509914336978959996866462951893589880095177034127654849915008265834873824851339495940482965475882486760956781560745040230509668003358599134383073827490146522933987152996093068410547513055372294125082842121538169884885836421339670004319072038764004531357764758686256003847944016659337458529395531856655089355519416964135758880341661950303151231245368075740362407290566146159178863098118536597854558703939321038650505154167551795447475954902361012074999475228318501470085868920879975161401593667913147026870311375861610001644722363277658728463886337944571510462937227870887999855341195323870935550313865481296086840128978639282400646884397613241372678632603090693535870524466671595466565810170055221764181260405397584526990604285091651009327893219133594923736845485084868287793254962180829161932797482751030454583835377657863658846322755088858450509619405524999107404216212940800815764097921040357404893292048726304803181706683999117847829508531595360990342753207144580086133920357518970298266342297234981500729291563604027397208431946584128433715883948920858872786294035602488702593290418715359681595324262078616993345321560878509040218318042520455665188613036601133557166512414189715170423509417299567508833699905050112760844222136487409690482014219538818857997247051210720894565059069636810465880988640072046680212737853270939176853183530164419828032652525955892954490616400988986525627334760554367941352581136924178098087330629197088372595559343895716120708289141195851077982508231839322891156934962221970428346657579512523164895261885435892780920964663006072147994682574630203570384072763288044543264701218055565809508436807117979779120665969853023225771652123171898791344477208287071942775843463332550916912743344769488893413825237550537856210942873822894345716811569634188777408290890596916379642122397935997318997847935416697518226906325759403956923510364613833999477203714343277941370993531569200638952355806006800171846257166756297980296570989909626145614954336111764371433893057110570323490961300602703695156920228667561354492209971155703389118701249565214532174764194072473106143246230194261084802671707203962842113820582057378110508211267099821830988411407559226814724564032424431810399773886113520526782122661501538229321395347069950761874677165491521864215381998064377576890923288787191403138576280575671974830861666352350899478799467978130689025058320631099633125184473216605396955655191213550683367578173757645229411763770461670071795191202395447597297727136216505769107821386314013088638612888117202512258502739033119773092943239475277386654696589395421081659209425195535313957629411424506936301101575090382121355425849395111834826151303353834845722210141786583260084375506295239478685416608609018640738525738368445811647165722726383226687618037599381848890532000930581768095540457579555697741736396604214805526827542334422936550416808333746101816319952493152503329736839588195762542372687505157653108126345618822467946495447343829507875152685823453725640934662205822424948877513428298678133432772233989039870520830153565624411262847503469606578801318587443660842208156005708221152197308783809483495689160778348040097411232235636243186204918324274475396036405318732061858888045764172412655308930793806029049327822713367415606152560505251057751224392608424143038494807440635947481310170189676099986210981820042018567120021481631187570990015441630059837141940425055716267796642209713394690112079166823332005479870847510433057341139498684953530726135276903692737865645891288043894883452284183944281218954694135545141742331659022997946367183177172700368518142991499311967650216055928584191277770463084668290602414297107303633254549150556248128107556655791998450036560303846013769656839751526542463878862767712707571589134665707870332517742352377979813181202321364739517965933781301407303681229293224133659418893722549663036484632062231355343042432980268264126604751610061223466072061478575789927333182600482862821133573289140851470534527528381828584019958571505007805315748192293733747640437570877173337350016088407188344648551338734510704744260513430518155265458987390582446051074286606448342403517195180322862146460060132770165482163646850480750605406440464177914740515455650398018815220872471494838964295839843735762326348942382270186001541562699308333157024906062467223003492311991871426366257154343222531011319657088480243195437051421512050998745479635342477453317065005027797964667219969034274669574700615884076524100970880451681386285024293368607006913662775585127445374597195136533033732919138281568224884828242534666060066317779931872168252365846934690856810936795511620564741750909589431187267529782927490613534639647056100864644904153489780931530182504301192794824718293166541143602805378957787372817572030781751982063744423913263626622893761260058752424837458168104286051859941748695580770737949974233479628679582505379259940579371827005516532272005337926914222094443660536204253838299980222507296711927470907756541122763309642292773670604969905014564274045682134933775570750246703330501676487688915968420288993343167872056435371848960214293949280821205013669074449981090930188312970183706414266147553189283987390153711765487513973259410469986248951536058225597797790747022771363940095073078295691635568533151321692269471708339914408787592547261364843922578330044261948451370584834689982903563201092318551396879541370236303940498382245906469629260137195437728985723569635036819373999647441537771591557358191613281705466715400502692987546929566270825618108805161304305780279863332395967361875679288415683469199058958798211221896053922826872949793518539884929228272021688772348701475882619695479925899835414661492772323449227853726862951077607712106715446368728397719196529843697393036543183950034603821624405014796663170894165981125427971297422239321502974990457527177026129104446510047284726947597933588536268624036292918423679325748600771757513186095755337575592028908256924940226790317310577777446425332798826647132391157308974762047963898419758743509952170158054926808963804728012390627430503136583472437307498476480152459184433868896700520149461190256881806724795786834716450941192239438733447914942172956360880968918080499991153781175717104614951321810732046803024803066857572872202825505525358877071141061817476710112449039568706654033133242865823042108270437212251489668777702710407388777768345549363560120588979761742395215955606416235292073217073502973586522469937384696458691477405982545213937360596338818212809086876362188909060085783710579196021828563005836745828808003008205102761935094258602608935173146758363329145931454854889697127815025999369093787130818779622651532843166150259527596862714626975990852210112872614181104224018189712991934365632363664646371475824379149439267318110903740992990766627194817861572852180480800043080957267389923169136887925834795952205197235582316858605169916365603260086582538154232382530360936732996948386916024296307803400068991216741413538410181904805436431575326480767556106838067787141653461517627601006319819850150327631633086622931928902304921598721371282174852830279993302101154598012830854620155001383653143159218834154152909989513482357690552509559918254088332113267982479006067709692427957748521177923517830812375275097108133256704018783392235072571415953716441609435396665693003800719229959446316620993502385438125047104444900884567723359574240467999244212522791409091255613552875675982201510819171341605560075086152678509111332791857893202809919077094821617964730065099768555037884012642570738672410288292073308613921773812119441347056941190459074673314300447164012128352455740359310456513869092438994380051672390842267221475494364266162740334307195322101550639459028166649092153171242333798153430120921398916050244193721537946041806150475176817912754767976202540978707669186171995392956940624791926559564554062732586732916172531213402352457299402961370675526525838948416771086347268177319642064186882432350075246336392529425243341450546639700533298085995344142044064699191967245661498135772696668303401068034224483631483094281287454764042218438770723420862392539528217002349112085892524283669134339744802173523884865442397038015516386765176006896329095940088183750244663823871713860001779765744881344895649239143580098984098873464793452478542796433562399695875576777177222554988793393766759919133860828565107199519715461573005458885766857788376544645885064131358506526457081102296305132177457541062016612287945508990276677416314125303089914260701669226602327348803401453800252835556451168899824569924588770936487680792665010817542061540176028071697528680036438668511499550975566178362105418837201460467526605822463374102798395185363324234407508327310147272625771797949781217844747105662144803285679128245171863375181429692117831962152925166192620230284880769284058280933696082896018182436251650553786926689964431663880213750986842681287771370309713464349754310976097441584979037183485978712401901216109314030638673992862900066102834388923539743859233739473256781219759273284017259345998339784067556734091253508600231607233318648642761692979107711876207708079993911441688716549300727104230047355934206387532005658865298725470722411384159888807476484999187910531103044890961167185785916266525285803683590268088550651705774792266755039266013915425706368409901123237612394659847744892007399121660334207498645754478177907314177725560488203482852573541903263714040393733778843671533526021712389434798356249698555502412693338020321695809028144984581452147406340206354979140743938855948029474021627838478501092969450023709062465389334462331118628217529432610010595646116392061655009544666612489673214202392846490941997764567843297270301737756776833924117523449123677490240019549887195673489069544932301990462400624141318160637363437982792029867136041652255251216118145535750621643154505020771007435612986588388545248939883155294564732037455745654091519790773413467897739945102752736634203374698249061473521345588403900209558689344985567593484154618156477567147800231583724071348792796378543983193936098132528215177385673605530226216626347353014018309810392789482012630495079043548594554158106107633388180702054020943183434951779013101244649191382636022808115451671670950022710299409779163673753242450552809173437121377782870111116908563761920527100379863428305112124346776418045768689859093041993417293771735319849484346757040680564421094533571111670290428604702900738980947289728835479485498610867228810976833980323667064980655247498895814787324848030725836224406851581612584035503113382198332958752854538152171588692127996389549008981767830959705609550033390568268192395135011952528320520231875235840439451581647207899909767313531540259656713451359884717799407723402012710665507596274576013311906527514257276761428101288797898544346286409715263379081751549433580564542604582942115711428460468765493380402848135287569452103652056825253635149270402740981718665993169945521529462417788141933876688473462197758992151075358787450777825928461534797298204365039650285986642502902330313989232448600437152156867477983046138008102390271684521148608334295950834945419964736773470811459440579739809773677282356448253545627519241408488330291632438144542543564680779917204719291568785600064481063894570837804049782475861147902277159070804718995548418574835608894392218108267651725013800626747757406766757634058691147580307119102725432058284823683293566158237873138060564424187980579304244850652552847667349717729111526866161095711881804331206506852004487850524091371845034631106496731971873476414526223923667170727022695020278596095557913332430744682361528252288052781795703982363318496580887020969471760543743684902036960978374094315982997998882067812442406983125093554207445752422537664333120410027058929431359266725155359586233089039051827620679494846112801833486197854347601547950244879863535389535950874939536220786166507111185569816372006238255726648126075988759185830394204447059521587960880929628967143687142746436384447174252551948271344175064665171632319064241143317863685867940557347440444723397574442026499045341018303192264828336429775845130545685967834636120737384901227844074564355808766393872005286674239145972261648427193511276329615725136622105214523178463678132144309808467640936922841822916199417967991954944534215123192249781074013068009239147006118826049006839517178465408630503569546109523782673240979766301474062854555321641580872867430506703951321734288830989944102477562590129125764197021903371758851105142486422260013996715772150900713506521582468081822072865489445689567449426101918476729813101642536668202075503986892871311391316346493663635161275783584735365446700694201877332164408452875494179178112559724602116235763802603901046537236324386446113189601078490160094342407655483463778259490801919795732159592836386293738472352332040536634211896306575741004957367052965574313920079749617281641278616621410835066147510720615896601525412260352704170664441244839458026526373582214158071484350711015745553866655435113881406510748027046125910536553170143465841272213178694371376803327882683969452643287647094419558185792265189749293856569387189678915863425688001641990077625101954371397568204443486301691143684069038235339223235508135879744073537287217643895870040365982158755072087962494833072685373520046013588166876693952848921318550116985003574317022890193173955723552791871788303131082720191935582565241695638259459559242773067119898589545196115118727190997611633490525124056800123886194725124107971177930356470822337399661291031958646992932789698788601016875274090738588516041805046222000189024108605860302280877894455875998827427669011264059055539919082488695899727973672183116276201433176310816757236451857221618359487752192536214111629091780715144202313942909316455304419062392224735644848337237919633324416540660637322327765299349164916629976371070024039179911343507425737601430337667447678813556446833540530917963220978354808163743649947265132833667775974494843732141447105906553722300144977122086522085671605454781971029150338774580633631706307154789588357458067353259445273279785038195346677765975791670850243724259942695607268402759556733685412051935925226885439141683532517301932989353855757616966667842789310465

private def n24_val : ℕ := 29972340484256461417612312803676064012092953690901019871366778376986226067913273388879030682527854421622687742069134796481798565521798749545652342170565745915375439950619583996671898625777793307544166868953674226344019491049383437510915974891792522799652860172652620740498596532992349156646763915519615876202819828071229774014139846881925232972820150492250197241459441989756011497312468545706735896199443658632728877465430864978895383321606187241701630661489709881001867526457136552301767120217036378079077214581456973177482309098834819981879322399217481311120038756811101008500288136278422604266709714060166569526329340800230567788547335544659940524406123718166122405363171630292850008372658551281404362127776814516282609210279655749358764601794302112460333313203387812908331755250097107034834413785777266105975908034857884894744613275744830876280318340412081161768012501428721560732074062912520063498518306150830118209011854270326246615538128530587371015055760722883136860328567421001015658577491483608322670816567504342141817962205090719353168042853019342974671166006676525027269138544230896870554705110164340795884334704637119429010103602884330238352681609220550756748036165364894607525107367424516846261764290247047540047702972225265347003421525191222945639545960499454969979081541498922712597739352055064826421584103239416812460763924670091660276405332963943176513257780682182362518001994260613568152790967388077852632750739121236281852206358992491027950947095158194297504210411252088360799965744425943519237352043428560619854966719091920310056089713096640362932539186595102536522552862612306019106360751866309453685818346115554558814599441589224383726407876357584783680701197526202595571546084533763176346537448186012839537884090256419956356541001673219028237122097935542510280146787716739052832356094143436413935688265205214450681488455352054190038935329197538214839820279795437648068820665408124200900639873105246439164541483456233632165535701987922104677367516529166642254171392485630898453149778549675874105116114016144112612537602894588729897311826939318218773979306135984758700698129134134955326942010136432170598732186790965967817087605331160256457098935377307485895230465282206568233629086045251301672963751916057001737513236075454836776703876184345928765921702917797515787829015644887370374983257632653690798919990748398713223979460371153919967306525620054607571844562987226577172117195227718239695341335106689698673328898530994513954763674957275079369331533755565697029698526355246983196503601540530643413083531223798602307104027768930622798846614582383956681745899251876456541816062785870232734229574154637032008341830501337977222053193252680927638545656932742018591080650419813074135675890191381679349842672036967660264672722420809209579455784839442604095554043385900240748900650022778123638763967850960527265854770310497740832725695669807549205260467524019555815714064016499794424351244951200998497515663590815993303782188741816470188355887111865756883654418544654272620926428156338946393748387034156004967656032004989093270783122699099332910879847856618194382809837136539024098227882312563446896240698372466924230860218482896528508962363316594473523657963499951818681822692049475442932466756562465122840265100415258586861792132590494063150452781370971145697879034589865145625096968028326747285690937882694331804744417702472066603602250657628954379622242855182048278898962690732872882313597287160974474369124490320929585088513554556004984152895353127969344566594782564775414950734388216117744705538796244735991084245239858219424459919905286535440876193791201627745637693509098219111118515601333518881412416159100823004825362372559874507017588597810661259456402201090628142276955980692980369802052953267286441300282943515820795933334905357938977554359547717611730106802460054440691469171674916461322298362366304440442254367092907403904404187432437433720392414948902979211603874555602035728866963557407296120989385272134984578215112565248119708311046295651198914135667834333372244720063208822360266013060584019217763569699947821508051424364310862354369482061260888717268943830360305713380596595182148972007305671723553763409311410030375813888786319867793673158465991453808420480513061748129444033857839396146988859034351483142410929497938988007299924732883122603053755791431887523045965865918079096844633607561034393981088751271815642018427694101950334508134617933824559263566484591210091647898391878080320422006413684737674656928525411612730698037329209801192421736674386786599079450641280765270115683704217304924008033429888061195877255732317470103897575636207199454339238280000215256192813347041469971402756336216024338760292032717930136771642486642625921639717670965562317565876713723652980552057851563678212615509671881740921711588622176502591297064054511852004310902468362496788998526405366331391643864792302574694145638684958171088852140022062605669482460753007118530945830862429530003163184383172655637905297014233239800240691280533796990756985765113624397801916380464096026293288989908394699198044092359526583404858778634078162993165315033374518951999968708266839524230635201220597856357728147105723439713657512643232544450906454768652629008939672450300685133318070519209529310096871700071981167134489134507100889117448647665849103877989840654328147203517379033679258180258102316121610343928534610242422821918715837152531333188970784508963240843486322148185944024389258141069560343984244540606146909939378714845351597846105334115828696076901166886329749361169274367658257460189141581062809482097670094713195227158954114050573090896641697635462478794253003911370164429220278181087224369517157523529372019322125401398869504036180521480465565378481945527687665714160943526189900049716137593306163285326530143539102415598275135081316761923265850673099602387572730503028552242869076039151809216710153401414613580253165518520105927196548342424918866685557486708917321089697465110542846552451140569803902397599724437160885931788077933613850723412125019711247656803629366862890486025107966115395392980327953411448591629311240052390139261058805109340812942385770659314908440148562162529758012235677184434383468031710357892130333872281139769601665229558771144841483767104897329375014221892198671683949202825669508738560831167984978118361664590708155305880977668509909786717746274190053971304023048692768929212651638076442152074024954533833960913102774611620276958786993770760652989925843303827005595327885757701660411258601791284489315585778578365604733692148432275735018378431204022486165673444552024590402311028761342926821572617910421244555108554339492425717312416771203528422501572287091797200706537844982326986556579504747617296192776720257434884727799687522176596303530782369543779262251417073871332668157467163075171340127995557945542897420319559169580736125027712635241080811650682664236756694801188454687767159929624462100457646565181891523037949165690482611719115708361191696596287001792774848072744411087826714771210738706384335770373784786346845399021039430647627143557863077221600020342640903041882664441434497930103300335653633145477411654224993808032805934923072676877202560591618442532170438026209116264824171871625766271281676969622115087799194050592404514916951196497290473725904189515687499538114969509744614096929278339587091223292691920812800142937157023879470268383022066410233738493844192072883413111621107537109389904580200928204967441821847120244457445761744842364826457132352258908566530774500646584688895114766415108713348386244765318756275069193474078212403670668183872547376400657362188337724849573385383567494777644710805078485050697496069015088315018892470393359400607480085058029664593944657649100643334050464064193160060008061397175465386009666461046303151987644605902637519943009066697599004644356945046444801499022464357069488980888331043640247601230599602516512100103055964694892222778304644029892812388202193277404912204542251659351414249970318894615285381209955817463025971957106822526237633093143722548730375230244887561542578585003925413004311812821101054831241169411456583713629480080807835154183910705976924307597570389937681509030049544504172147759176379721003785587293491248535719008124271177585919515215127977548175354098284043277717242158726098724809397596985108097468606218324409970606207243745297184714432286949834548328048305686823791967271864108105105475187982505039591487273139084028128594682431768688944221537893284292972135184764979678402157349212260503059810785418572035105565326872125770072034753702066918116559285383702040541015880159961961075800139394194072816559591713709866678972487882638353952213786145174918243965883920848324082231200827088056338892894159813120824116625275710265999855047542106066834834596612633623422253613986137063992741284570099124366746227808261845509001992226323977417327990415482092981540703163870133515967613100284085205394020553106151764000906915348332658972418359064220000508604819853335896283758071099214867045948556813354087477380097516657122198857969500152963239273629372903363105593093886773811673684438557478665494724558142028666172126364667484488843562533634834603468211673932002361801034638149487522783242266348894219295155868574416613050950431311653888551787799227673344610921260982719044653484148924472807089809703402440524495317392078912418495047742298291732298802293319571395567931480358197420384446021022021403143875215301401814845561982455302226433659639517174568302722189106411716115874716741717413680546024341350357084848488284840823187014433248385869898330860969523656746908375769337133223198886859585160682616447929784461904241885556154009802914507924574678762841985622091229482224945430561501274713829233260542773171580436798535528829717014223158368433010716209376473091804835825711144707196624424780656680531181562845751169271129057421940772608574982531587640499392473303619697486998650016733291001637734757252017232680299920394520681687696233371164825367979104603840906729108196703626386422806200200917175451252564649488613383167253474262734153312144025603701270767618039272932649299726946693980376344696104183711025907060584510022261382427437356354208428776456777482836965072880284353959257634541666745978036497259545948236818617222097518223022994402823239639526573605744444415055040344456762613885190489737934414105212126399564662025226172484968613188127537527721886909461014651946145889967522876698717573092792692134223141007979105014828233520919722697771120518544224445992415925471414223412602435225739636347141566803885305379338225714993396092654323421182724543275846239735871227369999830675681904732754129779368914007347867982082033223191464503243078563588856845203989392807228095918500871254591371078097458919335988133515348504389622502211375519907059831433531227436670988087378493097085521486524721663897765666633450022742343782098163517429434828278869775847774832161432207536094759878338654954792695414585690821026950886812769154269510148071539294028136589944032215787121268843389865971836706609672941702767197352113051018888532165226362768536738525714115473834734953884013744898308369144352217687311080916045467930497438711412983025634206907292921802993070958010571441106039304644797449316515790344733137182406943000243665352041457738841141715116573165265999857526217798803965584476404132549817246221995746582343869216676898093439842344465938548978988044986742771939507516074243339614783185043196858279608267404871097216671973988673867116122958892250499356990748127817331729933166052658326307530414366263043397696649217530069808740370457047885096541389526605990968775624099531646364718600939282283829104679347550791345854994151914985201955213248426138860998881744564789725488613433302644747684371262543674668635860061010926578228288203929416728904775942685208831600671378142888917044265642109549513745347389954607211984814395646133031020996701066399859695199760020221977924007556105062215566549821498709570641888579104683596907671635167828983887693998918594147130321399252770852237716087419011870602533832597613093853568414711312563665232038695478098597610335707549187758746587014744771796040927957324443338779921505357870618062244481468070578862932293374822698005304022226781759561606023092961962959847867747531792837198247271333789771404591882234408669960248447288522908362196747916728193277536194963162401988693327459756776973194700290688044219144493524008192430456448827655831539193583264535898988024623937425433037813392493450811749609303973416978735392076863335606560855138204740125308028210572084917540984331308284458831610127736585521774740298910477035291004921996774955563215101314542000646185069848079520076596416746494635595321069530297010267237288430319405107727362699631989059541746459979059991175318352406443441247392224501007830684151197418720699873594726031289032031224753060865605143449680851155552145423163052158016989018396814792260920986818183424443157794004590604906512351629741906455037782656624341242407073355362042043123959007808485199247584908255633305015906570857947050073858511219123028583418505990870628085953868117538428850858863468879729723341915355359311443335957363924567297544935189791710282873931235938471627196456930443810137028595451887535423596628293254599253964275909279461432316007880558786613034686152700670826081708030982225496254879050743744576354576684846426210439391558944550305183296383699985037998088287514584592585962698662347886165879468424037917247810987736284952128834166806281326982913786356383287291324253769971801656584382646051631670955943561622625630069958659432989293832634994459952467955409461020360191569983680898318407344344157455655957560809647164855502446558030282787463608870776457581750621557600243589055336916953676929734243135832778226839274101625333735296236966537405869633865854920796434183984685762303290641810645830596923259529336194172541492723071314356341327996210281733736878512344149159714975813209503406000713236462519427192063671872877228664687855973159548221121280112860201462535147944166123223934962826198877037420466098220336583546071597216149329031512930038281128321043393824658346677834752223639450953895484460388536545955633853375108357755907147432864707364146889055849780237466228169254482281975412939726955789080802541838106919762858127067870549654007983744295671592243539187993475833053170382952768322388411047341565830335988173719145956360766613730590660042343830991052177526162694996281344617091430620700488226373902285218617219611437060758046989262193434338641923557196000156656785168397905157623709663197353724163426872822001744428938664704998689974596945848104207670993473429033747589686559872741073884421071688660312811680513151116198856824997633414264399048501323791598322447886330271886612562018898180213370873264971312852069374267692470601538697172133042205867983897717430434888550976151860115866984775612583857972233122920436385762940643290727290519547878550607271551473243054255506901424563237646660358045717271512697312711295419219277626379885386188964468069876635914295624786876217880001200533231903531802181150890734516718550279883396486477449430394815777978097854761286659890996843450550248749024394906143408177723373294345628246797117218469275735357888320691841463739300700150969291358760966268252349863351789404237300097421249981881270055976329980657633722154158515620979411551504936015240952237322289195556753990945792120171234420208124055198752027928718580421964023409118644674575571286591149321674819198037734769195163289990248345947024505056305200323529980073898274549576620306842309277607702088788066237643024307400712375055565088566867172531886610440125716783505090289246235248717191467927305570028936221370708173285670324741998759868876112073623165700268302911998697205085817285753596378376026809208684343987281226768633650207928127184371056157521529503130025035047346802465231967387337280142694117389472393940288161373067720057463594544429287891025716522218489531186588848561381352991790669792976715843541849236429748026795142535814389438142305889891866495162961690781668066786530199419942260884086494735863452654974071196936907297389130006525916251121216400456243001553967799062436673946502946607812395170904486181277610065215323449199764497826998927425907339902681080121228637581165612162558395968619002399613247175375730555112013525649673480063456509918857687336477630710709341347344111028299160145037762850689186904705999058132225068646457144283308610609703006198101029721857341515395132336997250757773970829283201725819164380175976593623520895252965336516002791375624587187998699744830015374535376194459641768088964144526466155243422171067191035958644707088382782833365375737800158991761398478083293779872261747610544060836608248753245316936874576518723839663513531350318004288731211820019873736009212199976866839579734124109678108862592113938660917791778180599604680755135353453816389507184546590935676121077248314373925810468061991536365428630697879795625058264282158926784593046543584964240136654055707875214553933506259368900631812956444395332506512624261273504431944996984050230596426309859356118702581340278444151206250523132030674556403084230910013604169853778796734423572399263580134833917565934384515875921469747696498203205230246698308023941995395514702123731771503443686759509661648757467480059359685988275583108750525087845973256705245021120219852371756690995477851841068600950138489742867974161014035110416513768928859855876971166611690391309689209620209421125220365907480525322418241741695201362069533440071828711377817235952128607962834925496718648744868992238739931260188044485903937764141739033445257274472079334376341885402867907300802620807604139150717480151292717547141719764962660412521514708884187971881111397617008341737861166610282469305091202447626794643385918024176494675078317416528890800819977617970590481728641020240458888647625809303902909234240096195218935343680849772529705435433295835282744506337327321235915444356867141058776907583574503505139733106592040138842491546998076985442131116345258426750066974053383798871824294095549562253992245273862175428523309820300785118611066375122071462258542213089349538202624099276910246844685302984167937881605266262110794416129

private theorem h499_comp : prodTreeAux B1000 7 1 499 = n1_499_val := rfl

private theorem h1_comp :
    reducePow2 10 ((n1_499_val * (1 + 690 * tailPolyTree 9 500 500)) % B1000) = n1_val := rfl

private theorem h24_comp :
    let a2 := reducePow2 10 ((n1_val * n1_val) % B1000)
    let a4 := reducePow2 10 ((a2 * a2) % B1000)
    let a8 := reducePow2 10 ((a4 * a4) % B1000)
    let a16 := reducePow2 10 ((a8 * a8) % B1000)
    reducePow2 10 ((a16 * a8) % B1000) = n24_val := rfl

private theorem hnz_comp : checkAllNzTree 10 0 n24_val = true := rfl

theorem OMA.solution : OMA.R_oeis_a181104_R1.H1 := by
  have h499 := h499_comp
  have h1 := h1_comp
  have h24 := h24_comp
  rw [B1000_eq] at h499 h1 h24
  exact final_bridge n1_499_val n1_val n24_val h499 h1 h24 hnz_comp
