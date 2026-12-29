import OMAStatements.S_mo_363689_c2

/-!
# Proof of MO 363689: An elliptic curve all of whose torsion points act on its integral points

We use the global minimal Weierstrass curve `W : y² + xy = x³ + 52x² + 29x + 4`, which has
discriminant `Δ = 396165 = 3 · 5 · 7⁴ · 11` (nonzero and 12th-power-free).

1. Under the explicit isomorphism `X = 4x + 1`, `Y = 8y + 4x`, `W_ℚ` is isomorphic to
   `E : Y² = X³ + 206 X² + 49 X`.
2. For any integral point `(x, y) ∈ E(ℤ)`, `U = 4x + 1` satisfies `V² = U(U² + 206U + 49)`.
   Analyzing `gcd(U, U² + 206U + 49) ∣ 49` reduces all solutions to `(U + 103)² - w² = 10560`
   (or `-51 ≤ x ≤ -1`), yielding `E(ℤ) = {(0, 2), (0, -2), (12, 92), (12, -104)}`.
3. The rational 2-torsion point `t = (-1/4, 1/8)` swaps `(0, 2) ↔ (12, -104)` and
   `(0, -2) ↔ (12, 92)`, so `t ∈ T^`.
4. Using elementary `p`-adic formal-group coordinates `(t, w) = (-X/Y, -1/Y)` on `E` for
   `p ∈ {13, 17}`, the kernel of reduction modulo `p` is torsion-free, so torsion injects into
   `E(𝔽₁₃)` (size 16) and `E(𝔽₁₇)` (size 12). Thus every torsion point satisfies `4 • P = 0`.
   Direct check of `2 • P = 0` and `2 • P = (0, 0)` shows `T(ℚ) = {0, t} = T^`.
-/

namespace OMA.P_mo_363689_c2

open OMA.S_mo_363689_c2 WeierstrassCurve WeierstrassCurve.Affine

/-- The integer Weierstrass curve `y² + xy = x³ + 52x² + 29x + 4`. -/
def W : WeierstrassCurve ℤ := ⟨1, 52, 0, 29, 4⟩

/-- Base change of `W` to `ℚ`. -/
abbrev WQ : WeierstrassCurve ℚ := W.map (Int.castRingHom ℚ)

/-- Short-form curve `Y² = X³ + 206 X² + 49 X` over `ℚ`. -/
def E : WeierstrassCurve ℚ := ⟨0, 206, 0, 49, 0⟩

/-- Reduction of `E` modulo `p`. -/
def Ep (p : ℕ) : WeierstrassCurve (ZMod p) := ⟨0, 206, 0, 49, 0⟩

/-! ### Part 1: Discriminant and basic curve checks -/

lemma W_Δ : W.Δ = 396165 := by
  decide

lemma W_Δ_ne_zero : W.Δ ≠ 0 := by
  rw [W_Δ]; decide

lemma W_Δ_no_pow12 (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ^ 12 ∣ W.Δ := by
  rw [W_Δ]
  intro hdvd
  rcases hp.eq_two_or_odd with rfl | _
  · norm_num at hdvd
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpow : (3 : ℤ) ^ 12 ≤ (p : ℤ) ^ 12 :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp3) 12
    have hle : (p : ℤ) ^ 12 ≤ 396165 := Int.le_of_dvd (by norm_num) hdvd
    norm_num at hpow
    omega

lemma WQ_eq_iff (x y : ℚ) :
    WQ.toAffine.Equation x y ↔ y ^ 2 + x * y = x ^ 3 + 52 * x ^ 2 + 29 * x + 4 := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, WQ, W,
    WeierstrassCurve.map]
  norm_num
  constructor <;> intro h <;> linarith

lemma E_eq_iff (X Y : ℚ) :
    E.toAffine.Equation X Y ↔ Y ^ 2 = X ^ 3 + 206 * X ^ 2 + 49 * X := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, E]
  norm_num
  constructor <;> intro h <;> linarith

lemma E_quad_ne_zero (X : ℚ) : X ^ 2 + 206 * X + 49 ≠ 0 := by
  intro h
  have hsq : (X + 103) ^ 2 = 10560 := by linear_combination h
  set q : ℚ := X + 103
  have hq : (q.num : ℤ) ^ 2 = 10560 * (q.den : ℤ) ^ 2 := by
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 10560 := by
      simpa [Rat.num_div_den] using hsq
    have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    field_simp [hd] at h1
    exact_mod_cast h1
  have hnat : q.num.natAbs ^ 2 = 10560 * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((10560 * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast
      rw [Int.natAbs_sq]
      exact hq
    exact Int.ofNat.inj this
  have hlo : 102 ^ 2 * q.den ^ 2 < 10560 * q.den ^ 2 := by
    have hd : 0 < q.den ^ 2 := pow_pos q.den_pos 2
    nlinarith
  have hhi : 10560 * q.den ^ 2 < 103 ^ 2 * q.den ^ 2 := by
    have hd : 0 < q.den ^ 2 := pow_pos q.den_pos 2
    nlinarith
  rw [← hnat] at hlo hhi
  have h1 : 102 * q.den < q.num.natAbs := by nlinarith
  have h2 : q.num.natAbs < 103 * q.den := by nlinarith
  omega

lemma E_nonsingular_of_eq {X Y : ℚ} (heq : E.toAffine.Equation X Y) :
    E.toAffine.Nonsingular X Y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  simp only [WeierstrassCurve.toAffine, E]
  by_cases hY : Y = 0
  · left
    have hX : X ^ 3 + 206 * X ^ 2 + 49 * X = 0 := by
      have := (E_eq_iff X Y).mp heq
      rw [hY] at this
      linarith
    have hX0 : X = 0 := by
      have hfac : X * (X ^ 2 + 206 * X + 49) = 0 := by linear_combination hX
      exact (mul_eq_zero.mp hfac).resolve_right (E_quad_ne_zero X)
    rw [hX0]
    norm_num
  · right
    intro h
    apply hY
    linarith

lemma WQ_nonsingular_of_eq {x y : ℚ} (heq : WQ.toAffine.Equation x y) :
    WQ.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  simp only [WeierstrassCurve.toAffine, WQ, W, WeierstrassCurve.map]
  norm_num
  by_cases hy : 2 * y + x = 0
  · left
    have hW := (WQ_eq_iff x y).mp heq
    have hfac : (4 * x + 1) * ((4 * x + 1) ^ 2 + 206 * (4 * x + 1) + 49) = 0 := by
      linear_combination -64 * hW + 16 * (2 * y + x) * hy
    have h4x : 4 * x + 1 = 0 :=
      (mul_eq_zero.mp hfac).resolve_right (E_quad_ne_zero (4 * x + 1))
    have hx : x = -1 / 4 := by linarith
    have hy' : y = 1 / 8 := by linarith
    rw [hx, hy']
    norm_num
  · right
    intro h0
    apply hy
    linarith

/-! ### Part 2: Explicit isomorphism `WQ(ℚ) ≃+ E(ℚ)` -/

lemma toE_negY (x y : ℚ) :
    8 * (WQ.toAffine.negY x y) + 4 * x = E.toAffine.negY (4 * x + 1) (8 * y + 4 * x) := by
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, WQ, W, E,
    WeierstrassCurve.map]
  norm_num
  ring

lemma toE_slope {x₁ x₂ y₁ y₂ : ℚ}
    (h₁ : WQ.toAffine.Equation x₁ y₁) (h₂ : WQ.toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = WQ.toAffine.negY x₂ y₂)) :
    E.toAffine.slope (4 * x₁ + 1) (4 * x₂ + 1) (8 * y₁ + 4 * x₁) (8 * y₂ + 4 * x₂) =
      2 * WQ.toAffine.slope x₁ x₂ y₁ y₂ + 1 := by
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ WQ.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    have hX : (4 * x₁ + 1 : ℚ) = 4 * x₂ + 1 := by rw [hx]
    have hY : (8 * y₁ + 4 * x₁ : ℚ) ≠ E.toAffine.negY (4 * x₂ + 1) (8 * y₂ + 4 * x₂) := by
      rw [← toE_negY, ← hx]
      intro h
      apply hy
      rw [← hx]
      linarith
    rw [WeierstrassCurve.Affine.slope_of_Y_ne hX hY, WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
    have hden : 2 * y₁ + x₁ ≠ 0 := by
      intro h0
      apply hy
      rw [← hx, hy12]
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, WQ, W,
        WeierstrassCurve.map]
      norm_num
      linarith
    simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, WQ, W, E,
      WeierstrassCurve.map]
    norm_num
    have h1 : 8 * y₁ + 4 * x₁ - (-(8 * y₁ + 4 * x₁) - 0 * (4 * x₁ + 1) - 0) =
        8 * (2 * y₁ + x₁) := by ring
    have h2 : y₁ - (-y₁ - 1 * x₁ - 0) = 2 * y₁ + x₁ := by ring
    rw [h1, h2]
    field_simp [hden]
    ring
  · have hX : (4 * x₁ + 1 : ℚ) ≠ 4 * x₂ + 1 := by intro h; apply hx; linarith
    rw [WeierstrassCurve.Affine.slope_of_X_ne hX, WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hxsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    have hXsub : (4 * x₁ + 1 : ℚ) - (4 * x₂ + 1) ≠ 0 := sub_ne_zero.mpr hX
    field_simp [hxsub, hXsub]
    ring

lemma toE_addX (x₁ x₂ ℓ : ℚ) :
    E.toAffine.addX (4 * x₁ + 1) (4 * x₂ + 1) (2 * ℓ + 1) =
      4 * WQ.toAffine.addX x₁ x₂ ℓ + 1 := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WQ, W, E,
    WeierstrassCurve.map]
  norm_num
  ring

lemma toE_addY (x₁ x₂ y₁ ℓ : ℚ) :
    E.toAffine.addY (4 * x₁ + 1) (4 * x₂ + 1) (8 * y₁ + 4 * x₁) (2 * ℓ + 1) =
      8 * WQ.toAffine.addY x₁ x₂ y₁ ℓ + 4 * WQ.toAffine.addX x₁ x₂ ℓ := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
    WQ, W, E, WeierstrassCurve.map]
  norm_num
  ring

noncomputable def toE : WQ.toAffine.Point ≃+ E.toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h =>
      .some (4 * x + 1) (8 * y + 4 * x) (E_nonsingular_of_eq <| by
        rw [E_eq_iff]; have := (WQ_eq_iff x y).mp h.1; linear_combination 64 * this)
  invFun Q := match Q with
    | .zero => .zero
    | .some X Y h =>
      .some ((X - 1) / 4) ((Y - X + 1) / 8) (WQ_nonsingular_of_eq <| by
        rw [WQ_eq_iff]; have := (E_eq_iff X Y).mp h.1; linear_combination (1 / 64 : ℚ) * this)
  left_inv P := by
    cases P with
    | zero => rfl
    | some x y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> ring
  right_inv Q := by
    cases Q with
    | zero => rfl
    | some X Y h =>
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      constructor <;> ring
  map_add' P₁ P₂ := by
    cases P₁ with
    | zero => simp
    | some x₁ y₁ h₁ =>
      cases P₂ with
      | zero => simp
      | some x₂ y₂ h₂ =>
        by_cases hxy : x₁ = x₂ ∧ y₁ = WQ.toAffine.negY x₂ y₂
        · have hX : (4 * x₁ + 1 : ℚ) = 4 * x₂ + 1 := by rw [hxy.1]
          have hY : (8 * y₁ + 4 * x₁ : ℚ) = E.toAffine.negY (4 * x₂ + 1) (8 * y₂ + 4 * x₂) := by
            rw [← toE_negY, hxy.1, hxy.2]
          rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
            WeierstrassCurve.Affine.Point.add_of_Y_eq hX hY]
          rfl
        · have hXY : ¬ ((4 * x₁ + 1 : ℚ) = 4 * x₂ + 1 ∧
              (8 * y₁ + 4 * x₁ : ℚ) = E.toAffine.negY (4 * x₂ + 1) (8 * y₂ + 4 * x₂)) := by
            rintro ⟨hX, hY⟩
            apply hxy
            have hx : x₁ = x₂ := by linarith
            rw [← toE_negY, hx] at hY
            exact ⟨hx, by linarith⟩
          rw [WeierstrassCurve.Affine.Point.add_some hxy,
            WeierstrassCurve.Affine.Point.add_some hXY]
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          rw [toE_slope h₁.1 h₂.1 hxy]
          exact ⟨(toE_addX x₁ x₂ _).symm, (toE_addY x₁ x₂ y₁ _).symm⟩

/-- The distinguished rational 2-torsion point `(-1/4, 1/8)` on `WQ`. -/
noncomputable def tPt : WQ.toAffine.Point :=
  .some (-1 / 4) (1 / 8) (WQ_nonsingular_of_eq <| by rw [WQ_eq_iff]; norm_num)

/-- The corresponding 2-torsion point `(0, 0)` on `E`. -/
noncomputable def P₀ : E.toAffine.Point :=
  .some 0 0 (E_nonsingular_of_eq <| by rw [E_eq_iff]; norm_num)

lemma toE_tPt : toE tPt = P₀ := by
  simp only [toE, tPt, P₀, AddEquiv.coe_mk, Equiv.coe_fn_mk,
    WeierstrassCurve.Affine.Point.some.injEq]
  norm_num

lemma tPt_ne_zero : tPt ≠ 0 := by
  intro h; dsimp [tPt] at h; cases h

lemma P₀_two_nsmul : 2 • P₀ = 0 := by
  rw [two_nsmul]
  exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
    simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E])

lemma tPt_torsion : tPt ∈ torsionPoints W := by
  show IsOfFinAddOrder tPt
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨2, by omega, ?_⟩
  apply toE.injective
  rw [map_nsmul, toE_tPt, P₀_two_nsmul, map_zero]

/-! ### Part 3: Complete classification of `E(ℤ)` and action of `tPt` -/

lemma neg_range_check :
    ∀ k : Fin 51,
      let x : ℤ := -(k.val : ℤ) - 1
      let v : ℕ := ((4 * x + 1) * (x ^ 2 + 52 * x + 16)).toNat
      (Nat.sqrt v) ^ 2 ≠ v := by
  decide

lemma pos_divisor_check :
    ∀ d : Fin 103,
      1 ≤ d.val → 10560 % d.val = 0 → (d.val + 10560 / d.val) % 2 = 0 →
      103 < (d.val + 10560 / d.val) / 2 →
      let u := (d.val + 10560 / d.val) / 2 - 103
      u % 4 = 1 → (Nat.sqrt u) ^ 2 = u → u = 1 ∨ u = 49 := by
  decide

lemma mod7_check :
    ∀ r s : Fin 7, r.val ≠ 0 → (s.val ^ 2) % 7 ≠ (3 * r.val ^ 2) % 7 := by
  decide

lemma gcd_add_mul_self (a b k : ℕ) : Nat.gcd a (b + a * k) = Nat.gcd a b := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    have h1 : Nat.gcd a (b + a * k) ∣ b + a * k := Nat.gcd_dvd_right _ _
    have h2 : Nat.gcd a (b + a * k) ∣ a * k :=
      dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) k
    exact (Nat.dvd_add_left h2).mp h1
  · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
    exact dvd_add (Nat.gcd_dvd_right _ _) (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) k)

lemma coprime_mul_eq_sq_aux :
    ∀ n : ℕ, ∀ {a b c : ℕ}, a * b = n → Nat.Coprime a b → a * b = c ^ 2 →
      (∃ r : ℕ, a = r ^ 2) ∧ (∃ s : ℕ, b = s ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hprod hc hsq
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by simpa using hc
      exact ⟨⟨0, rfl⟩, ⟨1, by rw [hb1]; rfl⟩⟩
    by_cases ha1 : a = 1
    · subst ha1
      exact ⟨⟨1, rfl⟩, ⟨c, by simpa using hsq⟩⟩
    obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha1
    have hpc2 : p ∣ c ^ 2 := by rw [← hsq]; exact dvd_mul_of_dvd_left hpa b
    have hpc : p ∣ c := hp.dvd_of_dvd_pow hpc2
    obtain ⟨c', rfl⟩ := hpc
    have hpnb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpa hpb)
    have hp2ab : p ^ 2 ∣ a * b := ⟨c' ^ 2, by rw [hsq]; ring⟩
    have hcop_pb : Nat.Coprime (p ^ 2) b :=
      ((hp.coprime_iff_not_dvd).mpr hpnb).pow_left 2
    have hp2a : p ^ 2 ∣ a := hcop_pb.dvd_of_dvd_mul_right hp2ab
    obtain ⟨a', rfl⟩ := hp2a
    have hab' : a' * b = c' ^ 2 := by
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      have : p ^ 2 * (a' * b) = p ^ 2 * c' ^ 2 := by
        calc
          p ^ 2 * (a' * b) = p ^ 2 * a' * b := by ring
          _ = (p * c') ^ 2 := hsq
          _ = p ^ 2 * c' ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hp2 this
    have hc' : Nat.Coprime a' b := hc.coprime_dvd_left (dvd_mul_left a' (p ^ 2))
    by_cases hb0 : b = 0
    · subst hb0
      have : p ^ 2 * a' = 1 := by simpa using hc
      have : p ^ 2 ∣ 1 := ⟨a', this.symm⟩
      exact False.elim (hp.not_dvd_one (dvd_trans (dvd_pow_self p (by decide)) this))
    have ha'_pos : 0 < a' := by
      by_contra h0
      have : a' = 0 := by omega
      subst this; simp at ha0
    have hlt : a' * b < n := by
      rw [← hprod]
      have hp2gt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
      have h1 : a' < p ^ 2 * a' := lt_mul_of_one_lt_left ha'_pos hp2gt
      exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pos_of_ne_zero hb0)
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := ih (a' * b) hlt rfl hc' hab'
    exact ⟨⟨p * r, by rw [hr]; ring⟩, ⟨s, hs⟩⟩

lemma coprime_mul_eq_sq {a b c : ℕ} (hc : Nat.Coprime a b) (h : a * b = c ^ 2) :
    (∃ r : ℕ, a = r ^ 2) ∧ (∃ s : ℕ, b = s ^ 2) :=
  coprime_mul_eq_sq_aux (a * b) rfl hc h

lemma u_from_diff_sq {u w : ℕ} (hu : 0 < u) (hmod : u % 4 = 1)
    (hsq_u : ∃ r, u = r ^ 2) (hdiff : (u + 103) ^ 2 = w ^ 2 + 10560) :
    u = 1 ∨ u = 49 := by
  have hwlt : w < u + 103 := by nlinarith
  set d := u + 103 - w
  have hd_pos : 1 ≤ d := by omega
  have hprod : d * (u + 103 + w) = 10560 := by
    have : ((u + 103 : ℕ) - (w : ℤ)) * ((u + 103 : ℕ) + (w : ℤ)) = 10560 := by
      have h1 : ((u + 103 : ℕ) : ℤ) ^ 2 = ((w : ℕ) : ℤ) ^ 2 + 10560 := by exact_mod_cast hdiff
      linarith
    have h2 : ((d * (u + 103 + w) : ℕ) : ℤ) = 10560 := by
      push_cast [d, Nat.cast_sub hwlt.le]
      exact this
    exact Int.ofNat.inj h2
  have hd_lt : d < 103 := by
    have hlt2 : d * d < 10560 := by
      have : d < u + 103 + w := by omega
      nlinarith
    nlinarith
  have hdvd : 10560 % d = 0 := by
    rw [← hprod, Nat.mul_mod_right]
  have hq : 10560 / d = u + 103 + w := by
    rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
  have hsum : d + 10560 / d = 2 * (u + 103) := by
    rw [hq]; omega
  have heven : (d + 10560 / d) % 2 = 0 := by rw [hsum]; omega
  have hdiv2 : (d + 10560 / d) / 2 = u + 103 := by rw [hsum]; omega
  rcases hsq_u with ⟨r, hr⟩
  have hsqrt : (Nat.sqrt u) ^ 2 = u := by
    rw [hr, sq, Nat.sqrt_eq]
  have hres := pos_divisor_check ⟨d, hd_lt⟩ hd_pos hdvd heven (by omega)
  dsimp only at hres
  rw [hdiv2, Nat.add_sub_cancel] at hres
  exact hres hmod hsqrt

lemma integral_x_cases {x y : ℤ}
    (heq : y ^ 2 + x * y = x ^ 3 + 52 * x ^ 2 + 29 * x + 4) :
    (x = 0 ∧ (y = 2 ∨ y = -2)) ∨ (x = 12 ∧ (y = 92 ∨ y = -104)) := by
  have hUV : (4 * (2 * y + x)) ^ 2 = (4 * x + 1) * ((4 * x + 1) ^ 2 + 206 * (4 * x + 1) + 49) := by
    linear_combination 64 * heq
  have hx0_or_12 : x = 0 ∨ x = 12 := by
    by_cases hU : 4 * x + 1 ≤ 0
    · exfalso
      have hU_neg : 4 * x + 1 ≤ -1 := by omega
      have hprod_nn : 0 ≤ (4 * x + 1) * (x ^ 2 + 52 * x + 16) := by
        have : (2 * y + x) ^ 2 = (4 * x + 1) * (x ^ 2 + 52 * x + 16) := by
          linear_combination 4 * heq
        nlinarith
      have hq_le : x ^ 2 + 52 * x + 16 ≤ 0 := by nlinarith
      have hx_lo : -51 ≤ x := by nlinarith
      have hx_hi : x ≤ -1 := by omega
      set k : ℕ := (-x - 1).toNat
      have hk : k < 51 := by omega
      have hxk : x = -(k : ℤ) - 1 := by omega
      have hsq : (2 * y + x) ^ 2 = (4 * x + 1) * (x ^ 2 + 52 * x + 16) := by
        linear_combination 4 * heq
      have hv : ((4 * x + 1) * (x ^ 2 + 52 * x + 16)).toNat = (2 * y + x).natAbs ^ 2 := by
        have h1 : ((4 * x + 1) * (x ^ 2 + 52 * x + 16)) = ((2 * y + x).natAbs ^ 2 : ℕ) := by
          push_cast; rw [Int.natAbs_sq, ← hsq]
        rw [h1, Int.toNat_natCast]
      have hchk := neg_range_check ⟨k, hk⟩
      dsimp only at hchk
      rw [← hxk, hv, sq, Nat.sqrt_eq] at hchk
      exact hchk rfl
    · push_neg at hU
      set u : ℕ := (4 * x + 1).toNat
      set v : ℕ := (4 * (2 * y + x)).natAbs
      have hu_eq : (u : ℤ) = 4 * x + 1 := Int.toNat_of_nonneg (by omega)
      have hu_pos : 0 < u := by omega
      have hu_mod : u % 4 = 1 := by omega
      have huv : u * (u ^ 2 + 206 * u + 49) = v ^ 2 := by
        have h1 : ((u * (u ^ 2 + 206 * u + 49) : ℕ) : ℤ) = ((v ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [hu_eq, Int.natAbs_sq]
          exact hUV.symm
        exact Int.ofNat.inj h1
      have hgcd_eq : Nat.gcd u (u ^ 2 + 206 * u + 49) = Nat.gcd u 49 := by
        rw [show u ^ 2 + 206 * u + 49 = 49 + u * (u + 206) by ring]
        exact gcd_add_mul_self u 49 (u + 206)
      have hg_dvd : Nat.gcd u 49 ∣ 49 := Nat.gcd_dvd_right u 49
      have hg_le : Nat.gcd u 49 ≤ 49 := Nat.le_of_dvd (by decide) hg_dvd
      have hg_cases : Nat.gcd u 49 = 1 ∨ Nat.gcd u 49 = 7 ∨ Nat.gcd u 49 = 49 := by
        set g := Nat.gcd u 49
        interval_cases g <;> simp_all
      have hu149 : u = 1 ∨ u = 49 := by
        rcases hg_cases with hg1 | hg7 | hg49
        · have hcop : Nat.Coprime u (u ^ 2 + 206 * u + 49) := by
            rw [Nat.Coprime, hgcd_eq, hg1]
          obtain ⟨hsq_u, ⟨w, hw⟩⟩ := coprime_mul_eq_sq hcop huv
          exact u_from_diff_sq hu_pos hu_mod hsq_u (by nlinarith)
        · exfalso
          have h7u : 7 ∣ u := hg7 ▸ Nat.gcd_dvd_left u 49
          obtain ⟨k, rfl⟩ := h7u
          have h7nk : ¬ 7 ∣ k := by
            intro h7k
            obtain ⟨m, rfl⟩ := h7k
            have h49 : 49 ∣ Nat.gcd (7 * (7 * m)) 49 :=
              Nat.dvd_gcd ⟨m, by ring⟩ dvd_rfl
            rw [hg7] at h49
            omega
          have hv7 : 7 ∣ v := by
            have h49v : 7 ∣ v ^ 2 := by
              rw [← huv]
              exact ⟨k * (49 * k ^ 2 + 206 * 7 * k + 49), by ring⟩
            exact Nat.Prime.dvd_of_dvd_pow (by decide) h49v
          obtain ⟨v', rfl⟩ := hv7
          have hkv : k * (7 * k ^ 2 + 206 * k + 7) = v' ^ 2 := by
            have : 49 * (k * (7 * k ^ 2 + 206 * k + 7)) = 49 * v' ^ 2 := by
              linear_combination huv
            omega
          have hcop : Nat.Coprime k (7 * k ^ 2 + 206 * k + 7) := by
            have h1 : Nat.gcd k (7 * k ^ 2 + 206 * k + 7) = Nat.gcd k 7 := by
              rw [show 7 * k ^ 2 + 206 * k + 7 = 7 + k * (7 * k + 206) by ring]
              exact gcd_add_mul_self k 7 (7 * k + 206)
            rw [Nat.Coprime, h1, Nat.gcd_comm]
            exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h7nk
          obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hkv
          have hr7 : r % 7 ≠ 0 := by
            intro h0
            apply h7nk
            have : 7 ∣ r := Nat.dvd_of_mod_eq_zero h0
            rw [hr]; exact dvd_trans this (dvd_pow_self r (by decide))
          have hmod7 : (s % 7) ^ 2 % 7 = (3 * (r % 7) ^ 2) % 7 := by
            have h1 : s ^ 2 % 7 = (7 * k ^ 2 + 206 * k + 7) % 7 := by rw [← hs]
            have h2 : (7 * k ^ 2 + 206 * k + 7) % 7 = (3 * k) % 7 := by omega
            rw [hr] at h2
            have h3 : (s % 7) ^ 2 % 7 = s ^ 2 % 7 := by simp [sq, Nat.mul_mod]
            have h4 : (3 * (r % 7) ^ 2) % 7 = (3 * r ^ 2) % 7 := by simp [sq, Nat.mul_mod]
            omega
          exact mod7_check ⟨r % 7, Nat.mod_lt _ (by decide)⟩
            ⟨s % 7, Nat.mod_lt _ (by decide)⟩ hr7 hmod7
        · have h49u : 49 ∣ u := hg49 ▸ Nat.gcd_dvd_left u 49
          obtain ⟨k, rfl⟩ := h49u
          have hv7 : 7 ∣ v := by
            have h1 : 7 ∣ v ^ 2 := by
              rw [← huv]
              exact ⟨7 * k * ((49 * k) ^ 2 + 206 * (49 * k) + 49), by ring⟩
            exact Nat.Prime.dvd_of_dvd_pow (by decide) h1
          obtain ⟨v₁, rfl⟩ := hv7
          have hv₁7 : 7 ∣ v₁ := by
            have h1 : 7 ∣ v₁ ^ 2 := by
              have h2 : 49 * (49 * k * (49 * k ^ 2 + 206 * k + 1)) = 49 * v₁ ^ 2 := by
                linear_combination huv
              have h3 : 49 * k * (49 * k ^ 2 + 206 * k + 1) = v₁ ^ 2 := by omega
              rw [← h3]
              exact ⟨7 * k * (49 * k ^ 2 + 206 * k + 1), by ring⟩
            exact Nat.Prime.dvd_of_dvd_pow (by decide) h1
          obtain ⟨v', rfl⟩ := hv₁7
          have hkv : k * (49 * k ^ 2 + 206 * k + 1) = v' ^ 2 := by
            have : 49 ^ 2 * (k * (49 * k ^ 2 + 206 * k + 1)) = 49 ^ 2 * v' ^ 2 := by
              linear_combination huv
            omega
          have hcop : Nat.Coprime k (49 * k ^ 2 + 206 * k + 1) := by
            rw [Nat.Coprime, show 49 * k ^ 2 + 206 * k + 1 = 1 + k * (49 * k + 206) by ring,
              gcd_add_mul_self, Nat.gcd_one_right]
          obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := coprime_mul_eq_sq hcop hkv
          have hsq_u : ∃ t, 49 * k = t ^ 2 := ⟨7 * r, by rw [hr]; ring⟩
          exact u_from_diff_sq hu_pos hu_mod hsq_u (w := 7 * s) (by nlinarith)
      omega
  rcases hx0_or_12 with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    have : (y - 2) * (y + 2) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  · right
    refine ⟨rfl, ?_⟩
    have : (y - 92) * (y + 104) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega

lemma integralPoints_nonempty : (integralPoints W).Nonempty := by
  have hns : WQ.toAffine.Nonsingular (0 : ℤ) (2 : ℤ) :=
    WQ_nonsingular_of_eq (by rw [WQ_eq_iff]; norm_num)
  exact ⟨.some _ _ hns, 0, 2, hns, rfl⟩

lemma tPt_add_integral {P : WQ.toAffine.Point} (hP : P ∈ integralPoints W) :
    tPt + P ∈ integralPoints W := by
  rcases hP with ⟨x, y, hns, rfl⟩
  have heqQ : (y : ℚ) ^ 2 + (x : ℚ) * (y : ℚ) =
      (x : ℚ) ^ 3 + 52 * (x : ℚ) ^ 2 + 29 * (x : ℚ) + 4 := (WQ_eq_iff _ _).mp hns.1
  have heqZ : y ^ 2 + x * y = x ^ 3 + 52 * x ^ 2 + 29 * x + 4 := by exact_mod_cast heqQ
  have hcase := integral_x_cases heqZ
  have add_check : ∀ (x₀ y₀ x₃ y₃ : ℤ),
      x = x₀ → y = y₀ →
      WQ.toAffine.Nonsingular (x₃ : ℚ) (y₃ : ℚ) →
      (x₃ : ℚ) = WQ.toAffine.addX (-1 / 4) (x₀ : ℚ)
          (WQ.toAffine.slope (-1 / 4) (x₀ : ℚ) (1 / 8) (y₀ : ℚ)) →
      (y₃ : ℚ) = WQ.toAffine.addY (-1 / 4) (x₀ : ℚ) (1 / 8)
          (WQ.toAffine.slope (-1 / 4) (x₀ : ℚ) (1 / 8) (y₀ : ℚ)) →
      tPt + .some (x : ℚ) (y : ℚ) hns ∈ integralPoints W := by
    intro x₀ y₀ x₃ y₃ hx hy hns3 hx3 hy3
    subst hx; subst hy
    have hne : (-1 / 4 : ℚ) ≠ (x₀ : ℚ) := by
      intro h
      have : (-1 : ℚ) = 4 * (x₀ : ℚ) := by linarith
      have : (-1 : ℤ) = 4 * x₀ := by exact_mod_cast this
      omega
    have hxy : ¬ ((-1 / 4 : ℚ) = (x₀ : ℚ) ∧ (1 / 8 : ℚ) = WQ.toAffine.negY (x₀ : ℚ) (y₀ : ℚ)) :=
      fun h => hne h.1
    rw [tPt, WeierstrassCurve.Affine.Point.add_some hxy]
    refine ⟨x₃, y₃, hns3, ?_⟩
    simp only [WeierstrassCurve.Affine.Point.some.injEq, hx3, hy3, and_self]
  rcases hcase with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · refine add_check 0 2 12 (-104) rfl rfl
        (WQ_nonsingular_of_eq (by rw [WQ_eq_iff]; norm_num)) ?_ ?_
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WQ, W, WeierstrassCurve.map]
      norm_num
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
        WQ, W, WeierstrassCurve.map]
      norm_num
  · refine add_check 0 (-2) 12 92 rfl rfl
        (WQ_nonsingular_of_eq (by rw [WQ_eq_iff]; norm_num)) ?_ ?_
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WQ, W, WeierstrassCurve.map]
      norm_num
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
        WQ, W, WeierstrassCurve.map]
      norm_num
  · refine add_check 12 92 0 (-2) rfl rfl
        (WQ_nonsingular_of_eq (by rw [WQ_eq_iff]; norm_num)) ?_ ?_
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WQ, W, WeierstrassCurve.map]
      norm_num
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
        WQ, W, WeierstrassCurve.map]
      norm_num
  · refine add_check 12 (-104) 0 2 rfl rfl
        (WQ_nonsingular_of_eq (by rw [WQ_eq_iff]; norm_num)) ?_ ?_
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, WQ, W, WeierstrassCurve.map]
      norm_num
    · rw [WeierstrassCurve.Affine.slope_of_X_ne (by norm_num)]
      simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
        WQ, W, WeierstrassCurve.map]
      norm_num

/-! ### Part 4: Elementary `p`-adic arithmetic (`DivBy`) and torsion-free kernel of reduction -/

/-- `q ∈ p^r ℤ_{(p)}` expressed directly without localization machinery. -/
def DivBy (p r : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), ¬ p ∣ b ∧ q = ((p : ℤ) ^ r * a : ℤ) / (b : ℚ)

lemma DivBy.zero (p r : ℕ) (hp : p.Prime) : DivBy p r 0 :=
  ⟨0, 1, fun h => hp.not_dvd_one h, by simp⟩

lemma DivBy.intCast (p : ℕ) (hp : p.Prime) (z : ℤ) : DivBy p 0 (z : ℚ) :=
  ⟨z, 1, fun h => hp.not_dvd_one h, by simp⟩

lemma DivBy.mono {p r₁ r₂ : ℕ} {q : ℚ} (hle : r₁ ≤ r₂) (h : DivBy p r₂ q) : DivBy p r₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨(p : ℤ) ^ (r₂ - r₁) * a, b, hb, ?_⟩
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hle]

lemma DivBy.neg {p r : ℕ} {q : ℚ} (h : DivBy p r q) : DivBy p r (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨-a, b, hb, ?_⟩
  push_cast; ring

lemma DivBy.add {p r : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : DivBy p r q₁) (h₂ : DivBy p r q₂) : DivBy p r (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb1 : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₁ (h ▸ dvd_zero p))
  have hb2 : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb₂ (h ▸ dvd_zero p))
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  field_simp [hb1, hb2]
  ring

lemma DivBy.sub {p r : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : DivBy p r q₁) (h₂ : DivBy p r q₂) : DivBy p r (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

lemma DivBy.mul {p r₁ r₂ : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : DivBy p r₁ q₁) (h₂ : DivBy p r₂ q₂) : DivBy p (r₁ + r₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma DivBy.one_add_inv {p : ℕ} {q : ℚ} (hp : p.Prime) (h : DivBy p 1 q) :
    1 + q ≠ 0 ∧ DivBy p 0 (1 + q)⁻¹ := by
  rcases h with ⟨a, b, hb, rfl⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => hb (h ▸ dvd_zero p))
  set m : ℤ := (b : ℤ) + (p : ℤ) * a
  have hpm : ¬ p ∣ m.natAbs := by
    intro hd
    have h1 : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hd
    have h2 : (p : ℤ) ∣ (b : ℤ) := by
      have : (b : ℤ) = m - (p : ℤ) * a := by omega
      rw [this]
      exact dvd_sub h1 (dvd_mul_right _ _)
    exact hb (Int.natCast_dvd_natCast.mp h2)
  have hm0 : m ≠ 0 := fun h0 => hpm (by rw [h0]; simp)
  have h1q : 1 + ((p : ℤ) ^ 1 * a : ℤ) / (b : ℚ) = (m : ℚ) / (b : ℚ) := by
    simp only [m, pow_one]
    push_cast
    field_simp [hb0]
  have hne : 1 + ((p : ℤ) ^ 1 * a : ℤ) / (b : ℚ) ≠ 0 := by
    rw [h1q]
    exact div_ne_zero (Int.cast_ne_zero.mpr hm0) hb0
  refine ⟨hne, ?_⟩
  rw [h1q, inv_div]
  by_cases hmpos : 0 ≤ m
  · refine ⟨b, m.natAbs, hpm, ?_⟩
    have hm_eq : (m.natAbs : ℤ) = m := by omega
    simp [← hm_eq]
  · refine ⟨-(b : ℤ), m.natAbs, hpm, ?_⟩
    have hm_eq : (m.natAbs : ℤ) = -m := by omega
    have hm_q : (m.natAbs : ℚ) = -(m : ℚ) := by exact_mod_cast hm_eq
    simp only [pow_zero, one_mul, Int.cast_neg, Int.cast_natCast, hm_q]
    field_simp [Int.cast_ne_zero.mpr hm0]

lemma DivBy.dvd_den_of_inv {p : ℕ} {q : ℚ} (hp : p.Prime) (hq : q ≠ 0)
    (h : DivBy p 1 q⁻¹) : p ∣ q.den := by
  rcases h with ⟨a, b, hb, hinv⟩
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : q * q⁻¹ = 1 := mul_inv_cancel₀ hq
  rw [← Rat.num_div_den q, hinv] at hmul
  simp only [pow_one] at hmul
  push_cast at hmul
  have hZ : (q.num : ℤ) * ((p : ℤ) * a) = (q.den : ℤ) * (b : ℤ) := by
    have : (q.num : ℚ) * ((p : ℚ) * (a : ℚ)) = (q.den : ℚ) * (b : ℚ) := by
      field_simp [hb0, hd0] at hmul
      linarith
    exact_mod_cast this
  have hpdvd : (p : ℤ) ∣ (q.den : ℤ) * (b : ℤ) := by
    rw [← hZ]; exact ⟨q.num * a, by ring⟩
  have hnat : p ∣ q.den * b := Int.natCast_dvd_natCast.mp (by exact_mod_cast hpdvd)
  exact (hp.dvd_mul.mp hnat).resolve_right hb

lemma DivBy.of_not_dvd_den {p : ℕ} {q : ℚ} (h : ¬ p ∣ q.den) : DivBy p 0 q :=
  ⟨q.num, q.den, h, by simp [Rat.num_div_den]⟩

lemma DivBy.not_dvd_den {p : ℕ} {q : ℚ} (hp : p.Prime) (h : DivBy p 0 q) : ¬ p ∣ q.den := by
  rcases h with ⟨a, b, hb, hq⟩
  intro hd
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [← Rat.num_div_den q] at hq
  simp only [pow_zero, one_mul] at hq
  have hZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    have : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hb0, hd0] at hq
      linarith
    exact_mod_cast this
  have hpdvd : p ∣ q.num.natAbs * b := by
    have h1 : (p : ℤ) ∣ q.num * (b : ℤ) := by
      rw [hZ]; exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) a
    have h2 : p ∣ (q.num * (b : ℤ)).natAbs := Int.natCast_dvd.mp h1
    simpa [Int.natAbs_mul] using h2
  have hpnum : p ∣ q.num.natAbs := (hp.dvd_mul.mp hpdvd).resolve_right hb
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpnum hd
  exact hp.not_dvd_one this

/-- `redQ p q` reduces a `p`-integral rational modulo `p`. -/
def redQ (p : ℕ) (q : ℚ) : ZMod p :=
  (q.num : ZMod p) * ((q.den : ZMod p))⁻¹

lemma redQ_eq_of_divBy {p : ℕ} [Fact p.Prime] {a : ℤ} {b : ℕ} {q : ℚ}
    (hb : ¬ p ∣ b) (hq : q = (a : ℚ) / (b : ℚ)) :
    redQ p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have hp : p.Prime := Fact.out
  have hq0 : DivBy p 0 q := ⟨a, b, hb, by simpa using hq⟩
  have hqd : ¬ p ∣ q.den := hq0.not_dvd_den hp
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
  have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hZ : q.num * (b : ℤ) = a * (q.den : ℤ) := by
    rw [← Rat.num_div_den q] at hq
    have : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
      field_simp [hb0, hd0] at hq
      linarith
    exact_mod_cast this
  have hZb : (b : ZMod p) ≠ 0 := by
    intro h0; exact hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hZd : (q.den : ZMod p) ≠ 0 := by
    intro h0; exact hqd ((ZMod.natCast_eq_zero_iff q.den p).mp h0)
  have hmod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    have := congrArg (Int.cast : ℤ → ZMod p) hZ
    simpa using this
  unfold redQ
  calc
    (q.num : ZMod p) * (q.den : ZMod p)⁻¹
        = ((q.num : ZMod p) * (b : ZMod p)) * (q.den : ZMod p)⁻¹ * (b : ZMod p)⁻¹ := by
          field_simp [hZb, hZd]
    _ = ((a : ZMod p) * (q.den : ZMod p)) * (q.den : ZMod p)⁻¹ * (b : ZMod p)⁻¹ := by
          rw [hmod]
    _ = (a : ZMod p) * (b : ZMod p)⁻¹ := by
          field_simp [hZb, hZd]

lemma redQ_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) : redQ p (z : ℚ) = (z : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h := redQ_eq_of_divBy (p := p) (a := z) (b := 1) (q := (z : ℚ)) hp.not_dvd_one (by simp)
  simpa using h

lemma redQ_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : redQ p (n : ℚ) = (n : ZMod p) := by
  simpa using redQ_intCast p (n : ℤ)

lemma redQ_zero (p : ℕ) [Fact p.Prime] : redQ p 0 = 0 := by
  simpa using redQ_intCast p 0

lemma redQ_neg (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : DivBy p 0 q) :
    redQ p (-q) = -redQ p q := by
  rcases hq with ⟨a, b, hb, h⟩
  simp only [pow_zero, one_mul] at h
  rw [redQ_eq_of_divBy hb h,
    redQ_eq_of_divBy (a := -a) hb (by rw [h]; push_cast; ring)]
  push_cast; ring

lemma redQ_add (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : DivBy p 0 q₁) (h₂ : DivBy p 0 q₂) :
    redQ p (q₁ + q₂) = redQ p q₁ + redQ p q₂ := by
  have hp : p.Prime := Fact.out
  rcases h₁ with ⟨a₁, b₁, hb₁, h1⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, h2⟩
  simp only [pow_zero, one_mul] at h1 h2
  have hb1q : (b₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₁ (h0 ▸ dvd_zero p))
  have hb2q : (b₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb₂ (h0 ▸ dvd_zero p))
  have hb1z : (b₁ : ZMod p) ≠ 0 := fun h0 => hb₁ ((ZMod.natCast_eq_zero_iff b₁ p).mp h0)
  have hb2z : (b₂ : ZMod p) ≠ 0 := fun h0 => hb₂ ((ZMod.natCast_eq_zero_iff b₂ p).mp h0)
  have hsum : q₁ + q₂ = ((a₁ * b₂ + a₂ * b₁ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    rw [h1, h2]; push_cast; field_simp [hb1q, hb2q]
  rw [redQ_eq_of_divBy hb₁ h1, redQ_eq_of_divBy hb₂ h2,
    redQ_eq_of_divBy (fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂) hsum]
  push_cast
  field_simp [hb1z, hb2z]

lemma redQ_sub (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : DivBy p 0 q₁) (h₂ : DivBy p 0 q₂) :
    redQ p (q₁ - q₂) = redQ p q₁ - redQ p q₂ := by
  rw [sub_eq_add_neg, redQ_add p h₁ h₂.neg, redQ_neg p h₂, sub_eq_add_neg]

lemma redQ_mul (p : ℕ) [Fact p.Prime] {q₁ q₂ : ℚ}
    (h₁ : DivBy p 0 q₁) (h₂ : DivBy p 0 q₂) :
    redQ p (q₁ * q₂) = redQ p q₁ * redQ p q₂ := by
  have hp : p.Prime := Fact.out
  rcases h₁ with ⟨a₁, b₁, hb₁, h1⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, h2⟩
  simp only [pow_zero, one_mul] at h1 h2
  have hmul : q₁ * q₂ = ((a₁ * a₂ : ℤ) : ℚ) / ((b₁ * b₂ : ℕ) : ℚ) := by
    rw [h1, h2]; push_cast; ring
  rw [redQ_eq_of_divBy hb₁ h1, redQ_eq_of_divBy hb₂ h2,
    redQ_eq_of_divBy (fun h => (hp.dvd_mul.mp h).elim hb₁ hb₂) hmul]
  push_cast
  ring

lemma redQ_eq_zero_iff {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : DivBy p 0 q) :
    redQ p q = 0 ↔ DivBy p 1 q := by
  rcases hq with ⟨a, b, hb, h⟩
  simp only [pow_zero, one_mul] at h
  have hbz : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  rw [redQ_eq_of_divBy hb h]
  constructor
  · intro h0
    have ha0 : (a : ZMod p) = 0 := (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hbz)
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha0
    refine ⟨k, b, hb, ?_⟩
    rw [h, hk]; simp
  · rintro ⟨a', b', hb', h'⟩
    have h1 : redQ p q = ((p : ℤ) * a' : ZMod p) * ((b' : ZMod p))⁻¹ := by
      apply redQ_eq_of_divBy hb'
      simpa [pow_one] using h'
    rw [redQ_eq_of_divBy hb h] at h1
    rw [h1]
    simp

lemma DivBy.inv_of_redQ_ne_zero {p : ℕ} [Fact p.Prime] {q : ℚ}
    (hq : DivBy p 0 q) (hne : redQ p q ≠ 0) :
    q ≠ 0 ∧ DivBy p 0 q⁻¹ ∧ redQ p q⁻¹ = (redQ p q)⁻¹ := by
  have hq0 : q ≠ 0 := fun h => hne (by rw [h, redQ_zero])
  rcases hq with ⟨a, b, hb, h⟩
  simp only [pow_zero, one_mul] at h
  have hq' : DivBy p 0 q := ⟨a, b, hb, by simpa using h⟩
  rw [redQ_eq_of_divBy hb h] at hne
  have haz : (a : ZMod p) ≠ 0 := fun h0 => hne (by simp [h0])
  have hpa : ¬ p ∣ a.natAbs := fun hd =>
    haz ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mpr (Int.natCast_dvd.mp hd))
  have ha0 : a ≠ 0 := fun h0 => haz (by simp [h0])
  have hqinv : DivBy p 0 q⁻¹ := by
    rw [h, inv_div]
    by_cases hapos : 0 ≤ a
    · refine ⟨b, a.natAbs, hpa, ?_⟩
      have ha_eq : (a.natAbs : ℤ) = a := by omega
      simp [← ha_eq]
    · refine ⟨-(b : ℤ), a.natAbs, hpa, ?_⟩
      have ha_eq : (a.natAbs : ℤ) = -a := by omega
      have ha_q : (a.natAbs : ℚ) = -(a : ℚ) := by exact_mod_cast ha_eq
      simp only [pow_zero, one_mul, Int.cast_neg, Int.cast_natCast, ha_q]
      field_simp [Int.cast_ne_zero.mpr ha0]
  have hred : redQ p q⁻¹ = (redQ p q)⁻¹ := by
    have hmul := redQ_mul p hq' hqinv
    rw [mul_inv_cancel₀ hq0] at hmul
    have h1 : redQ p (1 : ℚ) = 1 := by simpa using redQ_natCast p 1
    rw [h1] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm
  exact ⟨hq0, hqinv, hred⟩

/-- Membership in the `r`-th formal-group filtration subgroup `K_p(r)` of `E(ℚ)`. -/
def InKern (p r : ℕ) (P : E.toAffine.Point) : Prop :=
  P = 0 ∨ ∃ X Y h, P = .some X Y h ∧ Y ≠ 0 ∧ DivBy p r (-X / Y) ∧ DivBy p (3 * r) (-1 / Y)

/-- The formal-group coordinate `t(P) = -X / Y` (`0` at infinity). -/
def tCoord : E.toAffine.Point → ℚ
  | .zero => 0
  | .some X Y _ => -X / Y

lemma kern_from_dvd_den {p : ℕ} (hp : p.Prime) {X Y : ℚ}
    (heq : E.toAffine.Equation X Y) (hden : p ∣ X.den) :
    ∃ r : ℕ, 1 ≤ r ∧ Y ≠ 0 ∧ DivBy p r (-X / Y) ∧ ¬ DivBy p (r + 1) (-X / Y) ∧
      DivBy p (3 * r) (-1 / Y) := by
  have heq' := (E_eq_iff X Y).mp heq
  have hX0 : X ≠ 0 := fun h0 => by rw [h0] at hden; exact hp.not_dvd_one hden
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0] at heq'
    have : X * (X ^ 2 + 206 * X + 49) = 0 := by linear_combination -heq'
    exact (mul_eq_zero.mp this).elim hX0 (E_quad_ne_zero X)
  have hxd : (X.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.den_nz
  have hyd : (Y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Y.den_nz
  have hZ : Y.num ^ 2 * (X.den : ℤ) ^ 3 =
      (Y.den : ℤ) ^ 2 * X.num * (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2) := by
    rw [← Rat.num_div_den X, ← Rat.num_div_den Y] at heq'
    have : (Y.num : ℚ) ^ 2 * (X.den : ℚ) ^ 3 =
        (Y.den : ℚ) ^ 2 * (X.num : ℚ) *
          ((X.num : ℚ) ^ 2 + 206 * (X.num : ℚ) * (X.den : ℚ) + 49 * (X.den : ℚ) ^ 2) := by
      field_simp [hxd, hyd] at heq'
      linarith
    exact_mod_cast this
  have hp_nx : ¬ p ∣ X.num.natAbs := fun h => hp.not_dvd_one (X.reduced ▸ Nat.dvd_gcd h hden)
  have hp_quad : ¬ p ∣ (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2).natAbs := by
    intro hq
    have hqZ : (p : ℤ) ∣ X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2 :=
      Int.natCast_dvd.mpr hq
    have hdZ : (p : ℤ) ∣ (X.den : ℤ) := Int.natCast_dvd_natCast.mpr hden
    have hsqZ : (p : ℤ) ∣ X.num ^ 2 := by
      have : X.num ^ 2 = (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2) -
          (206 * X.num + 49 * X.den) * X.den := by ring
      rw [this]
      exact dvd_sub hqZ (dvd_mul_of_dvd_right hdZ _)
    exact hp_nx (hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natCast_dvd.mp hsqZ))
  have hpy_den : p ∣ Y.den := by
    have h1 : (p : ℤ) ∣ (Y.den : ℤ) ^ 2 * X.num *
        (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2) := by
      rw [← hZ]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hden) (by decide)) _
    have h2 : p ∣ Y.den ^ 2 * X.num.natAbs *
        (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2).natAbs := by
      have := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have h3 : p ∣ Y.den ^ 2 * X.num.natAbs := (hp.dvd_mul.mp h2).resolve_right hp_quad
    have h4 : p ∣ Y.den ^ 2 := (hp.dvd_mul.mp h3).resolve_right hp_nx
    exact hp.dvd_of_dvd_pow h4
  have hp_ny : ¬ p ∣ Y.num.natAbs := fun h => hp.not_dvd_one (Y.reduced ▸ Nat.dvd_gcd h hpy_den)
  set Qnat : ℕ := (X.num ^ 2 + 206 * X.num * X.den + 49 * (X.den : ℤ) ^ 2).natAbs
  have hZnat : Y.num.natAbs ^ 2 * X.den ^ 3 = Y.den ^ 2 * X.num.natAbs * Qnat := by
    have := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow, Qnat] using this
  have hny0 : Y.num.natAbs ≠ 0 := fun h0 => hp_ny (h0 ▸ dvd_zero p)
  have hnx0 : X.num.natAbs ≠ 0 := fun h0 => hp_nx (h0 ▸ dvd_zero p)
  have hQ0 : Qnat ≠ 0 := fun h0 => hp_quad (h0 ▸ dvd_zero p)
  have hval := congrArg (fun n => n.factorization p) hZnat
  rw [Nat.factorization_mul (pow_ne_zero 2 hny0) (pow_ne_zero 3 X.den_nz),
    Nat.factorization_mul (mul_ne_zero (pow_ne_zero 2 Y.den_nz) hnx0) hQ0,
    Nat.factorization_mul (pow_ne_zero 2 Y.den_nz) hnx0] at hval
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hval
  have hv_ny : Y.num.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_ny
  have hv_nx : X.num.natAbs.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_nx
  have hv_Q : Qnat.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hp_quad
  rw [hv_ny, hv_nx, hv_Q] at hval
  set vx := X.den.factorization p
  set vy := Y.den.factorization p
  have hvx_pos : 1 ≤ vx := (hp.dvd_iff_one_le_factorization X.den_nz).mp hden
  have hrel : 3 * vx = 2 * vy := by omega
  set r : ℕ := vy - vx
  have hr_pos : 1 ≤ r := by omega
  have hvx_eq : vx = 2 * r := by omega
  have hvy_eq : vy = 3 * r := by omega
  obtain ⟨dx, hdx_eq⟩ : p ^ (2 * r) ∣ X.den := by
    rw [← hvx_eq]; exact Nat.ordProj_dvd X.den p
  obtain ⟨dy, hdy_eq⟩ : p ^ (3 * r) ∣ Y.den := by
    rw [← hvy_eq]; exact Nat.ordProj_dvd Y.den p
  have hp_dx : ¬ p ∣ dx := by
    intro h
    have hpow : p ^ (2 * r + 1) ∣ X.den := by
      rcases h with ⟨k, rfl⟩; exact ⟨k, by rw [hdx_eq, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization X.den_nz).mp hpow
    omega
  have hp_dy : ¬ p ∣ dy := by
    intro h
    have hpow : p ^ (3 * r + 1) ∣ Y.den := by
      rcases h with ⟨k, rfl⟩; exact ⟨k, by rw [hdy_eq, pow_succ]; ring⟩
    have hle := (hp.pow_dvd_iff_le_factorization Y.den_nz).mp hpow
    omega
  have hdx0 : (dx : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hp_dx (h0 ▸ dvd_zero p))
  have hnyq : (Y.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (fun h0 => hny0 (by simp [h0]))
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht_eq : -X / Y = ((p : ℤ) ^ r * (-X.num * dy) : ℤ) / ((dx : ℚ) * (Y.num : ℚ)) := by
    rw [← Rat.num_div_den X, ← Rat.num_div_den Y, hdx_eq, hdy_eq]
    push_cast
    rw [show 3 * r = 2 * r + r by omega, pow_add]
    field_simp [hpq, hdx0, hnyq]
    ring
  have hw_eq : -1 / Y = ((p : ℤ) ^ (3 * r) * (-(dy : ℤ)) : ℤ) / (Y.num : ℚ) := by
    rw [← Rat.num_div_den Y, hdy_eq]
    push_cast
    field_simp [hnyq]
    ring
  have ht_div : DivBy p r (-X / Y) := by
    by_cases hyn : 0 ≤ Y.num
    · refine ⟨-X.num * dy, dx * Y.num.natAbs, fun h => (hp.dvd_mul.mp h).elim hp_dx hp_ny, ?_⟩
      have hyeq : (Y.num.natAbs : ℚ) = (Y.num : ℚ) := by exact_mod_cast (show (Y.num.natAbs : ℤ) = Y.num by omega)
      rw [ht_eq]; push_cast; rw [hyeq]
    · refine ⟨X.num * dy, dx * Y.num.natAbs, fun h => (hp.dvd_mul.mp h).elim hp_dx hp_ny, ?_⟩
      have hyeq : (Y.num.natAbs : ℚ) = -(Y.num : ℚ) := by exact_mod_cast (show (Y.num.natAbs : ℤ) = -Y.num by omega)
      rw [ht_eq]; push_cast; rw [hyeq]
      field_simp [hdx0, hnyq]
      ring
  have ht_ndiv : ¬ DivBy p (r + 1) (-X / Y) := by
    rintro ⟨a, b, hb, hab⟩
    rw [ht_eq] at hab
    have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h0 => hb (h0 ▸ dvd_zero p))
    have hZ2 : ((p : ℤ) ^ r * (-X.num * dy)) * (b : ℤ) =
        ((p : ℤ) ^ (r + 1) * a) * ((dx : ℤ) * Y.num) := by
      have : (((p : ℤ) ^ r * (-X.num * dy) : ℤ) : ℚ) * (b : ℚ) =
          (((p : ℤ) ^ (r + 1) * a : ℤ) : ℚ) * ((dx : ℚ) * (Y.num : ℚ)) := by
        field_simp [hdx0, hnyq, hbq] at hab
        exact hab
      exact_mod_cast this
    have hcancel : (-X.num * dy) * (b : ℤ) = (p : ℤ) * (a * (dx : ℤ) * Y.num) := by
      have hpr : (p : ℤ) ^ r ≠ 0 := pow_ne_zero r (Int.natCast_ne_zero.mpr hp.ne_zero)
      apply mul_left_cancel₀ hpr
      linear_combination hZ2
    have hpd : p ∣ X.num.natAbs * dy * b := by
      have h1 : (p : ℤ) ∣ (-X.num * dy) * (b : ℤ) := ⟨a * dx * Y.num, hcancel⟩
      have h2 := Int.natCast_dvd.mp h1
      simpa [Int.natAbs_mul] using h2
    rcases hp.dvd_mul.mp hpd with h1 | h2
    · exact (hp.dvd_mul.mp h1).elim hp_nx hp_dy
    · exact hb h2
  have hw_div : DivBy p (3 * r) (-1 / Y) := by
    by_cases hyn : 0 ≤ Y.num
    · refine ⟨-(dy : ℤ), Y.num.natAbs, hp_ny, ?_⟩
      have hyeq : (Y.num.natAbs : ℚ) = (Y.num : ℚ) := by exact_mod_cast (show (Y.num.natAbs : ℤ) = Y.num by omega)
      rw [hw_eq, hyeq]
    · refine ⟨(dy : ℤ), Y.num.natAbs, hp_ny, ?_⟩
      have hyeq : (Y.num.natAbs : ℚ) = -(Y.num : ℚ) := by exact_mod_cast (show (Y.num.natAbs : ℤ) = -Y.num by omega)
      rw [hw_eq, hyeq]; push_cast
      field_simp [hnyq]
  exact ⟨r, hr_pos, hY0, ht_div, ht_ndiv, hw_div⟩

lemma kern_add {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {P₁ P₂ : E.toAffine.Point}
    (h₁ : InKern p r P₁) (h₂ : InKern p r P₂) :
    InKern p r (P₁ + P₂) ∧ DivBy p (3 * r) (tCoord (P₁ + P₂) - (tCoord P₁ + tCoord P₂)) := by
  rcases h₁ with rfl | ⟨X₁, Y₁, hns₁, rfl, hY₁, ht₁, hw₁⟩
  · simp only [zero_add, tCoord, sub_self]
    exact ⟨h₂, DivBy.zero p (3 * r) hp⟩
  rcases h₂ with rfl | ⟨X₂, Y₂, hns₂, rfl, hY₂, ht₂, hw₂⟩
  · simp only [add_zero, tCoord, sub_self]
    exact ⟨Or.inr ⟨X₁, Y₁, hns₁, rfl, hY₁, ht₁, hw₁⟩, DivBy.zero p (3 * r) hp⟩
  by_cases hxy : X₁ = X₂ ∧ Y₁ = E.toAffine.negY X₂ Y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    have hYeq : Y₁ = -Y₂ := by
      simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E] using hxy.2
    have hsum : tCoord (.some X₁ Y₁ hns₁) + tCoord (.some X₂ Y₂ hns₂) = 0 := by
      simp only [tCoord, hxy.1, hYeq]
      field_simp [hY₂]
      ring
    simp only [tCoord, hsum, sub_zero]
    exact ⟨Or.inl rfl, DivBy.zero p (3 * r) hp⟩
  · rw [WeierstrassCurve.Affine.Point.add_some hxy]
    set ℓ : ℚ := E.toAffine.slope X₁ X₂ Y₁ Y₂
    set X₃ : ℚ := E.toAffine.addX X₁ X₂ ℓ
    set Y₃ : ℚ := E.toAffine.addY X₁ X₂ Y₁ ℓ
    set t₁ : ℚ := -X₁ / Y₁
    set w₁ : ℚ := -1 / Y₁
    set t₂ : ℚ := -X₂ / Y₂
    set w₂ : ℚ := -1 / Y₂
    have heq₁ : Y₁ ^ 2 = X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ := (E_eq_iff X₁ Y₁).mp hns₁.1
    have heq₂ : Y₂ ^ 2 = X₂ ^ 3 + 206 * X₂ ^ 2 + 49 * X₂ := (E_eq_iff X₂ Y₂).mp hns₂.1
    have htw₁ : w₁ = t₁ ^ 3 + 206 * t₁ ^ 2 * w₁ + 49 * t₁ * w₁ ^ 2 := by
      simp only [t₁, w₁]; field_simp [hY₁]; linear_combination -heq₁
    have htw₂ : w₂ = t₂ ^ 3 + 206 * t₂ ^ 2 * w₂ + 49 * t₂ * w₂ ^ 2 := by
      simp only [t₂, w₂]; field_simp [hY₂]; linear_combination -heq₂
    set d₁ : ℚ := 1 - 206 * t₂ ^ 2 - 49 * t₂ * (w₁ + w₂)
    have hd₁_pert : DivBy p 1 (-(206 * t₂ ^ 2 + 49 * t₂ * (w₁ + w₂))) := by
      have ht2sq : DivBy p (r + r) (t₂ * t₂) := ht₂.mul hp ht₂
      have h1 : DivBy p (2 * r) (206 * t₂ ^ 2) := by
        simpa [sq, two_mul] using (DivBy.intCast p hp 206).mul hp ht2sq
      have h2 : DivBy p (4 * r) (49 * t₂ * (w₁ + w₂)) := by
        have hw12 : DivBy p (3 * r) (w₁ + w₂) := hw₁.add hp hw₂
        have hmul := ((DivBy.intCast p hp 49).mul hp ht₂).mul hp hw12
        simpa [show 0 + r + 3 * r = 4 * r by omega] using hmul
      exact ((h1.mono (by omega)).add hp (h2.mono (by omega))).neg
    have ⟨hd₁_ne, hd₁_inv⟩ := hd₁_pert.one_add_inv hp
    have hd₁_eq : d₁ = 1 + -(206 * t₂ ^ 2 + 49 * t₂ * (w₁ + w₂)) := by dsimp [d₁]; ring
    rw [← hd₁_eq] at hd₁_ne hd₁_inv
    set num₁ : ℚ := t₂ ^ 2 + t₂ * t₁ + t₁ ^ 2 + 206 * (t₂ + t₁) * w₁ + 49 * w₁ ^ 2
    have hnum₁_div : DivBy p (2 * r) num₁ := by
      have h_t22 : DivBy p (2 * r) (t₂ ^ 2) := by simpa [sq, two_mul] using ht₂.mul hp ht₂
      have h_t21 : DivBy p (2 * r) (t₂ * t₁) := by simpa [two_mul] using ht₂.mul hp ht₁
      have h_t11 : DivBy p (2 * r) (t₁ ^ 2) := by simpa [sq, two_mul] using ht₁.mul hp ht₁
      have h_mid : DivBy p (4 * r) (206 * (t₂ + t₁) * w₁) := by
        have := ((DivBy.intCast p hp 206).mul hp (ht₂.add hp ht₁)).mul hp hw₁
        simpa [show 0 + r + 3 * r = 4 * r by omega] using this
      have h_last : DivBy p (6 * r) (49 * w₁ ^ 2) := by
        have := (DivBy.intCast p hp 49).mul hp (hw₁.mul hp hw₁)
        simpa [sq, show 0 + (3 * r + 3 * r) = 6 * r by omega] using this
      exact (((h_t22.add hp h_t21).add hp h_t11).add hp (h_mid.mono (by omega))).add hp
        (h_last.mono (by omega))
    set lam : ℚ := num₁ / d₁
    have hlam_div : DivBy p (2 * r) lam := by
      simpa [lam, div_eq_mul_inv, add_zero] using hnum₁_div.mul hp hd₁_inv
    set nu : ℚ := w₁ - lam * t₁
    have hnu_div : DivBy p (3 * r) nu := by
      have hlt : DivBy p (3 * r) (lam * t₁) := by
        simpa [show 2 * r + r = 3 * r by omega] using hlam_div.mul hp ht₁
      exact hw₁.sub hp hlt
    have hw₂_lin : w₂ = lam * t₂ + nu := by
      have hdiff : (w₂ - w₁) * d₁ = (t₂ - t₁) * num₁ := by
        dsimp [d₁, num₁]; linear_combination htw₂ - htw₁
      have hsub : w₂ - w₁ = lam * (t₂ - t₁) := by
        dsimp [lam]; field_simp [hd₁_ne]; linarith
      dsimp [nu]; linarith
    have hw₁_lin : w₁ = lam * t₁ + nu := by dsimp [nu]; ring
    have h1lX₁ : 1 - lam * X₁ = -nu * Y₁ := by
      have := hw₁_lin; simp only [t₁, w₁] at this; field_simp [hY₁] at this; linarith
    have h1lX₂ : 1 - lam * X₂ = -nu * Y₂ := by
      have := hw₂_lin; simp only [t₂, w₂] at this; field_simp [hY₂] at this; linarith
    have hnu_ne : nu ≠ 0 := by
      intro h0
      have h1 : 1 - lam * X₁ = 0 := by rw [h1lX₁, h0]; ring
      have h2 : 1 - lam * X₂ = 0 := by rw [h1lX₂, h0]; ring
      have hlam0 : lam ≠ 0 := fun hl => by rw [hl] at h1; norm_num at h1
      have hXeq : X₁ = X₂ := mul_left_cancel₀ hlam0 (by linarith)
      have hYeq : Y₁ = Y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 hXeq
        (fun hy => hxy ⟨hXeq, hy⟩)
      have ht_eq : t₁ = t₂ := by simp [t₁, t₂, hXeq, hYeq]
      have hw_eq : w₁ = w₂ := by simp [w₁, w₂, hYeq]
      have hnud : nu * d₁ = -2 * w₁ := by
        have h1' : nu * d₁ = w₁ * d₁ - num₁ * t₁ := by
          dsimp [nu, lam]; field_simp [hd₁_ne]
        rw [h1']
        dsimp [d₁, num₁]
        rw [← ht_eq, ← hw_eq]
        linear_combination -3 * htw₁
      rw [h0, zero_mul] at hnud
      have hw10 : w₁ ≠ 0 := by simp [w₁, hY₁]
      apply hw10; linarith
    have hℓ_eq : ℓ = lam / nu := by
      by_cases hx : X₁ = X₂
      · have hy : Y₁ ≠ E.toAffine.negY X₂ Y₂ := fun h => hxy ⟨hx, h⟩
        have hYeq : Y₁ = Y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 hx hy
        rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
          WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
        simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E]
        norm_num
        have ht_eq : t₁ = t₂ := by simp [t₁, t₂, hx, hYeq]
        have hw_eq : w₁ = w₂ := by simp [w₁, w₂, hYeq]
        have hnud : nu * d₁ = -2 * w₁ := by
          have h1' : nu * d₁ = w₁ * d₁ - num₁ * t₁ := by
            dsimp [nu, lam]; field_simp [hd₁_ne]
          rw [h1']
          dsimp [d₁, num₁]
          rw [← ht_eq, ← hw_eq]
          linear_combination -3 * htw₁
        have hnum_eq : num₁ = 3 * t₁ ^ 2 + 412 * t₁ * w₁ + 49 * w₁ ^ 2 := by
          dsimp [num₁]; rw [← ht_eq]; ring
        have hnumY : num₁ * Y₁ ^ 2 = 3 * X₁ ^ 2 + 412 * X₁ + 49 := by
          rw [hnum_eq]; simp only [t₁, w₁]; field_simp [hY₁]; ring
        have hnuY : (nu * d₁) * Y₁ ^ 2 = 2 * Y₁ := by
          rw [hnud]; simp only [w₁]; field_simp [hY₁]; ring
        have hden2 : Y₁ - (-Y₁ - 0 * X₁ - 0) = 2 * Y₁ := by ring
        rw [hden2]
        have h2Y : (2 * Y₁ : ℚ) ≠ 0 := by intro h0; apply hY₁; linarith
        dsimp [lam]
        field_simp [h2Y, hnu_ne, hd₁_ne]
        have hgoal : (3 * X₁ ^ 2 + 2 * 206 * X₁ + 49 - 0 * Y₁) * (nu * d₁) = num₁ * (2 * Y₁) := by
          apply mul_right_cancel₀ (pow_ne_zero 2 hY₁)
          linear_combination -(nu * d₁ * Y₁ ^ 2) * hnumY + (num₁ * Y₁ ^ 2) * hnuY
        linear_combination hgoal
      · rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
          WeierstrassCurve.Affine.slope_of_X_ne hx]
        have hxsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hx
        field_simp [hxsub, hnu_ne]
        linear_combination h1lX₂ - h1lX₁
    set c : ℚ := -1 / nu
    have hc₁ : Y₁ = ℓ * X₁ + c := by
      rw [hℓ_eq]; dsimp [c]; field_simp [hnu_ne]; linarith
    have hc₂ : Y₂ = ℓ * X₂ + c := by
      rw [hℓ_eq]; dsimp [c]; field_simp [hnu_ne]; linarith
    have hX₃_def : X₃ = ℓ ^ 2 - 206 - X₁ - X₂ := by
      simp only [X₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, E]; ring
    have hY₃_def : Y₃ = -ℓ * (X₃ - X₁) - Y₁ := by
      simp only [Y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
        WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E]; ring
    have h1lX₃ : 1 - lam * X₃ = nu * Y₃ := by
      rw [hY₃_def, hc₁, hℓ_eq]; dsimp [c]; field_simp [hnu_ne]; ring
    -- Elementary symmetric identities for (X₁, X₂, X₃)
    have he₁ : X₁ + X₂ + X₃ = ℓ ^ 2 - 206 := by linarith [hX₃_def]
    have he₂ : X₁ * X₂ + X₂ * X₃ + X₃ * X₁ = 49 - 2 * ℓ * c := by
      by_cases hx : X₁ = X₂
      · have hslope_eq : ℓ * (2 * Y₁) = 3 * X₁ ^ 2 + 412 * X₁ + 49 := by
          rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
            WeierstrassCurve.Affine.slope_of_Y_ne hx (fun h => hxy ⟨hx, h⟩)]
          simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E]
          have hden : Y₁ - (-Y₁ - 0 * X₁ - 0) = 2 * Y₁ := by ring
          rw [hden]
          have h2Y : (2 * Y₁ : ℚ) ≠ 0 := by intro h0; apply hY₁; linarith
          field_simp [h2Y]; ring
        subst hx
        linear_combination 2 * X₁ * hX₃_def - hslope_eq - 2 * ℓ * hc₁
      · have hdiff : (X₁ - X₂) * (X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + 206 * (X₁ + X₂) + 49 -
            ℓ ^ 2 * (X₁ + X₂) - 2 * ℓ * c) = 0 := by
          have h1 : (ℓ * X₁ + c) ^ 2 = X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ := by rw [← hc₁, heq₁]
          have h2 : (ℓ * X₂ + c) ^ 2 = X₂ ^ 3 + 206 * X₂ ^ 2 + 49 * X₂ := by rw [← hc₂, heq₂]
          linear_combination h2 - h1
        have hfac := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx)
        linear_combination (X₁ + X₂) * hX₃_def - hfac
    have he₃ : X₁ * X₂ * X₃ = c ^ 2 := by
      have h1 : (ℓ * X₁ + c) ^ 2 = X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ := by rw [← hc₁, heq₁]
      linear_combination -h1 - X₁ ^ 2 * he₁ + X₁ * he₂
    have heq₃ : Y₃ ^ 2 = X₃ ^ 3 + 206 * X₃ ^ 2 + 49 * X₃ := by
      have hc₃ : Y₃ = -(ℓ * X₃ + c) := by linear_combination hY₃_def - hc₁
      rw [hc₃]
      linear_combination -X₃ ^ 2 * he₁ + X₃ * he₂ - he₃
    have hY₃_ne : Y₃ ≠ 0 := by
      intro h0
      have hX30 : X₃ = 0 := by
        rw [h0] at heq₃
        have : X₃ * (X₃ ^ 2 + 206 * X₃ + 49) = 0 := by linear_combination -heq₃
        exact (mul_eq_zero.mp this).resolve_right (E_quad_ne_zero X₃)
      rw [hX30, h0] at h1lX₃
      norm_num at h1lX₃
    set d₂ : ℚ := 1 + 206 * lam + 49 * lam ^ 2
    have hd₂_pert : DivBy p 1 (206 * lam + 49 * lam ^ 2) := by
      have h1 : DivBy p (2 * r) (206 * lam) := by
        simpa using (DivBy.intCast p hp 206).mul hp hlam_div
      have h2 : DivBy p (4 * r) (49 * lam ^ 2) := by
        have := (DivBy.intCast p hp 49).mul hp (hlam_div.mul hp hlam_div)
        simpa [sq, show 0 + (2 * r + 2 * r) = 4 * r by omega] using this
      exact (h1.mono (by omega)).add hp (h2.mono (by omega))
    have ⟨hd₂_ne, hd₂_inv⟩ := hd₂_pert.one_add_inv hp
    have hd₂_eq : d₂ = 1 + (206 * lam + 49 * lam ^ 2) := by dsimp [d₂]; ring
    rw [← hd₂_eq] at hd₂_ne hd₂_inv
    have hprod : (1 - lam * X₁) * (1 - lam * X₂) * (1 - lam * X₃) = d₂ := by
      have h1 : (1 - lam * X₁) * (1 - lam * X₂) * (1 - lam * X₃) =
          1 - lam * (X₁ + X₂ + X₃) + lam ^ 2 * (X₁ * X₂ + X₂ * X₃ + X₃ * X₁) -
            lam ^ 3 * (X₁ * X₂ * X₃) := by ring
      rw [h1, he₁, he₂, he₃, hℓ_eq]
      dsimp [c, d₂]
      field_simp [hnu_ne]
      ring
    have hlin : (1 - lam * X₁) * (1 - lam * X₂) * X₃ +
        (1 - lam * X₂) * (1 - lam * X₃) * X₁ +
        (1 - lam * X₃) * (1 - lam * X₁) * X₂ = -(206 + 98 * lam) := by
      have h1 : (1 - lam * X₁) * (1 - lam * X₂) * X₃ +
          (1 - lam * X₂) * (1 - lam * X₃) * X₁ +
          (1 - lam * X₃) * (1 - lam * X₁) * X₂ =
          (X₁ + X₂ + X₃) - 2 * lam * (X₁ * X₂ + X₂ * X₃ + X₃ * X₁) +
            3 * lam ^ 2 * (X₁ * X₂ * X₃) := by ring
      rw [h1, he₁, he₂, he₃, hℓ_eq]
      dsimp [c]
      field_simp [hnu_ne]
      ring
    set t₃ : ℚ := -X₃ / Y₃
    have ht₃_diff : t₃ - (t₁ + t₂) = (206 * nu + 98 * lam * nu) / d₂ := by
      have hYprod : (nu * Y₁) * (nu * Y₂) * (nu * Y₃) = d₂ := by
        rw [← hprod, h1lX₁, h1lX₂, h1lX₃]; ring
      have hnum : (nu * Y₁) * (nu * Y₂) * X₃ - (nu * Y₂) * (nu * Y₃) * X₁ -
          (nu * Y₃) * (nu * Y₁) * X₂ = -(206 + 98 * lam) := by
        rw [← hlin, h1lX₁, h1lX₂, h1lX₃]; ring
      dsimp [t₁, t₂, t₃]
      field_simp [hY₁, hY₂, hY₃_ne, hd₂_ne]
      rw [← hYprod]
      linear_combination -(nu * Y₁ * Y₂ * Y₃) * hnum
    have hdiff_div : DivBy p (3 * r) (t₃ - (t₁ + t₂)) := by
      rw [ht₃_diff, div_eq_mul_inv]
      have h1 : DivBy p (3 * r) (206 * nu) := by
        simpa using (DivBy.intCast p hp 206).mul hp hnu_div
      have h2 : DivBy p (5 * r) (98 * lam * nu) := by
        have := ((DivBy.intCast p hp 98).mul hp hlam_div).mul hp hnu_div
        simpa [show 0 + 2 * r + 3 * r = 5 * r by omega] using this
      have htop : DivBy p (3 * r) (206 * nu + 98 * lam * nu) := h1.add hp (h2.mono (by omega))
      simpa using htop.mul hp hd₂_inv
    have ht₃_div : DivBy p r t₃ := by
      have : t₃ = (t₁ + t₂) + (t₃ - (t₁ + t₂)) := by ring
      rw [this]
      exact (ht₁.add hp ht₂).add hp (hdiff_div.mono (by omega))
    have hw₃_eq : -1 / Y₃ = lam * t₃ - nu := by
      dsimp [t₃]; field_simp [hY₃_ne]; linarith [h1lX₃]
    have hw₃_div : DivBy p (3 * r) (-1 / Y₃) := by
      rw [hw₃_eq]
      have hlt : DivBy p (3 * r) (lam * t₃) := by
        simpa [show 2 * r + r = 3 * r by omega] using hlam_div.mul hp ht₃_div
      exact hlt.sub hp hnu_div
    exact ⟨Or.inr ⟨X₃, Y₃, _, rfl, hY₃_ne, ht₃_div, hw₃_div⟩, hdiff_div⟩

lemma kern_nsmul {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) {P : E.toAffine.Point}
    (hP : InKern p r P) (n : ℕ) :
    InKern p r (n • P) ∧ DivBy p (3 * r) (tCoord (n • P) - (n : ℚ) * tCoord P) := by
  induction n with
  | zero =>
    simp only [zero_nsmul, tCoord, Nat.cast_zero, zero_mul, sub_zero]
    exact ⟨Or.inl rfl, DivBy.zero p (3 * r) hp⟩
  | succ n ih =>
    rw [succ_nsmul]
    obtain ⟨haddK, haddD⟩ := kern_add hp hr ih.1 hP
    refine ⟨haddK, ?_⟩
    have hsplit : tCoord (n • P + P) - ((n + 1 : ℕ) : ℚ) * tCoord P =
        (tCoord (n • P + P) - (tCoord (n • P) + tCoord P)) +
          (tCoord (n • P) - (n : ℚ) * tCoord P) := by
      push_cast; ring
    rw [hsplit]
    exact haddD.add hp ih.2

/-- No nonzero torsion point of `E(ℚ)` can lie in the kernel of reduction mod `p`. -/
lemma torsion_not_dvd_den {p : ℕ} (hp : p.Prime) {X Y : ℚ}
    {hns : E.toAffine.Nonsingular X Y} (htor : IsOfFinAddOrder (Point.some X Y hns)) :
    ¬ p ∣ X.den := by
  intro hden
  obtain ⟨n, hn_pos, hn_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
  have hn_gt1 : 1 < n := by
    by_contra hle
    have : n = 1 := by omega
    rw [this, one_nsmul] at hn_zero
    cases hn_zero
  suffices hprime : ∀ (q : ℕ), q.Prime → ∀ (X' Y' : ℚ) (hns' : E.toAffine.Nonsingular X' Y'),
      p ∣ X'.den → q • (Point.some X' Y' hns') ≠ 0 by
    have hmain : ∀ m : ℕ, 1 < m → ∀ (X' Y' : ℚ) (hns' : E.toAffine.Nonsingular X' Y'),
        p ∣ X'.den → m • (Point.some X' Y' hns') ≠ 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm X' Y' hns' hden' hmz
        obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        rcases hqm with ⟨k, rfl⟩
        by_cases hk1 : k = 1
        · rw [hk1, mul_one] at hmz
          exact hprime q hq X' Y' hns' hden' hmz
        · have hk_gt1 : 1 < k := by
            have : k ≠ 0 := fun h0 => by rw [h0, mul_zero] at hm; omega
            omega
          have hkq : k < q * k := lt_mul_of_one_lt_left (by omega) hq.one_lt
          have hqP_ne : q • Point.some X' Y' hns' ≠ 0 := hprime q hq X' Y' hns' hden'
          obtain ⟨r, hr, hY', ht', _, hw'⟩ := kern_from_dvd_den hp hns'.1 hden'
          have hK := (kern_nsmul hp hr (Or.inr ⟨X', Y', hns', rfl, hY', ht', hw'⟩) q).1
          rcases hK with h0 | ⟨Xq, Yq, hnsq, hqeq, hYq, _, hwq⟩
          · exact hqP_ne h0
          · have hXq_den : p ∣ Xq.den := by
              by_contra hnd
              have hX0 : DivBy p 0 Xq := DivBy.of_not_dvd_den hnd
              have hYsq0 : DivBy p 0 (Yq ^ 2) := by
                have heqQ := (E_eq_iff Xq Yq).mp hnsq.1
                rw [heqQ]
                have h1 : DivBy p 0 (Xq ^ 3) := by
                  simpa [pow_succ, pow_zero] using (hX0.mul hp hX0).mul hp hX0
                have h2 : DivBy p 0 (206 * Xq ^ 2) := by
                  simpa [sq] using (DivBy.intCast p hp 206).mul hp (hX0.mul hp hX0)
                have h3 : DivBy p 0 (49 * Xq) := by
                  simpa using (DivBy.intCast p hp 49).mul hp hX0
                exact (h1.add hp h2).add hp h3
              have hinv2 : DivBy p 1 (Yq ^ 2)⁻¹ := by
                have hmul := hwq.mul hp hwq
                have heq2 : (-1 / Yq) * (-1 / Yq) = (Yq ^ 2)⁻¹ := by field_simp [hYq]
                rw [heq2] at hmul
                exact hmul.mono (by omega)
              exact hYsq0.not_dvd_den hp (hinv2.dvd_den_of_inv hp (pow_ne_zero 2 hYq))
            have hkz : k • Point.some Xq Yq hnsq = 0 := by
              rw [← hqeq, ← mul_nsmul, Nat.mul_comm, hmz]
            exact ih k hkq hk_gt1 Xq Yq hnsq hXq_den hkz
    exact hmain n hn_gt1 X Y hns hden hn_zero
  intro q hq X' Y' hns' hden' hqz
  obtain ⟨r, hr, hY', ht', htnd', hw'⟩ := kern_from_dvd_den hp hns'.1 hden'
  have hdiff := (kern_nsmul hp hr (Or.inr ⟨X', Y', hns', rfl, hY', ht', hw'⟩) q).2
  rw [hqz] at hdiff
  simp only [tCoord, zero_sub] at hdiff
  have hq_div : DivBy p (3 * r) ((q : ℚ) * (-X' / Y')) := by
    simpa using hdiff.neg
  by_cases hqp : q = p
  · subst hqp
    have h1 : DivBy p (r + 2) ((p : ℚ) * (-X' / Y')) := hq_div.mono (by omega)
    rcases h1 with ⟨a, b, hb, hab⟩
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply htnd'
    refine ⟨a, b, hb, ?_⟩
    have hpow : ((p : ℤ) ^ (r + 2) * a : ℤ) = (p : ℤ) * ((p : ℤ) ^ (r + 1) * a) := by
      rw [pow_succ]; ring
    rw [hpow] at hab
    push_cast at hab ⊢
    apply mul_left_cancel₀ hpq
    rw [hab]; ring
  · have h1 : DivBy p (r + 1) ((q : ℚ) * (-X' / Y')) := hq_div.mono (by omega)
    rcases h1 with ⟨a, b, hb, hab⟩
    have hpq_nd : ¬ p ∣ q :=
      fun h => hqp ((hq.eq_one_or_self_of_dvd p h).resolve_left hp.ne_one).symm
    have hqq : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
    apply htnd'
    refine ⟨a, q * b, fun h => (hp.dvd_mul.mp h).elim hpq_nd hb, ?_⟩
    push_cast
    apply mul_left_cancel₀ hqq
    rw [hab]; field_simp [hqq]

lemma torsion_not_dvd_den_Y {p : ℕ} (hp : p.Prime) {X Y : ℚ}
    {hns : E.toAffine.Nonsingular X Y} (htor : IsOfFinAddOrder (Point.some X Y hns)) :
    ¬ p ∣ Y.den := by
  have hX := torsion_not_dvd_den hp htor
  have hX0 : DivBy p 0 X := DivBy.of_not_dvd_den hX
  have hYsq0 : DivBy p 0 (Y ^ 2) := by
    have heqQ := (E_eq_iff X Y).mp hns.1
    rw [heqQ]
    have h1 : DivBy p 0 (X ^ 3) := by
      simpa [pow_succ, pow_zero] using (hX0.mul hp hX0).mul hp hX0
    have h2 : DivBy p 0 (206 * X ^ 2) := by
      simpa [sq] using (DivBy.intCast p hp 206).mul hp (hX0.mul hp hX0)
    have h3 : DivBy p 0 (49 * X) := by
      simpa using (DivBy.intCast p hp 49).mul hp hX0
    exact (h1.add hp h2).add hp h3
  intro hYd
  have hnd : ¬ p ∣ (Y ^ 2).den := hYsq0.not_dvd_den hp
  have h1 : (Y.num : ℤ) ^ 2 * ((Y ^ 2).den : ℤ) = (Y ^ 2).num * (Y.den : ℤ) ^ 2 := by
    have hyd : (Y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Y.den_nz
    have hy2d : ((Y ^ 2).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Y ^ 2).den_nz
    have hq : ((Y.num : ℚ) / (Y.den : ℚ)) ^ 2 = ((Y ^ 2).num : ℚ) / ((Y ^ 2).den : ℚ) := by
      rw [Rat.num_div_den, Rat.num_div_den]
    have : (Y.num : ℚ) ^ 2 * ((Y ^ 2).den : ℚ) = ((Y ^ 2).num : ℚ) * (Y.den : ℚ) ^ 2 := by
      field_simp [hyd, hy2d] at hq; linarith
    exact_mod_cast this
  have hpd : p ∣ Y.num.natAbs ^ 2 * (Y ^ 2).den := by
    have h2 : (p : ℤ) ∣ (Y.num : ℤ) ^ 2 * ((Y ^ 2).den : ℤ) := by
      rw [h1]
      exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hYd) (by decide)) _
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natCast_dvd.mp h2
  have hpyn : p ∣ Y.num.natAbs :=
    hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hpd).resolve_right hnd)
  exact hp.not_dvd_one (Y.reduced ▸ Nat.dvd_gcd hpyn hYd)

/-! ### Part 5: Reduction modulo 13 and 17 and exact torsion subgroup -/

lemma Ep_eq_iff (p : ℕ) (x y : ZMod p) :
    (Ep p).toAffine.Equation x y ↔ y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x := by
  simp only [WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.toAffine, Ep]
  constructor <;> intro h <;> linear_combination h

lemma Ep_13_nonsingular :
    ∀ x y : ZMod 13, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0 := by
  decide

lemma Ep_17_nonsingular :
    ∀ x y : ZMod 17, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0 := by
  decide

lemma Ep_nonsingular_of_check {p : ℕ}
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    {x y : ZMod p} (heq : (Ep p).toAffine.Equation x y) :
    (Ep p).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff]
  refine ⟨heq, ?_⟩
  have h := hchk x y ((Ep_eq_iff p x y).mp heq)
  simp only [WeierstrassCurve.toAffine, Ep]
  rcases h with h1 | h2
  · left; intro h0; apply h1; first | linear_combination h0 | linear_combination -h0
  · right; intro h0; apply h2; first | linear_combination h0 | linear_combination -h0

def ptsFinset (p : ℕ) [NeZero p] : Finset (Option (ZMod p × ZMod p)) :=
  Finset.univ.filter fun o => match o with
    | none => true
    | some (x, y) => decide (y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x)

lemma ptsFinset_13_card : (ptsFinset 13).card = 16 := by decide
lemma ptsFinset_17_card : (ptsFinset 17).card = 12 := by decide

noncomputable def epEquivFinset (p : ℕ) [NeZero p]
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0) :
    (Ep p).toAffine.Point ≃ {o : Option (ZMod p × ZMod p) // o ∈ ptsFinset p} where
  toFun P := match P with
    | .zero => ⟨none, by simp [ptsFinset]⟩
    | .some x y h => ⟨some (x, y), by simp [ptsFinset, (Ep_eq_iff p x y).mp h.1]⟩
  invFun o := match o with
    | ⟨none, _⟩ => .zero
    | ⟨some (x, y), ho⟩ => .some x y (Ep_nonsingular_of_check hchk <| by
        rw [Ep_eq_iff]
        simpa [ptsFinset] using ho)
  left_inv P := by cases P <;> rfl
  right_inv o := by
    rcases o with ⟨_ | ⟨x, y⟩, ho⟩ <;> rfl

lemma Ep_card_nsmul_eq_zero (p card : ℕ) [Fact p.Prime]
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    (hcard : (ptsFinset p).card = card) (Q : (Ep p).toAffine.Point) :
    card • Q = 0 := by
  letI : Fintype (Ep p).toAffine.Point := Fintype.ofEquiv _ (epEquivFinset p hchk).symm
  have hc : Fintype.card (Ep p).toAffine.Point = card := by
    rw [Fintype.card_congr (epEquivFinset p hchk), Fintype.card_coe, hcard]
  rw [← hc]
  exact card_nsmul_eq_zero Q

/-- Reduction of a torsion point of `E(ℚ)` modulo `p` (valid for `p = 13, 17`). -/
noncomputable def redPt (p : ℕ) [Fact p.Prime]
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    (P : E.toAffine.Point) : (Ep p).toAffine.Point :=
  match P with
  | .zero => .zero
  | .some X Y h =>
    if hgood : ¬ p ∣ X.den ∧ ¬ p ∣ Y.den then
      .some (redQ p X) (redQ p Y) (Ep_nonsingular_of_check hchk <| by
        have hp : p.Prime := Fact.out
        have hX0 : DivBy p 0 X := DivBy.of_not_dvd_den hgood.1
        have hY0 : DivBy p 0 Y := DivBy.of_not_dvd_den hgood.2
        rw [Ep_eq_iff]
        have heq := (E_eq_iff X Y).mp h.1
        have hcongr := congrArg (redQ p) heq
        have hY2 : redQ p (Y ^ 2) = (redQ p Y) ^ 2 := by
          simpa [sq] using redQ_mul p hY0 hY0
        have hX2 : DivBy p 0 (X ^ 2) := by simpa [sq] using hX0.mul hp hX0
        have hX3 : DivBy p 0 (X ^ 3) := by simpa [pow_succ, pow_zero] using hX2.mul hp hX0
        have h206 : DivBy p 0 (206 * X ^ 2) := by
          simpa using (DivBy.intCast p hp 206).mul hp hX2
        have h49 : DivBy p 0 (49 * X) := by
          simpa using (DivBy.intCast p hp 49).mul hp hX0
        rw [hY2, redQ_add p (hX3.add hp h206) h49, redQ_add p hX3 h206] at hcongr
        have hrX2 : redQ p (X ^ 2) = (redQ p X) ^ 2 := by simpa [sq] using redQ_mul p hX0 hX0
        have hrX3 : redQ p (X ^ 3) = (redQ p X) ^ 3 := by
          rw [show X ^ 3 = X ^ 2 * X by ring, redQ_mul p hX2 hX0, hrX2]; ring
        have hr206 : redQ p (206 * X ^ 2) = 206 * (redQ p X) ^ 2 := by
          rw [redQ_mul p (DivBy.intCast p hp 206) hX2, hrX2]
          simpa using congrArg (· * (redQ p X) ^ 2) (redQ_intCast p 206)
        have hr49 : redQ p (49 * X) = 49 * redQ p X := by
          rw [redQ_mul p (DivBy.intCast p hp 49) hX0]
          simpa using congrArg (· * redQ p X) (redQ_intCast p 49)
        rw [hrX3, hr206, hr49] at hcongr
        exact hcongr)
    else .zero

lemma redPt_eq_zero_iff {p : ℕ} [Fact p.Prime]
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    {P : E.toAffine.Point} (htor : IsOfFinAddOrder P) :
    redPt p hchk P = 0 ↔ P = 0 := by
  have hp : p.Prime := Fact.out
  cases P with
  | zero => simp [redPt]
  | some X Y h =>
    have hgood : ¬ p ∣ X.den ∧ ¬ p ∣ Y.den :=
      ⟨torsion_not_dvd_den hp htor, torsion_not_dvd_den_Y hp htor⟩
    simp [redPt, hgood]

lemma torsion_add {P Q : E.toAffine.Point}
    (hP : IsOfFinAddOrder P) (hQ : IsOfFinAddOrder Q) :
    IsOfFinAddOrder (P + Q) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP hQ ⊢
  rcases hP with ⟨m, hm, hm0⟩
  rcases hQ with ⟨n, hn, hn0⟩
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [nsmul_add, mul_comm m n, mul_nsmul, hm0, smul_zero, zero_add, mul_comm n m, mul_nsmul, hn0,
    smul_zero]

lemma redPt_add {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    {P₁ P₂ : E.toAffine.Point} (htor₁ : IsOfFinAddOrder P₁) (htor₂ : IsOfFinAddOrder P₂) :
    redPt p hchk (P₁ + P₂) = redPt p hchk P₁ + redPt p hchk P₂ := by
  have hp : p.Prime := Fact.out
  have h2z : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2dvd
    exact hp_odd this
  cases P₁ with
  | zero => simp [redPt]
  | some X₁ Y₁ h₁ =>
    cases P₂ with
    | zero => simp [redPt]
    | some X₂ Y₂ h₂ =>
      have hg₁ : ¬ p ∣ X₁.den ∧ ¬ p ∣ Y₁.den :=
        ⟨torsion_not_dvd_den hp htor₁, torsion_not_dvd_den_Y hp htor₁⟩
      have hg₂ : ¬ p ∣ X₂.den ∧ ¬ p ∣ Y₂.den :=
        ⟨torsion_not_dvd_den hp htor₂, torsion_not_dvd_den_Y hp htor₂⟩
      have hX₁ : DivBy p 0 X₁ := DivBy.of_not_dvd_den hg₁.1
      have hY₁ : DivBy p 0 Y₁ := DivBy.of_not_dvd_den hg₁.2
      have hX₂ : DivBy p 0 X₂ := DivBy.of_not_dvd_den hg₂.1
      have hY₂ : DivBy p 0 Y₂ := DivBy.of_not_dvd_den hg₂.2
      have heq₁ : Y₁ ^ 2 = X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ := (E_eq_iff X₁ Y₁).mp h₁.1
      have heq₂ : Y₂ ^ 2 = X₂ ^ 3 + 206 * X₂ ^ 2 + 49 * X₂ := (E_eq_iff X₂ Y₂).mp h₂.1
      by_cases hxy : X₁ = X₂ ∧ Y₁ = E.toAffine.negY X₂ Y₂
      · have hYeq : Y₁ = -Y₂ := by
          simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E] using hxy.2
        rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
        simp only [redPt, hg₁, hg₂, dite_true]
        symm
        apply WeierstrassCurve.Affine.Point.add_of_Y_eq
        · rw [hxy.1]
        · simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, Ep]
          rw [hYeq, redQ_neg p hY₂]
          ring
      · have htor₃ : IsOfFinAddOrder (Point.some X₁ Y₁ h₁ + Point.some X₂ Y₂ h₂) :=
          torsion_add htor₁ htor₂
        rw [WeierstrassCurve.Affine.Point.add_some hxy] at htor₃ ⊢
        set ℓ := E.toAffine.slope X₁ X₂ Y₁ Y₂
        set X₃ := E.toAffine.addX X₁ X₂ ℓ
        set Y₃ := E.toAffine.addY X₁ X₂ Y₁ ℓ
        have hg₃ : ¬ p ∣ X₃.den ∧ ¬ p ∣ Y₃.den :=
          ⟨torsion_not_dvd_den hp htor₃, torsion_not_dvd_den_Y hp htor₃⟩
        have hX₃_def : X₃ = ℓ ^ 2 - 206 - X₁ - X₂ := by
          simp only [X₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, E]; ring
        have hY₃_def : Y₃ = -ℓ * (X₃ - X₁) - Y₁ := by
          simp only [Y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E]; ring
        have hℓ_no_pole : ¬ (ℓ ≠ 0 ∧ DivBy p 1 ℓ⁻¹) := by
          rintro ⟨hℓ0, hℓinv⟩
          set B := 206 + X₁ + X₂
          have hB0 : DivBy p 0 B := ((DivBy.intCast p hp 206).add hp hX₁).add hp hX₂
          have hpert : DivBy p 1 (-(B * (ℓ⁻¹ * ℓ⁻¹))) := by
            have h2 : DivBy p 2 (B * (ℓ⁻¹ * ℓ⁻¹)) := by
              simpa [show 0 + (1 + 1) = 2 by omega] using hB0.mul hp (hℓinv.mul hp hℓinv)
            exact (h2.mono (by omega)).neg
          have ⟨h1ne, h1inv⟩ := hpert.one_add_inv hp
          have hX3fac : X₃ = ℓ ^ 2 * (1 + -(B * (ℓ⁻¹ * ℓ⁻¹))) := by
            rw [hX₃_def]; dsimp [B]; field_simp [hℓ0]; ring
          have hX3ne : X₃ ≠ 0 := by
            rw [hX3fac]; exact mul_ne_zero (pow_ne_zero 2 hℓ0) h1ne
          have hX3inv : DivBy p 1 X₃⁻¹ := by
            have heqinv : X₃⁻¹ = (ℓ⁻¹ * ℓ⁻¹) * (1 + -(B * (ℓ⁻¹ * ℓ⁻¹)))⁻¹ := by
              rw [hX3fac, mul_inv, inv_pow, sq]
            rw [heqinv]
            have h2 := (hℓinv.mul hp hℓinv).mul hp h1inv
            exact h2.mono (by omega)
          exact hg₃.1 (hX3inv.dvd_den_of_inv hp hX3ne)
        have hno_cancel : ¬ (redQ p X₁ = redQ p X₂ ∧
            redQ p Y₁ = (Ep p).toAffine.negY (redQ p X₂) (redQ p Y₂)) := by
          rintro ⟨hXr, hYr⟩
          have hYr' : redQ p Y₁ = -redQ p Y₂ := by
            simpa [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, Ep] using hYr
          set N : ℚ := X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + 206 * (X₁ + X₂) + 49
          have hN0 : DivBy p 0 N := by
            have a1 := hX₁.mul hp hX₁
            have a2 := hX₁.mul hp hX₂
            have a3 := hX₂.mul hp hX₂
            have a4 := (DivBy.intCast p hp 206).mul hp (hX₁.add hp hX₂)
            have a5 := DivBy.intCast p hp 49
            simpa [N, sq] using (((a1.add hp a2).add hp a3).add hp a4).add hp a5
          have hNred : redQ p N = 3 * (redQ p X₁) ^ 2 + 412 * redQ p X₁ + 49 := by
            have a1 : DivBy p 0 (X₁ ^ 2) := by simpa [sq] using hX₁.mul hp hX₁
            have a2 : DivBy p 0 (X₁ * X₂) := hX₁.mul hp hX₂
            have a3 : DivBy p 0 (X₂ ^ 2) := by simpa [sq] using hX₂.mul hp hX₂
            have a4 : DivBy p 0 (206 * (X₁ + X₂)) :=
              (DivBy.intCast p hp 206).mul hp (hX₁.add hp hX₂)
            have a5 : DivBy p 0 (49 : ℚ) := DivBy.intCast p hp 49
            dsimp only [N]
            rw [redQ_add p (((a1.add hp a2).add hp a3).add hp a4) a5,
              redQ_add p ((a1.add hp a2).add hp a3) a4,
              redQ_add p (a1.add hp a2) a3, redQ_add p a1 a2,
              show redQ p (X₁ ^ 2) = (redQ p X₁) ^ 2 by simpa [sq] using redQ_mul p hX₁ hX₁,
              redQ_mul p hX₁ hX₂,
              show redQ p (X₂ ^ 2) = (redQ p X₂) ^ 2 by simpa [sq] using redQ_mul p hX₂ hX₂,
              redQ_mul p (DivBy.intCast p hp 206) (hX₁.add hp hX₂),
              redQ_add p hX₁ hX₂, redQ_intCast p 206, redQ_intCast p 49, ← hXr]
            ring
          have hYsum_div : DivBy p 1 (Y₁ + Y₂) := by
            rw [← redQ_eq_zero_iff (hY₁.add hp hY₂), redQ_add p hY₁ hY₂, hYr']; ring
          have hXdiff_div : DivBy p 1 (X₁ - X₂) := by
            rw [← redQ_eq_zero_iff (hX₁.sub hp hX₂), redQ_sub p hX₁ hX₂, hXr, sub_self]
          have hEqR : (redQ p Y₁) ^ 2 = (redQ p X₁) ^ 3 + 206 * (redQ p X₁) ^ 2 + 49 * redQ p X₁ := by
            have hX2 := hX₁.mul hp hX₁
            have hX3 := hX2.mul hp hX₁
            have h206 := (DivBy.intCast p hp 206).mul hp hX2
            have h49 := (DivBy.intCast p hp 49).mul hp hX₁
            have hc := congrArg (redQ p) heq₁
            rw [show redQ p (Y₁ ^ 2) = (redQ p Y₁) ^ 2 by simpa [sq] using redQ_mul p hY₁ hY₁,
              show X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ = (X₁ * X₁ * X₁ + 206 * (X₁ * X₁)) + 49 * X₁ by ring,
              redQ_add p (hX3.add hp h206) h49, redQ_add p hX3 h206,
              redQ_mul p hX2 hX₁, redQ_mul p hX₁ hX₁,
              redQ_mul p (DivBy.intCast p hp 206) hX2, redQ_mul p hX₁ hX₁,
              redQ_mul p (DivBy.intCast p hp 49) hX₁, redQ_intCast p 206, redQ_intCast p 49] at hc
            linear_combination hc
          by_cases hY0r : redQ p Y₁ = 0
          · have hNne : redQ p N ≠ 0 := by
              rw [hNred]
              rcases hchk (redQ p X₁) (redQ p Y₁) hEqR with h1 | h2
              · exact h1
              · exact False.elim (h2 (by rw [hY0r, mul_zero]))
            obtain ⟨hNneQ, hNinv, _⟩ := hN0.inv_of_redQ_ne_zero hNne
            have hYs_ne : Y₁ + Y₂ ≠ 0 := by
              intro h0
              have hYsq : Y₁ ^ 2 = Y₂ ^ 2 := by linear_combination (Y₁ - Y₂) * h0
              have hfac : (X₁ - X₂) * N = 0 := by dsimp [N]; linear_combination heq₂ - heq₁ + hYsq
              have hXeq : X₁ = X₂ := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hNneQ)
              apply hxy
              refine ⟨hXeq, ?_⟩
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E]; linarith
            have hℓ_form : ℓ = N / (Y₁ + Y₂) := by
              by_cases hx : X₁ = X₂
              · have hy : Y₁ ≠ E.toAffine.negY X₂ Y₂ := fun h => hxy ⟨hx, h⟩
                have hYeq : Y₁ = Y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
                rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
                  WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
                simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E, N, hx, hYeq]
                have hden : Y₂ - (-Y₂ - 0 * X₂ - 0) = Y₂ + Y₂ := by ring
                rw [hden]; ring
              · rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
                  WeierstrassCurve.Affine.slope_of_X_ne hx]
                have hxsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hx
                field_simp [hxsub, hYs_ne]
                dsimp [N]; linear_combination heq₁ - heq₂
            apply hℓ_no_pole
            refine ⟨by rw [hℓ_form]; exact div_ne_zero hNneQ hYs_ne, ?_⟩
            rw [hℓ_form, inv_div, div_eq_mul_inv]
            simpa using hYsum_div.mul hp hNinv
          · have hxne : X₁ ≠ X₂ := by
              intro hx
              have hYeq : Y₁ = Y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx
                (fun h => hxy ⟨hx, h⟩)
              rw [hYeq] at hYr'
              have : 2 * redQ p Y₂ = 0 := by linear_combination hYr'
              have : redQ p Y₂ = 0 := (mul_eq_zero.mp this).resolve_left h2z
              rw [hYeq] at hY0r; exact hY0r this
            have hYd_ne : redQ p (Y₁ - Y₂) ≠ 0 := by
              rw [redQ_sub p hY₁ hY₂, hYr']
              intro h0
              have : 2 * redQ p Y₂ = 0 := by linear_combination -h0
              have : redQ p Y₂ = 0 := (mul_eq_zero.mp this).resolve_left h2z
              rw [this, neg_zero] at hYr'
              exact hY0r hYr'
            obtain ⟨hYsub_ne, hYsub_inv, _⟩ := (hY₁.sub hp hY₂).inv_of_redQ_ne_zero hYd_ne
            have hℓ_form : ℓ = (Y₁ - Y₂) / (X₁ - X₂) :=
              WeierstrassCurve.Affine.slope_of_X_ne hxne
            apply hℓ_no_pole
            refine ⟨by rw [hℓ_form]; exact div_ne_zero hYsub_ne (sub_ne_zero.mpr hxne), ?_⟩
            rw [hℓ_form, inv_div, div_eq_mul_inv]
            simpa using hXdiff_div.mul hp hYsub_inv
        simp only [redPt, hg₁, hg₂, hg₃, dite_true]
        rw [WeierstrassCurve.Affine.Point.add_some hno_cancel]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        have hℓ_good : DivBy p 0 ℓ ∧
            redQ p ℓ = (Ep p).toAffine.slope (redQ p X₁) (redQ p X₂) (redQ p Y₁) (redQ p Y₂) := by
          by_cases hXr : redQ p X₁ = redQ p X₂
          · have hYr : redQ p Y₁ ≠ (Ep p).toAffine.negY (redQ p X₂) (redQ p Y₂) :=
              fun h => hno_cancel ⟨hXr, h⟩
            have hYsum_ne : redQ p (Y₁ + Y₂) ≠ 0 := by
              rw [redQ_add p hY₁ hY₂]
              intro h0
              apply hYr
              simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, Ep]
              linear_combination h0
            obtain ⟨hYs_ne, hYs_inv, hYs_red⟩ := (hY₁.add hp hY₂).inv_of_redQ_ne_zero hYsum_ne
            set N : ℚ := X₁ ^ 2 + X₁ * X₂ + X₂ ^ 2 + 206 * (X₁ + X₂) + 49
            have hN0 : DivBy p 0 N := by
              have a1 := hX₁.mul hp hX₁
              have a2 := hX₁.mul hp hX₂
              have a3 := hX₂.mul hp hX₂
              have a4 := (DivBy.intCast p hp 206).mul hp (hX₁.add hp hX₂)
              have a5 := DivBy.intCast p hp 49
              simpa [N, sq] using (((a1.add hp a2).add hp a3).add hp a4).add hp a5
            have hℓ_form : ℓ = N * (Y₁ + Y₂)⁻¹ := by
              rw [← div_eq_mul_inv]
              by_cases hx : X₁ = X₂
              · have hy : Y₁ ≠ E.toAffine.negY X₂ Y₂ := fun h => hxy ⟨hx, h⟩
                have hYeq : Y₁ = Y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
                rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
                  WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
                simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E, N, hx, hYeq]
                have hden : Y₂ - (-Y₂ - 0 * X₂ - 0) = Y₂ + Y₂ := by ring
                rw [hden]; ring
              · rw [show ℓ = E.toAffine.slope X₁ X₂ Y₁ Y₂ from rfl,
                  WeierstrassCurve.Affine.slope_of_X_ne hx]
                have hxsub : X₁ - X₂ ≠ 0 := sub_ne_zero.mpr hx
                field_simp [hxsub, hYs_ne]
                dsimp [N]; linear_combination heq₁ - heq₂
            have hℓ0 : DivBy p 0 ℓ := by rw [hℓ_form]; exact hN0.mul hp hYs_inv
            refine ⟨hℓ0, ?_⟩
            rw [WeierstrassCurve.Affine.slope_of_Y_ne hXr hYr]
            have hYeq_r : redQ p Y₁ = redQ p Y₂ := by
              have he1 : (Ep p).toAffine.Equation (redQ p X₁) (redQ p Y₁) := by
                have hX2 := hX₁.mul hp hX₁; have hX3 := hX2.mul hp hX₁
                have h206 := (DivBy.intCast p hp 206).mul hp hX2
                have h49 := (DivBy.intCast p hp 49).mul hp hX₁
                rw [Ep_eq_iff]
                have hc := congrArg (redQ p) heq₁
                rw [show redQ p (Y₁ ^ 2) = (redQ p Y₁) ^ 2 by simpa [sq] using redQ_mul p hY₁ hY₁,
                  show X₁ ^ 3 + 206 * X₁ ^ 2 + 49 * X₁ =
                    (X₁ * X₁ * X₁ + 206 * (X₁ * X₁)) + 49 * X₁ by ring,
                  redQ_add p (hX3.add hp h206) h49, redQ_add p hX3 h206,
                  redQ_mul p hX2 hX₁, redQ_mul p hX₁ hX₁,
                  redQ_mul p (DivBy.intCast p hp 206) hX2, redQ_mul p hX₁ hX₁,
                  redQ_mul p (DivBy.intCast p hp 49) hX₁, redQ_intCast p 206, redQ_intCast p 49] at hc
                linear_combination hc
              have he2 : (Ep p).toAffine.Equation (redQ p X₂) (redQ p Y₂) := by
                have hX2 := hX₂.mul hp hX₂; have hX3 := hX2.mul hp hX₂
                have h206 := (DivBy.intCast p hp 206).mul hp hX2
                have h49 := (DivBy.intCast p hp 49).mul hp hX₂
                rw [Ep_eq_iff]
                have hc := congrArg (redQ p) heq₂
                rw [show redQ p (Y₂ ^ 2) = (redQ p Y₂) ^ 2 by simpa [sq] using redQ_mul p hY₂ hY₂,
                  show X₂ ^ 3 + 206 * X₂ ^ 2 + 49 * X₂ =
                    (X₂ * X₂ * X₂ + 206 * (X₂ * X₂)) + 49 * X₂ by ring,
                  redQ_add p (hX3.add hp h206) h49, redQ_add p hX3 h206,
                  redQ_mul p hX2 hX₂, redQ_mul p hX₂ hX₂,
                  redQ_mul p (DivBy.intCast p hp 206) hX₂, redQ_mul p hX₂ hX₂,
                  redQ_mul p (DivBy.intCast p hp 49) hX₂, redQ_intCast p 206, redQ_intCast p 49] at hc
                linear_combination hc
              exact WeierstrassCurve.Affine.Y_eq_of_Y_ne he1 he2 hXr hYr
            rw [hℓ_form, redQ_mul p hN0 hYs_inv, hYs_red, redQ_add p hY₁ hY₂]
            have hNred : redQ p N = 3 * (redQ p X₁) ^ 2 + 412 * redQ p X₁ + 49 := by
              have a1 : DivBy p 0 (X₁ ^ 2) := by simpa [sq] using hX₁.mul hp hX₁
              have a2 : DivBy p 0 (X₁ * X₂) := hX₁.mul hp hX₂
              have a3 : DivBy p 0 (X₂ ^ 2) := by simpa [sq] using hX₂.mul hp hX₂
              have a4 : DivBy p 0 (206 * (X₁ + X₂)) :=
                (DivBy.intCast p hp 206).mul hp (hX₁.add hp hX₂)
              have a5 : DivBy p 0 (49 : ℚ) := DivBy.intCast p hp 49
              dsimp only [N]
              rw [redQ_add p (((a1.add hp a2).add hp a3).add hp a4) a5,
                redQ_add p ((a1.add hp a2).add hp a3) a4,
                redQ_add p (a1.add hp a2) a3, redQ_add p a1 a2,
                show redQ p (X₁ ^ 2) = (redQ p X₁) ^ 2 by simpa [sq] using redQ_mul p hX₁ hX₁,
                redQ_mul p hX₁ hX₂,
                show redQ p (X₂ ^ 2) = (redQ p X₂) ^ 2 by simpa [sq] using redQ_mul p hX₂ hX₂,
                redQ_mul p (DivBy.intCast p hp 206) (hX₁.add hp hX₂),
                redQ_add p hX₁ hX₂, redQ_intCast p 206, redQ_intCast p 49, ← hXr]
              ring
            rw [hNred, ← hYeq_r]
            simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, Ep]
            rw [div_eq_mul_inv]
            congr 1 <;> ring
          · have hxne : X₁ ≠ X₂ := fun h => hXr (by rw [h])
            have hXsub_r : redQ p (X₁ - X₂) ≠ 0 := by
              rw [redQ_sub p hX₁ hX₂]; exact sub_ne_zero.mpr hXr
            obtain ⟨_, hXsub_inv, hXsub_red⟩ := (hX₁.sub hp hX₂).inv_of_redQ_ne_zero hXsub_r
            have hℓ_form : ℓ = (Y₁ - Y₂) * (X₁ - X₂)⁻¹ := by
              rw [← div_eq_mul_inv]; exact WeierstrassCurve.Affine.slope_of_X_ne hxne
            refine ⟨by rw [hℓ_form]; exact (hY₁.sub hp hY₂).mul hp hXsub_inv, ?_⟩
            rw [WeierstrassCurve.Affine.slope_of_X_ne hXr, hℓ_form,
              redQ_mul p (hY₁.sub hp hY₂) hXsub_inv, hXsub_red,
              redQ_sub p hY₁ hY₂, redQ_sub p hX₁ hX₂, div_eq_mul_inv]
        obtain ⟨hℓ0, hℓred⟩ := hℓ_good
        have hX3red : redQ p X₃ = (Ep p).toAffine.addX (redQ p X₁) (redQ p X₂) (redQ p ℓ) := by
          have hℓ2 : DivBy p 0 (ℓ ^ 2) := by simpa [sq] using hℓ0.mul hp hℓ0
          rw [hX₃_def,
            redQ_sub p ((hℓ2.sub hp (DivBy.intCast p hp 206)).sub hp hX₁) hX₂,
            redQ_sub p (hℓ2.sub hp (DivBy.intCast p hp 206)) hX₁,
            redQ_sub p hℓ2 (DivBy.intCast p hp 206),
            show redQ p (ℓ ^ 2) = (redQ p ℓ) ^ 2 by simpa [sq] using redQ_mul p hℓ0 hℓ0,
            redQ_intCast p 206]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine, Ep]
          ring
        have hX30 : DivBy p 0 X₃ := DivBy.of_not_dvd_den hg₃.1
        have hY3red : redQ p Y₃ =
            (Ep p).toAffine.addY (redQ p X₁) (redQ p X₂) (redQ p Y₁) (redQ p ℓ) := by
          rw [hY₃_def, redQ_sub p (hℓ0.neg.mul hp (hX30.sub hp hX₁)) hY₁,
            redQ_mul p hℓ0.neg (hX30.sub hp hX₁), redQ_neg p hℓ0, redQ_sub p hX30 hX₁, hX3red]
          simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
            WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.addX, WeierstrassCurve.toAffine,
            Ep]
          ring
        exact ⟨by rw [hX3red, hℓred], by rw [hY3red, hℓred]⟩

lemma redPt_nsmul {p : ℕ} [Fact p.Prime] (hp_odd : p ≠ 2)
    (hchk : ∀ x y : ZMod p, y ^ 2 = x ^ 3 + 206 * x ^ 2 + 49 * x →
      3 * x ^ 2 + 412 * x + 49 ≠ 0 ∨ 2 * y ≠ 0)
    {P : E.toAffine.Point} (htor : IsOfFinAddOrder P) (n : ℕ) :
    IsOfFinAddOrder (n • P) ∧ redPt p hchk (n • P) = n • redPt p hchk P := by
  induction n with
  | zero =>
    refine ⟨isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨1, one_pos, by simp⟩, by simp [redPt]⟩
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact ⟨torsion_add ih.1 htor, by rw [redPt_add hp_odd hchk ih.1 htor, ih.2]⟩

lemma E_torsion_four_nsmul {P : E.toAffine.Point} (htor : IsOfFinAddOrder P) :
    4 • P = 0 := by
  haveI : Fact (Nat.Prime 13) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h16 : 16 • P = 0 := by
    have ⟨ht16, hr16⟩ := redPt_nsmul (p := 13) (by decide) Ep_13_nonsingular htor 16
    rw [← redPt_eq_zero_iff Ep_13_nonsingular ht16, hr16]
    exact Ep_card_nsmul_eq_zero 13 16 Ep_13_nonsingular ptsFinset_13_card _
  have h12 : 12 • P = 0 := by
    have ⟨ht12, hr12⟩ := redPt_nsmul (p := 17) (by decide) Ep_17_nonsingular htor 12
    rw [← redPt_eq_zero_iff Ep_17_nonsingular ht12, hr12]
    exact Ep_card_nsmul_eq_zero 17 12 Ep_17_nonsingular ptsFinset_17_card _
  have hsum : 4 • P + 12 • P = 16 • P := by rw [← add_nsmul]
  rw [h12, h16, add_zero] at hsum
  exact hsum

lemma rat_sq_ne_nat {q : ℚ} {n k : ℕ} (hlo : k ^ 2 < n) (hhi : n < (k + 1) ^ 2) :
    q ^ 2 ≠ (n : ℚ) := by
  intro hsq
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hZ : (q.num : ℤ) ^ 2 = (n : ℤ) * (q.den : ℤ) ^ 2 := by
    rw [← Rat.num_div_den q] at hsq
    have : (q.num : ℚ) ^ 2 = (n : ℚ) * (q.den : ℚ) ^ 2 := by
      field_simp [hd] at hsq; linarith
    exact_mod_cast this
  have hnat : q.num.natAbs ^ 2 = n * q.den ^ 2 := by
    have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((n * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [Int.natAbs_sq]; exact hZ
    exact Int.ofNat.inj this
  have hdpos : 0 < q.den ^ 2 := pow_pos q.den_pos 2
  have h1 : k ^ 2 * q.den ^ 2 < q.num.natAbs ^ 2 := by rw [hnat]; nlinarith
  have h2 : q.num.natAbs ^ 2 < (k + 1) ^ 2 * q.den ^ 2 := by rw [hnat]; nlinarith
  have h3 : k * q.den < q.num.natAbs := by nlinarith
  have h4 : q.num.natAbs < (k + 1) * q.den := by nlinarith
  nlinarith

lemma E_two_torsion {P : E.toAffine.Point} (h2 : 2 • P = 0) : P = 0 ∨ P = P₀ := by
  cases P with
  | zero => exact Or.inl rfl
  | some X Y h =>
    right
    rw [two_nsmul, add_eq_zero_iff_eq_neg, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq] at h2
    have hY0 : Y = 0 := by
      have hneg := h2.2
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E] at hneg
      linarith
    have heq := (E_eq_iff X Y).mp h.1
    rw [hY0] at heq
    have hX0 : X = 0 := by
      have : X * (X ^ 2 + 206 * X + 49) = 0 := by linear_combination -heq
      exact (mul_eq_zero.mp this).resolve_right (E_quad_ne_zero X)
    simp only [P₀, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hX0, hY0⟩

lemma E_no_four_torsion (P : E.toAffine.Point) : 2 • P ≠ P₀ := by
  intro h2
  cases P with
  | zero =>
    simp only [smul_zero] at h2
    dsimp [P₀] at h2
    cases h2
  | some X Y h =>
    have hY_ne : Y ≠ 0 := by
      intro hY0
      have h20 : 2 • Point.some X Y h = 0 := by
        rw [two_nsmul]
        exact WeierstrassCurve.Affine.Point.add_of_Y_eq rfl (by
          simp [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E, hY0])
      rw [h20] at h2
      dsimp [P₀] at h2
      cases h2
    have hxy : ¬ (X = X ∧ Y = E.toAffine.negY X Y) := by
      rintro ⟨_, hneg⟩
      simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.toAffine, E] at hneg
      apply hY_ne; linarith
    rw [two_nsmul, WeierstrassCurve.Affine.Point.add_some hxy] at h2
    simp only [P₀, WeierstrassCurve.Affine.Point.some.injEq] at h2
    have hX2 := h2.1
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl (fun hy => hxy ⟨rfl, hy⟩)] at hX2
    simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.toAffine, E] at hX2
    have heq := (E_eq_iff X Y).mp h.1
    have hden : Y - (-Y - 0 * X - 0) = 2 * Y := by ring
    rw [hden] at hX2
    have h2Y : (2 * Y : ℚ) ≠ 0 := by intro h0; apply hY_ne; linarith
    have hX2' : (3 * X ^ 2 + 412 * X + 49) ^ 2 = 4 * (2 * X + 206) * Y ^ 2 := by
      field_simp [h2Y] at hX2
      linarith
    have hX49 : (X ^ 2 - 49) ^ 2 = 0 := by
      linear_combination hX2' - 4 * (2 * X + 206) * heq
    have hXsq : X ^ 2 = 49 := by
      have := sq_eq_zero_iff.mp hX49
      linarith
    have hXpm : X = 7 ∨ X = -7 := by
      have : (X - 7) * (X + 7) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linarith
    rcases hXpm with rfl | rfl
    · have : Y ^ 2 = (10780 : ℕ) := by norm_num at heq ⊢; linarith
      exact rat_sq_ne_nat (k := 103) (by decide) (by decide) this
    · have : Y ^ 2 = (9408 : ℕ) := by norm_num at heq ⊢; linarith
      exact rat_sq_ne_nat (k := 96) (by decide) (by decide) this

lemma E_torsion_classify {P : E.toAffine.Point} (htor : IsOfFinAddOrder P) :
    P = 0 ∨ P = P₀ := by
  have h4 := E_torsion_four_nsmul htor
  have h22 : 2 • (2 • P) = 0 := by rw [← mul_nsmul]; exact h4
  rcases E_two_torsion h22 with h20 | h2P0
  · exact E_two_torsion h20
  · exact False.elim (E_no_four_torsion P h2P0)

lemma torsion_classify {P : WQ.toAffine.Point} (hP : P ∈ torsionPoints W) :
    P = 0 ∨ P = tPt := by
  have htorE : IsOfFinAddOrder (toE P) := by
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at hP ⊢
    rcases hP with ⟨n, hn, h0⟩
    exact ⟨n, hn, by rw [← map_nsmul, h0, map_zero]⟩
  rcases E_torsion_classify htorE with h0 | hP0
  · left; exact toE.injective (by rw [h0, map_zero])
  · right; exact toE.injective (by rw [hP0, toE_tPt])

end OMA.P_mo_363689_c2

open OMA.P_mo_363689_c2

theorem OMA.solution : type_of% @OMA.S_mo_363689_c2.main := by
  refine ⟨W, W_Δ_ne_zero, W_Δ_no_pow12, integralPoints_nonempty, ?_, ?_⟩
  · exact ⟨tPt, ⟨tPt_torsion, fun P hP => tPt_add_integral hP⟩, tPt_ne_zero⟩
  · ext P
    constructor
    · exact fun h => h.1
    · intro hP
      refine ⟨hP, fun Q hQ => ?_⟩
      rcases torsion_classify hP with rfl | rfl
      · simpa using hQ
      · exact tPt_add_integral hQ
