import Risch

/-!
# P11-iff on a real `unknown`: `∫ e^{b₀}` over `ℚ(x)(eˣ)(e^{x²})(e^{b₀})`

`b₀ = x/2 − eˣ/((1 − 2x)·e^{x²})`, `ψ = e^{b₀}`. **The shipped heuristic's run (`rischV`, `risch`
until ADR 0007's switch) answers `unknown`** citing one question (checked by evaluation, `#guard`;
~4 min interpreted): at `j = 1` (`ℚ(x)(eˣ)`, the step
`e^{x²}`), the degree bound's `α = −1/2`, bound `0`: is `−1/2 = m·D(x²) + Dz/z` for some `m ∈ ℤ`,
`z ∈ ℚ(x)(eˣ)*`? It is p.253's "failed" exit (`η = 2x`, `α` below the exp top).

**The cited question settled (machine-checked): no** (`cited_unsolvable`: `polyLogDeriv_exp`
writes `Dz/z = q + Dc/c`, `c ∈ ℚ(x)`, and the polynomial part at `ℚ(x)` forces `q = −1/2`).
The tower is regular (`isRegular_T4`: `D b₀` has a simple pole at `e^{x²} = 0`, which no `Dv/(n v)`
has). Hence **`∫ e^{b₀}` is not elementary** in any realization, new constants allowed
(`int_not_elementary`, via `risch_unknown_sound`), and, consistently with `risch_unknown_iff`, the
run with the true oracle does not answer `int` (`trueOracle_run_not_int`). The cited question
carries its RDE and is in the local corollary's scope: `∫ e^{b₀}` is elementary iff the question
is `Good`, and both are false (`local_iff_consistent`).

**Since ADR 0007's D3-branch change, `risch` answers `notElementary` here** (`#guard` below): B1
decides `qT4` by root extraction (no `z` with `z² = c·e^{−x}`; R2 `noRoot_no`, R1 proved). That is
a recorded `unknown → notElementary` change (rule 14), consistent with `int_not_elementary`. The
P11-iff consistency theorems therefore read `rischV`, the run that still answers `unknown`; on
`risch` their hypothesis would now be false and they would hold vacuously.
-/

open Risch Risch.Exp Risch.Run
open scoped Differential

namespace CitedTest
def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def X : Lvl 1 := Lvl.up x

/-- The base step: `a − 2m·x` (`a ∈ ℚ`) is a logarithmic derivative in `ℚ(x)` only if `a = 0`. -/
theorem base_step (a : ℚ) (m : ℤ) (c : Lvl 0) (hc : c ≠ 0)
    (h : ((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x) = T0.D c / c) : a = 0 := by
  letI : Differential ℚ := ⟨0⟩
  have hofP : ofP (CompPoly.CPolynomial.C a - CompPoly.CPolynomial.C (2 * (m : ℚ)) *
      CompPoly.CPolynomial.X ^ 1) = ofL0 (((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x)) := by
    rw [OracleSpec.ofP_sub', ofP_mul'', OracleSpec.ofP_C', OracleSpec.ofP_C', ofP_X_pow, pow_one]
    have e1 : (Frac.C a : Frac ℚ) = ofL0 ((a : ℚ) : Lvl 0) := (map_ratCast Frac.C a)
    have e2 : (Frac.C (2 * (m : ℚ)) : Frac ℚ) = ofL0 (2 * (m : Lvl 0)) := by
      rw [map_mul, map_ofNat, map_intCast]; rfl
    rw [e1, e2]
    change ((((a : ℚ) : Lvl 0) - 2 * (m : Lvl 0) * x : Lvl 0)) = _
    show _ = (((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x) : Lvl 0)
    ring
  have hl : letI : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C 1)⟩
      ofP (CompPoly.CPolynomial.C a - CompPoly.CPolynomial.C (2 * (m : ℚ)) *
        CompPoly.CPolynomial.X ^ 1) = (ofL0 c)′ / ofL0 c := by
    rw [hofP]; unfold ofL0; rw [h]; rfl
  obtain ⟨c₁, hc₁, hrc⟩ := OracleSpec.polyLogDeriv_prim (1 : ℚ) (w := ofL0 c) hc hl
  have h0 : (c₁′ : ℚ) = 0 := rfl
  rw [h0, zero_div] at hrc
  have := congrArg (fun p => (CompPoly.CPolynomial.toPoly p).coeff 0) hrc
  simp only [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
    CompPoly.CPolynomial.X_toPoly, Polynomial.coeff_sub, Polynomial.coeff_C_zero, pow_one,
    Polynomial.coeff_C_mul_X, map_zero, Polynomial.coeff_zero] at this
  simpa using this

/-- **The cited question is unsolvable**: `−1/2 ≠ m·D(x²) + Dz/z` in `ℚ(x)(eˣ)`. -/
theorem cited_unsolvable :
    letI : Differential (Lvl 1) := ⟨T1.D⟩
    ¬ IsExpLogDerivElt (T1.D (X ^ 2)) (-1 / 2 : Lvl 1) := by
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨m, z, hz, hα⟩
  have hα' : (-1 / 2 : Lvl 1) = (m : Lvl 1) * T1.D (X ^ 2) + T1.D z / z := hα
  have hDx : T0.D x = 1 := Tower.D_base_x
  have hη : T1.D (X ^ 2) = Lvl.up (2 * x) := by
    show (T0.snoc (.exp x)).D (Lvl.up x ^ 2) = _
    rw [← map_pow, Tower.D_up]
    have h2 : T0.D (x ^ 2) = 2 * x := by
      rw [pow_two, Derivation.leibniz, hDx]; simp only [smul_eq_mul]; ring
    rw [h2]
  set c₀ : Lvl 0 := ((-1 / 2 : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x) with hc₀
  have hup : (Lvl.up c₀ : Lvl 1) = T1.D z / z := by
    rw [hc₀, map_sub, map_mul, map_intCast, ← hη, map_ratCast]
    push_cast
    rw [hα']; ring
  have hl : letI : Differential (Frac (Lvl 0)) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T0.D x) * CompPoly.CPolynomial.X)⟩
      ofP (CompPoly.CPolynomial.C c₀) = (ofL z)′ / ofL z := by
    rw [OracleSpec.ofP_C']; exact hup
  obtain ⟨c, q, hc, hrc⟩ := OracleSpec.polyLogDeriv_exp (T0.D x) (w := ofL z) hz hl
  have hco := congrArg CompPoly.CPolynomial.toPoly hrc
  rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly, Polynomial.C_inj, hDx,
    mul_one] at hco
  have hb : (((-1 / 2 - q : ℚ)) : Lvl 0) - (m : Lvl 0) * (2 * x) = T0.D c / c := by
    have : T0.D c / c = c₀ - (q : Lvl 0) := by
      show c′ / c = _
      rw [hco]; ring
    rw [this, hc₀]; push_cast; ring
  have := base_step _ m c hc hb
  have h2 : (2 * q : ℚ) = -1 := by linear_combination -2 * this
  have h3 : (2 * q : ℤ) = -1 := by exact_mod_cast h2
  omega


/-- The base step, `X`-coefficient: `a − 2m·x` (`a ∈ ℚ`) is a logarithmic derivative in `ℚ(x)` only
if `m = 0`. -/
theorem base_step_m (a : ℚ) (m : ℤ) (c : Lvl 0) (hc : c ≠ 0)
    (h : ((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x) = T0.D c / c) : m = 0 := by
  letI : Differential ℚ := ⟨0⟩
  have hofP : ofP (CompPoly.CPolynomial.C a - CompPoly.CPolynomial.C (2 * (m : ℚ)) *
      CompPoly.CPolynomial.X ^ 1) = ofL0 (((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x)) := by
    rw [OracleSpec.ofP_sub', ofP_mul'', OracleSpec.ofP_C', OracleSpec.ofP_C', ofP_X_pow, pow_one]
    have e1 : (Frac.C a : Frac ℚ) = ofL0 ((a : ℚ) : Lvl 0) := (map_ratCast Frac.C a)
    have e2 : (Frac.C (2 * (m : ℚ)) : Frac ℚ) = ofL0 (2 * (m : Lvl 0)) := by
      rw [map_mul, map_ofNat, map_intCast]; rfl
    rw [e1, e2]
    change ((((a : ℚ) : Lvl 0) - 2 * (m : Lvl 0) * x : Lvl 0)) = _
    show _ = (((a : ℚ) : Lvl 0) - (m : Lvl 0) * (2 * x) : Lvl 0)
    ring
  have hl : letI : Differential (Frac ℚ) := ⟨Frac.derivation (CompPoly.CPolynomial.C 1)⟩
      ofP (CompPoly.CPolynomial.C a - CompPoly.CPolynomial.C (2 * (m : ℚ)) *
        CompPoly.CPolynomial.X ^ 1) = (ofL0 c)′ / ofL0 c := by
    rw [hofP]; unfold ofL0; rw [h]; rfl
  obtain ⟨c₁, hc₁, hrc⟩ := OracleSpec.polyLogDeriv_prim (1 : ℚ) (w := ofL0 c) hc hl
  have h0 : (c₁′ : ℚ) = 0 := rfl
  rw [h0, zero_div] at hrc
  have := congrArg (fun p => (CompPoly.CPolynomial.toPoly p).coeff 1) hrc
  simp only [CompPoly.CPolynomial.toPoly_sub, CompPoly.CPolynomial.toPoly_mul,
    CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.toPoly_pow,
    CompPoly.CPolynomial.X_toPoly, Polynomial.coeff_sub, Polynomial.coeff_C, pow_one,
    Polynomial.coeff_C_mul_X, map_zero, Polynomial.coeff_zero] at this
  simp at this
  exact_mod_cast this

/-- `x′ = 1` is not the logarithmic derivative of a radical of `ℚ(x)`. -/
theorem not_isLogDerivRadical_D_x :
    letI : Differential (Lvl 0) := ⟨T0.D⟩
    ¬ IsLogDerivRadical (T0.D x) := by
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have hD : ∀ w : Lvl 0, Frac.toRF (T0.D w) = (Frac.toRF w)′ := fun w => by
    have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
        (Frac.toRF w) := Frac.toRF_derivation _ w
    rw [Frac.tpRF_C, map_one] at h1
    refine h1.trans ?_
    rw [← monomialDerivation_apply, monomialDerivation_one]
    rfl
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) (r := 1) one_ne_zero
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have hx : Frac.toRF (T0.D x) = 1 := by
    rw [hD]; erw [Frac.toRF_X]; exact deriv_X
  have h' : Frac.toRF ((n : Lvl 0) * T0.D x) = Frac.toRF (T0.D v / v) := congrArg Frac.toRF h
  have hmul : ∀ a b : Lvl 0, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hdiv : ∀ a b : Lvl 0, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hint : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n
  have e1 : Frac.toRF ((n : Lvl 0) * T0.D x) = (n : RatFunc ℚ) := by
    rw [hmul, hint, hx, mul_one]
  have e2 : Frac.toRF (T0.D v / v) = (Frac.toRF v)′ / Frac.toRF v := by
    rw [hdiv, hD]
  rw [map_one, mul_one]
  exact e1.symm.trans (h'.trans e2)

/-- `D(x²) = 2x` is not the logarithmic derivative of a radical of `ℚ(x)(eˣ)`. -/
theorem not_isLogDerivRadical_D_X2 :
    letI : Differential (Lvl 1) := ⟨T1.D⟩
    ¬ IsLogDerivRadical (T1.D (X ^ 2)) := by
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have h' : (n : Lvl 1) * T1.D (X ^ 2) = T1.D v / v := h
  have hDx : T0.D x = 1 := Tower.D_base_x
  have hη : T1.D (X ^ 2) = Lvl.up (2 * x) := by
    show (T0.snoc (.exp x)).D (Lvl.up x ^ 2) = _
    rw [← map_pow, Tower.D_up]
    have h2 : T0.D (x ^ 2) = 2 * x := by
      rw [pow_two, Derivation.leibniz, hDx]; simp only [smul_eq_mul]; ring
    rw [h2]
  set c₀ : Lvl 0 := (n : Lvl 0) * (2 * x) with hc₀
  have hup : (Lvl.up c₀ : Lvl 1) = T1.D v / v := by
    rw [hc₀, map_mul, map_intCast, ← hη, h']
  have hl : letI : Differential (Frac (Lvl 0)) :=
        ⟨Frac.derivation (CompPoly.CPolynomial.C (T0.D x) * CompPoly.CPolynomial.X)⟩
      ofP (CompPoly.CPolynomial.C c₀) = (ofL v)′ / ofL v := by
    rw [OracleSpec.ofP_C']; exact hup
  obtain ⟨c, q, hc, hrc⟩ := OracleSpec.polyLogDeriv_exp (T0.D x) (w := ofL v) hv hl
  have hco := congrArg CompPoly.CPolynomial.toPoly hrc
  rw [CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.C_toPoly, Polynomial.C_inj, hDx,
    mul_one] at hco
  have hb : (((-q : ℚ)) : Lvl 0) - ((-n : ℤ) : Lvl 0) * (2 * x) = T0.D c / c := by
    have : T0.D c / c = c₀ - (q : Lvl 0) := by
      show c′ / c = _
      rw [hco]; ring
    rw [this, hc₀]; push_cast; ring
  have := base_step_m _ (-n) c hc hb
  omega

def θ : Lvl 1 := Lvl.t 0
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def θ3 : Lvl 2 := Lvl.up θ
def X3 : Lvl 2 := Lvl.up X
def b0 : Lvl 2 := X3 / 2 - θ3 / ((1 - 2 * X3) * φ3)
def T4 : Tower 3 := T3.snoc (.exp b0)


/-! ### `T4`: the derivative of `b₀` and its pole at `φ` -/

theorem D1_X : T1.D X = 1 := by
  show (T0.snoc (.exp x)).D (Lvl.up x) = 1
  rw [Tower.D_up]; show Lvl.up (T0.D x) = 1; rw [show T0.D x = 1 from Tower.D_base_x, map_one]

theorem D1_θ : T1.D θ = θ := by
  show (T0.snoc (.exp x)).D (Lvl.t 0) = Lvl.t 0
  rw [Tower.D_exp_t]; show Lvl.up (T0.D x) * _ = _
  rw [show T0.D x = 1 from Tower.D_base_x, map_one, one_mul]

theorem D1_X2 : T1.D (X ^ 2) = 2 * X := by
  rw [pow_two, Derivation.leibniz, D1_X]; simp only [smul_eq_mul]; ring

theorem D3_X3 : T3.D X3 = 1 := by
  show (T1.snoc (.exp (X ^ 2))).D (Lvl.up X) = 1
  rw [Tower.D_up, D1_X, map_one]

theorem D3_θ3 : T3.D θ3 = θ3 := by
  show (T1.snoc (.exp (X ^ 2))).D (Lvl.up θ) = Lvl.up θ
  rw [Tower.D_up, D1_θ]

theorem D3_φ3 : T3.D φ3 = 2 * X3 * φ3 := by
  show (T1.snoc (.exp (X ^ 2))).D (Lvl.t 1) = _
  rw [Tower.D_exp_t, D1_X2, map_mul, map_ofNat]; rfl

theorem one_sub_two_X3_ne : (1 - 2 * X3 : Lvl 2) ≠ 0 := by
  intro h
  have := congrArg T3.D h
  rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, D3_X3, map_zero] at this
  have h2 : T3.D (2 : Lvl 2) = 0 := by
    rw [show (2 : Lvl 2) = ((2 : ℕ) : Lvl 2) by norm_num, Derivation.map_natCast]
  rw [h2] at this
  simp only [smul_eq_mul] at this
  norm_num at this

theorem one_sub_two_X_ne : (1 - 2 * X : Lvl 1) ≠ 0 := by
  intro h
  have := congrArg T1.D h
  rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, D1_X, map_zero] at this
  have h2 : T1.D (2 : Lvl 1) = 0 := by
    rw [show (2 : Lvl 1) = ((2 : ℕ) : Lvl 1) by norm_num, Derivation.map_natCast]
  rw [h2] at this
  simp only [smul_eq_mul] at this
  norm_num at this

/-- The `φ⁻¹`-coefficient of `D b₀`. -/
def hb : Lvl 1 := θ * (1 + 2 / (1 - 2 * X) ^ 2)

theorem hb_ne : hb ≠ 0 := by
  have hθ : θ ≠ 0 := Lvl.t_ne_zero 0
  have hq : (1 - 2 * X : Lvl 1) ^ 2 + 2 ≠ 0 := by
    intro h
    have hd := congrArg T1.D h
    have h2 : T1.D (2 : Lvl 1) = 0 := by
      rw [show (2 : Lvl 1) = ((2 : ℕ) : Lvl 1) by norm_num, Derivation.map_natCast]
    rw [map_add, h2, pow_two, Derivation.leibniz, map_sub, Derivation.map_one_eq_zero,
      Derivation.leibniz, D1_X, h2, map_zero] at hd
    simp only [smul_eq_mul] at hd
    have : (2 : Lvl 1) = 0 := by linear_combination h - (X / 2 - 1 / 4) * hd
    norm_num at this
  have hne := one_sub_two_X_ne
  unfold hb
  refine mul_ne_zero hθ ?_
  rw [show (1 + 2 / (1 - 2 * X) ^ 2 : Lvl 1) = ((1 - 2 * X) ^ 2 + 2) / (1 - 2 * X) ^ 2 by
    field_simp]
  exact div_ne_zero hq (pow_ne_zero _ hne)

theorem D3_b0 : T3.D b0 = 1 / 2 - Lvl.up hb / φ3 := by
  have hne := one_sub_two_X3_ne
  have hφ : φ3 ≠ 0 := Lvl.t_ne_zero 1
  have h2 : T3.D (2 : Lvl 2) = 0 := by
    rw [show (2 : Lvl 2) = ((2 : ℕ) : Lvl 2) by norm_num, Derivation.map_natCast]
  have hup : (Lvl.up hb : Lvl 2) = θ3 * (1 + 2 / (1 - 2 * X3) ^ 2) := by
    unfold hb; simp only [map_mul, map_add, map_div₀, map_pow, map_sub, map_one, map_ofNat]; rfl
  rw [hup]
  unfold b0
  rw [map_sub, Derivation.leibniz_div, Derivation.leibniz_div, Derivation.leibniz,
    map_sub, Derivation.map_one_eq_zero, Derivation.leibniz, D3_X3, D3_θ3, D3_φ3, h2]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem not_isLogDerivRadical_D_b0 :
    letI : Differential (Lvl 2) := ⟨T3.D⟩
    ¬ IsLogDerivRadical (T3.D b0) := by
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  letI : Differential (Lvl 2) := ⟨T3.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have h' : (n : Lvl 2) * T3.D b0 = T3.D v / v := h
  set η : Lvl 1 := T1.D (X ^ 2) with hη
  set Δ := monomialDerivation (algebraMap (Polynomial (Lvl 1)) (RatFunc (Lvl 1))
      (Polynomial.C η * Polynomial.X)) with hΔ
  have hD : ∀ a : Lvl 2, Frac.toRF (T3.D a) = Δ (Frac.toRF a) := fun a => by
    have h1 : Frac.toRF ((T1.snoc (.exp (X ^ 2))).D a) =
        monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T1.D (X ^ 2)) * CompPoly.CPolynomial.X))
          (Frac.toRF a) := Frac.toRF_derivation _ a
    have e : algebraMap (Polynomial (Lvl 1)) (RatFunc (Lvl 1))
        (Polynomial.C η * Polynomial.X) = RatFunc.C η * RatFunc.X := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hΔ, monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X]
    exact h1
  have hY : Frac.toRF v ≠ 0 := fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm))
  have hp : Irreducible (Polynomial.X : Polynomial (Lvl 1)) := Polynomial.irreducible_X
  have hle := (Exp.OracleSpec.GD.val_logDeriv_le (Polynomial.C η * Polynomial.X) hp hY).2
    (Exp.OracleSpec.GD.special_of_assoc_X ⟨η, rfl⟩ (Associated.refl _))
  have hdiv : ∀ a b : Lvl 2, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hmul : ∀ a b : Lvl 2, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hsub : ∀ a b : Lvl 2, Frac.toRF (a - b) = Frac.toRF a - Frac.toRF b :=
    fun a b => Frac.toRF_sub a b
  have e2 : Frac.toRF ((n : Lvl 2) * T3.D b0) = Δ (Frac.toRF v) / Frac.toRF v := by
    rw [h', hdiv, hD]
  have hFe : Frac.toRF ((n : Lvl 2) * T3.D b0) =
      (n : RatFunc (Lvl 1)) * (1 / 2 - RatFunc.C hb / RatFunc.X) := by
    rw [D3_b0, hmul, hsub, hdiv, hdiv]
    have i1 : Frac.toRF (n : Lvl 2) = (n : RatFunc (Lvl 1)) := Frac.toRF_intCast n
    have i2 : Frac.toRF (1 : Lvl 2) = 1 := Frac.toRF_one
    have i3 : Frac.toRF (2 : Lvl 2) = 2 := by
      have := Frac.toRF_natCast (K := Lvl 1) 2
      exact_mod_cast this
    have i4 : Frac.toRF (Lvl.up hb : Lvl 2) = RatFunc.C hb := Frac.toRF_C hb
    have i5 : Frac.toRF (φ3 : Lvl 2) = RatFunc.X := Frac.toRF_X
    rw [i1, i2, i3, i4, i5]
  rw [← e2, hFe] at hle
  set F := (n : RatFunc (Lvl 1)) * (1 / 2 - RatFunc.C hb / RatFunc.X) with hF
  set ι := algebraMap (Polynomial (Lvl 1)) (RatFunc (Lvl 1)) with hι
  have hX0 : (RatFunc.X : RatFunc (Lvl 1)) ≠ 0 := RatFunc.X_ne_zero
  have hkey : ι (Polynomial.C ((n : Lvl 1) * hb)) =
      ι (Polynomial.C ((n : Lvl 1) / 2) * Polynomial.X) - ι Polynomial.X * F := by
    rw [hF, hι]
    simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_div₀, map_intCast,
      map_ofNat]
    field_simp
    ring
  have hnh : (n : Lvl 1) * hb ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hb_ne
  have hone : valuationAt hp (ι (Polynomial.C ((n : Lvl 1) * hb))) = 1 := by
    rw [hι, valuation_algebraMap_eq_one_iff hp, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
    exact hnh
  have hlt1 : valuationAt hp (ι (Polynomial.C ((n : Lvl 1) / 2) * Polynomial.X)) < 1 := by
    rw [hι, valuation_algebraMap_lt_one_iff hp]; exact dvd_mul_left _ _
  have hlt2 : valuationAt hp (ι Polynomial.X * F) < 1 := by
    rw [Valuation.map_mul]
    have := valuation_algebraMap_self_lt_one hp
    exact (mul_le_of_le_one_right' hle).trans_lt this
  have := (Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
  rw [← hkey, hone] at this
  exact lt_irrefl _ this

/-- `ℚ(x)(eˣ)` is regular (as `Test/P10cTotality.lean`'s `isRegularTower_Texp`). -/
theorem isRegular_T1 : IsRegularTower T1 :=
  IsRegularTower.base.snoc_exp not_isLogDerivRadical_D_x

/-- `ℚ(x)(eˣ)(e^{x²})` is regular: `D(x²) = 2x` is not `Dv/(n v)` in `ℚ(x)(eˣ)`. -/
theorem isRegular_T3 : IsRegularTower T3 :=
  isRegular_T1.snoc_exp not_isLogDerivRadical_D_X2

/-- `ℚ(x)(eˣ)(e^{x²})(e^{b₀})` is regular: `D b₀ = 1/2 − (θ/φ)(1 + 2/(1−2x)²)` has a simple pole
at `φ = 0`, which no `Dv/(n v)` has (`φ` is special). -/
theorem isRegular_T4 : IsRegularTower T4 :=
  isRegular_T3.snoc_exp not_isLogDerivRadical_D_b0


def ψ : Lvl 3 := Lvl.t 2

/-- **The cited question**, as the run builds it (`askAt` at `T3`'s top step, lifted to `T4`). -/
def qT4 : PLDQ T4 := (askAt T1 (X ^ 2) (-1 / 2 : Lvl 1) .degreeBound 0).lift (.exp b0)

theorem qT4_not_holds : ¬ qT4.Holds := fun h =>
  cited_unsolvable ((askAt_holds T1 (X ^ 2) (-1 / 2 : Lvl 1) .degreeBound 0).mp
    ((PLDQ.lift_holds (T := T3) (.exp b0) _).mp h))

/-- A run-cited question that is `qT4`, carrying its cited RDE (`inst = some _`, P11-iff (a)),
decided field by field. -/
def isQT4 (q : PLDQ T4) : Bool :=
  match q with
  | ⟨1, _, b, _, α, .degreeBound, 0, some _⟩ => decide (b = X ^ 2) && decide (α = -1 / 2)
  | _ => false

theorem isQT4_spec (q : PLDQ T4) (h : isQT4 q = true) :
    q.j = 1 ∧ q.site = .degreeBound ∧ (q.Holds ↔ qT4.Holds) := by
  match q, h with
  | ⟨1, _, b, _, α, .degreeBound, 0, some _⟩, h =>
    simp only [isQT4, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, Iff.rfl⟩

-- **The shipped heuristic's run** (`rischV`): `unknown`, citing exactly `qT4`, with its RDE.
#guard match rischV T4 ψ with
  | .unknown (.parametricLogDeriv [q] _) => isQT4 q
  | _ => false

-- **The library's `risch`** since ADR 0007's D3-branch change: `notElementary` (B1 answers `qT4`
-- no: no root). Before that change it was `unknown`, citing `qT4`, as `rischV` above.
#guard match risch T4 ψ with
  | .notElementary => true
  | _ => false

/-- **`∫ e^{b₀}` is not elementary** (new constants allowed, any realization), given the run's
answer above: every cited question is `qT4`, which is unsolvable (`risch_unknown_sound`). -/
theorem int_not_elementary {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (qs : List (PLDQ T4)) (hne : qs ≠ [])
    (h : rischV T4 ψ = .unknown (.parametricLogDeriv qs hne)) (hq : ∀ q ∈ qs, isQT4 q = true)
    (ρ : Realization T4 C L) : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ ψ) :=
  rischV_unknown_sound T4 ψ qs hne h
    (fun q hm hh => qT4_not_holds ((isQT4_spec q (hq q hm)).2.2.mp hh)) ρ

/-- **Consistent with P11-iff**: the run with every consultation answered truthfully does not
answer `int`. -/
theorem trueOracle_run_not_int (qs : List (PLDQ T4)) (hne : qs ≠ [])
    (h : rischV T4 ψ = .unknown (.parametricLogDeriv qs hne)) (hq : ∀ q ∈ qs, isQT4 q = true) :
    ¬ ∃ v logs roots, runUWith trueOracle T4 ψ = .int v logs roots := by
  obtain ⟨L, _, _, _, ⟨ρ⟩⟩ := exists_realization T4 isRegular_T4 (AlgebraicClosure ℚ)
  exact fun hi => int_not_elementary qs hne h hq ρ
    ((rischV_unknown_iff T4 ψ qs hne h ρ).mpr
      (by rwa [Risch.P11b.runUW_of_logBelowExp trueOracle T4 trivial ψ]))

/-- **Consistent with the local corollary** (P11-iff (a)): the single cited question is at the
degree-bound site of the top step's coefficient RDE (`q.j + 2 = 3`), so `∫ e^{b₀}` is elementary
iff `q` is `Good` (`rischP11a_unknown_local_iff`, through `rischV_eq_risch` and
`risch'_eq_rischP11a`); `q` does not hold, so both sides are false. -/
theorem local_iff_consistent {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (q : PLDQ T4) (hne : [q] ≠ [])
    (h : rischV T4 ψ = .unknown (.parametricLogDeriv [q] hne)) (hq : isQT4 q = true)
    (ρ : Realization T4 C L) :
    (HasElementaryIntegralAnyConstants L (ρ.ρ ψ) ↔ q.Good) ∧ ¬ q.Good := by
  obtain ⟨hj, hs, hh⟩ := isQT4_spec q hq
  rw [rischV_eq_risch T4 isRegular_T4, risch'_eq_rischP11a T4 trivial] at h
  exact ⟨rischP11a_unknown_local_iff T4 trivial isRegular_T4 ψ q hne h hs (by omega) ρ,
    fun hg => qT4_not_holds (hh.mp (PLDQ.holds_of_good hg))⟩

end CitedTest
