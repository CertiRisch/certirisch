import Risch

/-!
# The local corollary, both ways (P11a review M-1, Q3, L-2)

* **M-1, fixed** (`ℚ(x)(eˣ)(e^{x²})(e^{bM})`, `bM = −x² + e^{−x²}`): `∫ −2x·e^{bM} = e^{x²}·e^{bM}`.
  The degree-bound question `α = 2x = 1·D(x²)` sits at p.253's "failed" exit. Lemma 7.3.1 alone
  (`expLogDerivCore`) leaves it undecided, and `risch` answered `unknown` (the review's V1). With
  the cheap checked candidates (`cheapYes`), `risch` answers `integral` with `v = e^{x²}·ψ`.
* **Both sides of the local iff true** (`local_iff_both_true`): with the pre-M-1 oracle
  (`coreFam`, correct) the run cites that single in-scope question; `∫` is elementary, so it is
  `Good`, and it holds directly (`m = 1`, `z = 1`).
* **`Holds` true, `Good` false, in scope** (`holds_not_good`; §12's shape, P7.5 §8.4): on
  `ℚ(x)(eˣ)(e^{−x+e^{−x}})`, `∫ x·e^{−x+e^{−x}}` is not elementary (`risch` decides it). The
  empty-answer oracle (correct) leaves the single in-scope question `α = 1 = 1·Dx` undecided; it
  holds, so by the local iff the cited RDE has no solution of degree `≤ max(0, 1)`.
* Regularity of both towers is machine-checked (`isRegular_TM`, `isRegular_TS`: `Db` has a simple
  pole at the special generator below; agent, verified), as for `isRegular_T4` (copied from
  `Test/UnknownIffExample.lean`).

The run facts are checked by evaluation (`#guard`; ~16 min interpreted, timed); the theorems take
them as hypotheses.
-/

open Risch Risch.Exp Risch.Run
open scoped Differential

namespace Risch.Test.LocalIffPositive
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


/-! ## Targets (do not change the statements) -/

/-- The P11a review's M-1 tower: `ℚ(x)(eˣ)(e^{x²})(e^{bM})`, `bM = −x² + e^{−x²}`. -/
def bM : Lvl 2 := -X3 ^ 2 + 1 / φ3
def TM : Tower 3 := T3.snoc (.exp bM)

theorem D3_bM : T3.D bM = -2 * X3 - Lvl.up (2 * X) / φ3 := by
  have hφ : φ3 ≠ 0 := Lvl.t_ne_zero 1
  have hup : (Lvl.up (2 * X) : Lvl 2) = 2 * X3 := by
    simp only [map_mul, map_ofNat]; rfl
  rw [hup]
  unfold bM
  rw [map_add, map_neg, Derivation.leibniz_pow, Derivation.leibniz_div, Derivation.map_one_eq_zero,
    D3_X3, D3_φ3]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem two_X_ne : (2 * X : Lvl 1) ≠ 0 := by
  intro h
  have := congrArg T1.D h
  rw [Derivation.leibniz, D1_X, map_zero] at this
  have h2 : T1.D (2 : Lvl 1) = 0 := by
    rw [show (2 : Lvl 1) = ((2 : ℕ) : Lvl 1) by norm_num, Derivation.map_natCast]
  rw [h2] at this
  simp only [smul_eq_mul] at this
  norm_num at this

theorem not_isLogDerivRadical_D_bM :
    letI : Differential (Lvl 2) := ⟨T3.D⟩
    ¬ IsLogDerivRadical (T3.D bM) := by
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  letI : Differential (Lvl 2) := ⟨T3.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have h' : (n : Lvl 2) * T3.D bM = T3.D v / v := h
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
  have e2 : Frac.toRF ((n : Lvl 2) * T3.D bM) = Δ (Frac.toRF v) / Frac.toRF v := by
    rw [h', hdiv, hD]
  have hFe : Frac.toRF ((n : Lvl 2) * T3.D bM) =
      (n : RatFunc (Lvl 1)) * (-2 * RatFunc.C X - RatFunc.C (2 * X) / RatFunc.X) := by
    rw [D3_bM, hmul, hsub, hmul, hdiv]
    have i1 : Frac.toRF (n : Lvl 2) = (n : RatFunc (Lvl 1)) := Frac.toRF_intCast n
    have i3 : Frac.toRF (-2 : Lvl 2) = -2 := by
      have := Frac.toRF_intCast (K := Lvl 1) (-2)
      exact_mod_cast this
    have i4 : Frac.toRF (Lvl.up (2 * X) : Lvl 2) = RatFunc.C (2 * X) := Frac.toRF_C (2 * X)
    have i6 : Frac.toRF (X3 : Lvl 2) = RatFunc.C X := Frac.toRF_C X
    have i5 : Frac.toRF (φ3 : Lvl 2) = RatFunc.X := Frac.toRF_X
    rw [i1, i3, i4, i5, i6]
  rw [← e2, hFe] at hle
  set F := (n : RatFunc (Lvl 1)) * (-2 * RatFunc.C X - RatFunc.C (2 * X) / RatFunc.X) with hF
  set ι := algebraMap (Polynomial (Lvl 1)) (RatFunc (Lvl 1)) with hι
  have hX0 : (RatFunc.X : RatFunc (Lvl 1)) ≠ 0 := RatFunc.X_ne_zero
  have hkey : ι (Polynomial.C ((n : Lvl 1) * (2 * X))) =
      ι (Polynomial.C (-((n : Lvl 1) * (2 * X))) * Polynomial.X) - ι Polynomial.X * F := by
    rw [hF, hι]
    simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_intCast, map_neg,
      map_ofNat]
    field_simp
    ring
  have hnh : (n : Lvl 1) * (2 * X) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) two_X_ne
  have hone : valuationAt hp (ι (Polynomial.C ((n : Lvl 1) * (2 * X)))) = 1 := by
    rw [hι, valuation_algebraMap_eq_one_iff hp, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
    exact hnh
  have hlt1 : valuationAt hp (ι (Polynomial.C (-((n : Lvl 1) * (2 * X))) * Polynomial.X)) < 1 := by
    rw [hι, valuation_algebraMap_lt_one_iff hp]; exact dvd_mul_left _ _
  have hlt2 : valuationAt hp (ι Polynomial.X * F) < 1 := by
    rw [Valuation.map_mul]
    have := valuation_algebraMap_self_lt_one hp
    exact (mul_le_of_le_one_right' hle).trans_lt this
  have := (Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
  rw [← hkey, hone] at this
  exact lt_irrefl _ this

theorem isRegular_TM : IsRegularTower TM :=
  isRegular_T3.snoc_exp not_isLogDerivRadical_D_bM

/-- §12's tower: `ℚ(x)(eˣ)(e^{−x + e^{−x}})`. -/
def bS : Lvl 1 := -X + 1 / θ
def TS : Tower 2 := T1.snoc (.exp bS)

theorem D1_bS : T1.D bS = -1 - 1 / θ := by
  have hθ : θ ≠ 0 := Lvl.t_ne_zero 0
  unfold bS
  rw [map_add, map_neg, Derivation.leibniz_div, Derivation.map_one_eq_zero, D1_X, D1_θ]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem not_isLogDerivRadical_D_bS :
    letI : Differential (Lvl 1) := ⟨T1.D⟩
    ¬ IsLogDerivRadical (T1.D bS) := by
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  have h' : (n : Lvl 1) * T1.D bS = T1.D v / v := h
  set η : Lvl 0 := T0.D x with hη
  set Δ := monomialDerivation (algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0))
      (Polynomial.C η * Polynomial.X)) with hΔ
  have hD : ∀ a : Lvl 1, Frac.toRF (T1.D a) = Δ (Frac.toRF a) := fun a => by
    have h1 : Frac.toRF ((T0.snoc (.exp x)).D a) =
        monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C (T0.D x) * CompPoly.CPolynomial.X))
          (Frac.toRF a) := Frac.toRF_derivation _ a
    have e : algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0))
        (Polynomial.C η * Polynomial.X) = RatFunc.C η * RatFunc.X := by
      rw [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    rw [hΔ, monomialDerivation_apply, e, ← Frac.tpRF_C_mul_X]
    exact h1
  have hY : Frac.toRF v ≠ 0 := fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm))
  have hp : Irreducible (Polynomial.X : Polynomial (Lvl 0)) := Polynomial.irreducible_X
  have hle := (Exp.OracleSpec.GD.val_logDeriv_le (Polynomial.C η * Polynomial.X) hp hY).2
    (Exp.OracleSpec.GD.special_of_assoc_X ⟨η, rfl⟩ (Associated.refl _))
  have hdiv : ∀ a b : Lvl 1, Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b :=
    fun a b => Frac.toRF_div a b
  have hmul : ∀ a b : Lvl 1, Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b :=
    fun a b => Frac.toRF_mul a b
  have hsub : ∀ a b : Lvl 1, Frac.toRF (a - b) = Frac.toRF a - Frac.toRF b :=
    fun a b => Frac.toRF_sub a b
  have e2 : Frac.toRF ((n : Lvl 1) * T1.D bS) = Δ (Frac.toRF v) / Frac.toRF v := by
    rw [h', hdiv, hD]
  have hFe : Frac.toRF ((n : Lvl 1) * T1.D bS) =
      (n : RatFunc (Lvl 0)) * (-1 - 1 / RatFunc.X) := by
    rw [D1_bS, hmul, hsub, hdiv]
    have i1 : Frac.toRF (n : Lvl 1) = (n : RatFunc (Lvl 0)) := Frac.toRF_intCast n
    have i2 : Frac.toRF (1 : Lvl 1) = 1 := Frac.toRF_one
    have i3 : Frac.toRF (-1 : Lvl 1) = -1 := by
      have := Frac.toRF_intCast (K := Lvl 0) (-1)
      exact_mod_cast this
    have i5 : Frac.toRF (θ : Lvl 1) = RatFunc.X := Frac.toRF_X
    rw [i1, i2, i3, i5]
  rw [← e2, hFe] at hle
  set F := (n : RatFunc (Lvl 0)) * (-1 - 1 / RatFunc.X) with hF
  set ι := algebraMap (Polynomial (Lvl 0)) (RatFunc (Lvl 0)) with hι
  have hX0 : (RatFunc.X : RatFunc (Lvl 0)) ≠ 0 := RatFunc.X_ne_zero
  have hkey : ι (Polynomial.C ((n : Lvl 0))) =
      ι (Polynomial.C (-(n : Lvl 0)) * Polynomial.X) - ι Polynomial.X * F := by
    rw [hF, hι]
    simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, map_intCast]
    field_simp
    ring
  have hnh : (n : Lvl 0) ≠ 0 := by exact_mod_cast hn
  have hone : valuationAt hp (ι (Polynomial.C ((n : Lvl 0)))) = 1 := by
    rw [hι, valuation_algebraMap_eq_one_iff hp, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
    exact hnh
  have hlt1 : valuationAt hp (ι (Polynomial.C (-(n : Lvl 0)) * Polynomial.X)) < 1 := by
    rw [hι, valuation_algebraMap_lt_one_iff hp]; exact dvd_mul_left _ _
  have hlt2 : valuationAt hp (ι Polynomial.X * F) < 1 := by
    rw [Valuation.map_mul]
    have := valuation_algebraMap_self_lt_one hp
    exact (mul_le_of_le_one_right' hle).trans_lt this
  have := (Valuation.map_sub _ _ _).trans_lt (max_lt hlt1 hlt2)
  rw [← hkey, hone] at this
  exact lt_irrefl _ this

theorem isRegular_TS : IsRegularTower TS :=
  isRegular_T1.snoc_exp not_isLogDerivRadical_D_bS

/-! ## The M-1 integral: `∫ −2x·e^{−x² + e^{−x²}} = e^{e^{−x²}}` -/

def ψM : Lvl 3 := Lvl.t 2
def fM : Lvl 3 := -2 * Lvl.up X3 * ψM
-- `∫ fM = φ·ψ`
#guard TM.D (Lvl.up φ3 * ψM) = fM

-- **P11a review M-1, fixed**: with the cheap candidates the run answers `integral` (`α = 2x =
-- 1·D(x²)`, `z = 1`), and the antiderivative is `e^{x²}·ψ`.
#guard match risch TM fM with | .integral c _ => decide (c.v = Lvl.up φ3 * ψM) | _ => false

/-- The pre-M-1 oracle (Lemma 7.3.1 alone); correct, so the local corollary applies to it. -/
def coreFam : ElemOracleFam := fun T => expLogDerivCore T

theorem coreFam_correct : OracleCorrect coreFam :=
  fun T hT hreg η α hη => expLogDerivCore_correct T hT hreg η α hη

/-- The run's question under `coreFam`: `j = 1` (the step `e^{x²}`), degree bound, bound 0, with
its RDE, `α = 2x`. -/
def isQM (q : PLDQ TM) : Bool :=
  match q with
  | ⟨1, _, b, _, α, .degreeBound, 0, some _⟩ => decide (b = X ^ 2) && decide (α = 2 * X)
  | _ => false

theorem isQM_spec (q : PLDQ TM) (h : isQM q = true) :
    q.j = 1 ∧ q.site = .degreeBound ∧ q.Holds := by
  match q, h with
  | ⟨1, _, b, _, α, .degreeBound, 0, some _⟩, h =>
    simp only [isQM, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, 1, 1, one_ne_zero, ?_⟩
    show (2 * X : Lvl 1) = ((1 : ℤ) : Lvl 1) * T1.D (X ^ 2) + T1.D 1 / 1
    rw [D1_X2, Derivation.map_one_eq_zero]
    push_cast
    ring

-- **the run with the pre-M-1 oracle**: `unknown`, one in-scope question
#guard match runUWith coreFam TM fM with
  | .undecided [q] => isQM q
  | _ => false

/-- **Both sides of the local iff true** (P11a review Q3, L-2's non-vacuity test): the
pre-M-1 oracle leaves the single in-scope question undecided, `∫ fM` is elementary (the run's
own certificate, `risch_sound`), and so `q` is `Good` (`runUWith_local_iff`); `q` holds directly
(`m = 1`, `z = 1`). -/
theorem local_iff_both_true {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (q : PLDQ TM)
    (hr : runUWith coreFam TM fM = .undecided [q]) (hq : isQM q = true)
    (hi : ∃ c hc, risch TM fM = .integral c hc) (ρ : Realization TM C L) :
    HasElementaryIntegralAnyConstants L (ρ.ρ fM) ∧ q.Good ∧ q.Holds := by
  obtain ⟨hj, hs, hh⟩ := isQM_spec q hq
  obtain ⟨c, hc, he⟩ := hi
  have hel : HasElementaryIntegralAnyConstants L (ρ.ρ fM) := by
    have := risch_sound TM isRegular_TM fM ρ
    rw [he] at this
    exact this.anyConstants
  exact ⟨hel, (runUWith_local_iff coreFam coreFam_correct TM trivial isRegular_TM fM q hr hs
    (by omega) ρ).mp hel, hh⟩

/-! ## §12's shape as an in-scope `unknown`: `Holds` true, `Good` false -/

def ψS : Lvl 2 := Lvl.t 1
def fS : Lvl 2 := Lvl.up X * ψS

/-- An oracle that answers nothing (correct: `undecided` claims nothing). -/
def undecFam : ElemOracleFam := fun _ _ _ => .undecided

theorem undecFam_correct : OracleCorrect undecFam := fun _ _ _ _ _ _ => trivial

/-- The question: `j = 0` (the step `eˣ`), degree bound, bound 0, with its RDE, `α = 1 = 1·Dx`. -/
def isQS (q : PLDQ TS) : Bool :=
  match q with
  | ⟨0, _, b, _, α, .degreeBound, 0, some _⟩ => decide (b = x) && decide (α = 1)
  | _ => false

theorem isQS_spec (q : PLDQ TS) (h : isQS q = true) :
    q.j = 0 ∧ q.site = .degreeBound ∧ q.Holds := by
  match q, h with
  | ⟨0, _, b, _, α, .degreeBound, 0, some _⟩, h =>
    simp only [isQS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, rfl, 1, 1, one_ne_zero, ?_⟩
    show (1 : Lvl 0) = ((1 : ℤ) : Lvl 0) * T0.D x + T0.D 1 / 1
    have hx : T0.D x = 1 := Tower.D_base_x
    rw [hx, Derivation.map_one_eq_zero]
    push_cast
    ring

-- `risch` decides `∫ x·ψ` (at `ℚ(x)`): not elementary
#guard match risch TS fS with | .notElementary => true | _ => false
-- with the empty-answer oracle: one in-scope question
#guard match runUWith undecFam TS fS with
  | .undecided [q] => isQS q
  | _ => false

/-- **`Holds` true but `Good` false, in scope** (L-2's degenerate row; §12, P7.5 §8.4): the
element-form question is solvable (`m = 1`), the integral is not elementary (`risch_sound`), so
by `runUWith_local_iff` the cited RDE has no solution of degree `≤ max(0, 1)`. -/
theorem holds_not_good {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L]
    [Differential L] [Algebra C L] (q : PLDQ TS)
    (hr : runUWith undecFam TS fS = .undecided [q]) (hq : isQS q = true)
    (hno : risch TS fS = .notElementary) (ρ : Realization TS C L) :
    q.Holds ∧ ¬ q.Good := by
  obtain ⟨hj, hs, hh⟩ := isQS_spec q hq
  have hnel : ¬ HasElementaryIntegralAnyConstants L (ρ.ρ fS) := by
    have := risch_sound TS isRegular_TS fS ρ
    rw [hno] at this
    exact this
  exact ⟨hh, fun hg => hnel ((runUWith_local_iff undecFam undecFam_correct TS trivial
    isRegular_TS fS q hr hs (by omega) ρ).mpr hg)⟩

end Risch.Test.LocalIffPositive
