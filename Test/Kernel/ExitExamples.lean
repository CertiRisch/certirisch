import Risch

/-!
# Phase 3 exit: per-example theorems through the algorithm (ADR 0005 "Phase 3 exit")

`risch`'s answer on each example is computed **by the kernel** (`decide +kernel` on a Boolean
reading of the answer), so these are theorems about the algorithm, not `#guard` evaluations.
Lead's decision (2026-11-05): this whole-algorithm kernel evaluation is a recorded, narrow exception
to ADR 0003 §6 ("kernel-side checks must not compute gcds"), which governs certificate checkers;
these are tests. Measured: Gaussian 17 s / 7.0 GB, `eˣ/x` 22 s / 7.9 GB, `eˣ(1 + x)` 49 s /
12.5 GB peak (13.0 GB for the file), so it runs in the local suite's sequential phase
(`scripts/run_tests.py`, its own memory cap); `Test/Kernel/` is not in CI's `Test/*.lean` loop,
whose private runner has too little memory.

* `∫ e^{−x²}` on `ℚ(x)(e^{−x²})`: `notElementary`; hence not elementary in any realization
  (`risch_sound`, the tower is regular: `isRegular_Tg`). Agrees with H6c
  (`gaussian_not_elementary_algebraicClosure`, proved by hand).
* `∫ eˣ/x` on `ℚ(x)(eˣ)`: `notElementary`; hence not elementary in any realization.
* `∫ eˣ(1 + x)` on `ℚ(x)(eˣ)`: `integral` with `v = x·eˣ`; hence elementary in every realization
  (`integral_holds`, no regularity needed).
* ADR 0037 A1 (NV1): `gaussian_germ_not_elementary`, the Gaussian's non-elementarity as a
  statement about germs of functions at every `z₀ ∈ ℂ`, from `gaussian_risch` and the library's
  hypothesis-form NV1.
* ADR 0040 A3 (NV-E): `integrateExpr exp(−x²)` answers `notElementary` in the kernel
  (`gauss_isNE`), so A3-H has content at every real point (`gauss_real_not_elementary`): the
  real function `e^{−t²}` near `r` is the restriction of a function analytic at `r`, and no
  elementary germ at `r` is an antiderivative of any such function. `isNE (integrateExpr 0)` is
  `false` (the `e = 0` degenerate row).
-/

namespace Risch.Test.ExitExamples

open Risch Risch.Run Risch.Exp
open scoped Differential

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
/-- `ℚ(x)(eˣ)`. -/
def T1 : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
/-- `ℚ(x)(e^{−x²})`. -/
def Tg : Tower 1 := T0.snoc (.exp (-x ^ 2))

/-- Reading an answer as `notElementary`. -/
def isNotElem {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → Bool
  | .notElementary => true
  | _ => false

theorem eq_notElementary_of {n : ℕ} {T : Tower n} {f : Lvl n} {r : RischResult T f}
    (h : isNotElem r = true) : r = .notElementary := by
  cases r <;> simp_all [isNotElem]

/-- Reading an answer as `integral` with a given `v`. -/
def isIntWith {n : ℕ} {T : Tower n} {f : Lvl n} (w : Lvl n) : RischResult T f → Bool
  | .integral c _ => decide (c.v = w)
  | _ => false

theorem eq_integral_of {n : ℕ} {T : Tower n} {f : Lvl n} {w : Lvl n} {r : RischResult T f}
    (h : isIntWith w r = true) : ∃ c hc, r = .integral c hc ∧ c.v = w := by
  cases r with
  | integral c hc => exact ⟨c, hc, rfl, of_decide_eq_true h⟩
  | _ => simp [isIntWith] at h

/-! ## Regularity -/

theorem hD0 (w : Lvl 0) : Frac.toRF (T0.D w) = (Frac.toRF w)′ := by
  have h1 : Frac.toRF (Tower.base.D w) = monomialDeriv (Frac.tpRF (CompPoly.CPolynomial.C 1))
      (Frac.toRF w) := Frac.toRF_derivation _ w
  rw [Frac.tpRF_C, map_one] at h1
  refine h1.trans ?_
  rw [← monomialDerivation_apply, monomialDerivation_one]
  rfl

theorem toRF_mul0 (a b : Lvl 0) : Frac.toRF (a * b) = Frac.toRF a * Frac.toRF b := Frac.toRF_mul a b
theorem toRF_div0 (a b : Lvl 0) : Frac.toRF (a / b) = Frac.toRF a / Frac.toRF b := Frac.toRF_div a b
theorem toRF_neg0 (a : Lvl 0) : Frac.toRF (-a) = -Frac.toRF a := Frac.toRF_neg a
theorem toRF_pow0 (a : Lvl 0) (k : ℕ) : Frac.toRF (a ^ k) = Frac.toRF a ^ k := Frac.toRF_npow a k
theorem toRF_int0 (n : ℤ) : Frac.toRF (n : Lvl 0) = (n : RatFunc ℚ) := Frac.toRF_intCast n

/-- A nonzero polynomial of `ℚ(x)` is not `n·Dv/v`. -/
theorem not_isLogDerivRadical_poly (b : Lvl 0) (r : Polynomial ℚ) (hr : r ≠ 0)
    (hb : Frac.toRF (T0.D b) = algebraMap (Polynomial ℚ) (RatFunc ℚ) r) :
    letI : Differential (Lvl 0) := ⟨T0.D⟩
    ¬ IsLogDerivRadical (T0.D b) := by
  let _ : Differential (Lvl 0) := ⟨T0.D⟩
  rintro ⟨n, v, hn, hv, h⟩
  apply not_isLogDerivRadical_algebraMap_polynomial (K := ℚ) hr
  refine ⟨n, Frac.toRF v, hn, fun h0 => hv (Frac.toRF_injective (h0.trans Frac.toRF_zero.symm)), ?_⟩
  have h' : Frac.toRF ((n : Lvl 0) * T0.D b) = Frac.toRF (T0.D v / v) := congrArg Frac.toRF h
  rw [toRF_mul0, toRF_int0, hb, toRF_div0, hD0] at h'
  exact h'

theorem toRF_x : Frac.toRF x = RatFunc.X := by erw [Frac.toRF_X]

/-- `D(−x²) = −2x`. -/
theorem D_neg_x2 : Frac.toRF (T0.D (-x ^ 2)) =
    algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (-2) * Polynomial.X) := by
  rw [hD0, toRF_neg0, toRF_pow0, toRF_x]
  rw [Derivation.map_neg, Derivation.leibniz_pow, deriv_X]
  simp only [map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X, smul_eq_mul, nsmul_eq_mul]
  rw [map_neg, map_ofNat]
  norm_num

theorem D_x : Frac.toRF (T0.D x) = algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
  rw [hD0, toRF_x, deriv_X, map_one]

/-- `ℚ(x)(e^{−x²})` is regular. -/
theorem isRegular_Tg : IsRegularTower Tg :=
  IsRegularTower.base.snoc_exp
    (not_isLogDerivRadical_poly _ _ (mul_ne_zero (by norm_num) Polynomial.X_ne_zero) D_neg_x2)

/-- `ℚ(x)(eˣ)` is regular. -/
theorem isRegular_T1 : IsRegularTower T1 :=
  IsRegularTower.base.snoc_exp (not_isLogDerivRadical_poly _ _ one_ne_zero D_x)

/-! ## The examples (kernel-evaluated) -/

set_option maxRecDepth 100000

theorem gaussian_answer_bool : isNotElem (risch Tg (Lvl.t 0)) = true := by decide +kernel

/-- **`∫ e^{−x²}`: `risch` answers `notElementary`.** -/
theorem gaussian_risch : risch Tg (Lvl.t 0) = .notElementary :=
  eq_notElementary_of gaussian_answer_bool

/-- **The Gaussian through the algorithm**: `e^{−x²}` has no elementary integral in any
realization of `ℚ(x)(e^{−x²})` (new constants allowed). -/
theorem gaussian_not_elementary_by_risch {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ρ : Realization Tg C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ (Lvl.t 0)) := by
  have h := risch_sound Tg (Lvl.t 0) ρ
  rw [gaussian_risch] at h
  exact h

/-! ## The Gaussian as functions (ADR 0037 A1; NV1's instantiation)

NV1 is proved in the library in hypothesis form (`Risch.Analytic.gaussian_germ_not_elementary`,
`hg : risch Tg37 (Lvl.t 0) = .notElementary`); here the hypothesis is discharged by the
kernel-proved `gaussian_risch` (the lead, 2026-11-17: only the instantiation lives in this file). -/

/-- The library's `Tg37` is this file's `Tg`. -/
theorem tg37_eq_Tg : Risch.Analytic.Tg37 = Tg := rfl

/-- **NV1 (ADR 0037): at every `z₀ ∈ ℂ`, no elementary germ is an antiderivative of
`exp(−z²)`.** Elementary germs are D2's (`IsElementaryGerm`: finitely many exp, log and algebraic
adjunctions over `ℂ(z)` inside the field of meromorphic germs at `z₀`). -/
theorem gaussian_germ_not_elementary (z₀ : ℂ) :
    ¬ ∃ g : Risch.Analytic.M z₀, Risch.Analytic.IsElementaryGerm z₀ g ∧
      g′ = Risch.Analytic.gaussG z₀ :=
  Risch.Analytic.gaussian_germ_not_elementary z₀ (tg37_eq_Tg ▸ gaussian_risch)

/-- **ADR 0068 D-EO's negative control, instantiated** (the lead, 2026-12-14: cite the kernel-proved theorem
directly): no function elementary on `ℝ` (`Risch.Analytic.AC1.ElementaryOn`) is an antiderivative of `e^{−z²}`. -/
theorem gaussian_not_elementaryOn_kernel :
    ¬ ∃ F : ℂ → ℂ, Risch.Analytic.AC1.ElementaryOn Set.univ F ∧
      ∀ t ∈ (Set.univ : Set ℝ), ∀ᶠ z in nhds (t : ℂ), deriv F z = Complex.exp (-z ^ 2) :=
  Risch.Analytic.AC1.gaussian_not_elementaryOn (tg37_eq_Tg ▸ gaussian_risch)

theorem expx_over_x_answer_bool : isNotElem (risch T1 (θ / X)) = true := by decide +kernel

/-- **`∫ eˣ/x`: `risch` answers `notElementary`.** -/
theorem expx_over_x_risch : risch T1 (θ / X) = .notElementary :=
  eq_notElementary_of expx_over_x_answer_bool

/-- `eˣ/x` has no elementary integral in any realization of `ℚ(x)(eˣ)`. -/
theorem expx_over_x_not_elementary {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ρ : Realization T1 C L) :
    ¬ HasElementaryIntegralAnyConstants L (ρ.ρ (θ / X)) := by
  have h := risch_sound T1 (θ / X) ρ
  rw [expx_over_x_risch] at h
  exact h

theorem expx_one_plus_x_answer_bool : isIntWith (X * θ) (risch T1 (θ * (1 + X))) = true := by
  decide +kernel

/-- **`∫ eˣ(1 + x)`: `risch` answers `integral` with `v = x·eˣ`.** -/
theorem expx_one_plus_x_risch :
    ∃ c hc, risch T1 (θ * (1 + X)) = .integral c hc ∧ c.v = X * θ :=
  eq_integral_of expx_one_plus_x_answer_bool

/-- `eˣ(1 + x)` has an elementary integral in every realization of `ℚ(x)(eˣ)` (no regularity
needed: the certificate is checked). -/
theorem expx_one_plus_x_elementary {C L : Type} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ρ : Realization T1 C L) :
    HasElementaryIntegral L (ρ.ρ (θ * (1 + X))) := by
  obtain ⟨c, hc, h, -⟩ := expx_one_plus_x_risch
  exact integral_holds c hc ρ

end Risch.Test.ExitExamples

/-! ## ADR 0040 A3: NV-E (signed off as draft v3's `KernelA3.lean`) -/

namespace Risch.Analytic.KernelA3

open Risch.Analytic Risch.Build
open scoped Differential
open Filter Topology

/-- `exp(−x²)`. -/
def eG : Expr := .exp (.neg (.zpow .x 2))

def isNE {e : Expr} : ExprResult e → Bool
  | .ran _ _ _ .notElementary => true
  | _ => false

theorem exists_of_isNE {e : Expr} (h : isNE (integrateExpr e) = true) :
    ∃ c o h, integrateExpr e = .ran c o h .notElementary := by
  revert h
  generalize integrateExpr e = r
  rcases r with ⟨c, o, h, r⟩ | _ | _ <;> simp [isNE]
  cases r <;> simp_all

-- **Item 2 (L-5), `e = 0`:** `integrateExpr` does not answer `notElementary` on `0`.
#guard isNE (integrateExpr (.rat 0)) == false

/-- `integrateExpr` answers `notElementary` on `exp(−x²)` (kernel). -/
theorem gauss_isNE : isNE (integrateExpr eG) = true := by decide +kernel

/-- **NV-E.** At **every** real `r`, `t ↦ e^{−t²}` near `r` is the restriction of a function `F`
analytic at `r`, and no elementary germ at `r` is an antiderivative of `F`: A3-H on a run. -/
theorem gauss_real_not_elementary (r : ℝ) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r),
      (∀ᶠ t : ℝ in 𝓝 r, F t = (Risch.Interval.realValAt t eG : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨c, o, h, hr⟩ := exists_of_isNE gauss_isNE
  refine integrateExpr_notElementary_real eG c o h hr r ?_
  intro c hc
  simp [eG, Expr.conditions, Expr.subterms, Expr.post, Expr.ins] at hc
  subst hc
  trivial

end Risch.Analytic.KernelA3
