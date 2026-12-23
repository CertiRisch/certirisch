import Risch.Display.Radical
import Risch.G0K.Answer

/-!
# The meaning of the curve variable `y` and the curve checker `checkC` (ADR 0074 §17.4; signed by the lead 2026-12-23)

New definitions only, on top of the constructor change (`DExpr.y` inert in every existing definition): nothing
signed earlier changes meaning. Signed as drafted (DraftAll v1) with amendment (A), `IsBranch`'s fifth condition
(every coefficient of `F` defined on `I`; without it `IsBranch.hasDerivAt` is false: `Test/DisplayCurve.lean`,
`hasDerivAt_needs_coeffs`). The checker `checkC` and its reading D-YS (`checkC_antiderivAlongY`) are below.

- **D-Y1** `CurveQ`: `F(x, y) = Σᵢ Fᵢ(x)·yⁱ`, coefficients in `ℚ[X]`, lowest first; `ev`, `evx`, `evy` over `ℝ`.
- **D-Y2** `IsBranch C I yb`: `I` open, `yb` continuous on `I`, on the curve and off its `y`-critical points
  (the analytic session's review: continuity, not differentiability; `I` open, no convexity).
- **Lemma** `IsBranch.hasDerivAt`: the implicit derivative `yb′ = −F_x/F_y` (a one-variable implicit-function
  argument).
- **D-Y3** `DExpr.valY env yb t`: `val` with `.y` read as `yb t`.
- **D-Y4** `DExpr.DefinedAtY env yb t`: `DefinedAt` with `.y` defined.
- **D-Y5** `DForm.AntiderivOnY`: along every real branch of `C` on `I`, defined and differentiating to the integrand.
  Root sums are out of v0 (`d.sums = []`).
- **Agreement:** on a `y`-free formula (`hasY = false`), `valY = val` and `DefinedAtY ↔ DefinedAt`.
- **Non-vacuity:** `y² = x`, `yb = √t` on `(0, ∞)` is a branch.
-/

open Polynomial

namespace Risch.Printed

/-- **D-Y1.** A curve `F(x, y) = Σᵢ Fᵢ(x)·yⁱ = 0`, by its coefficients in `y` (lowest first), each in `ℚ(x)` (`Lvl 0`, the
checker's own type: one curve, read by both; the analytic session's review). The checker accepts only polynomial
coefficients (`polyCoeffs`), as a typed input's `F` has. -/
structure CurveQ where
  F : List (Risch.Lvl 0)

namespace CurveQ

open Risch.Display in
/-- `F(t, u)` over `ℝ`. -/
noncomputable def ev (C : CurveQ) (t u : ℝ) : ℝ :=
  ∑ i : Fin C.F.length, evalQ (C.F.get i) t * u ^ (i : ℕ)

open Risch.Display in
/-- `∂F/∂x (t, u)`: the coefficients' derivatives (the level-0 derivation, `d/dx`). -/
noncomputable def evx (C : CurveQ) (t u : ℝ) : ℝ :=
  ∑ i : Fin C.F.length, evalQ ((Risch.TowerK.base : Risch.TowerK ℚ 0).D (C.F.get i)) t * u ^ (i : ℕ)

open Risch.Display in
/-- `∂F/∂y (t, u)`. -/
noncomputable def evy (C : CurveQ) (t u : ℝ) : ℝ :=
  ∑ i : Fin C.F.length, (i : ℝ) * evalQ (C.F.get i) t * u ^ ((i : ℕ) - 1)

end CurveQ

/-- **D-Y2.** A real branch of the curve `C` on `I`: `I` open, `yb` continuous on `I`, on the curve, and off its
`y`-critical points (`∂F/∂y ≠ 0`), and every coefficient of `F` defined on `I` (its reduced denominator nonzero at
each point; the lead, 2026-12-23, option (A), after the counterexample `Test`'s `hasDerivAt_needs_coeffs`). Continuity only: the typed-curve readings provide continuous branches, and
differentiability is proved (`IsBranch.hasDerivAt`). -/
def IsBranch (C : CurveQ) (I : Set ℝ) (yb : ℝ → ℝ) : Prop :=
  IsOpen I ∧ ContinuousOn yb I ∧ (∀ t ∈ I, C.ev t (yb t) = 0 ∧ C.evy t (yb t) ≠ 0) ∧
    ∀ t ∈ I, ∀ c ∈ C.F, ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0

end Risch.Printed

namespace Risch.Display.Curve
open Polynomial Risch Risch.G0K Risch.Display
open scoped Differential

/-- A polynomial, as a rational function, is good everywhere, with its polynomial value. -/
theorem goodG_alg (f : ℚ →+* ℝ) (z : ℝ) (p : ℚ[X]) :
    GoodG f z (algebraMap ℚ[X] (RatFunc ℚ) p) ∧ RatFunc.eval f z (algebraMap ℚ[X] (RatFunc ℚ) p) = p.eval₂ f z := by
  refine ⟨by simp [GoodG, RatFunc.denom_algebraMap], ?_⟩
  simp [RatFunc.eval, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

/-- `evalQ c` has derivative `evalQ (D c)` at every point where `c`'s reduced denominator does not vanish. -/
theorem hasDerivAt_evalQ (c : Lvl 0) (t : ℝ) (hc : GoodQ t c) :
    HasDerivAt (fun s => evalQ c s) (evalQ ((TowerK.base : TowerK ℚ 0).D c) t) t := by
  set r := toRK c with hr
  set p := r.num
  set q := r.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  have hqt : q.eval₂ (algebraMap ℚ ℝ) t ≠ 0 := hc
  -- the function is p/q
  have hfun : (fun s => evalQ c s) = fun s => p.eval₂ (algebraMap ℚ ℝ) s / q.eval₂ (algebraMap ℚ ℝ) s := by
    funext s; rw [evalQ_eq]; rfl
  -- the value: ratDeriv r = (p'q − pq')/q²
  have hD : toRK ((TowerK.base : TowerK ℚ 0).D c) = ratDeriv r := by
    have := toRK_D (K := ℚ) c
    exact this
  have hrm : r = RatFunc.mk p q := by rw [RatFunc.mk_eq_div]; exact (RatFunc.num_div_denom r).symm
  have hval : evalQ ((TowerK.base : TowerK ℚ 0).D c) t =
      ((derivative p).eval₂ (algebraMap ℚ ℝ) t * q.eval₂ (algebraMap ℚ ℝ) t -
        p.eval₂ (algebraMap ℚ ℝ) t * (derivative q).eval₂ (algebraMap ℚ ℝ) t) /
        q.eval₂ (algebraMap ℚ ℝ) t ^ 2 := by
    rw [evalQ_eq, hD, hrm, ratDeriv_mk p q hq0, ratDerivAux]
    set f := algebraMap ℚ ℝ
    have a1 := goodG_alg f t (derivative p)
    have a2 := goodG_alg f t q
    have a3 := goodG_alg f t p
    have a4 := goodG_alg f t (derivative q)
    have m1 := goodG_mul f t a1.1 a2.1
    have m2 := goodG_mul f t a3.1 a4.1
    have n2 := goodG_neg f t m2.1
    have s1 := goodG_add f t m1.1 n2.1
    have pw := goodG_pow f t a2.1 2
    have pw0 : RatFunc.eval f t (algebraMap ℚ[X] (RatFunc ℚ) q ^ 2) ≠ 0 := by
      rw [pw.2, a2.2]; exact pow_ne_zero _ hqt
    have iv := goodG_inv f t pw.1 pw0
    have fin := goodG_mul f t s1.1 iv.1
    rw [div_eq_mul_inv, sub_eq_add_neg, fin.2, s1.2, iv.2, pw.2, m1.2, n2.2, m2.2, a1.2, a2.2, a3.2, a4.2]
    ring
  rw [hfun, hval]
  have hp := (Polynomial.hasDerivAt_aeval p t)
  have hq := (Polynomial.hasDerivAt_aeval q t)
  simp only [Polynomial.aeval_def] at hp hq
  exact hp.div hq hqt

end Risch.Display.Curve

namespace Risch.Printed

/-- **The implicit derivative.** A branch is differentiable on `I`, with `yb′ = −F_x/F_y`. Proof: for `s ∈ I`,
`0 = F(s, yb s) − F(t, yb t) = Σ (Fᵢ(s) − Fᵢ(t))·(yb s)ⁱ + (yb s − yb t)·P(yb s)`, with `P(u) = Σ Fᵢ(t)·Σ_{j<i} uʲ·(yb t)^{i−1−j}`
(`geom_sum₂_mul`), continuous, and `P(yb t) = F_y(t, yb t) ≠ 0`; so the slope of `yb` is
`−Σ slope(Fᵢ)·(yb s)ⁱ / P(yb s)`, which tends to `−F_x/F_y` because each coefficient is differentiable at `t`
(`hasDerivAt_evalQ`, using the fifth condition) and `yb` is continuous at `t`. -/
theorem IsBranch.hasDerivAt {C : CurveQ} {I : Set ℝ} {yb : ℝ → ℝ} (h : IsBranch C I yb) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt yb (-(C.evx t (yb t)) / C.evy t (yb t)) t := by
  open Risch.Display Risch.Display.Curve Filter Topology in
  obtain ⟨hI, hc, hon, hden⟩ := h
  set n := C.F.length
  let a : Fin n → ℝ → ℝ := fun i s => evalQ (C.F.get i) s
  let a' : Fin n → ℝ := fun i => evalQ ((Risch.TowerK.base : Risch.TowerK ℚ 0).D (C.F.get i)) t
  let G : ℕ → ℝ → ℝ := fun i u => ∑ j ∈ Finset.range i, u ^ j * yb t ^ (i - 1 - j)
  let P : ℝ → ℝ := fun u => ∑ i : Fin n, a i t * G i u
  have hIn : I ∈ 𝓝 t := hI.mem_nhds ht
  have hyc : ContinuousAt yb t := hc.continuousAt hIn
  have hda : ∀ i, HasDerivAt (a i) (a' i) t := fun i =>
    hasDerivAt_evalQ _ t ((goodQ_iff_denNe0 (fun _ => 0) _ t).mpr (hden t ht _ (List.get_mem _ _)))
  have hP : Continuous P := by simp only [P, G]; fun_prop
  have hPt : P (yb t) = C.evy t (yb t) := by
    simp only [P, G, CurveQ.evy, geom_sum₂_self]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [a]; ring
  have hPt0 : P (yb t) ≠ 0 := by rw [hPt]; exact (hon t ht).2
  have hPne : ∀ᶠ s in 𝓝 t, P (yb s) ≠ 0 := (hP.continuousAt.comp hyc).eventually_ne hPt0
  -- the slope, where the curve holds and `P ≠ 0`
  have key : ∀ s ∈ I, (yb s - yb t) * P (yb s) = -(∑ i : Fin n, (a i s - a i t) * yb s ^ (i : ℕ)) := by
    intro s hs
    have e1 : ∑ i : Fin n, a i s * yb s ^ (i : ℕ) = 0 := (hon s hs).1
    have e0 : ∑ i : Fin n, a i t * yb t ^ (i : ℕ) = 0 := (hon t ht).1
    have hL : (yb s - yb t) * P (yb s) = ∑ i : Fin n, a i t * yb s ^ (i : ℕ) - ∑ i : Fin n, a i t * yb t ^ (i : ℕ) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [G]; rw [← mul_sub, ← geom_sum₂_mul]; ring
    have hR : -(∑ i : Fin n, (a i s - a i t) * yb s ^ (i : ℕ)) =
        ∑ i : Fin n, a i t * yb s ^ (i : ℕ) - ∑ i : Fin n, a i s * yb s ^ (i : ℕ) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [hL, hR, e1, e0]
  have hT : Tendsto (fun s => -(∑ i : Fin n, slope (a i) t s * yb s ^ (i : ℕ)) / P (yb s)) (𝓝[≠] t)
      (𝓝 (-(C.evx t (yb t)) / C.evy t (yb t))) := by
    rw [← hPt]
    have hy' : Tendsto yb (𝓝[≠] t) (𝓝 (yb t)) := hyc.tendsto.mono_left nhdsWithin_le_nhds
    have hsum : Tendsto (fun s => ∑ i : Fin n, slope (a i) t s * yb s ^ (i : ℕ)) (𝓝[≠] t)
        (𝓝 (∑ i : Fin n, a' i * yb t ^ (i : ℕ))) :=
      tendsto_finsetSum _ fun i _ => (hasDerivAt_iff_tendsto_slope.mp (hda i)).mul (hy'.pow _)
    exact hsum.neg.div ((hP.continuousAt.tendsto).comp hy') hPt0
  refine hasDerivAt_iff_tendsto_slope.mpr (hT.congr' ?_)
  filter_upwards [nhdsWithin_le_nhds hIn, nhdsWithin_le_nhds hPne, self_mem_nhdsWithin] with s hs hp hst
  have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
  have k := key s hs
  simp only [slope_def_field]
  rw [div_eq_div_iff hp hst']
  have : ∑ i : Fin n, (a i s - a i t) / (s - t) * yb s ^ (i : ℕ) * (s - t) =
      ∑ i : Fin n, (a i s - a i t) * yb s ^ (i : ℕ) := by
    refine Finset.sum_congr rfl fun i _ => ?_; field_simp
  rw [neg_mul, Finset.sum_mul, this, ← k]

namespace DExpr

/-- Does the formula mention the curve variable `y`? -/
def hasY : DExpr → Bool
  | .y => true
  | .x | .param _ | .rat _ | .pi | .algRoot _ _ => false
  | .add a b | .mul a b => hasY a || hasY b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sin a | .cos a | .tan a | .cot a
  | .sec a | .csc a | .sinh a | .cosh a | .tanh a | .coth a | .sech a | .csch a | .arctan a | .arcsin a
  | .arccos a | .floor a => hasY a

/-- **D-Y3.** The value along a branch `yb`: `val`, with `y` read as `yb t`. -/
noncomputable def valY (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : DExpr → ℝ
  | .y => yb t
  | .x => t
  | .param i => env i
  | .rat q => q
  | .pi => Real.pi
  | .add a b => valY env yb t a + valY env yb t b
  | .mul a b => valY env yb t a * valY env yb t b
  | .neg a => -valY env yb t a
  | .inv a => (valY env yb t a)⁻¹
  | .zpow a k => valY env yb t a ^ k
  | .rpow a q => Real.rpow (valY env yb t a) q
  | .exp a => Real.exp (valY env yb t a)
  | .log a => Real.log (valY env yb t a)
  | .abs a => |valY env yb t a|
  | .sin a => Real.sin (valY env yb t a)
  | .cos a => Real.cos (valY env yb t a)
  | .tan a => Real.sin (valY env yb t a) / Real.cos (valY env yb t a)
  | .cot a => Real.cos (valY env yb t a) / Real.sin (valY env yb t a)
  | .sec a => (Real.cos (valY env yb t a))⁻¹
  | .csc a => (Real.sin (valY env yb t a))⁻¹
  | .sinh a => Real.sinh (valY env yb t a)
  | .cosh a => Real.cosh (valY env yb t a)
  | .tanh a => Real.tanh (valY env yb t a)
  | .coth a => (Real.tanh (valY env yb t a))⁻¹
  | .sech a => (Real.cosh (valY env yb t a))⁻¹
  | .csch a => (Real.sinh (valY env yb t a))⁻¹
  | .arctan a => Real.arctan (valY env yb t a)
  | .arcsin a => Real.arcsin (valY env yb t a)
  | .arccos a => Real.arccos (valY env yb t a)
  | .floor a => (Int.floor (valY env yb t a) : ℝ)
  | .algRoot P k => (realRoots P).getD k 0

/-- **D-Y4.** Where the value is meant along the branch: `DefinedAt`'s conditions on `valY`, and `y` defined. -/
def DefinedAtY (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : DExpr → Prop
  | .y => True
  | .x | .param _ | .rat _ | .pi => True
  | .add a b | .mul a b => DefinedAtY env yb t a ∧ DefinedAtY env yb t b
  | .neg a | .exp a | .abs a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a | .floor a =>
    DefinedAtY env yb t a
  | .inv a => DefinedAtY env yb t a ∧ valY env yb t a ≠ 0
  | .zpow a k => DefinedAtY env yb t a ∧ (0 ≤ k ∨ valY env yb t a ≠ 0)
  | .rpow a _ | .log a => DefinedAtY env yb t a ∧ 0 < valY env yb t a
  | .tan a | .sec a => DefinedAtY env yb t a ∧ Real.cos (valY env yb t a) ≠ 0
  | .cot a | .csc a => DefinedAtY env yb t a ∧ Real.sin (valY env yb t a) ≠ 0
  | .coth a | .csch a => DefinedAtY env yb t a ∧ valY env yb t a ≠ 0
  | .arcsin a | .arccos a => DefinedAtY env yb t a ∧ |valY env yb t a| < 1
  | .algRoot P k => P ≠ 0 ∧ k < (realRoots P).length

/-- **Agreement:** on a formula without `y`, the branch does not matter: `valY = val`. -/
theorem valY_eq_val (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : ∀ a : DExpr, a.hasY = false → a.valY env yb t = a.val env t := by
  intro a
  induction a with
  | y => intro h; simp [hasY] at h
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [hasY, Bool.or_eq_false_iff] at h; simp [valY, val, iha h.1, ihb h.2]
  | _ => first
    | (intro _; rfl)
    | (rename_i ih; intro h; simp only [hasY] at h; simp [valY, val, ih h])

/-- **Agreement:** on a formula without `y`, `DefinedAtY ↔ DefinedAt`. -/
theorem definedAtY_iff (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) :
    ∀ a : DExpr, a.hasY = false → (a.DefinedAtY env yb t ↔ a.DefinedAt env t) := by
  intro a
  induction a with
  | y => intro h; simp [hasY] at h
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [hasY, Bool.or_eq_false_iff] at h; simp [DefinedAtY, DefinedAt, iha h.1, ihb h.2]
  | _ => first
    | (intro _; rfl)
    | (rename_i ih; intro h; simp only [hasY] at h; simp [DefinedAtY, DefinedAt, ih h, valY_eq_val env yb t _ h])

end DExpr

/-- **D-Y5.** The claim a printed typed-curve answer `d` makes about the integrand `fD` on `I`: along **every** real
branch of `C` on `I`, `d` is defined at each point of `I` and its value has `fD`'s value as its derivative. Root sums
are not covered in v0 (`d.sums = []`). The status wording: "along each real branch of F on this interval"; never
printed for an interval with no real branch (the lead's adopted recommendations). -/
def DForm.AntiderivOnY (env : ℕ → ℝ) (C : CurveQ) (d : DForm) (fD : DExpr) (I : Set ℝ) : Prop :=
  d.sums = [] ∧ ∀ yb, IsBranch C I yb → ∀ t ∈ I,
    d.main.DefinedAtY env yb t ∧ HasDerivAt (fun s => d.main.valY env yb s) (fD.valY env yb t) t

/-- **D-Y5′.** The claim along one branch `yb` (`AntiderivOnY` is it for every branch): the reading theorem gives it
for each branch on which the conditions hold (the analytic session's review: strictly stronger than requiring the
conditions on every branch). -/
def DForm.AntiderivAlongY (env : ℕ → ℝ) (d : DForm) (fD : DExpr) (I : Set ℝ) (yb : ℝ → ℝ) : Prop :=
  d.sums = [] ∧ ∀ t ∈ I,
    d.main.DefinedAtY env yb t ∧ HasDerivAt (fun s => d.main.valY env yb s) (fD.valY env yb t) t

open Risch.Display Risch.G0K in
/-- **Non-vacuity:** `y² = x` (`F = −x + y²`) has the branch `√t` on `(0, ∞)`. -/
theorem isBranch_sqrt : IsBranch ⟨[-(Risch.LvlK.x 0), 0, 1]⟩ (Set.Ioi 0) Real.sqrt := by
  have gx : ∀ t, GoodQ t (Risch.LvlK.x 0) := fun t => by rw [GoodQ, toRK_x]; exact (goodG_X _ t).1
  have hx : ∀ t, evalQ (Risch.LvlK.x 0) t = t := fun t => by rw [evalQ_eq, toRK_x]; exact (goodG_X _ t).2
  have hneg : ∀ t, evalQ (-(Risch.LvlK.x 0)) t = -t := fun t => by rw [(goodQ_neg t (gx t)).2, hx]
  refine ⟨isOpen_Ioi, Real.continuous_sqrt.continuousOn, fun t ht => ?_, fun t _ c hc => ?_⟩
  swap
  · refine (goodQ_iff_denNe0 (fun _ => 0) c t).mp ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    exacts [(goodQ_neg t (gx t)).1, goodQ_zero t, (goodQ_one t).1]
  have ht' : (0 : ℝ) < t := ht
  constructor
  · simp [CurveQ.ev, Fin.sum_univ_three, hneg, evalQ_zero t, (goodQ_one t).2, Real.sq_sqrt ht'.le]
  · simp [CurveQ.evy, Fin.sum_univ_three, evalQ_zero t, (goodQ_one t).2, (Real.sqrt_pos.mpr ht').ne']

end Risch.Printed

/-!
# DRAFT (scratch): the curve checker `checkC` (DRAFT.md §10, D-Y6–D-Y8), computable, with its guards

The derivative is taken in the encoding `ℚ(x)[y]/(F)`: `D(Σ cᵢ yⁱ) = Σ (cᵢ′ yⁱ + i·cᵢ·yⁱ⁻¹·y′)`, with
`y′ = −F_x·W` and `W` the witness for `(F_y)⁻¹`, checked by multiplying (rule 9c). No gcd in the check.
-/

namespace Risch.Display.Curve

open Risch Risch.Printed Risch.Display

/-- **D-Y6.** The checker reads the meaning's curve (`CurveQ`: coefficients in `ℚ(x)`, lowest first; `n = deg_y F`). -/
abbrev CurveC := Risch.Printed.CurveQ

end Risch.Display.Curve

namespace Risch.Printed.CurveQ
open Risch Risch.Display
def n (C : CurveQ) : ℕ := C.F.length - 1
def lead (C : CurveQ) : Lvl 0 := C.F.getD C.n 0
/-- `F_x = Σ Fᵢ′ yⁱ` and `F_y = Σ i·Fᵢ·yⁱ⁻¹`, as elements (unreduced). -/
def Fx (C : CurveQ) : RElt := C.F.map fun c => (TowerK.base : TowerK ℚ 0).D c
def Fy (C : CurveQ) : RElt := (List.range C.n).map fun i => ((i + 1 : ℕ) : Lvl 0) * C.F.getD (i + 1) 0
/-- Every coefficient is a polynomial (denominator 1), as a typed input's `F`. -/
def polyCoeffs (C : CurveQ) : Bool := C.F.all fun c => (show Frac ℚ from c).1.den == 1
end Risch.Printed.CurveQ

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display

/-- `yⁿ = −(Σ_{i<n} Fᵢ yⁱ)/Fₙ`, applied from the top: an element of any length reduced to length `n`. -/
def reduce (C : CurveC) (v : RElt) : RElt := Id.run do
  let n := C.n
  let mut w := v
  for k in (List.range (v.length)).reverse do
    if n ≤ k then
      let c := w.coef k / C.lead
      -- subtract c·y^{k−n}·F
      w := (List.range (max w.length (k + 1))).map fun i =>
        if k - n ≤ i ∧ i ≤ k then w.coef i - c * C.F.getD (i - (k - n)) 0 else w.coef i
  return (List.range n).map w.coef

/-- The product, reduced. -/
def mulC (C : CurveC) (v w : RElt) : RElt :=
  reduce C ((List.range (v.length + w.length)).map fun k =>
    ((List.range (k + 1)).map fun i => v.coef i * w.coef (k - i)).sum)

def powC (C : CurveC) (v : RElt) : ℕ → RElt
  | 0 => [1]
  | m + 1 => mulC C (powC C v m) v

/-- Equal in the quotient: the first `n` coefficients agree. -/
def eqC (C : CurveC) (v w : RElt) : Bool :=
  let v' := reduce C v
  let w' := reduce C w
  (List.range C.n).all fun i => v'.coef i == w'.coef i

/-- An inverse: of a `y`-free element directly, otherwise a witness from `wit` checked by multiplying. -/
def invC (C : CurveC) (wit : List RElt) (v : RElt) : Option RElt :=
  if (List.range C.n).all (fun i => i == 0 || v.coef i == 0) then
    if v.coef 0 == 0 then none else some [(v.coef 0)⁻¹]
  -- reduced: a witness may carry multiples of F (the analytic session's forgery: y⁻¹ + F, unreduced, made eqC drop
  -- its top coefficients)
  else (wit.find? (fun w => eqC C (mulC C v w) [1])).map (reduce C)

/-- **D-Y6.** The encoding: `x`, rationals, `y`, `+ · −`, integer powers; inverses of `y`-free elements directly,
of the others by a witness from `wit` (checked by multiplying). Everything else: `none`. -/
def encC (C : CurveC) (wit : List RElt) : DExpr → Option RElt
  | .x => some [LvlK.x 0]
  | .rat q => some [LvlK.const q]
  | .y => some (reduce C [0, 1])
  | .add a b => do pure (RElt.add (← encC C wit a) (← encC C wit b))
  | .neg a => do pure (RElt.neg (← encC C wit a))
  | .mul a b => do pure (mulC C (← encC C wit a) (← encC C wit b))
  | .inv a => do invC C wit (← encC C wit a)
  | .zpow a k => do
    let v ← encC C wit a
    if 0 ≤ k then pure (powC C v k.toNat) else
    pure (powC C (← invC C wit v) k.natAbs)
  | _ => none

/-- **D-Y7.** The derivation of `ℚ(x)[y]/(F)` with `y′ = −F_x·W`. -/
def derivC (C : CurveC) (W : RElt) (v : RElt) : RElt :=
  let yp := RElt.neg (mulC C (reduce C C.Fx) W)
  let d0 : RElt := v.map fun c => (TowerK.base : TowerK ℚ 0).D c
  let d1 : RElt := (List.range (v.length - 1)).map fun i => ((i + 1 : ℕ) : Lvl 0) * v.coef (i + 1)
  RElt.add (reduce C d0) (mulC C d1 yp)

/-- **D-Y8.** The check: no root sums, `n ≥ 1`, `Fₙ ≠ 0`, `W` inverts `F_y`, and the display's derivative is the
integrand in the quotient. -/
def checkC (d : DForm) (fD : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : Bool :=
  d.sums.isEmpty && 1 ≤ C.n && C.lead != 0 && C.polyCoeffs && eqC C (mulC C (reduce C C.Fy) W) [1] &&
    match encC C wit d.main, encC C wit fD with
    | some v, some f => eqC C (derivC C W v) f
    | _, _ => false


/-- `x` and the rational constants in `ℚ(x)` (shorthands for the proofs and the guards). -/
def X0 : Lvl 0 := LvlK.x 0
def q (r : ℚ) : Lvl 0 := LvlK.const r

end Risch.Display.Curve

/-! ## D-YS: the reading theorem (signed 2026-12-23) -/

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display

/-- A condition read along a branch `yb` (`Cond.Holds` with `y` read as `yb t`). -/
def Cond.HoldsY (env : ℕ → ℝ) (yb : ℝ → ℝ) (t : ℝ) : Cond → Prop
  | .ne0 a => a.valY env yb t ≠ 0
  | .pos a => 0 < a.valY env yb t
  | .cosNe0 a => Real.cos (a.valY env yb t) ≠ 0
  | .sinNe0 a => Real.sin (a.valY env yb t) ≠ 0
  | .absLt1 a => |a.valY env yb t| < 1
  | .nonInt a => ∀ n : ℤ, a.valY env yb t ≠ n
  | .rootOK P k => P ≠ 0 ∧ k < (realRoots P).length
  | .denNe0 c => ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0

/-- `defCond`, with the curve variable defined (`.y ↦ []`): the conditions of a typed display along a branch. -/
def defCondY : DExpr → List Cond
  | .y => []
  | .x | .param _ | .rat _ | .pi => []
  | .algRoot P k => [.rootOK P k]
  | .add a b | .mul a b => defCondY a ++ defCondY b
  | .neg a | .exp a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a => defCondY a
  | .inv a => .ne0 a :: defCondY a
  | .zpow a k => (if k < 0 then [.ne0 a] else []) ++ defCondY a
  | .rpow a _ | .log a => .pos a :: defCondY a
  | .abs a => .ne0 a :: defCondY a
  | .tan a | .sec a => .cosNe0 a :: defCondY a
  | .cot a | .csc a => .sinNe0 a :: defCondY a
  | .coth a | .csch a => .ne0 a :: defCondY a
  | .arcsin a | .arccos a => .absLt1 a :: defCondY a
  | .floor a => .nonInt a :: defCondY a

/-- The conditions of a checked typed answer, along the branch: the display's and the integrand's, every witness's
denominators, the curve's coefficients' denominators, and `Fₙ(t) ≠ 0` (the denominator of `1/Fₙ`, which `reduce`
divides by: decision 2's introduced denominator). -/
def condsC (d : DForm) (fD : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : List Cond :=
  defCondY d.main ++ defCondY fD ++ witConds (W :: wit) ++ C.F.map Cond.denNe0 ++ [.denNe0 C.lead⁻¹]

end Risch.Display.Curve

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display

/-- One step of `reduce`: subtract `(w_k/Fₙ)·y^{k−n}·F`. -/
def rstep (C : CurveC) (w : RElt) (k : ℕ) : RElt :=
  (List.range (max w.length (k + 1))).map fun i =>
    if k - C.n ≤ i ∧ i ≤ k then w.coef i - w.coef k / C.lead * C.F.getD (i - (k - C.n)) 0 else w.coef i

theorem forIn_eq_foldl' {l : List ℕ} {init : RElt} {f : ℕ → RElt → Id (ForInStep RElt)} {g : ℕ → RElt → RElt}
    (h : ∀ a b, f a b = pure (.yield (g a b))) : forIn l init f = pure (l.foldl (fun b a => g a b) init) := by
  rw [show f = fun a b => pure (.yield (g a b)) from funext₂ h]
  exact List.forIn_pure_yield_eq_foldl _ _

theorem reduce_eq (C : CurveC) (v : RElt) :
    reduce C v = (List.range C.n).map
      (((List.range v.length).reverse.foldl (fun w k => if C.n ≤ k then rstep C w k else w) v).coef) := by
  simp only [reduce, Id.run]
  rw [forIn_eq_foldl' (g := fun k w => if C.n ≤ k then rstep C w k else w) (fun a b => by split_ifs <;> rfl)]
  rfl

open Risch.G0K in
theorem good_x (t : ℝ) : GoodQ t X0 ∧ evalQ X0 t = t := by
  have := goodG_X (algebraMap ℚ ℝ) t
  exact ⟨by rw [GoodQ, X0, toRK_x]; exact this.1, by rw [evalQ_eq, X0, toRK_x]; exact this.2⟩

open Risch.G0K in
theorem good_q (t : ℝ) (r : ℚ) : GoodQ t (q r) ∧ evalQ (q r) t = r := by
  have := goodG_C (algebraMap ℚ ℝ) t r
  exact ⟨by rw [GoodQ, q, toRK_const]; exact this.1, by rw [evalQ_eq, q, toRK_const, this.2]; rfl⟩

section PolyEval
open Polynomial Risch.G0K

variable (t : ℝ)

/-- `v`'s coefficients at `t`, as a real polynomial in `y` (all of `v`'s coefficients, reduced or not). -/
noncomputable def polyAt (v : RElt) : ℝ[X] :=
  ∑ i ∈ Finset.range v.length, Polynomial.C (evalQ (v.coef i) t) * X ^ i

theorem coeff_polyAt (v : RElt) (k : ℕ) : (polyAt t v).coeff k = evalQ (v.coef k) t := by
  simp only [polyAt, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coef_beyond v (by simpa using h), evalQ_zero]

theorem polyAt_ext {v w : RElt} (h : ∀ k, evalQ (v.coef k) t = evalQ (w.coef k) t) : polyAt t v = polyAt t w :=
  Polynomial.ext fun k => by rw [coeff_polyAt, coeff_polyAt, h]

/-- Every coefficient good at `t`. -/
def GoodL (v : RElt) : Prop := ∀ i, GoodQ t (v.coef i)

theorem goodL_of_mem {v : RElt} (h : ∀ c ∈ v, GoodQ t c) : GoodL t v := by
  intro i
  rw [coef_getD]
  rcases lt_or_ge i v.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; exact goodQ_zero t

theorem polyAt_add {v w : RElt} (hv : GoodL t v) (hw : GoodL t w) :
    GoodL t (RElt.add v w) ∧ polyAt t (RElt.add v w) = polyAt t v + polyAt t w := by
  refine ⟨fun i => by rw [coef_add]; exact (goodQ_add t (hv i) (hw i)).1, Polynomial.ext fun k => ?_⟩
  rw [coeff_add, coeff_polyAt, coeff_polyAt, coeff_polyAt, coef_add, (goodQ_add t (hv k) (hw k)).2]

theorem polyAt_neg {v : RElt} (hv : GoodL t v) :
    GoodL t (RElt.neg v) ∧ polyAt t (RElt.neg v) = -polyAt t v := by
  refine ⟨fun i => by rw [coef_neg]; exact (goodQ_neg t (hv i)).1, Polynomial.ext fun k => ?_⟩
  rw [coeff_neg, coeff_polyAt, coeff_polyAt, coef_neg, (goodQ_neg t (hv k)).2]

theorem polyAt_single {c : Lvl 0} (hc : GoodQ t c) : GoodL t [c] ∧ polyAt t [c] = Polynomial.C (evalQ c t) := by
  refine ⟨goodL_of_mem t (by simpa using hc), ?_⟩
  simp [polyAt, RElt.coef]

/-- The raw product (before reducing). -/
def conv (v w : RElt) : RElt :=
  (List.range (v.length + w.length)).map fun k => ((List.range (k + 1)).map fun i => v.coef i * w.coef (k - i)).sum

theorem mulC_eq (C : CurveC) (v w : RElt) : mulC C v w = reduce C (conv v w) := rfl

theorem polyAt_conv {v w : RElt} (hv : GoodL t v) (hw : GoodL t w) :
    GoodL t (conv v w) ∧ polyAt t (conv v w) = polyAt t v * polyAt t w := by
  have hk : ∀ k, GoodQ t ((List.range (k + 1)).map fun i => v.coef i * w.coef (k - i)).sum ∧
      evalQ ((List.range (k + 1)).map fun i => v.coef i * w.coef (k - i)).sum t =
        ∑ i ∈ Finset.range (k + 1), evalQ (v.coef i) t * evalQ (w.coef (k - i)) t := by
    intro k
    obtain ⟨g, e⟩ := goodQ_fsum t (k + 1) _ fun i _ => (goodQ_mul t (hv i) (hw (k - i))).1
    exact ⟨g, by rw [e]; exact Finset.sum_congr rfl fun i _ => (goodQ_mul t (hv i) (hw (k - i))).2⟩
  refine ⟨fun i => ?_, Polynomial.ext fun k => ?_⟩
  · rw [conv, coef_map_range]; split_ifs
    · exact (hk i).1
    · exact goodQ_zero t
  · rw [coeff_polyAt, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (polyAt t v).coeff i *
      (polyAt t w).coeff j), conv, coef_map_range]
    simp only [coeff_polyAt]
    split_ifs with h
    · exact (hk k).2
    · rw [evalQ_zero]
      refine (Finset.sum_eq_zero fun i hi => ?_).symm
      rcases lt_or_ge i v.length with hi' | hi'
      · rw [coef_beyond w (by omega), evalQ_zero, mul_zero]
      · rw [coef_beyond v hi', evalQ_zero, zero_mul]

/-- The curve's coefficients are good at `t`. -/
def GoodF (C : CurveC) : Prop := ∀ j, GoodQ t (C.F.getD j 0)

theorem coef_F (C : CurveC) (j : ℕ) : RElt.coef C.F j = C.F.getD j 0 := rfl

/-- One step: `polyAt (rstep b m) = polyAt b − c·y^{m−n}·F`. -/
theorem rstep_spec (C : CurveC) (hF : GoodF t C) (hli : GoodQ t C.lead⁻¹) {b : RElt} (hb : GoodL t b) {m : ℕ}
    (hnm : C.n ≤ m) (hm : m < b.length) :
    (rstep C b m).length = b.length ∧ GoodL t (rstep C b m) ∧
    (∀ j, m < j → (rstep C b m).coef j = b.coef j) ∧
    (C.lead ≠ 0 → (rstep C b m).coef m = 0) ∧
    polyAt t (rstep C b m) =
      polyAt t b - Polynomial.C (evalQ (b.coef m / C.lead) t) * X ^ (m - C.n) * polyAt t C.F := by
  have hmax : max b.length (m + 1) = b.length := by omega
  have hc : GoodQ t (b.coef m / C.lead) := by rw [div_eq_mul_inv]; exact (goodQ_mul t (hb m) hli).1
  have hcoef : ∀ i, (rstep C b m).coef i =
      if m - C.n ≤ i ∧ i ≤ m then b.coef i - b.coef m / C.lead * C.F.getD (i - (m - C.n)) 0 else b.coef i := by
    intro i
    rw [rstep, coef_map_range, hmax]
    split_ifs with h1 h2 h2 <;> try rfl
    · omega
    · rw [coef_beyond b (by omega)]
  have hterm : ∀ i, GoodQ t (b.coef m / C.lead * C.F.getD (i - (m - C.n)) 0) ∧
      evalQ (b.coef m / C.lead * C.F.getD (i - (m - C.n)) 0) t =
        evalQ (b.coef m / C.lead) t * evalQ (C.F.getD (i - (m - C.n)) 0) t := fun i => goodQ_mul t hc (hF _)
  refine ⟨by simp [rstep, hmax], fun i => ?_, fun j hj => ?_, fun hl => ?_, Polynomial.ext fun k => ?_⟩
  · rw [hcoef]; split_ifs
    · exact (goodQ_add t (hb i) (goodQ_neg t (hterm i).1).1).1 |> fun g => by rw [sub_eq_add_neg]; exact g
    · exact hb i
  · rw [hcoef, ite_eq_right (by omega)]
  · rw [hcoef, if_pos (show m - C.n ≤ m ∧ m ≤ m from ⟨by omega, le_rfl⟩), show m - (m - C.n) = C.n by omega]
    change b.coef m - b.coef m / C.lead * C.lead = 0
    rw [div_mul_cancel₀ _ hl, sub_self]
  · rw [coeff_sub, mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_polyAt, coeff_polyAt, hcoef]
    simp only [coeff_polyAt, coef_F]
    split_ifs with h1 h2 h2
    · rw [sub_eq_add_neg, (goodQ_add t (hb k) (goodQ_neg t (hterm k).1).1).2, (goodQ_neg t (hterm k).1).2,
        (hterm k).2]; ring
    · omega
    · -- k > m: the curve's coefficient index is beyond `n`
      have : C.F.length ≤ k - (m - C.n) := by
        have : C.n = C.F.length - 1 := rfl
        omega
      rw [List.getD_eq_default _ _ this, evalQ_zero, mul_zero, sub_zero]
    · rw [mul_zero, sub_zero]


/-- The fold of `reduce`, processing `m − 1, …, 0`. -/
theorem fold_spec (C : CurveC) (hF : GoodF t C) (hli : GoodQ t C.lead⁻¹) (hl : C.lead ≠ 0) :
    ∀ (m : ℕ) (b : RElt), m ≤ b.length → GoodL t b → (∀ j, m ≤ j → C.n ≤ j → b.coef j = 0) →
      let r := (List.range m).foldr (fun k w => if C.n ≤ k then rstep C w k else w) b
      r.length = b.length ∧ GoodL t r ∧ (∀ j, C.n ≤ j → r.coef j = 0) ∧
        ∃ Q : ℝ[X], polyAt t r = polyAt t b - Q * polyAt t C.F := by
  intro m
  induction m with
  | zero => intro b _ hb hz; exact ⟨rfl, hb, fun j hj => hz j (Nat.zero_le _) hj, 0, by simp⟩
  | succ m ih =>
    intro b hmb hb hz
    simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    split_ifs with hnm
    · obtain ⟨hlen, hg, hhi, hzero, hp⟩ := rstep_spec t C hF hli hb hnm (by omega)
      obtain ⟨l2, g2, z2, Q, hQ⟩ := ih (rstep C b m) (by omega) hg (fun j hj hnj => by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact hzero hl
        · rw [hhi j hlt]; exact hz j hlt hnj)
      refine ⟨l2.trans hlen, g2, z2, Polynomial.C (evalQ (b.coef m / C.lead) t) * X ^ (m - C.n) + Q, ?_⟩
      rw [hQ, hp]; ring
    · exact ih b (by omega) hb (fun j hj hnj => hz j (by omega) hnj)

/-- **`reduce`** is `v` minus a multiple of `F` (so it has `v`'s value on the curve), and good. -/
theorem polyAt_reduce (C : CurveC) (hF : GoodF t C) (hli : GoodQ t C.lead⁻¹) (hl : C.lead ≠ 0) {v : RElt}
    (hv : GoodL t v) : GoodL t (reduce C v) ∧ ∃ Q : ℝ[X], polyAt t (reduce C v) = polyAt t v - Q * polyAt t C.F := by
  obtain ⟨-, hg, hz, Q, hQ⟩ := fold_spec t C hF hli hl v.length v le_rfl hv
    (fun j hj _ => coef_beyond v hj)
  rw [reduce_eq, List.foldl_reverse]
  have hcoef : ∀ k, RElt.coef ((List.range C.n).map
      ((List.range v.length).foldr (fun k w => if C.n ≤ k then rstep C w k else w) v).coef) k =
      ((List.range v.length).foldr (fun k w => if C.n ≤ k then rstep C w k else w) v).coef k := by
    intro k; rw [coef_map_range]; split_ifs with h
    · rfl
    · rw [hz k (by omega)]
  refine ⟨fun i => by rw [hcoef]; exact hg i, Q, ?_⟩
  rw [← hQ]; exact polyAt_ext t fun k => by rw [hcoef]

theorem length_reduce (C : CurveC) (v : RElt) : (reduce C v).length = C.n := by
  rw [reduce_eq]; simp

theorem coef_map (f : Lvl 0 → Lvl 0) (hf : f 0 = 0) (v : RElt) (i : ℕ) : RElt.coef (v.map f) i = f (v.coef i) := by
  rcases lt_or_ge i v.length with h | h
  · rw [coef_getD, coef_getD, List.getD_eq_getElem _ _ (by simpa using h), List.getD_eq_getElem _ _ h,
      List.getElem_map]
  · rw [coef_beyond _ (by simpa using h), coef_beyond _ h, hf]

theorem goodQ_natCast (m : ℕ) : GoodQ t (m : Lvl 0) ∧ evalQ (m : Lvl 0) t = m := by
  have h : toRK ((m : ℕ) : Lvl 0) = RatFunc.C (m : ℚ) := by rw [map_natCast, map_natCast]
  have g := goodG_C (algebraMap ℚ ℝ) t (m : ℚ)
  exact ⟨by rw [GoodQ, h]; exact g.1, by rw [evalQ_eq, h, g.2]; simp⟩

/-- The formal `y`-derivative's coefficients `(i + 1)·c_{i+1}` (`F_y`, and `derivC`'s `d1`). -/
theorem polyAt_dy {v : RElt} (hv : GoodL t v) (m : ℕ) (hm : v.length ≤ m + 1) :
    GoodL t ((List.range m).map fun i => ((i + 1 : ℕ) : Lvl 0) * v.coef (i + 1)) ∧
    polyAt t ((List.range m).map fun i => ((i + 1 : ℕ) : Lvl 0) * v.coef (i + 1)) = derivative (polyAt t v) := by
  refine ⟨fun i => ?_, Polynomial.ext fun k => ?_⟩
  · rw [coef_map_range]; split_ifs
    · exact (goodQ_mul t (goodQ_natCast t _).1 (hv _)).1
    · exact goodQ_zero t
  · rw [coeff_polyAt, coeff_derivative, coeff_polyAt, coef_map_range]
    split_ifs with h
    · rw [(goodQ_mul t (goodQ_natCast t _).1 (hv _)).2, (goodQ_natCast t _).2]; push_cast; ring
    · rw [evalQ_zero, coef_beyond v (by omega), evalQ_zero, zero_mul]

theorem eval_polyAt_F (C : CurveC) (u : ℝ) : (polyAt t C.F).eval u = C.ev t u := by
  simp only [polyAt, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, CurveQ.ev]
  rw [← Fin.sum_univ_eq_sum_range (fun i => evalQ (RElt.coef C.F i) t * u ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_getD, List.getD_eq_getElem _ _ i.2]; rfl

theorem eval_polyAt_Fx (C : CurveC) (u : ℝ) : (polyAt t C.Fx).eval u = C.evx t u := by
  simp only [polyAt, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, CurveQ.evx, CurveQ.Fx, List.length_map]
  rw [← Fin.sum_univ_eq_sum_range (fun i => evalQ (RElt.coef (C.F.map _) i) t * u ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_map _ (map_zero _), coef_getD, List.getD_eq_getElem _ _ i.2]; rfl

theorem eval_derivative_F (C : CurveC) (u : ℝ) : (derivative (polyAt t C.F)).eval u = C.evy t u := by
  simp only [polyAt, derivative_sum, derivative_C_mul_X_pow, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X,
    CurveQ.evy]
  rw [← Fin.sum_univ_eq_sum_range (fun i => evalQ (RElt.coef C.F i) t * (i : ℝ) * u ^ (i - 1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_getD, List.getD_eq_getElem _ _ i.2]; simp only [Fin.getElem_fin, List.get_eq_getElem]; ring

/-- Along the branch at `t`: what the checker's operations mean. -/
structure AtPt (C : CurveC) (u : ℝ) : Prop where
  F : GoodF t C
  li : GoodQ t C.lead⁻¹
  l : C.lead ≠ 0
  curve : (polyAt t C.F).eval u = 0

variable {t}

theorem eval_reduce {C : CurveC} {u : ℝ} (h : AtPt t C u) {v : RElt} (hv : GoodL t v) :
    GoodL t (reduce C v) ∧ (polyAt t (reduce C v)).eval u = (polyAt t v).eval u := by
  obtain ⟨g, Q, hQ⟩ := polyAt_reduce t C h.F h.li h.l hv
  exact ⟨g, by rw [hQ, eval_sub, eval_mul, h.curve, mul_zero, sub_zero]⟩

theorem eval_mulC {C : CurveC} {u : ℝ} (h : AtPt t C u) {v w : RElt} (hv : GoodL t v) (hw : GoodL t w) :
    GoodL t (mulC C v w) ∧ (polyAt t (mulC C v w)).eval u = (polyAt t v).eval u * (polyAt t w).eval u := by
  obtain ⟨g, e⟩ := polyAt_conv t hv hw
  obtain ⟨g2, e2⟩ := eval_reduce h g
  exact ⟨g2, by rw [mulC_eq, e2, e, eval_mul]⟩

theorem eval_eqC {C : CurveC} {u : ℝ} (h : AtPt t C u) {v w : RElt} (hv : GoodL t v) (hw : GoodL t w)
    (he : eqC C v w = true) : (polyAt t v).eval u = (polyAt t w).eval u := by
  have hc : ∀ k, (reduce C v).coef k = (reduce C w).coef k := by
    intro k
    simp only [eqC, List.all_eq_true, List.mem_range, beq_iff_eq] at he
    rcases lt_or_ge k C.n with hk | hk
    · exact he k hk
    · rw [coef_beyond _ (by rw [length_reduce]; exact hk), coef_beyond _ (by rw [length_reduce]; exact hk)]
  rw [← (eval_reduce h hv).2, ← (eval_reduce h hw).2]
  exact congrArg _ (polyAt_ext t fun k => by rw [hc k])

theorem eval_powC {C : CurveC} {u : ℝ} (h : AtPt t C u) {v : RElt} (hv : GoodL t v) :
    ∀ m : ℕ, GoodL t (powC C v m) ∧ (polyAt t (powC C v m)).eval u = (polyAt t v).eval u ^ m := by
  intro m
  induction m with
  | zero =>
    obtain ⟨g, e⟩ := polyAt_single t (goodQ_one t).1
    exact ⟨g, by rw [powC, e, eval_C, (goodQ_one t).2, pow_zero]⟩
  | succ m ih =>
    obtain ⟨g, e⟩ := eval_mulC h ih.1 hv
    exact ⟨g, by rw [powC, e, ih.2, pow_succ]⟩

variable (t) in
/-- The value of an element along the branch, differentiated: coefficients by `D`, `y` by the chain rule. -/
theorem hasDerivAt_polyAt {v : RElt} (hv : GoodL t v) {yb : ℝ → ℝ} {y' : ℝ} (hy : HasDerivAt yb y' t) :
    HasDerivAt (fun s => (polyAt s v).eval (yb s))
      ((polyAt t (v.map (TowerK.base : TowerK ℚ 0).D)).eval (yb t) + (derivative (polyAt t v)).eval (yb t) * y') t := by
  have hf : (fun s => (polyAt s v).eval (yb s)) = fun s => ∑ i ∈ Finset.range v.length, evalQ (v.coef i) s * yb s ^ i := by
    funext s; simp [polyAt, eval_finset_sum]
  rw [hf]
  have := HasDerivAt.fun_sum (u := Finset.range v.length) fun i _ =>
    (hasDerivAt_evalQ (v.coef i) t (hv i)).mul (hy.pow i)
  convert this using 1
  simp only [polyAt, eval_finset_sum, derivative_sum, derivative_C_mul_X_pow, eval_mul, eval_C, eval_pow, eval_X,
    List.length_map, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coef_map _ (map_zero _), Pi.pow_apply]; ring

variable (t) in
theorem goodQ_D {c : Lvl 0} (hc : GoodQ t c) : GoodQ t ((TowerK.base : TowerK ℚ 0).D c) := by
  set r := toRK c
  set p := r.num
  set q := r.denom
  have hq0 : q ≠ 0 := RatFunc.denom_ne_zero r
  have hqt : q.eval₂ (algebraMap ℚ ℝ) t ≠ 0 := hc
  have hD : toRK ((TowerK.base : TowerK ℚ 0).D c) = ratDeriv r := toRK_D (K := ℚ) c
  have hrm : r = RatFunc.mk p q := by rw [RatFunc.mk_eq_div]; exact (RatFunc.num_div_denom r).symm
  show GoodG _ _ _
  rw [hD, hrm, ratDeriv_mk p q hq0, ratDerivAux]
  set f := algebraMap ℚ ℝ
  have a1 := goodG_alg f t (derivative p)
  have a2 := goodG_alg f t q
  have a3 := goodG_alg f t p
  have a4 := goodG_alg f t (derivative q)
  have m1 := goodG_mul f t a1.1 a2.1
  have m2 := goodG_mul f t a3.1 a4.1
  have n2 := goodG_neg f t m2.1
  have s1 := goodG_add f t m1.1 n2.1
  have pw := goodG_pow f t a2.1 2
  have pw0 : RatFunc.eval f t (algebraMap ℚ[X] (RatFunc ℚ) q ^ 2) ≠ 0 := by
    rw [pw.2, a2.2]; exact pow_ne_zero _ hqt
  have iv := goodG_inv f t pw.1 pw0
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact (goodG_mul f t s1.1 iv.1).1

theorem invC_length {C : CurveC} (hn : 1 ≤ C.n) {wit : List RElt} {v w : RElt} (h : invC C wit v = some w) :
    w.length ≤ C.n := by
  unfold invC at h
  split_ifs at h with h1 h2
  · simp only [Option.some.injEq] at h; subst h; simpa using hn
  · obtain ⟨w0, -, rfl⟩ := Option.map_eq_some_iff.mp h; rw [length_reduce]

theorem powC_length {C : CurveC} (hn : 1 ≤ C.n) (v : RElt) : ∀ m, (powC C v m).length ≤ C.n
  | 0 => by simpa [powC] using hn
  | m + 1 => by rw [powC, mulC_eq, length_reduce]

theorem encC_length {C : CurveC} (hn : 1 ≤ C.n) (wit : List RElt) :
    ∀ (a : DExpr) (v : RElt), encC C wit a = some v → v.length ≤ C.n := by
  intro a
  induction a with
  | x => intro v h; simp only [encC, Option.some.injEq] at h; subst h; simpa using hn
  | rat _ => intro v h; simp only [encC, Option.some.injEq] at h; subst h; simpa using hn
  | y => intro v h; simp only [encC, Option.some.injEq] at h; subst h; rw [length_reduce]
  | add a b iha ihb =>
    intro v h
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    simp only [RElt.add, List.length_map, List.length_range]
    exact max_le (iha va ha) (ihb vb hb)
  | neg a iha =>
    intro v h
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨va, ha, rfl⟩ := h
    simpa [RElt.neg] using iha va ha
  | mul a b iha ihb =>
    intro v h
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨va, ha, vb, hb, rfl⟩ := h
    rw [mulC_eq, length_reduce]
  | inv a iha =>
    intro v h
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, hi⟩ := h
    exact invC_length hn hi
  | zpow a k iha =>
    intro v h
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨va, ha, h2⟩ := h
    split_ifs at h2 with hk
    · simp only [Option.pure_def, Option.some.injEq] at h2; subst h2; exact powC_length hn _ _
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨w, -, rfl⟩ := h2; exact powC_length hn _ _
  | _ => intro v h; simp [encC] at h

/-- The value of a `y`-free element of length `≤ n`. -/
theorem polyAt_yfree {C : CurveC} {v : RElt} (hlen : v.length ≤ C.n)
    (hy : (List.range C.n).all (fun i => i == 0 || v.coef i == 0) = true) :
    polyAt t v = polyAt t [v.coef 0] := by
  refine polyAt_ext t fun k => ?_
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at hy
  rcases k with _ | k
  · rfl
  · rw [coef_beyond [v.coef 0] (by simp)]
    rcases lt_or_ge (k + 1) C.n with hk | hk
    · rw [(hy _ hk).resolve_left (by omega)]
    · rw [coef_beyond v (by omega)]

theorem eval_invC {C : CurveC} {u : ℝ} (h : AtPt t C u) {wit : List RElt} (hw : ∀ w ∈ wit, GoodL t w) {v w : RElt}
    (hv : GoodL t v) (hlen : v.length ≤ C.n) (hx : (polyAt t v).eval u ≠ 0) (hi : invC C wit v = some w) :
    GoodL t w ∧ (polyAt t w).eval u = ((polyAt t v).eval u)⁻¹ := by
  unfold invC at hi
  split_ifs at hi with hy h0
  · simp only [Option.some.injEq] at hi; subst hi
    have e0 : (polyAt t v).eval u = evalQ (v.coef 0) t := by
      rw [polyAt_yfree hlen hy, (polyAt_single t (hv 0)).2, eval_C]
    obtain ⟨g, e⟩ := goodQ_inv t (hv 0) (by rwa [← e0])
    obtain ⟨g2, e2⟩ := polyAt_single t g
    exact ⟨g2, by rw [e2, eval_C, e, e0]⟩
  · obtain ⟨w0, hf, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have g0 := hw w0 hmem
    have hm := eval_mulC h hv g0
    have e1 := eval_eqC h hm.1 (polyAt_single t (goodQ_one t).1).1 hp
    rw [hm.2, (polyAt_single t (goodQ_one t).1).2, eval_C, (goodQ_one t).2] at e1
    obtain ⟨g, e⟩ := eval_reduce h g0
    exact ⟨g, by rw [e]; exact eq_inv_of_mul_eq_one_right e1⟩

/-- **The encoding's value** along the branch, where the formula's conditions hold. -/
theorem encC_sound (env : ℕ → ℝ) {C : CurveC} {u : ℝ} (h : AtPt t C u) (hn : 1 ≤ C.n) {wit : List RElt}
    (hw : ∀ w ∈ wit, GoodL t w) {yb : ℝ → ℝ} (hyb : yb t = u) :
    ∀ (a : DExpr) (v : RElt), encC C wit a = some v → (∀ c ∈ defCondY a, Cond.HoldsY env yb t c) →
      GoodL t v ∧ (polyAt t v).eval u = a.valY env yb t := by
  intro a
  induction a with
  | x =>
    intro v hv _; simp only [encC, Option.some.injEq] at hv; subst hv
    have gx : GoodQ t (LvlK.x 0) := (good_x t).1
    have ex : evalQ (LvlK.x 0) t = t := (good_x t).2
    obtain ⟨g, e⟩ := polyAt_single t gx
    exact ⟨g, by rw [e, eval_C, ex]; rfl⟩
  | rat r =>
    intro v hv _; simp only [encC, Option.some.injEq] at hv; subst hv
    have gq : GoodQ t (LvlK.const r) := (good_q t r).1
    have eq' : evalQ (LvlK.const r) t = r := (good_q t r).2
    obtain ⟨g, e⟩ := polyAt_single t gq
    exact ⟨g, by rw [e, eval_C, eq']; rfl⟩
  | y =>
    intro v hv _; simp only [encC, Option.some.injEq] at hv; subst hv
    have g01 : GoodL t [0, 1] := goodL_of_mem t (by simp [goodQ_zero t, (goodQ_one t).1])
    obtain ⟨g, e⟩ := eval_reduce h g01
    refine ⟨g, ?_⟩
    rw [e]; simp [polyAt, RElt.coef, Finset.sum_range_succ, evalQ_zero, (goodQ_one t).2, DExpr.valY, hyb]
  | add a b iha ihb =>
    intro v hv hc
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨va, ha, vb, hb, rfl⟩ := hv
    have ea := iha va ha fun c hc' => hc c (by simp [defCondY, hc'])
    have eb := ihb vb hb fun c hc' => hc c (by simp [defCondY, hc'])
    obtain ⟨g, e⟩ := polyAt_add t ea.1 eb.1
    exact ⟨g, by rw [e, eval_add, ea.2, eb.2]; rfl⟩
  | neg a iha =>
    intro v hv hc
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨va, ha, rfl⟩ := hv
    have ea := iha va ha fun c hc' => hc c (by simpa [defCondY] using hc')
    obtain ⟨g, e⟩ := polyAt_neg t ea.1
    exact ⟨g, by rw [e, eval_neg, ea.2]; rfl⟩
  | mul a b iha ihb =>
    intro v hv hc
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hv
    obtain ⟨va, ha, vb, hb, rfl⟩ := hv
    have ea := iha va ha fun c hc' => hc c (by simp [defCondY, hc'])
    have eb := ihb vb hb fun c hc' => hc c (by simp [defCondY, hc'])
    obtain ⟨g, e⟩ := eval_mulC h ea.1 eb.1
    exact ⟨g, by rw [e, ea.2, eb.2]; rfl⟩
  | inv a iha =>
    intro v hv hc
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, hi⟩ := hv
    have ea := iha va ha fun c hc' => hc c (by simp [defCondY, hc'])
    have hne : a.valY env yb t ≠ 0 := hc (.ne0 a) (by simp [defCondY])
    obtain ⟨g, e⟩ := eval_invC h hw ea.1 (encC_length hn wit a va ha) (by rw [ea.2]; exact hne) hi
    exact ⟨g, by rw [e, ea.2]; rfl⟩
  | zpow a k iha =>
    intro v hv hc
    simp only [encC, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
    obtain ⟨va, ha, h2⟩ := hv
    have ea := iha va ha fun c hc' => hc c (by simp [defCondY, hc'])
    split_ifs at h2 with hk
    · simp only [Option.pure_def, Option.some.injEq] at h2; subst h2
      obtain ⟨g, e⟩ := eval_powC h ea.1 k.toNat
      refine ⟨g, ?_⟩
      rw [e, ea.2]; show _ = a.valY env yb t ^ k
      rw [← zpow_natCast, Int.toNat_of_nonneg hk]
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
      obtain ⟨w, hi, rfl⟩ := h2
      have hne : a.valY env yb t ≠ 0 := hc (.ne0 a) (by simp [defCondY, show k < 0 by omega])
      obtain ⟨gw, ew⟩ := eval_invC h hw ea.1 (encC_length hn wit a va ha) (by rw [ea.2]; exact hne) hi
      obtain ⟨g, e⟩ := eval_powC h gw k.natAbs
      refine ⟨g, ?_⟩
      rw [e, ew, ea.2]; show _ = a.valY env yb t ^ k
      rw [inv_pow, ← zpow_natCast, ← zpow_neg, Int.natCast_natAbs, abs_of_neg (by omega), neg_neg]
  | _ => intro v hv _; simp [encC] at hv

/-- The conditions give the meaning's `DefinedAtY`. -/
theorem definedAtY_of_conds (env : ℕ → ℝ) (yb : ℝ → ℝ) :
    ∀ a : DExpr, (∀ c ∈ defCondY a, Cond.HoldsY env yb t c) → a.DefinedAtY env yb t := by
  intro a
  induction a with
  | add a b iha ihb | mul a b iha ihb =>
    intro h; exact ⟨iha fun c hc => h c (by simp [defCondY, hc]), ihb fun c hc => h c (by simp [defCondY, hc])⟩
  | zpow a k iha =>
    intro h
    refine ⟨iha fun c hc => h c (by simp [defCondY, hc]), ?_⟩
    by_cases hk : k < 0
    · exact Or.inr (h (.ne0 a) (by simp [defCondY, hk]))
    · exact Or.inl (by omega)
  | algRoot P k => intro h; exact h (.rootOK P k) (by simp [defCondY])
  | _ => first
    | (intro _; simp [DExpr.DefinedAtY]; done)
    | (rename_i ih; intro h; have h0 := h _ (List.mem_cons_self ..); simp only [DExpr.DefinedAtY]
       exact ⟨ih fun c hc => h c (by simp [defCondY, hc]), h0⟩)
    | (rename_i ih; intro h; simp only [DExpr.DefinedAtY]; exact ih fun c hc => h c (by simp [defCondY, hc]))

end PolyEval

open Polynomial in
/-- **D-YS.** A typed display that passes `checkC` is proved along each real branch of the checker's own curve on
which its conditions hold, on `I` (per branch: the analytic session's review). -/
theorem checkC_antiderivAlongY (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {C : CurveC} {W : RElt}
    {wit : List RElt} (h : checkC d fD C W wit = true) {I : Set ℝ} {yb : ℝ → ℝ} (hb : IsBranch C I yb)
    (hI : ∀ t ∈ I, ∀ c ∈ condsC d fD C W wit, Cond.HoldsY env yb t c) :
    d.AntiderivAlongY env fD I yb := by
  open Filter Topology in
  obtain ⟨m, ss⟩ := d
  simp only [checkC, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hs, hn⟩, hl⟩, -⟩, hW⟩, h2⟩ := h
  split at h2
  case h_2 => exact absurd h2 (by simp)
  rename_i v f hv hf
  -- membership in the conditions
  have mm : ∀ c ∈ defCondY m, c ∈ condsC ⟨m, ss⟩ fD C W wit := fun c hc => by
    simp only [condsC, List.mem_append]; tauto
  have mf : ∀ c ∈ defCondY fD, c ∈ condsC ⟨m, ss⟩ fD C W wit := fun c hc => by
    simp only [condsC, List.mem_append]; tauto
  have mw : ∀ w ∈ W :: wit, ∀ c ∈ w, Cond.denNe0 c ∈ condsC ⟨m, ss⟩ fD C W wit := fun w hw c hc => by
    have : Cond.denNe0 c ∈ witConds (W :: wit) := List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    simp only [condsC, List.mem_append]; tauto
  have ml : Cond.denNe0 C.lead⁻¹ ∈ condsC ⟨m, ss⟩ fD C W wit := by simp [condsC]
  -- what holds at each point of `I`
  have hat : ∀ s ∈ I, AtPt s C (yb s) := fun s hs =>
    { F := goodL_of_mem s fun c hc => (goodQ_iff_denNe0 env c s).mpr (hb.2.2.2 s hs c hc)
      li := (goodQ_iff_denNe0 env _ s).mpr (hI s hs _ ml)
      l := hl
      curve := by rw [eval_polyAt_F]; exact (hb.2.2.1 s hs).1 }
  have hwit : ∀ s ∈ I, ∀ w ∈ W :: wit, GoodL s w := fun s hs w hw =>
    goodL_of_mem s fun c hc => (goodQ_iff_denNe0 env c s).mpr (hI s hs _ (mw w hw c hc))
  have encm : ∀ s ∈ I, GoodL s v ∧ (polyAt s v).eval (yb s) = m.valY env yb s := fun s hs =>
    encC_sound env (hat s hs) hn (fun w hw => hwit s hs w (List.mem_cons_of_mem _ hw)) rfl m v hv
      fun c hc => hI s hs c (mm c hc)
  refine ⟨hs, fun t ht => ⟨definedAtY_of_conds env yb m fun c hc => hI t ht c (mm c hc), ?_⟩⟩
  have ht' := hat t ht
  have gv := (encm t ht).1
  have encf := encC_sound env ht' hn (fun w hw => hwit t ht w (List.mem_cons_of_mem _ hw)) rfl fD f hf
    fun c hc => hI t ht c (mf c hc)
  have gW : GoodL t W := hwit t ht W (List.mem_cons_self ..)
  have hy := IsBranch.hasDerivAt hb ht
  have hd := hasDerivAt_polyAt t gv hy
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hb.1.mem_nhds ht] with s hs using (encm s hs).2.symm
  -- the derivative's value, computed in the encoding
  set u := yb t
  have hlen : C.F.length ≤ C.n + 1 := by simp only [CurveQ.n]; omega
  have gFy : GoodL t C.Fy ∧ polyAt t C.Fy = derivative (polyAt t C.F) := polyAt_dy t ht'.F C.n hlen
  have gFx : GoodL t C.Fx := fun i => by rw [CurveQ.Fx, coef_map _ (map_zero _)]; exact goodQ_D t (ht'.F i)
  -- W inverts F_y on the curve
  have hrFy := eval_reduce ht' gFy.1
  have hWm := eval_mulC ht' hrFy.1 gW
  have hW1 := eval_eqC ht' hWm.1 (polyAt_single t (goodQ_one t).1).1 hW
  rw [hWm.2, (polyAt_single t (goodQ_one t).1).2, eval_C, (goodQ_one t).2, hrFy.2] at hW1
  rw [gFy.2, eval_derivative_F] at hW1
  -- the pieces of derivC
  have gd0 : GoodL t (v.map fun c => (TowerK.base : TowerK ℚ 0).D c) := fun i => by
    rw [coef_map _ (map_zero _)]; exact goodQ_D t (gv i)
  have gd1 := polyAt_dy t gv (v.length - 1) (by omega)
  have hrFx := eval_reduce ht' gFx
  have hyp := eval_mulC ht' hrFx.1 gW
  have hypn := polyAt_neg t hyp.1
  have hr0 := eval_reduce ht' gd0
  have hm1 := eval_mulC ht' gd1.1 hypn.1
  have hadd := polyAt_add t hr0.1 hm1.1
  have hfin := eval_eqC ht' hadd.1 encf.1 h2
  rw [hadd.2, eval_add, hr0.2, hm1.2, gd1.2, hypn.2, eval_neg, hyp.2, hrFx.2, eval_polyAt_Fx, encf.2] at hfin
  rw [← hfin]
  have hev : C.evy t u ≠ 0 := (hb.2.2.1 t ht).2
  have hWv : (polyAt t W).eval u = (C.evy t u)⁻¹ := eq_inv_of_mul_eq_one_right hW1
  rw [hWv]; simp only [div_eq_mul_inv]; ring

end Risch.Display.Curve
