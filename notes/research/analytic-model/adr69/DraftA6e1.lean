import Risch.Analytic.Coverage2P
import Risch.Analytic.Coverage2b
import Risch.Analytic.TrigGerm2
import Risch.Route.BridgeHypK
import Risch.Analytic.Improper

/-!
# ADR 0069 stage A6e-1 draft v1 (for sign-off): form (b) for the Hyp, HypB and HypK routes

The interval reading ("form (b)") of A7's pointwise answers for the three hyperelliptic families, in complex form
(ADR 0069 §2.2 item 4, as AC-2a): along any branch `Y` of `y² = P` continued over an open preconnected `J ⊆ ℝ` where
the source integrand is analytic, the complete certificate's antiderivative is one antiderivative on all of `J` up to
locally constant jumps in `span_ℤ {2πi·c}` across a closed discrete excluded set.

* **D-L** (`LTerms`, `exclLF`, `ContLogLF`, `antiLF`, `jumpLF`): a log form `V + Σ cᵢ·log Uᵢ` along `J`, generically.
* **A6e-C** `logForm_along`: AC-2a's argument for any log form whose identity holds at every point of `J`.
* **A6e-CE** `contLogLF_exists`: continuous logarithms exist (non-vacuity).
* **D-F** (`lvlFn`, `lvlKFn`, `rootFn`, `baseTerms`): level-0 elements and root-sum terms as functions.
* **D-HB** `HypAlong`, **D-HS** `hypSrcFn`, **D-HF** (`hypV`, `hypTerms`, `hypBV`, `hypBTerms`, `hypKV`, `hypKTerms`).
* **A6e-H/B/K** `hyp_along`, `hypB_along`, `hypK_along`: the family statements, for every continued branch (and for
  HypK every embedding `σ` of `ℚ(√d)`).
* **A6e-R** the six route headlines at `routeExpr6`.
* **A6e-X** the `ev x = X` siblings of the bridges, in `Risch/Analytic/` (`Risch/Route/` untouched).
* **A6e-E** the e-level corollary: on `J` with ADR 0026's conditions for `e` and `P` nonzero and analytic, a branch
  with `hypSrcFn = realValAt · e` on `J` exists.

All proofs `sorry` (plan in ADR 0069 §18). Tests at the end.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.HypK Risch.Interval

/-! ## D-L: a log form along `J` -/

/-- **D-LT.** Log terms `(c, U)`: a coefficient and a function. -/
abbrev LTerms := List (ℂ × (ℂ → ℂ))

/-- **D-LZ.** The excluded set: points of `J` where `V` or a log argument is not analytic, or a log argument
vanishes. -/
def exclLF (V : ℂ → ℂ) (T : LTerms) (J : Set ℝ) : Set ℝ :=
  {t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0}

/-- **D-LL.** Continuous logarithms along `J \ Z` of the log arguments, keyed by position. -/
def ContLogLF (T : LTerms) (J Z : Set ℝ) (ℓ : ℕ → ℝ → ℂ) : Prop :=
  ∀ i < T.length, ContinuousOn (ℓ i) (J \ Z) ∧ ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = (T.getD i (0, 0)).2 t

/-- **D-LA.** The log form along `J`: `V(t) + Σᵢ cᵢ·ℓᵢ(t)`. -/
def antiLF (V : ℂ → ℂ) (T : LTerms) (ℓ : ℕ → ℝ → ℂ) (t : ℝ) : ℂ :=
  V t + ∑ i ∈ Finset.range T.length, (T.getD i (0, 0)).1 * ℓ i t

/-- **D-LΛ.** The jump lattice `2πi·Σ ℤ·cᵢ`. -/
def jumpLF (T : LTerms) : AddSubgroup ℂ :=
  AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1}

/-- **A6e-C (the generic core; AC-2a's argument).** For `g` analytic, `V` and the log arguments meromorphic and not
identically zero at every point of an open preconnected `J`, with `g = V′ + Σ cᵢ·Uᵢ′/Uᵢ` near every point (punctured):
the excluded set is closed and discrete in `J`, some `F` is an antiderivative of `g` on all of `J`, and for any
continuous logarithms, `F − (V + Σ cᵢ·ℓᵢ)` is locally constant on `J \ Z` with changes in `jumpLF T`. -/
theorem logForm_along {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {g V : ℂ → ℂ} {T : LTerms}
    (hg : ∀ t ∈ J, AnalyticAt ℂ g t) (hV : ∀ t ∈ J, MeromorphicAt V t)
    (hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)
    (hid : ∀ t ∈ J, g =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum) :
    let Z := exclLF V T J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
      ∀ ℓ, ContLogLF T J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T := by
  sorry

/-- **A6e-CE (non-vacuity).** On an open `J`, continuous logarithms of the log arguments exist off the excluded
set. -/
theorem contLogLF_exists {J : Set ℝ} (hJo : IsOpen J) (V : ℂ → ℂ) (T : LTerms) :
    ∃ ℓ, ContLogLF T J (exclLF V T J) ℓ := by
  sorry

/-! ## D-F: level-0 elements and root-sum terms as functions -/

/-- **D-F0.** A level-0 element as a function of `z` (AC-1's `ratFnC`). -/
def lvlFn (a : Lvl 0) : ℂ → ℂ := AC1.ratFnC (show Frac ℚ from a).1

/-- **D-FK.** A level-0 element over `k` as a function of `z`, coefficients through `σ : k →+* ℂ`. -/
def lvlKFn {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) : ℂ :=
  (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).eval₂ σ z /
    (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).eval₂ σ z

/-- **D-FR.** The root-sum term `S_rs(α)` as a function of `z` (A5a's `rootArg`, read along `z`). -/
def rootFn (rs : RootSumX 0) (α : ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range ((CompPoly.CPolynomial.toPoly rs.S).natDegree + 1),
    lvlFn ((CompPoly.CPolynomial.toPoly rs.S).coeff k) z * α ^ k

/-- **D-FB.** A level-0 certificate's log terms as functions (AC-2b's `certTerms`, read along `z`). -/
def baseTerms {g : Lvl 0} (c : TowerIntegralCert Tower.base g) : LTerms :=
  c.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), lvlFn cu.2)) ++
    c.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootFn rs α)

/-! ## D-H: branches, the source integrand, the families' log forms -/

/-- **D-HB.** `Y` is a branch of `y² = P` continued along `J`: analytic at every point of `J`, with `Y² = P` near it. -/
def HypAlong (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z

/-- **D-HS.** The source integrand along `Y` (`HypRealization.srcVal`, generators read as `0`). -/
def hypSrcFn (inp : HypInput) (Y : ℂ → ℂ) (z : ℂ) : ℂ := inp.src.eval z (Y z) (fun _ => 0)

/-- **D-HF (Hyp).** `∫A + (h + b)·Y` (A7's D-AH) as a log form along `Y`. -/
def hypV {inp : HypInput} (f : HypFull inp) (Y : ℂ → ℂ) (z : ℂ) : ℂ := lvlFn f.base.v z + lvlFn f.odd z * Y z

def hypTerms {inp : HypInput} (f : HypFull inp) : LTerms := baseTerms f.base

/-- **D-HF (HypB).** `∫A + w·Y + Σ c·(log(a + bY) − log(a − bY))` (A7's D-AB). -/
def hypBV {inp : HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) (z : ℂ) : ℂ := lvlFn f.base.v z + lvlFn f.w z * Y z

def hypBTerms {inp : HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) : LTerms :=
  baseTerms f.base ++ (nzB f.logs).flatMap fun l =>
    [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * Y z),
     (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)]

/-- **D-HF (HypK).** As HypB over `k(x)`, through `σ : k →+* ℂ` (A7's D-AK). -/
def hypKV {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput} (f : HypKFull k inp)
    (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlFn f.base.v z + lvlKFn σ f.w z * Y z

def hypKTerms {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : HypInput} (f : HypKFull k inp)
    (Y : ℂ → ℂ) : LTerms :=
  baseTerms f.base ++ (nzK f.logs).flatMap fun l =>
    [(σ l.c, fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z),
     (-σ l.c, fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z)]

/-! ## A6e-H/B/K: the family statements -/

/-- **A6e-H.** For `rischHyp`'s complete certificate `f`, any open preconnected `J`, any branch `Y` of `y² = P`
continued along `J` on which the source integrand is analytic, and log arguments not identically zero: A6e-C's
conclusion for `hypSrcFn inp Y` and the log form `(hypV f Y, hypTerms f)`. -/
theorem hyp_along (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypV f Y) (hypTerms f) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
            jumpLF (hypTerms f) := by
  sorry

/-- **A6e-B.** As A6e-H for `rischHypB`'s complete certificate. -/
theorem hypB_along (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
            (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) := by
  sorry

/-- **A6e-K.** As A6e-B for `rischHypK`'s complete certificate over `ℚ(√d)`, for **every** embedding
`σ : ℚ(√d) →+* ℂ`. -/
theorem hypK_along {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput) {f : HypKFull (QF d) inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
      ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
          F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
            (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) := by
  sorry

/-! ## A6e-R: the six route headlines at `routeExpr6` -/

section Routes

open Risch.G0F.Route Risch.GCRoute

/-- A6e-C's conclusion for an integrand `g` and a log form `(V, T)` on `J`, as one proposition (to shorten the six
headlines; unfolded it is A6e-H's conclusion). -/
def FormB (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) : Prop :=
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T

/-- **A6e-R (Hyp, normalized).** `routeExpr6`'s `.hyp` answer, complete certificate `f`. -/
theorem hyp_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) := by
  sorry

/-- **A6e-R (HypB, normalized).** -/
theorem hypB_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) := by
  sorry

/-- **A6e-R (HypK, normalized).** For every embedding `σ` of `ℚ(√d)`. -/
theorem hypK_along6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) := by
  sorry

/-- **A6e-R (Hyp, unnormalized: ADR 0014's `.hyp`).** -/
theorem hyp_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypV f Y) (hypTerms f) := by
  sorry

/-- **A6e-R (HypB, unnormalized: ADR 0017's `.hypB`).** -/
theorem hypB_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) := by
  sorry

/-- **A6e-R (HypK, unnormalized: ADR 0017's `.hypK`).** -/
theorem hypK_along6_base (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0) :
    FormB J (hypSrcFn (p.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) := by
  sorry

end Routes

/-! ## A6e-X: the `ev x = X` siblings of the bridges -/

section Siblings

variable {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **A6e-X (`hyp_bridge`'s sibling).** As `hyp_bridge`'s existence half, with the realization reading `x` as `X`. -/
theorem hyp_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X := by
  sorry

/-- **A6e-X (`hyp_bridge_norm`'s sibling).** -/
theorem hyp_bridge_norm_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  sorry

/-- **A6e-X (`hypK_bridge`'s sibling).** -/
theorem hypK_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  sorry

/-- **A6e-X (`hypK_bridge_norm`'s sibling).** -/
theorem hypK_bridge_norm_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
        ((R.srcVal : K) : L) = e.eval S X := by
  sorry

end Siblings

/-! ## A6e-E: the e-level corollary -/

/-- **A6e-E (Hyp, normalized; the other five entry points alike).** For `routeExpr6`'s `.hyp` answer, an open
preconnected `J` with ADR 0026's conditions for `e` at every point and `P` analytic and nonzero on `J`: some branch
`Y` continued along `J` carries the source integrand to `e`'s real values (`hypSrcFn = realValAt · e` on `J`) and
makes it analytic there; with A6e-R, `realValAt · e` then has an antiderivative on `J` equal to the certificate's log
form up to jumps in `jumpLF`. -/
theorem hyp_e_along (pr : Producers) (pr2 : Producers2) (prF : Risch.G0F.Route.ProducerF)
    (prG : Risch.GCRoute.ProducerGC) (e : Expr) (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem)
    (hq : normXY p = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : Risch.GCRoute.routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hJn : J.Nonempty)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P J Y ∧
      (∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t) ∧
      ∀ t ∈ J, hypSrcFn (nq.q.toHyp s) Y t = (realValAt t e : ℂ) := by
  sorry

/-! ## Tests (draft) -/

/-- D-LΛ with no terms is `⊥`: jumps are claimed only where logs exist. -/
theorem jumpLF_nil : jumpLF [] = ⊥ := by
  rw [jumpLF, AddSubgroup.closure_eq_bot_iff]
  rintro w ⟨cu, hcu, -⟩
  simp at hcu

/-- D-LΛ is not everything: with one term `(c, U)` it contains `2πi·c`. -/
theorem jumpLF_one (c : ℂ) (U : ℂ → ℂ) : 2 * Real.pi * Complex.I * c ∈ jumpLF [(c, U)] :=
  AddSubgroup.subset_closure ⟨(c, U), by simp, rfl⟩

/-- D-LZ is not empty in general: `log z` excludes `0`. -/
theorem exclLF_id : (0 : ℝ) ∈ exclLF 0 [(1, id)] (Set.Ioo (-1) 1) :=
  ⟨by norm_num, Or.inr ⟨(1, id), by simp, Or.inr (by simp)⟩⟩

/-- D-LZ excludes poles of `V`: `1/z` excludes `0` with no log terms. -/
theorem exclLF_pole : (0 : ℝ) ∈ exclLF (fun z => z⁻¹) [] (Set.Ioo (-1) 1) := by
  refine ⟨by norm_num, Or.inl fun h => ?_⟩
  have h0 : (((0 : ℝ) : ℂ)) = 0 := by simp
  rw [h0] at h
  have hc : ContinuousAt (fun z : ℂ => z * z⁻¹) 0 := continuousAt_id.mul h.continuousAt
  have h1 : Tendsto (fun z : ℂ => z * z⁻¹) (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (mul_inv_cancel₀ hz).symm)
  have := tendsto_nhds_unique h1 (hc.tendsto.mono_left nhdsWithin_le_nhds)
  simp at this

/-- D-LZ with no terms and an entire `V` is empty: nothing is excluded without a reason. -/
theorem exclLF_none (J : Set ℝ) : exclLF (fun z => z) [] J = ∅ := by
  ext t
  simp only [exclLF, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, List.not_mem_nil,
    false_and, exists_false, or_false, not_not]
  intro _
  exact analyticAt_id

/-- D-HB holds for `P = 1`, `Y = 1` on all of `ℝ`, and for `P = x²`, `Y = id` (a branch through a double zero). -/
theorem lvlFn_one : lvlFn 1 = fun _ => 1 := by
  funext z
  have h1 : ((show Frac ℚ from (1 : Lvl 0)).1).toRatFunc = 1 := Frac.toRF_one
  simp only [lvlFn, AC1.ratFnC, AC1.polyQ, h1, RatFunc.num_one, RatFunc.denom_one]
  simp

theorem hypAlong_one : HypAlong 1 Set.univ (fun _ => 1) := fun t _ =>
  ⟨analyticAt_const, Eventually.of_forall fun z => by rw [lvlFn_one]; ring⟩

/-- D-HB fails for `Y = 0` when `P = 1`: a branch must square to `P`. -/
theorem hypAlong_zero_false : ¬ HypAlong 1 Set.univ (fun _ => 0) := fun h => by
  obtain ⟨-, hz⟩ := h 0 trivial
  obtain ⟨z, hz⟩ := hz.exists
  rw [lvlFn_one] at hz
  norm_num at hz

/-- **Control (A6e-H's `hnz`, A6e-C's `order ≠ ⊤`).** A log argument that vanishes identically excludes every point:
the excluded set is all of `J`, so it is not discrete in a nonempty open `J`. -/
theorem exclLF_zero_term (J : Set ℝ) : exclLF 0 [(1, fun _ => 0)] J = J := by
  ext t
  refine ⟨fun h => h.1, fun ht => ⟨ht, Or.inr ⟨(1, fun _ => 0), by simp, Or.inr rfl⟩⟩⟩

end Risch.Analytic.A6e
