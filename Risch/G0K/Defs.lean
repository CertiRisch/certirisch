import Risch.G0.Defs
import Risch.Certificate.Checker
import Risch.Tower.Level

/-!
# ADR 0012, Part G: G0 at level 0 over a constant field `K` (definitions E5–E9; stage S3)

The definitions as signed off (ADR 0012, Appendix A as at `5a759ea`), in `Risch.G0K` instead of
the draft's `Risch.Draft12`; bodies verbatim. `Test/G0KSignedOff.lean` checks them and K0–K3
against the signed-off text.

* E5 `G0KInput` (rational radicand `a : Lvl 0`, read in `K(x)` by `ofQ`), E6 `G0KWitness`;
* E7 `checkParamK`, `checkSrcK` (with `toTK`), and `gOfK` (computed by the run);
* E8 `RefuseK`, `G0KResult`, the run `rischG0K`;
* E9 `OrigRealizationK`, `srcVal`, and the meaning `G0KResult.Holds`: an `integral` answer means
  the certificate's identity in `L`, read through the realization.
-/

universe u

namespace Risch.G0K

open Risch Risch.G0
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- `K(x) → K(t)`, `x ↦ z` (as `G0.subst`, with `K` in place of `ℚ`). -/
def substK (z g : LvlK K 0) : LvlK K 0 :=
  (show Frac K from g).1.num.eval₂ (Frac.C : K →+* Frac K) z /
    (show Frac K from g).1.den.eval₂ (Frac.C : K →+* Frac K) z

/-- `max(deg num, deg den)` (= `[K(t) : K(X)]`). -/
def degXK (X : LvlK K 0) : ℕ :=
  max (show Frac K from X).1.num.natDegree (show Frac K from X).1.den.natDegree

/-- `Σ cᵢ(X)·Yⁱ`. -/
def evalCoordK (coord : List (LvlK K 0)) (X Y : LvlK K 0) : LvlK K 0 :=
  (coord.zipIdx.map fun p => substK X p.1 * Y ^ p.2).sum

/-- `ℚ(x) → K(x)`: a rational function of `x` with its coefficients read in `K`. -/
def ofQ (g : Lvl 0) : LvlK K 0 :=
  (show Frac ℚ from g).1.num.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K)) (LvlK.x 0) /
    (show Frac ℚ from g).1.den.eval₂ ((Frac.C : K →+* Frac K).comp (algebraMap ℚ K)) (LvlK.x 0)

/-- **E5.** The problem at level 0 over `K`: the radical `yⁿ = a` with a **rational** radicand
`a ∈ ℚ(x)` (review M-2: the user's problem, the same under every embedding of `K`), the source
(ADR 0009's `Source`, rational constants; it must have no steps), the coordinate
`t = Σ coord[i]·yⁱ` over `K`, and the stored integrand `f ∈ K(t)`. Problem data, written by the
untrusted front end. -/
structure G0KInput (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  a : Lvl 0
  coord : List (LvlK K 0)
  src : Source
  f : LvlK K 0

/-- **E6.** The witnesses: the inverse parametrization `x = X(t)`, `y = Y(t)` over `K`, and,
optionally, an integral certificate for the transformed integrand (Phase 1's `IntegralCert`,
over `K`). -/
structure G0KWitness (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  X : LvlK K 0
  Y : LvlK K 0
  integral : Option (IntegralCert K)

/-- **E7.** The parametrization checker (ADR 0009's `checkParam`, over `K`). -/
def checkParamK (inp : G0KInput K) (w : G0KWitness K) : Bool :=
  decide (1 ≤ inp.n) &&
  decide (w.Y ^ inp.n = substK w.X (ofQ inp.a)) &&
  decide (evalCoordK inp.coord w.X w.Y = LvlK.x 0) &&
  decide (degXK w.X = inp.n)

/-- A source expression written in `t` (no generators at level 0: `gen` is `none`). -/
def toTK (w : G0KWitness K) : XYExpr → Option (LvlK K 0)
  | .x => some w.X
  | .y => some w.Y
  | .gen _ => none
  | .rat q => some (q : LvlK K 0)
  | .add a b => do pure ((← toTK w a) + (← toTK w b))
  | .neg a => do pure (-(← toTK w a))
  | .mul a b => do pure ((← toTK w a) * (← toTK w b))
  | .inv a => do
      let v ← toTK w a
      if v = 0 then none else pure v⁻¹
  | .pow a k => do pure ((← toTK w a) ^ k)

/-- **E7.** The source checker: no steps, and the source integrand written in `t` is the stored
`f`. -/
def checkSrcK (inp : G0KInput K) (w : G0KWitness K) : Bool :=
  inp.src.steps.isEmpty && decide (toTK w inp.src.f = some inp.f)

/-- The transformed integrand `g = f · X′(t)`, **computed by the run** from the problem and the
witness `X` (rule 9c). -/
def gOfK (inp : G0KInput K) (w : G0KWitness K) : LvlK K 0 :=
  inp.f * (TowerK.base : TowerK K 0).D w.X

/-- **E8.** Why the run refused. Refusals claim nothing. -/
inductive RefuseK where
  | noCertificate
  | certificateRejected
  | sourceMismatch
  /-- The producer found no integral certificate over `K` (e.g. a residue outside `K`). -/
  | noIntegral
  /-- The producer's integral certificate failed `checkIntegral` (a producer bug). -/
  | integralRejected
  deriving DecidableEq, Repr

/-- **E8.** The answer. At level 0 every rational function has an elementary integral over an
algebraically closed `C`, so there is no `notElementary`. -/
inductive G0KResult (inp : G0KInput K) where
  | integral (w : G0KWitness K) (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true)
      (ic : IntegralCert K) (hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true)
  | refused (why : RefuseK)

/-- **E8.** The run, for any untrusted producer. -/
def rischG0K (prod : G0KInput K → Option (G0KWitness K)) (inp : G0KInput K) : G0KResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some w =>
    if hc : checkParamK inp w = true then
      if hs : checkSrcK inp w = true then
        match w.integral with
        | none => .refused .noIntegral
        | some ic =>
          if hi : checkIntegral (show Frac K from gOfK inp w).1 ic = true then
            .integral w hc hs ic hi
          else .refused .integralRejected
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **E9.** A realization of the problem in `L` over the constants `C`, stated in `x` and `y`
(ADR 0009's `OrigRealization` at `m = 0`, plus `agree`: the problem's `K` is embedded the same way
in `t` and in `x`). -/
structure OrigRealizationK (inp : G0KInput K) (C L : Type u) [Field C] [Field L]
    [Differential L] [Algebra C L] where
  ρ : LvlK K 0 →+* L
  ev : LvlK K 0 →+* L
  y : L
  x_deriv : (ev (LvlK.x 0))′ = 1
  rad : y ^ inp.n = ev (ofQ inp.a)
  coord : ρ (LvlK.x 0) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  agree : ∀ c : K, ρ (LvlK.const c) = ev (LvlK.const c)
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

/-- A source expression's value: `x`, `y`; no generators. -/
def OrigRealizationK.srcVal {inp : G0KInput K} {C L : Type u} [Field C] [Field L]
    [Differential L] [Algebra C L] (R : OrigRealizationK inp C L) (e : XYExpr) : L :=
  e.eval (R.ev (LvlK.x 0)) R.y (fun _ => 0)

/-- Does a source expression name a generator? (At height 0 there are none.) -/
def _root_.Risch.G0.XYExpr.hasGen : XYExpr → Bool
  | .gen _ => true
  | .x | .y | .rat _ => false
  | .add a b | .mul a b => a.hasGen || b.hasGen
  | .neg a | .inv a | .pow a _ => a.hasGen

/-- A certificate's rational function of `t`, as an element of `K(t)`. -/
def ofRatFnK (v : RatFn K) : LvlK K 0 := Frac.mk v

/-- A certificate's polynomial of `t`, as an element of `K(t)`. -/
def ofPolyK (p : Poly K) : LvlK K 0 := Frac.ofP p

/-- **E9 (v2, review H-1).** What an answer means: **the certificate's identity**, read through the
realization: the source integrand, in `x` and `y`, equals `(ρ v)′ + Σ ρ(cᵢ)·(ρ Gᵢ)′/(ρ Gᵢ)`,
where `v`, `cᵢ`, `Gᵢ` are the certificate's (functions of `t`, mapped by `ρ`) and `′` is `L`'s
derivation (so `d/dx`). Not merely "has an elementary integral", which at height 0 holds for
every element (v1's vacuity). The first two conjuncts say the source is a height-0 problem (no
steps, no generator), so that a run accepting a source with generators (read as `0` by `srcVal`)
makes K1 false rather than vacuously true. -/
def G0KResult.Holds {inp : G0KInput K} {C L : Type u} [Field C] [Field L] [Differential L]
    [Algebra C L] (R : OrigRealizationK inp C L) : G0KResult inp → Prop
  | .integral _ _ _ ic _ =>
      inp.src.steps = [] ∧ inp.src.f.hasGen = false ∧
      R.srcVal inp.src.f = (R.ρ (ofRatFnK ic.v))′ +
        (ic.logs.map fun cG =>
          R.ρ (LvlK.const cG.1) * Differential.logDeriv (R.ρ (ofPolyK cG.2))).sum
  | .refused _ => True

end Risch.G0K
