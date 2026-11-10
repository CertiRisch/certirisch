import Risch.G0.Scaled
import Risch.Structure.Switch
import Risch.Tower.ModelOver

/-!
# G0-Q: the problem, the checkers, the run, and the meaning (ADR 0009, D1–D6)

The definitions signed off in ADR 0009 (2026-11-08, as at `7038316`), verbatim from its Appendix
A: the input `G0Input` with its source (`XYExpr`, `Source`), the witness `ParamCert`, the checkers
`checkParam` and `checkSrc`, the run `rischG0Core`/`rischG0With` with its refusals, the
realizations `OrigRealization`, and `G0Result.Holds`. `Scaled` (D7) is in `Risch.G0.Scaled`.
Statements G1–G12 are proved in the stage files.
-/

universe u

namespace Risch.G0

open Risch Risch.Run
open scoped Differential

/-! ## Computable helpers -/

/-- `ℚ(x) → ℚ(t)`, `x ↦ z`: evaluate a reduced fraction at `z` (numerator over denominator,
each by `eval₂`). Division by zero gives `0`; `checkParam` only substitutes into `X` of positive
degree, where no denominator vanishes (G1). -/
def subst (z : Lvl 0) (g : Lvl 0) : Lvl 0 :=
  (show Frac ℚ from g).1.num.eval₂ (Rat.castHom (Lvl 0)) z /
    (show Frac ℚ from g).1.den.eval₂ (Rat.castHom (Lvl 0)) z

/-- The degree of a reduced fraction: `max(deg num, deg den)` (= `[ℚ(t) : ℚ(X)]`, by
`RatFunc.finrank_eq_max_natDegree`). Reduced representatives are canonical (`Frac`), so this
is a function of the element. -/
def degX (X : Lvl 0) : ℕ :=
  max (show Frac ℚ from X).1.num.natDegree (show Frac ℚ from X).1.den.natDegree

/-- `Σ cᵢ(X)·Yⁱ`: the coordinate polynomial evaluated at `x = X`, `y = Y`. -/
def evalCoord (coord : List (Lvl 0)) (X Y : Lvl 0) : Lvl 0 :=
  (coord.zipIdx.map fun p => subst X p.1 * Y ^ p.2).sum

/-- Level 0 inside level `m`. -/
def from0 : (m : ℕ) → Lvl 0 →+* Lvl m
  | 0 => RingHom.id _
  | m + 1 => Lvl.up.comp (from0 m)

/-- The `i`-th step's generator (0-based), at level `m`; `none` if `i ≥ m`. -/
def genAt (m i : ℕ) : Option (Lvl m) :=
  if h : i + 1 < m + 1 then some (Lvl.gens m ⟨i + 1, h⟩) else none

/-! ## D1a: source expressions (the user's problem, in `x` and `y`) -/

/-- **D1a.** An expression in `x`, the radical `y` and the generators of earlier steps
(`gen i`, 0-based), with rational constants. Exp and log are not nodes: each is a tower step
(`SrcStep`), referred to by `gen`. -/
inductive XYExpr where
  | x
  | y
  | gen (i : ℕ)
  | rat (q : ℚ)
  | add (a b : XYExpr)
  | neg (a : XYExpr)
  | mul (a b : XYExpr)
  | inv (a : XYExpr)
  | pow (a : XYExpr) (k : ℕ)
  deriving Repr, Inhabited

/-- The kind of a tower step. -/
inductive StepKind where
  | log
  | exp
  deriving DecidableEq, Repr

/-- **D1a.** A source step: `θ = log(arg)` or `θ = exp(arg)`. -/
structure SrcStep where
  kind : StepKind
  arg : XYExpr

/-- **D1a.** The user's problem: the steps, in order, and the integrand. -/
structure Source where
  steps : List SrcStep
  f : XYExpr

/-- **The value of a source expression** in a field, given `x`, `y` and the generators. The
inverse is the field inverse; `checkSrc` excludes inverting zero. -/
def XYExpr.eval {L : Type u} [Field L] (x y : L) (θ : ℕ → L) : XYExpr → L
  | .x => x
  | .y => y
  | .gen i => θ i
  | .rat q => (q : L)
  | .add a b => a.eval x y θ + b.eval x y θ
  | .neg a => -a.eval x y θ
  | .mul a b => a.eval x y θ * b.eval x y θ
  | .inv a => (a.eval x y θ)⁻¹
  | .pow a k => a.eval x y θ ^ k

/-! ## D1–D3: the input, the witness, the checkers -/

/-- **D1.** The problem: the radical `yⁿ = a`, the source (in `x`, `y`), the coordinate
`t = Σ coord[i]·yⁱ`, and the stored v1 tower `T` with integrand `f`, written in `t` (`Lvl.x 0`
read as `t`). All of it is problem data, written by an untrusted front end; `checkSrc` ties the
stored part to the source. Nothing here is a witness. -/
structure G0Input where
  n : ℕ
  a : Lvl 0
  coord : List (Lvl 0)
  src : Source
  m : ℕ
  T : Tower m
  f : Lvl m

/-- **D2.** The witness: the inverse parametrization `x = X(t)`, `y = Y(t)`. -/
structure ParamCert where
  X : Lvl 0
  Y : Lvl 0

/-- **D3.** The certificate checker. Equalities in `Lvl 0` are of reduced fractions, hence
semantic. -/
def checkParam (inp : G0Input) (c : ParamCert) : Bool :=
  decide (1 ≤ inp.n) &&
  decide (c.Y ^ inp.n = subst c.X inp.a) &&
  decide (evalCoord inp.coord c.X c.Y = Lvl.x 0) &&
  decide (degX c.X = inp.n)

/-- **D3a.** A source expression written in `t`, at level `m`: `x ↦ X(t)`, `y ↦ Y(t)`,
`gen i ↦ tᵢ`. `none` if a generator index is out of range or an inverse's argument is `0`. -/
def toT (c : ParamCert) (m : ℕ) : XYExpr → Option (Lvl m)
  | .x => some (from0 m c.X)
  | .y => some (from0 m c.Y)
  | .gen i => genAt m i
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← toT c m a) + (← toT c m b))
  | .neg a => do pure (-(← toT c m a))
  | .mul a b => do pure ((← toT c m a) * (← toT c m b))
  | .inv a => do
      let v ← toT c m a
      if v = 0 then none else pure v⁻¹
  | .pow a k => do pure ((← toT c m a) ^ k)

/-- The stored tower's steps, each with its argument lifted to the top level. -/
def argsTop : {m : ℕ} → Tower m → List (StepKind × Lvl m)
  | 0, .base => []
  | _, .snoc T (.log u _) => ((argsTop T).map fun p => (p.1, Lvl.up p.2)) ++ [(.log, Lvl.up u)]
  | _, .snoc T (.exp b) => ((argsTop T).map fun p => (p.1, Lvl.up p.2)) ++ [(.exp, Lvl.up b)]

/-- **D3a. The source check:** the stored tower and integrand are the source written in `t`.
- the same number of steps;
- step `i`: the same kind; its source argument, written in `t`, **equals the stored argument**
  (no rewriting: `log x` must be stored as `log(X(t))`). Which generators the source expression
  names is not checked: only its value is used (an argument naming its own generator and
  cancelling it has the stored value; review R3);
- the integrand, written in `t`, equals the stored `f`.
Comparisons are at the top level; `Lvl.up` is injective, so this is equality at the step's own
level. -/
def checkSrc (inp : G0Input) (c : ParamCert) : Bool :=
  decide (inp.src.steps.length = inp.m) &&
  ((inp.src.steps.zip (argsTop inp.T)).zipIdx.all fun q =>
    decide (q.1.1.kind = q.1.2.1) && decide (toT c inp.m q.1.1.arg = some q.1.2.2)) &&
  decide (toT c inp.m inp.src.f = some inp.f)

/-- The transformed integrand `g = f · X′(t)`, computed from the problem and the witness. -/
def gOf (inp : G0Input) (c : ParamCert) : Lvl inp.m :=
  inp.f * from0 inp.m (Tower.base.D c.X)

/-! ## D5: the answer and the run -/

/-- Why `rischG0` refused. **Not `unknown`:** a refusal makes no mathematical claim about the
integrand. -/
inductive RefuseReason where
  /-- The producer returned no certificate (genus > 0, no ℚ-point found, or a radicand it
  does not handle). -/
  | noCertificate
  /-- The producer's certificate failed `checkParam` (a producer bug). -/
  | certificateRejected
  /-- The stored tower or integrand is not the source written in `t` (a front-end bug, or a
  rewrite of a step's argument). -/
  | sourceMismatch
  deriving DecidableEq, Repr

/-- **D5.** The answer: the solver's answer on the transformed problem, with the certificate and
both checks, or a refusal. -/
inductive G0Result (inp : G0Input) where
  | answer (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
      (r : RischResult inp.T (gOf inp c))
  | refused (why : RefuseReason)

/-- **D5.** The run with a given solver (tests pass a constructed one; `rischG0With` passes
`risch`), for any (untrusted) producer of certificates. -/
def rischG0Core (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : G0Input → Option ParamCert) (inp : G0Input) : G0Result inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkParam inp c = true then
      if hs : checkSrc inp c = true then .answer c hc hs (solve inp.T (gOf inp c))
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **D5.** The run: `rischG0Core` with v1's `risch`. -/
def rischG0With (prod : G0Input → Option ParamCert) (inp : G0Input) : G0Result inp :=
  rischG0Core (fun T g => risch T g) prod inp

/-! ## D4, D6: meaning -/

/-- The generators' images: `θ i = ρ(tᵢ)` for `i < m`, else `0`. -/
def genVal {m : ℕ} {L : Type u} [Field L] (ρ : Lvl m →+* L) (i : ℕ) : L :=
  if h : i + 1 < m + 1 then ρ (Lvl.gens m ⟨i + 1, h⟩) else 0

/-- **D4.** A realization of the problem in `L`, over the constants `C`, **stated in `x` and
`y`**: `x′ = 1`, `yⁿ = a(x)`, and each generator satisfies the exp or log equation of its
**source** argument, evaluated in `x`, `y` and the earlier generators. `ρ` embeds the problem's
field (its stored levels, written in `t`) with `t ↦ coord(x, y)`; no derivative is stated in
terms of `t`. -/
structure OrigRealization (inp : G0Input) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  /-- The problem's field inside `L` (its stored levels, written in `t`). -/
  ρ : Lvl inp.m →+* L
  /-- Rational functions of `x`. -/
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ inp.n = ev inp.a
  coord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  /-- Step `i` of the source: `θᵢ′ = u′/u` (log) or `θᵢ′ = u′·θᵢ` (exp), `u` its source argument
  evaluated in `x`, `y` and the generators. -/
  steps : ∀ (i : ℕ) (s : SrcStep), inp.src.steps[i]? = some s →
    match s.kind with
    | .log => (genVal ρ i)′ =
        Differential.logDeriv (s.arg.eval (ev (Lvl.x 0)) y (genVal ρ))
    | .exp => (genVal ρ i)′ = (s.arg.eval (ev (Lvl.x 0)) y (genVal ρ))′ * genVal ρ i
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- A source expression's value in a realization: `x`, `y` and the generators. -/
def OrigRealization.srcVal {inp : G0Input} (R : OrigRealization inp C L) (e : XYExpr) : L :=
  e.eval (R.ev (Lvl.x 0)) R.y (genVal R.ρ)

/-- The scale factor `w = X′(t)` of a realization. -/
def OrigRealization.w {inp : G0Input} (R : OrigRealization inp C L) (c : ParamCert) : L :=
  R.ρ (from0 inp.m (Tower.base.D c.X))

/-- **A1 (new).** The value in `L` of v1's integral certificate along an embedding `ψ`: the
right side of `checkTowerIntegral`'s identity, with `L`'s derivation. Root sums run over the
distinct roots in `C` (decided classically). -/
noncomputable def certVal {n : ℕ} {T : Tower n} {g : Lvl n} (C : Type u) {L : Type u} [Field C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (ψ : Lvl n →+* L) (ic : TowerIntegralCert T g) : L :=
  letI := Classical.decEq C
  (ψ ic.v)′ +
    (ic.logs.map fun cu => ((cu.1 : ℚ) : L) * Differential.logDeriv (ψ cu.2)).sum +
    (ic.roots.map fun rs =>
      ∑ α ∈ ((CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ C)).roots.toFinset,
        algebraMap C L α * Differential.logDeriv
          (((CompPoly.CPolynomial.toPoly rs.S).map ψ).eval (algebraMap C L α))).sum

/-- **D6.** What an answer means: about the **source** integrand, evaluated in `x` and `y`.
`unknown` and refusals claim nothing (their content is G3b and G9). -/
def G0Result.Holds {inp : G0Input} (R : OrigRealization inp C L) : G0Result inp → Prop
  | .answer _ _ _ (.integral ic _) => R.srcVal inp.src.f = certVal C R.ρ ic
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True

end Risch.G0
