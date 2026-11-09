import Risch.G0.Defs

/-!
# G0-Q through the substitution `θ = e^{qx}` or `θ = log x`: the definitions (ADR 0010, E1–E6)

The definitions signed off in ADR 0010 (2026-11-09, as at `ffc0bb4`), verbatim from its
Appendix A: the input `SubInput` (E1), the certificate check `checkParamS` (E2, ADR 0009's
`checkParam` unchanged), the source check `checkSrcS` with `toTS`, `stepOK`, `xImg`, `zTop` (E3),
the scale factor `wS` and the transformed integrand `gOfS`, the run `rischSubCore`/`rischSubWith`
(E4), the realizations `SubRealization` (E5) and `SubResult.Holds` (E6).

The radical sits over a first step `θ₀`: `yⁿ = a(θ₀)` with `θ₀ = exp(q·x)` (`q ∈ ℚ`, `q ≠ 0`) or
`θ₀ = log x`. A checked parametrization `θ₀ = X(t)`, `y = Y(t)` makes `ℚ(θ₀, y) = ℚ(t)`, and `x`
itself is stored as the first v1 step over `ℚ(t)`, inverted:
- `θ₀ = exp(q·x)`: `z = q·x = log X(t)`, a log step; `x ↦ z/q`;
- `θ₀ = log x`: `z = x = exp X(t)`, an exp step; `x ↦ z`.
With the derivation scaled so that `t′ = 1` (`w = X′(t)/(q·X(t))` or `w = z·X′(t)`), this is an
ordinary v1 problem `(T, f·w)`. Statements J1–J10 are proved in the stage files.
-/

universe u

namespace Risch.G0.Sub

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## E1: the input -/

/-- **E1.** The substituted step `θ₀`: `θ₀ = exp(q·x)` or `θ₀ = log x`. -/
inductive SubKind where
  | exp (q : ℚ)
  | log
  deriving DecidableEq, Repr

/-- The kind of the source step `θ₀`. -/
def SubKind.srcKind : SubKind → StepKind
  | .exp _ => .exp
  | .log => .log

/-- The kind of the stored step that inverts it: `q·x = log θ₀`, or `x = exp θ₀`. -/
def SubKind.storedKind : SubKind → StepKind
  | .exp _ => .log
  | .log => .exp

/-- **E1.** The problem: the radical `yⁿ = a(θ₀)` (`a ∈ ℚ(u)`, `u` read as `θ₀`), the
coordinate `t = Σ coord[i](θ₀)·yⁱ`, the substituted step's kind, the source (in `x`, `y` and the
generators; **`gen 0` is `θ₀`**, whose step is the source's step 0), and the stored v1 tower `T`
with integrand `f`, written in `t`: step 0 of `T` is `x`'s inverted step, steps `1…` are the
source's steps `1…`. All problem data; nothing here is a witness. -/
structure SubInput where
  n : ℕ
  a : Lvl 0
  coord : List (Lvl 0)
  kind : SubKind
  src : Source
  m : ℕ
  T : Tower m
  f : Lvl m

/-- The fields `checkParam` reads, as ADR 0009's input. -/
def SubInput.toG0 (inp : SubInput) : G0Input :=
  ⟨inp.n, inp.a, inp.coord, inp.src, inp.m, inp.T, inp.f⟩

/-! ## E2, E3: the certificate check and the source check -/

/-- **E2.** The certificate check: ADR 0009's `checkParam` (D3), unchanged, on `yⁿ = a(u)`. -/
def checkParamS (inp : SubInput) (c : ParamCert) : Bool :=
  checkParam inp.toG0 c

/-- The stored step 0's generator `z` at level `m` (`0` if `m = 0`, never used so). -/
def zTop (m : ℕ) : Lvl m :=
  (genAt m 0).getD 0

/-- `x` written in `t`: `z/q` or `z`. -/
def xImg : SubKind → (m : ℕ) → Lvl m
  | .exp q, m => ((q⁻¹ : ℚ) : Lvl m) * zTop m
  | .log, m => zTop m

/-- **E3.** A source expression written in `t`: `x ↦ xImg`, `y ↦ Y(t)`, `gen 0 = θ₀ ↦ X(t)`,
`gen (i+1) ↦ t_{i+2}` (stored level `i + 2`). `none` if a generator is out of range or an
inverse's argument is `0`. -/
def toTS (k : SubKind) (c : ParamCert) (m : ℕ) : XYExpr → Option (Lvl m)
  | .x => some (xImg k m)
  | .y => some (from0 m c.Y)
  | .gen 0 => some (from0 m c.X)
  | .gen (i + 1) => genAt m (i + 1)
  | .rat q => some (q : Lvl m)
  | .add a b => do pure ((← toTS k c m a) + (← toTS k c m b))
  | .neg a => do pure (-(← toTS k c m a))
  | .mul a b => do pure ((← toTS k c m a) * (← toTS k c m b))
  | .inv a => do
      let v ← toTS k c m a
      if v = 0 then none else pure v⁻¹
  | .pow a k' => do pure ((← toTS k c m a) ^ k')

/-- `q ≠ 0` for `exp(q·x)`. -/
def SubKind.ok : SubKind → Bool
  | .exp q => decide (q ≠ 0)
  | .log => true

/-- **E3.** One step of the source check, at index `i`:
- `i = 0` (`θ₀`): the source step has the substitution's kind, and its argument, written in `t`,
  **is `z`** (so `exp(q·x)` with `x ↦ z/q`, or `log x` with `x ↦ z`); the stored step 0 has the
  inverted kind and argument **`X(t)`**;
- `i ≥ 1`: as ADR 0009's `checkSrc`: the same kind, and the source argument written in `t`
  equals the stored one (no rewriting). -/
def stepOK (inp : SubInput) (c : ParamCert) (q : (SrcStep × (StepKind × Lvl inp.m)) × ℕ) :
    Bool :=
  if q.2 = 0 then
    decide (q.1.1.kind = inp.kind.srcKind) &&
    decide (toTS inp.kind c inp.m q.1.1.arg = some (zTop inp.m)) &&
    decide (q.1.2.1 = inp.kind.storedKind) && decide (q.1.2.2 = from0 inp.m c.X)
  else
    decide (q.1.1.kind = q.1.2.1) && decide (toTS inp.kind c inp.m q.1.1.arg = some q.1.2.2)

/-- **E3. The source check:** `q ≠ 0`; at least one step; as many source steps as stored ones;
each step by `stepOK`; the integrand written in `t` equals the stored `f`. -/
def checkSrcS (inp : SubInput) (c : ParamCert) : Bool :=
  inp.kind.ok && decide (1 ≤ inp.m) && decide (inp.src.steps.length = inp.m) &&
  (inp.src.steps.zip (argsTop inp.T)).zipIdx.all (stepOK inp c) &&
  decide (toTS inp.kind c inp.m inp.src.f = some inp.f)

/-- **E3.** The scale factor `w` (`t′ = 1` under `w·D`): `X′(t)/(q·X(t))` for `exp(q·x)`,
`z·X′(t)` for `log x`. Computed from the problem and the witness. -/
def wS (inp : SubInput) (c : ParamCert) : Lvl inp.m :=
  from0 inp.m (Tower.base.D c.X) *
    match inp.kind with
    | .exp q => (((q : ℚ) : Lvl inp.m) * from0 inp.m c.X)⁻¹
    | .log => zTop inp.m

/-- The transformed integrand `f·w`. -/
def gOfS (inp : SubInput) (c : ParamCert) : Lvl inp.m :=
  inp.f * wS inp c

/-! ## E4: the answer and the run -/

/-- **E4.** ADR 0009's refusal reasons, unchanged; the answer carries both checks. -/
inductive SubResult (inp : SubInput) where
  | answer (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
      (r : RischResult inp.T (gOfS inp c))
  | refused (why : RefuseReason)

/-- **E4.** The run with a given solver, for any (untrusted) producer. -/
def rischSubCore (solve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g)
    (prod : SubInput → Option ParamCert) (inp : SubInput) : SubResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkParamS inp c = true then
      if hs : checkSrcS inp c = true then .answer c hc hs (solve inp.T (gOfS inp c))
      else .refused .sourceMismatch
    else .refused .certificateRejected

/-- **E4.** The run: `rischSubCore` with v1's `risch`. -/
def rischSubWith (prod : SubInput → Option ParamCert) (inp : SubInput) : SubResult inp :=
  rischSubCore (fun T g => risch T g) prod inp

/-! ## E5, E6: meaning -/

/-- The source's generators: `gen 0 = θ₀ = ev u`; `gen (i+1)` is the stored level `i + 2`. -/
def srcGen {m : ℕ} {L : Type u} [Field L] (ρ : Lvl m →+* L) (ev : Lvl 0 →+* L) : ℕ → L
  | 0 => ev (Lvl.x 0)
  | i + 1 => genVal ρ (i + 1)

/-- **E5.** A realization, **stated in `x`, `θ₀` and `y`**: `x′ = 1`; `yⁿ = a(θ₀)`; each source
generator (`θ₀` included) satisfies the exp or log equation of its source argument, evaluated in
`x`, `y` and the generators. `ρ` embeds the stored levels with `t ↦ coord(θ₀, y)` and
`xImg ↦ x`; `ev` is `ℚ(u) → L`, `u ↦ θ₀`. No derivative is stated in terms of `t` or `z`. -/
structure SubRealization (inp : SubInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ρ : Lvl inp.m →+* L
  ev : Lvl 0 →+* L
  x : L
  y : L
  x_deriv : x′ = 1
  x_img : ρ (xImg inp.kind inp.m) = x
  rad : y ^ inp.n = ev inp.a
  coord : ρ (from0 inp.m (Lvl.x 0)) = (inp.coord.zipIdx.map fun p => ev p.1 * y ^ p.2).sum
  steps : ∀ (i : ℕ) (s : SrcStep), inp.src.steps[i]? = some s →
    match s.kind with
    | .log => (srcGen ρ ev i)′ = Differential.logDeriv (s.arg.eval x y (srcGen ρ ev))
    | .exp => (srcGen ρ ev i)′ = (s.arg.eval x y (srcGen ρ ev))′ * srcGen ρ ev i
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ρ) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- A source expression's value in a realization. -/
def SubRealization.srcVal {inp : SubInput} (R : SubRealization inp C L) (e : XYExpr) : L :=
  e.eval R.x R.y (srcGen R.ρ R.ev)

/-- The scale factor of a realization. -/
def SubRealization.w {inp : SubInput} (R : SubRealization inp C L) (c : ParamCert) : L :=
  R.ρ (wS inp c)

/-- **E6.** What an answer means: about the **source** integrand, in `x`, `θ₀` and `y`. -/
def SubResult.Holds {inp : SubInput} (R : SubRealization inp C L) : SubResult inp → Prop
  | .answer _ _ _ (.integral _ _) => HasElementaryIntegral L (R.srcVal inp.src.f)
  | .answer _ _ _ .notElementary => ¬ HasElementaryIntegralAnyConstants L (R.srcVal inp.src.f)
  | .answer _ _ _ (.invalidTower _) => ¬ IsRegularTower inp.T
  | .answer _ _ _ (.unknown _) => True
  | .refused _ => True


end Risch.G0.Sub
