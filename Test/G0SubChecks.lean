import Risch.G0.Sub.Exists
/-!
# ADR 0010: the checkers and the run (E1–E6)

The signed-off draft's tests (ADR 0010, Appendix B as at `ffc0bb4`), verbatim: path tests through
`rischSubWith` with hand-supplied certificates and sources (stand-ins for the S4 front end) on
three corpus entries and synthetic inputs (`x` in the integrand, a log step above, `q = 1/2`,
`∫ √(log x)`, `∫ x`); degenerate settings and forgeries for `checkSrcS`; refusals; a log-constant
relation (`invalidTower`); `unknown`'s pass-through with a constructed solver. The review's
killing tests R2 (a), (f), (g) are marked; each is the only test of its clause (ADR 0010,
Appendix C: 31 of 32 draft mutants killed, `noKindOk` by design).
-/
/-! ## Tests (ADR 0010 draft; appended to the draft as `DraftTests.lean`) -/

namespace Risch.G0.Sub.Tests

open Risch Risch.Run Risch.G0 Risch.G0.Sub

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
abbrev t : Lvl 0 := Lvl.x 0

def tag : {i : SubInput} → SubResult i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"

def run (c : ParamCert) (inp : SubInput) : String := tag (rischSubWith (fun _ => some c) inp)

open XYExpr in
abbrev X' := XYExpr.x
abbrev Y' := XYExpr.y
abbrev G (i : ℕ) := XYExpr.gen i
instance : Add XYExpr := ⟨.add⟩
instance : Mul XYExpr := ⟨.mul⟩
instance : Neg XYExpr := ⟨.neg⟩
instance : Sub XYExpr := ⟨fun a b => .add a (.neg b)⟩
instance : OfNat XYExpr n := ⟨.rat n⟩
def inv' (e : XYExpr) : XYExpr := .inv e

/-! ### R-exp-1084: `√(e^{2x} + 1)·eˣ` (θ₀ = eˣ, y² = θ₀² + 1, t = θ₀ + y) -/

/-- `θ₀ = (t² − 1)/(2t)`, `y = (t² + 1)/(2t)`. -/
def X1084 : Lvl 0 := qq 0 (1/2) * t - qq 0 (1/2) * t⁻¹
def Y1084 : Lvl 0 := qq 0 (1/2) * t + qq 0 (1/2) * t⁻¹
def c1084 : ParamCert := ⟨X1084, Y1084⟩
def S1084 : Source := ⟨[⟨.exp, X'⟩], G 0 * Y'⟩

def P1084 : SubInput :=
  { n := 2, a := t ^ 2 + 1, coord := [t, 1], kind := .exp 1, src := S1084,
    m := 1, T := Tower.base.snoc (.log X1084 (by decide +kernel)),
    f := from0 1 (X1084 * Y1084) }

#guard checkParamS P1084 c1084
#guard checkSrcS P1084 c1084
-- the transformed integrand is `f·X′/X = Y·X′`, at level 0
#guard decide ((show Lvl 1 from gOfS P1084 c1084) = from0 1 (Y1084 * Tower.base.D X1084))
#guard run c1084 P1084 == "integral"

/-! ### R-log-270: `√(log x + 1)/x` (θ₀ = log x, y² = θ₀ + 1, t = y) -/

def X270 : Lvl 0 := t ^ 2 - 1
def c270 : ParamCert := ⟨X270, t⟩
def P270 : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y' * inv' X'⟩,
    m := 1, T := Tower.base.snoc (.exp X270), f := tl 1 * (th 1 0)⁻¹ }

#guard checkParamS P270 c270
#guard checkSrcS P270 c270
-- `w = z·X′(t)`: the transformed integrand is `t·z⁻¹·2t·z = 2t²`
#guard decide ((show Lvl 1 from gOfS P270 c270) = qq 1 2 * tl 1 ^ 2)
#guard run c270 P270 == "integral"

/-! ### R-exp-1140: `e^{2x}/(eˣ + 1)^{1/3}` (n = 3; `e^{2x}` written `θ₀²`, front-end rule 2′) -/

def X1140 : Lvl 0 := t ^ 3 - 1
def c1140 : ParamCert := ⟨X1140, t⟩
def P1140 : SubInput :=
  { n := 3, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩], .pow (G 0) 2 * inv' Y'⟩,
    m := 1, T := Tower.base.snoc (.log X1140 (by decide +kernel)),
    f := from0 1 (X1140 ^ 2 * t⁻¹) }

#guard checkSrcS P1140 c1140
#guard run c1140 P1140 == "integral"

/-! ### Synthetic: `x` present, a step above, `q ≠ 1`, `notElementary` -/

/-- `∫ (y + x·θ₀/(2y))` with `θ₀ = eˣ`, `y² = 1 + θ₀`: `= x·y`. `x` is in the integrand. -/
def Xs : Lvl 0 := t ^ 2 - 1
def cs : ParamCert := ⟨Xs, t⟩
def Pxs : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩], Y' + X' * G 0 * inv' (2 * Y')⟩,
    m := 1, T := Tower.base.snoc (.log Xs (by decide +kernel)),
    f := tl 1 + th 1 0 * from0 1 Xs * (qq 1 2 * tl 1)⁻¹ }
#guard checkSrcS Pxs cs
#guard run cs Pxs == "integral"

/-- A log step above: `∫ (log y + x·θ₀/(2(1 + θ₀)))  = x·log y`; the tower `ℚ(t)(log(t²−1))(log t)`
is a log tower. -/
def Pstep : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩, ⟨.log, Y'⟩], G 1 + X' * G 0 * inv' (2 * (1 + G 0))⟩,
    m := 2, T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.log (tl 1) (by decide +kernel)),
    f := th 2 1 + th 2 0 * from0 2 Xs * (qq 2 2 * (1 + from0 2 Xs))⁻¹ }
#guard checkSrcS Pstep cs
example : Pstep.T.IsLogTower := by simp [Pstep, Tower.IsLogTower, TowerK.IsLogTower]
#guard run cs Pstep == "integral"

/-- `q = 1/2`: `θ₀ = e^{x/2}`, `∫ θ₀·√(1 + θ₀) = (4/3)(1 + θ₀)^{3/2}`; `x ↦ 2z`. -/
def Phalf : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp (1/2),
    src := ⟨[⟨.exp, qq0 X'⟩], G 0 * Y'⟩,
    m := 1, T := Tower.base.snoc (.log Xs (by decide +kernel)), f := from0 1 (Xs * t) }
  where qq0 (e : XYExpr) : XYExpr := .mul (.rat (1/2)) e
#guard checkSrcS Phalf cs
#guard run cs Phalf == "integral"
-- the scale factor's `1/q` (review R2 (a); the only guard on `gOfS` with `q ≠ 1`; kills `wNoQ`):
-- `g = f·X′/(q·X)` with `f = X·t`, `q = 1/2`
#guard decide ((show Lvl 1 from gOfS Phalf cs) = from0 1 (Xs * t * Tower.base.D Xs * (qq 0 2) * Xs⁻¹))

/-- `∫ √(log x) dx` is not elementary (`√π·erfi`): `θ₀ = log x = t²`, `g = 2t²·e^{t²}`. -/
def Psqrtlog : SubInput :=
  { n := 2, a := t, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y'⟩,
    m := 1, T := Tower.base.snoc (.exp (t ^ 2)), f := tl 1 }
def csl : ParamCert := ⟨t ^ 2, t⟩
#guard checkSrcS Psqrtlog csl
#guard run csl Psqrtlog == "notElementary"

/-- `∫ x dx` via `θ₀ = log x` (`n = 1`, `y = θ₀`): an exp tower, `g = z²`. -/
def Pxlog : SubInput :=
  { n := 1, a := t, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], X'⟩,
    m := 1, T := Tower.base.snoc (.exp t), f := th 1 0 }
def cxl : ParamCert := ⟨t, t⟩
#guard checkParamS Pxlog cxl
#guard checkSrcS Pxlog cxl
#guard run cxl Pxlog == "integral"

-- zero integrand
#guard run c1084 { P1084 with src := ⟨S1084.steps, 0⟩, f := 0 } == "integral"

/-! ### Degenerate settings and forgeries (each `checkSrcS = false` unless stated) -/

-- `q = 0`: `x ↦ 0`
#guard !checkSrcS { P1084 with kind := .exp 0 } c1084
-- no steps (`m = 0`), and no source step for a stored one
#guard !checkSrcS { P1084 with src := ⟨[], G 0 * Y'⟩, m := 0, T := .base, f := from0 0 (X1084 * Y1084) } c1084
#guard !checkSrcS { P1084 with src := ⟨[], G 0 * Y'⟩ } c1084
-- the wrong substitution kind (log for an exp source step)
#guard !checkSrcS { P1084 with kind := .log } c1084
-- source step 0 of the wrong kind
#guard !checkSrcS { P1084 with src := ⟨[⟨.log, X'⟩], G 0 * Y'⟩ } c1084
-- the stored step 0 not inverted (`exp X(t)` for `θ₀ = eˣ`)
#guard !checkSrcS { P1084 with T := Tower.base.snoc (.exp X1084) } c1084
-- **a constant in the stored step 0:** `log(2·X(t))` (same derivative; `z = x + log 2`)
#guard !checkSrcS { P1084 with T := Tower.base.snoc (.log (2 * X1084) (by decide +kernel)) } c1084
-- **a constant in the source step 0:** `θ₀ = e^{x+1}` (`= e·eˣ`), and `θ₀ = log(2x)`
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, X' + 1⟩], G 0 * Y'⟩ } c1084
#guard !checkSrcS { P270 with src := ⟨[⟨.log, 2 * X'⟩], Y' * inv' X'⟩ } c270
-- `q` disagreeing with the source argument (`e^{2x}` declared as `q = 1`), and the honest `q = 2`
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, 2 * X'⟩], G 0 * Y'⟩ } c1084
#guard checkSrcS { P1084 with src := ⟨[⟨.exp, 2 * X'⟩], G 0 * Y'⟩, kind := .exp 2 } c1084
-- step 0's argument naming `θ₀` itself (`θ₀ = exp(θ₀)`)
#guard !checkSrcS { P1084 with src := ⟨[⟨.exp, G 0⟩], G 0 * Y'⟩ } c1084
-- a dropped factor in the stored integrand
#guard !checkSrcS { P1084 with f := from0 1 X1084 } c1084
-- a generator beyond the tower, and an inverse of zero
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, G 1⟩ } c1084
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, inv' (X' - X')⟩ } c1084
-- **forgery:** an inverse of zero in the source, with the stored integrand `0` (`0⁻¹ = 0` in a
-- field, so only the `toTS` zero check rejects it)
#guard !checkSrcS { P1084 with src := ⟨S1084.steps, inv' (X' - X')⟩, f := 0 } c1084
-- `q = 0` is also rejected without the `q ≠ 0` clause: `x ↦ 0`, and step 0's argument cannot
-- be `z` (the clause is kept for J4a's `w ≠ 0`; mutant `noKindOk` survives by design)
#guard !checkSrcS { P1084 with kind := .exp 0, src := ⟨[⟨.exp, 0 * X'⟩], G 0 * Y'⟩ } c1084
-- `x` and `θ₀` confused in the source (`1/θ₀` for `1/x`)
#guard !checkSrcS { P270 with src := ⟨[⟨.log, X'⟩], Y' * inv' (G 0)⟩ } c270
-- a stored step 1 of the wrong kind (`exp(t)` for the source's `log y`; review R2 (f); the only
-- test of the step-kind clause for `i ≥ 1`; kills `noKind1`)
#guard !checkSrcS { Pstep with T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.exp (tl 1)) } cs
-- a stored step 1 whose argument differs from the source's (`log(2t)` for `log y`; review R2 (g);
-- the only test of the step-argument clause for `i ≥ 1`; kills `noArg1`)
#guard !checkSrcS { Pstep with T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc (.log (qq 1 2 * tl 1) (by decide +kernel)) } cs
-- a corrupted certificate: `certificateRejected`; no certificate: `noCertificate`
#guard run ⟨X1084, -Y1084⟩ P1084 == "refused:certificateRejected"
#guard tag (rischSubWith (fun _ => none) P1084) == "refused:noCertificate"
#guard run c1084 { P1084 with f := from0 1 X1084 } == "refused:sourceMismatch"
-- **a log-constant relation** between `x`'s step and a source step (`log(eˣ) = x`), stored
-- literally: both checks pass and v1 answers `invalidTower`
def Plogexp : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .exp 1,
    src := ⟨[⟨.exp, X'⟩, ⟨.log, G 0⟩], G 1⟩,
    m := 2, T := (Tower.base.snoc (.log Xs (by decide +kernel))).snoc
      (.log (from0 1 Xs) (by decide +kernel)),
    f := th 2 1 }
#guard checkSrcS Plogexp cs
#guard run cs Plogexp == "invalidTower"

/-! ### `unknown`: pass-through with a constructed solver (no input makes `risch` answer it) -/

def fakeSolve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g
  | _, .snoc T (.exp b), _ => .unknown (.parametricLogDeriv [askAt T b 0 .degreeBound 0] (by simp))
  | _, _, _ => .unknown .notYetImplemented
-- the log-case stored tower ends in `x`'s exp step: one cited question comes through
#guard tag (rischSubCore fakeSolve (fun _ => some c270) P270) == "unknown 1"
#guard tag (rischSubCore fakeSolve (fun _ => some c1084) P1084) == "unknown other"
-- refusals come before the solver
#guard tag (rischSubCore fakeSolve (fun _ => some c1084) { P1084 with f := from0 1 X1084 }) ==
  "refused:sourceMismatch"
#guard tag (rischSubCore fakeSolve (fun _ => none) P270) == "refused:noCertificate"

end Risch.G0.Sub.Tests
