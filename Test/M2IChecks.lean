import Risch.M2I.Run

/-! # ADR 0018 (signed off 2026-11-11): Appendix B's tests, verbatim (S3) -/

namespace Risch.M2I.Tests
open Risch Risch.M2I

instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

abbrev Ki := QF (-1)
/-- `i` and rational constants of `ℚ(i)`. -/
def iK : Ki := ⟨0, 1⟩
def qK (q : ℚ) : Ki := ⟨q, 0⟩

/-! ## Expressions over `ℚ(i)` (the trig front end's output shape) -/

abbrev E := ExprK Ki
def X : E := .x
def c (k : Ki) : E := .cst k
def I : E := .cst iK
def q (r : ℚ) : E := .cst (qK r)
def sub (a b : E) : E := .add a (.neg b)
def dv (a b : E) : E := .mul a (.inv b)
/-- `θ = e^{ix}`, `θ⁻¹ = e^{−ix}`. -/
def θ : E := .exp (.mul I X)
def θi : E := .exp (.neg (.mul I X))
/-- `sin x = (θ − θ⁻¹)/(2i)`, `cos x = (θ + θ⁻¹)/2`. -/
def sinE : E := dv (sub θ θi) (.mul (q 2) I)
def cosE : E := dv (.add θ θi) (q 2)

def kind {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K] {e G : ExprK K} :
    IntResultK e G → String
  | .integral .. => "integral"
  | .refused m => s!"refused: {m}"

def run (e G : E) : String := kind (integrateK e G)

/-- v2: the generated builder and checker on one expression (not the run, which has no report exit
since v2): `rep`, or the checked report's kind. Keeps the κ rule (E3, CK) under test for F1. -/
def bkind (e : E) : String :=
  match buildK e with
  | .rep _ => "rep"
  | .report w => match checkReportK e w with
    | .ok o => s!"report {repr o.kind}"
    | .error m => s!"report rejected: {m}"
  | .failed m => s!"failed: {m}"

/-! ## Sanity: `x′ = 1`, `i′ = 0`, `θ′ = i·θ` (over the tower `exp(i·x)`) -/

def T1 : TowerK Ki 1 := TowerK.base.snoc (.exp (LvlK.cst 0 iK * LvlK.x 0))
#guard T1.D (LvlK.x 1) = 1
#guard T1.D (LvlK.cst 1 iK) = 0
#guard T1.D (LvlK.t 0) = LvlK.cst 1 iK * LvlK.t 0
#guard T1.D (LvlK.t 0) ≠ LvlK.t 0          -- not the derivation of `eˣ`

/-! ## The tower check over `K` -/

#guard (match checkTowerK T1 with | .regular => true | _ => false)
-- `log θ` is `i·x`: `u′/u = i` is in the ℚ-span of `w = (i)`: a new constant `t₂ − i·x`... over
-- `K` the span finds `r = 1` and the relation is checked: irregular
def T2 : TowerK Ki 2 := T1.snoc (.log (LvlK.t 0) (LvlK.t_ne_zero 0))
#guard (match checkTowerK T2 with | .relation _ => true | _ => false)
-- `exp(2ix)` over `θ`: `2i = 2·w`: irregular (`t₂/θ²` constant)
def T3 : TowerK Ki 2 := T1.snoc (.exp (LvlK.cst 1 (qK 2) * LvlK.cst 1 iK * LvlK.x 1))
#guard (match checkTowerK T3 with | .relation _ => true | _ => false)
-- the coordinate trap: `exp((1+i)x)` then `exp(x)`: projecting on `1` alone would read
-- `1 = r·(1+i)` as `r = 1`; all coordinates give no solution: regular
def T4 : TowerK Ki 2 :=
  (TowerK.base.snoc (.exp (LvlK.cst 0 ⟨1, 1⟩ * LvlK.x 0))).snoc (.exp (LvlK.x 1))
#guard (match checkTowerK T4 with | .regular => true | _ => false)
#guard flatQK 0 (fun _ : Fin 1 => (LvlK.cst 0 iK : LvlK Ki 0)) = [fun _ => 0, fun _ => 1]
-- a forged span answer (rule 9b; `stepFromK` takes it as an argument): over `θ = e^{ix}`, the
-- step `log x` with the forged `r = (1)` claims `D(i·x) = 1/x`; the identity is decided: `failed`
#guard (match stepFromK T1 (.log (LvlK.x 1) (LvlK.x_ne_zero 1)) (some fun _ => 1) with
  | .failed => true | _ => false)

/-! ## Path tests: the run on trig entries (the producer's `G`: stand-ins until S4) -/

-- R-log-356: `∫ cot x·log(sin x) = log(sin x)²/2`
def cotE : E := dv (.mul I (.add θ θi)) (sub θ θi)
#guard run (.mul cotE (.log sinE)) (.mul (q (1/2)) (.zpow (.log sinE) 2)) == "integral"
-- R-log-366: `∫ log(sin x)·cos x = sin x·log(sin x) − sin x`
#guard run (.mul (.log sinE) cosE) (sub (.mul sinE (.log sinE)) sinE) == "integral"
-- R-exp-1124: `∫ e^{−x} cos 3x` (Rubi's antiderivative, in exp form)
def θ3 : E := .exp (.mul (.mul (q 3) I) X)
def θ3i : E := .exp (.neg (.mul (.mul (q 3) I) X))
def em : E := .exp (.neg X)
#guard run (.mul em (dv (.add θ3 θ3i) (q 2)))
  (.add (.mul (q (-1/10)) (.mul em (dv (.add θ3 θ3i) (q 2))))
        (.mul (q (3/10)) (.mul em (dv (sub θ3 θ3i) (.mul (q 2) I))))) == "integral"

/-! ## Forgeries (rule 9b) -/

-- the antiderivative without the factor `1/2`
#guard run (.mul cotE (.log sinE)) (.zpow (.log sinE) 2) == "refused: the identity G′ = e fails"
-- `i ↦ −i` in `G` only (the conjugate antiderivative of a different integrand)
#guard run (.mul (.log sinE) cosE)
  (sub (.mul (dv (sub θ θi) (.mul (q (-2)) I)) (.log sinE)) sinE) ==
  "refused: the identity G′ = e fails"
-- `G = 0` (an empty certificate) for a nonzero integrand
#guard run cosE (q 0) == "refused: the identity G′ = e fails"

/-! ## Reports are refusals (v2, review M-1, option (b)) -/

-- the review's witnesses: a report caused by the witness `G` (rule 9c) is a refusal
-- (1) `e = cos x` is defined; `G = 1/0` (v1: `report undefined`)
#guard run cosE (.inv (q 0)) == "refused: the certificate does not build: a report on e + G"
-- (3) `e = log(−sin x)` builds alone; `G = 0·log(sin x)` adds a `κ = −1` relation (v1: `report undefined`)
#guard run (.log (.neg sinE)) (.mul (q 0) (.log sinE)) == "refused: the certificate does not build: a report on e + G"
-- honest controls: the same `e`s with honest `G`s are not refused for a report
#guard run cosE sinE == "integral"
#guard run (.log (.neg sinE)) (q 0) == "refused: the identity G′ = e fails"

/-! ## The κ rules (the ADR's decision 6), on the generated builder and checker (`bkind`) -/

-- `κ = −1`: `log(sin x) + log(−sin x)`: defined nowhere (ADR 0008's rule, over `K`)
#guard bkind (.add (.log sinE) (.log (.neg sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = i`: `log(sin x) + log(i·sin x)`: defined nowhere (new: `i⁴ = 1`)
#guard bkind (.add (.log sinE) (.log (.mul I sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = −i`
#guard bkind (.add (.log sinE) (.log (.mul (.neg I) sinE))) == "report Risch.M2I.ReportKind.undefined"
-- `κ = 2`: a transcendental constant `log 2`: `logConst`
#guard bkind (.add (.log sinE) (.log (.mul (q 2) sinE))) == "report Risch.M2I.ReportKind.logConst"
-- the run refuses each of them (v1: the reports above)
#guard run (.add (.log sinE) (.log (.neg sinE))) (q 0) == "refused: the certificate does not build: a report on e + G"
#guard run (.add (.log sinE) (.log (.mul (q 2) sinE))) (q 0) == "refused: the certificate does not build: a report on e + G"
-- honest control: a lone `log(sin x)` keeps its constant factor `1/(2i)` inside (a generator)
#guard bkind (.log sinE) == "rep"
#guard run (.log sinE) (q 0) == "refused: the identity G′ = e fails"
#guard isRootOfUnityB 4 iK && isRootOfUnityB 4 (-iK) && isRootOfUnityB 4 (qK (-1)) &&
  !isRootOfUnityB 4 (qK 1) && !isRootOfUnityB 4 (qK 2) && !isRootOfUnityB 4 (⟨1, 1⟩ : Ki)

/-! ## Degenerate settings -/

-- `K = ℚ`: `∫ 1/x = log x` over `ℚ`
#guard kind (integrateK (K := ℚ) (.inv .x) (.log .x)) == "integral"
-- the zero integrand and `G = 0`
#guard run (q 0) (q 0) == "integral"
-- an undefined integrand (`1/0`): refused (v1: `report undefined`); the checker's kind is `undefined`
#guard run (.inv (q 0)) (q 0) == "refused: the certificate does not build: a report on e + G"
#guard bkind (.inv (q 0)) == "report Risch.M2I.ReportKind.undefined"

end Risch.M2I.Tests
