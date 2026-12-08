import Risch.S2b.ExpStageK
import Risch.S2b.WeakNormK
import Risch.S2b.Ops

/-!
# ADR 0051 (S2b), stage S2b-E: tests (1 of 2)

Split from `Test/S2bE.lean` (the lead, 2026-12-07: 245–261 s against 300 s): this file has the
exp stage over `ℚ(c)` (honest inputs and the residue exit); `S2bE2.lean` has its producer
controls, the B-D10 amendment's finders and weak normalizer, and the comparison over `ℚ`.

**B-D8c, `expLogStageK`** (the exp stage over `K₀`) on the exp level `t = eˣ` (`Dt = t`) over
`K₀ = ℚ(c)` and over `ℚ`: honest inputs whose `ok` the run's check `checkOkEK` accepts (a log
term, a root sum over `ℚ(c)`, a Laurent polynomial, the degenerate `f = 0`), the residue exit's `no`
(`∫ 1/(eˣ + x)`), and adversarial producers (a reader that reads nothing; explicit roots that are
not roots; a factorization that is not one): the stage never returns an `ok` the run's check
rejects, and a wrong producer gives `err`, never `ok` or `no`. At `ℚ` the stage with
`FactorProducer.ofQ` answers today's (`expLogStageK_ofQ`, proved; the guards check the computation).
-/

namespace Risch.S2b.TE1
open Risch Risch.Run Risch.S2 Risch.S2b Risch.Exp

/-- The stage's answer at the exp level `T.snoc (.exp b)` (`T` at level 0), with the run's check
of an `ok`: `ok L R s` (`L` logs, `R` root sums, `s` the Laurent support's size) when it passes. -/
def expKind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (T : TowerK K₀ 0)
    (fp : FactorProducer K₀ (LvlK K₀ 0)) (b : LvlK K₀ 0) (f : LvlK K₀ 1) : String :=
  letI : Differential (LvlK K₀ 0) := ⟨T.D⟩
  match expLogStageK (LvlK.cst 0) fp (T.D b) f with
  | .ok v₀ logs roots =>
    match checkOkEK (LvlK.cst 0) (T.D b) f v₀ logs roots with
    | some sa => s!"ok {logs.length} {roots.length} {sa.1.card}"
    | none => "ok-unchecked"
  | .no => "no"
  | .err => "err"

/-- A producer that reads nothing (the reader's control). -/
def noRead (K₀ K : Type) [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K] [ToConst K₀ K] :
    FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with read := fun _ => none }

/-- A forged producer: proposes `r` as an explicit root of every squarefree resultant. -/
def badRoot (K₀ K : Type) [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K] [ToConst K₀ K]
    (r : K₀) : FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with roots := fun _ => [r] }

/-- A forged producer: proposes `[z, z]` as the factorization of every `rest` (not its factorization:
`factorsOfK` must replace it by `[rest]`, so the answer is the honest one). -/
def badFactors (K₀ K : Type) [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K] [ToConst K₀ K] :
    FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with factors := fun _ => [CompPoly.CPolynomial.X, CompPoly.CPolynomial.X] }

/-! ## Over `K₀ = ℚ(c)`: the exp level `t = eˣ` -/

abbrev c : QT 0 := cvar 0 0
abbrev X : LvlK (QT 0) 0 := LvlK.x 0
abbrev cc (a : QT 0) : LvlK (QT 0) 1 := LvlK.cst 1 a
abbrev x1 : LvlK (QT 0) 1 := LvlK.up X
abbrev t : LvlK (QT 0) 1 := LvlK.t 0
abbrev B0 : TowerK (QT 0) 0 := TowerK.base
abbrev dynC : FactorProducer (QT 0) (LvlK (QT 0) 0) := FactorProducer.dyn (QT 0) (LvlK (QT 0) 0)

-- honest inputs: `∫ c·eˣ` (Laurent, support `{1}`), `∫ eˣ/(eˣ + c) = log(eˣ + c)` (residue `1`,
-- one root sum under `dyn`: no explicit roots over `K₀`), `∫ eˣ/(e²ˣ − c)` (residues `±1/(2√c)`, a
-- root sum over `ℚ(c)`), `∫ (eˣ + e⁻ˣ)`, the degenerate `f = 0`
#guard expKind B0 dynC X (cc c * t) == "ok 0 0 1"
#guard expKind B0 dynC X (t / (t + cc c)) == "ok 0 1 0"
#guard expKind B0 dynC X (t / (t ^ 2 - cc c)) == "ok 0 1 0"
#guard expKind B0 dynC X (t + 1 / t) == "ok 0 0 2"
#guard expKind B0 dynC X 0 == "ok 0 0 0"
-- the residue exit: `∫ 1/(eˣ + x)` has a non-constant residue (`1/(1 − x)`): `no`
#guard expKind B0 dynC X (1 / (t + x1)) == "no"
end Risch.S2b.TE1
