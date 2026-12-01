import Risch.S2b.ExpStageK
import Risch.S2b.WeakNormK
import Risch.S2b.Ops

/-!
# ADR 0051 (S2b), stage S2b-E: tests

**B-D8c, `expLogStageK`** (the exp stage over `K₀`) on the exp level `t = eˣ` (`Dt = t`) over
`K₀ = ℚ(c)` and over `ℚ`: honest inputs whose `ok` the run's check `checkOkEK` accepts (a log
term, a root sum over `ℚ(c)`, a Laurent polynomial, the degenerate `f = 0`), the residue exit's `no`
(`∫ 1/(eˣ + x)`), and adversarial producers (a reader that reads nothing; explicit roots that are
not roots; a factorization that is not one): the stage never returns an `ok` the run's check
rejects, and a wrong producer gives `err`, never `ok` or `no`. At `ℚ` the stage with
`FactorProducer.ofQ` answers today's (`expLogStageK_ofQ`, proved; the guards check the computation).
-/

namespace Risch.S2b.TE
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
-- controls: reading nothing errs (a nonconstant resultant must be read); a forged explicit root
-- (`2`, or the constant `c`, where the residue is `1`) errs: its log fails the run's check, on both
-- paths; a forged factorization is replaced by `[rest]` (the honest answer). (On the cheaper input
-- `t/(t + c)`: the honest root sums over `ℚ(c)` are interpreted, ~20–40 s each.)
#guard expKind B0 (noRead (QT 0) (LvlK (QT 0) 0)) X (t / (t + cc c)) == "err"
#guard expKind B0 (badRoot (QT 0) (LvlK (QT 0) 0) 2) X (t / (t + cc c)) == "err"
#guard expKind B0 (badRoot (QT 0) (LvlK (QT 0) 0) c) X (t / (t + cc c)) == "err"
#guard expKind B0 (badFactors (QT 0) (LvlK (QT 0) 0)) X (t / (t + cc c)) == "ok 0 1 0"
-- an honest explicit root is accepted (the reader's root `1` for `log(eˣ + c)`)
#guard expKind B0 (badRoot (QT 0) (LvlK (QT 0) 0) 1) X (t / (t + cc c)) == "ok 1 0 0"
-- the residue exit does not depend on the producer; the log part always reads the resultant, even
-- a constant one (today's `logPartT` calls `readMonic` the same way), so reading nothing errs on a
-- polynomial input too
#guard expKind B0 (noRead (QT 0) (LvlK (QT 0) 0)) X (1 / (t + x1)) == "no"
#guard expKind B0 (noRead (QT 0) (LvlK (QT 0) 0)) X (cc c * t) == "err"

/-! ## The B-D10 amendment: `posIntRoots`, and the weak normalizer over `K₀ = ℚ(c)`

The lead's guard (2026-12-01): `(z − c)(z − 2)` over `ℚ(c)` finds the root `2`. End to end: on the
base `ℚ(c)(x)` (`D = d/dx`), `f = c/x + 2/(x − 1)` has residues `c` and `2`, so `r₀ = (z − c)(z − 2)`
and the weak normalizer's `q` is `(x − 1)²`; its final witness passes `WeakNormEvXG.check`. Controls:
a finder listing nothing (today's `ℚ` reader reads `r₀` as `1`, the same effect), or a forged root
`3`, leaves `q = 1`, and the final witness fails the check (the root `2` remains). -/

abbrev z : Poly (QT 0) := CompPoly.CPolynomial.X
abbrev zC (a : QT 0) : Poly (QT 0) := CompPoly.CPolynomial.C a
abbrev cx (a : QT 0) : LvlK (QT 0) 0 := LvlK.cst 0 a

/-- `ExpOps.span` on the constants themselves (`selfConst`), for the base level's weak normalizer. -/
def opsC : ExpOps (QT 0) (QT 0) :=
  @ExpOps.span (QT 0) (QT 0) _ _ _ _ _ _ _ (selfConst (QT 0)) (RingHom.id _)
/-- A forged finder listing nothing. -/
def noRoots (ops : ExpOps (QT 0) (QT 0)) : ExpOps (QT 0) (QT 0) := { ops with posIntRoots := fun _ => [] }
/-- A forged finder listing `3`, not a root. -/
def badRoots (ops : ExpOps (QT 0) (QT 0)) : ExpOps (QT 0) (QT 0) := { ops with posIntRoots := fun _ => [3] }

/-- The base level's weak normalization of `f` over `ℚ(c)`: `q`, and whether the final witness (for
`f − Dq/q`) passes `WeakNormEvXG.check ops`. -/
def wn (ops : ExpOps (QT 0) (QT 0)) (f : LvlK (QT 0) 0) : Poly (QT 0) × Bool :=
  letI : Differential (QT 0) := ⟨0⟩
  letI : FastResultant (QT 0) := genFastRes (QT 0)
  let tp : Poly (QT 0) := CompPoly.CPolynomial.C 1
  let w := weakNormWitGK ops tp (splitWit tp) (show Frac (QT 0) from f)
  let f' : Frac (QT 0) := (show Frac (QT 0) from f) - ofP (Poly.polyDM tp w.1) / ofP w.1
  (w.1, w.2.check ops tp f')

-- the finders: over `ℚ(c)` (`(z − c)(z − 2)`: `[2]`; `(z − c)(z − c − 1)`: none; rational roots) and
-- today's over `ℚ`
#guard posIntRootsK ((z - zC c) * (z - zC 2)) == [2]
#guard posIntRootsK ((z - zC c) * (z - zC (c + 1))) == []
#guard posIntRootsK ((z - 1) * (z - zC 2) * (z + 3)) == [1, 2]
#guard posIntRootsQ ((CompPoly.CPolynomial.X - 1) * (CompPoly.CPolynomial.X - 2) *
  (CompPoly.CPolynomial.X + 3)) == [1, 2]
-- the weak normalizer over `ℚ(c)`: the root `2` found, `q = (x − 1)²`, the final witness checked
#guard (wn opsC (cx c / X + 2 / (X - 1))).1 == (z - 1) ^ 2
#guard (wn opsC (cx c / X + 2 / (X - 1))).2
-- residue `1`: `q = x − 1`; residue `c` alone: `q = 1`; residue `2` at the pole `x = c`: `(x − c)²`
#guard wn opsC (cx c / X + 1 / (X - 1)) == (z - 1, true)
#guard wn opsC (cx c / X) == (1, true)
#guard wn opsC (cx c / X + 2 / (X - cx c)) == ((z - zC c) ^ 2, true)
-- controls: a finder listing nothing, or a forged root, misses `2`: `q = 1`, the check fails
#guard wn (noRoots opsC) (cx c / X + 2 / (X - 1)) == (1, false)
#guard wn (badRoots opsC) (cx c / X + 2 / (X - 1)) == (1, false)

/-! ## Over `ℚ`: today's producer is today's stage (`expLogStageK_ofQ`) -/

abbrev x0 : Lvl 0 := LvlK.x 0
abbrev tq : Lvl 1 := LvlK.t 0
abbrev xq : Lvl 1 := LvlK.up x0

/-- Today's answer's kind, as `expKind`'s (logs, roots, Laurent support). -/
def todayKind (f : Lvl 1) : String :=
  letI : Differential (Lvl 0) := ⟨Tower.base.D⟩
  match expLogStage (Tower.base.D x0) (fun R => [R]) (show Frac (Lvl 0) from f) with
  | .ok _ logs roots s _ => s!"ok {logs.length} {roots.length} {s.card}"
  | .no => "no"
  | .err => "err"

-- `∫ eˣ/(eˣ + 1)` (an explicit rational root: a log), `∫ eˣ/(e²ˣ + 1)` (a root sum), `∫ 1/(eˣ + x)`
#guard expKind TowerK.base (FactorProducer.ofQ (Lvl 0)) x0 (tq / (tq + 1)) == todayKind (tq / (tq + 1))
#guard expKind TowerK.base (FactorProducer.ofQ (Lvl 0)) x0 (tq / (tq + 1)) == "ok 1 0 0"
#guard expKind TowerK.base (FactorProducer.ofQ (Lvl 0)) x0 (tq / (tq ^ 2 + 1)) ==
  todayKind (tq / (tq ^ 2 + 1))
#guard expKind TowerK.base (FactorProducer.ofQ (Lvl 0)) x0 (1 / (tq + xq)) == "no"
#guard todayKind (1 / (tq + xq)) == "no"
-- over `ℚ`, `dyn` finds no explicit roots: the same log as a root sum (same kind of answer)
#guard expKind TowerK.base (FactorProducer.dyn ℚ (Lvl 0)) x0 (tq / (tq + 1)) == "ok 0 1 0"
-- a negative control for the comparison: different inputs are told apart
#guard expKind TowerK.base (FactorProducer.ofQ (Lvl 0)) x0 (tq / (tq + 1)) != todayKind (tq + 1 / tq)

end Risch.S2b.TE
