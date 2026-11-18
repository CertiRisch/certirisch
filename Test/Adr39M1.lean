import Risch.Const.TotalK

/-!
# ADR 0039 M1: tests for D5–D6 (Part 2's draft tests, Appendix C's test block)

Part 2's tests for the definitions merged at M1: `runXK`/`rischK₀` at `ℚ` against today's run, the
certificate check over `K₀ = ℚ(c)`, the `intLimFrom` path test reaching `c ∉ ℚ` (review M-5),
`runXK` on exp steps, `dyn`'s reader, the run's check of a stage's `ok` (review P1, H-1), the
`ℚ` relation and `invalidTower` (L-1), the forged stage logs and `v₀` (re-review L-1, L-3), and
**`dyn`'s stage over `K₀`** (M1, `logStageK_dyn_ok`/`logStageK0_dyn_ok`'s honest inputs and the
reader's control). Part 2's `Sound` control (review P2) moves with `Sound` to M2, its `F5Model`
control (re-review H-1) with `F5Model` to M4.
-/
namespace Risch.S2.T2
open Risch Risch.Run Risch.S2 Risch.P11b Risch.Rde

/-! ## D6d at `ℚ`: `runXK` with today's parameters is `runX` (proved: `runXK_ofQ`; these guards
check the computation, and that `RunResC`'s components are compared, not only kinds) -/

def kindC {K₀ F : Type} [Field K₀] [Field F] : RunResC K₀ F → String
  | .int .. => "int" | .no => "no" | .internalError => "err" | .notYetImplemented => "nyi"

def kindG {F : Type} [Field F] [DecidableEq F] : RunResG F → String
  | .int .. => "int" | .no => "no" | .internalError => "err" | .notYetImplemented => "nyi"

def sameRun {n : ℕ} (a : RunResC ℚ (Lvl n)) (b : RunResG (Lvl n)) : Bool :=
  match a, b with
  | .int v logs roots, .int v' logs' roots' =>
    v == v' && logs == logs' && roots.length == roots'.length
  | .no, .no => true
  | .internalError, .internalError => true
  | .notYetImplemented, .notYetImplemented => true
  | _, _ => false

abbrev x0 : Lvl 0 := LvlK.x 0
theorem x0_ne : x0 ≠ 0 := by decide
abbrev Tlog : Tower 1 := Tower.base.snoc (.log x0 x0_ne)
abbrev u (a : Lvl 0) : Lvl 1 := LvlK.up a
abbrev t1 : Lvl 1 := LvlK.t 0

-- base level: `∫ 1/x = log x` (a log term), `∫ x = x²/2`, `∫ 1/(x²+1)` (a root sum)
#guard sameRun (runXK RunParamsK.ofQ Tower.base (1 / x0)) (runX Tower.base (1 / x0))
#guard sameRun (runXK RunParamsK.ofQ Tower.base x0) (runX Tower.base x0)
#guard sameRun (runXK RunParamsK.ofQ Tower.base (1 / (x0 ^ 2 + 1)))
  (runX Tower.base (1 / (x0 ^ 2 + 1)))
#guard kindC (runXK RunParamsK.ofQ Tower.base (1 / (x0 ^ 2 + 1))) == "int"
-- `ℚ(x)(log x)`: `∫ log x` (int), `∫ 1/log x` (no: li), `∫ 1/(x·log x)` (log log x)
#guard sameRun (runXK RunParamsK.ofQ Tlog t1) (runX Tlog t1)
#guard sameRun (runXK RunParamsK.ofQ Tlog (1 / t1)) (runX Tlog (1 / t1))
#guard kindC (runXK RunParamsK.ofQ Tlog (1 / t1)) == "no"
#guard sameRun (runXK RunParamsK.ofQ Tlog (1 / (u x0 * t1))) (runX Tlog (1 / (u x0 * t1)))
-- `∫ log x/(x+1)` (dilogarithm): the stage passes (a polynomial in `t`), IPP's `LI` answers `no`
#guard sameRun (runXK RunParamsK.ofQ Tlog (u (1 / (x0 + 1)) * t1)) (runX Tlog (u (1 / (x0 + 1)) * t1))
#guard kindC (runXK RunParamsK.ofQ Tlog (u (1 / (x0 + 1)) * t1)) == "no"
-- degenerate input `f = 0`
#guard sameRun (runXK RunParamsK.ofQ Tlog 0) (runX Tlog 0)
-- an exp step: `.notYetImplemented` on both (S2b)
abbrev Texp : Tower 1 := Tower.base.snoc (.exp x0)
#guard kindC (runXK RunParamsK.ofQ Texp t1) == "nyi"

-- a negative control for `sameRun`: different answers are told apart
#guard !sameRun (runXK RunParamsK.ofQ Tower.base x0) (runX Tower.base (2 * x0))

/-! ## D6b over `K₀ = ℚ(c)`: `∫ c/x = c·log x`, checked by `checkTowerIntegralK` -/

abbrev c : QT 0 := cvar 0 0
abbrev B : TowerK (QT 0) 0 := TowerK.base
abbrev X : LvlK (QT 0) 0 := LvlK.x 0
abbrev cc (a : QT 0) : LvlK (QT 0) 0 := LvlK.cst 0 a

def certC (k : QT 0) (v : LvlK (QT 0) 0) : TowerIntegralCertK B (cc c / X) := ⟨v, [(k, X)], []⟩

-- honest: `c/x = D 0 + c·(Dx/x)`
#guard checkTowerIntegralK B (cc c / X) (certC c 0)
-- forgeries: wrong coefficient (`2c`, the rational `1`), a zero coefficient, a wrong `v`
#guard !checkTowerIntegralK B (cc c / X) (certC (2 * c) 0)
#guard !checkTowerIntegralK B (cc c / X) (certC 1 0)
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, X), (0, X)], []⟩
#guard !checkTowerIntegralK B (cc c / X) (certC c X)
-- a log argument `0` (degenerate witness) is rejected
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, 0)], []⟩
-- the equation holds (`c·D0/0 = 0`) but a log argument is `0`: rejected only by `cu.2 ≠ 0`
#guard !checkTowerIntegralK B (cc c / X) ⟨0, [(c, X), (c, 0)], []⟩
-- `∫ c = c·x` (a polynomial part; `c` constant): honest and a forgery
#guard checkTowerIntegralK B (cc c) ⟨cc c * X, [], []⟩
#guard !checkTowerIntegralK B (cc c) ⟨X, [], []⟩

/-! ## The `intLimFrom` path test reaching `c ∉ ℚ` (review M-5)

Over the level `K = ℚ(c)(x)` (`LvlK (QT 0) 0`, `Dx = 1`, `Dc = 0`), `η₀ = 1/x`. The question is
`α = s·η₀ + Dz` with `s ∈ ℤ`. **Stand-in** (checklist item 6; recorded in ADR 0039 §14): the level's
limited integration is not yet over `K₀` (M2), so `liStd` answers `(0, α/η₀)` only when `α/η₀` is a
constant (a checked, correct answer: `α = D 0 + (α/η₀)·η₀`, `D(α/η₀) = 0`). `intLimFrom` then reads
the constant with the lawful reader (D4/S5): for `α = c/x` it reads `none` (`c ∉ ℚ`) and answers
`.no`, correctly (`c ∉ ℤ`). -/

instance : ToRat (LvlK (QT 0) 0) := inferInstanceAs (ToRat (Frac (QT 0)))

def DB : LvlK (QT 0) 0 → LvlK (QT 0) 0 := fun a => (B.D a)

def liStd (α η₀ : LvlK (QT 0) 0) : Option (LIAnswer (LvlK (QT 0) 0) × List Unit) :=
  let s := α / η₀
  if DB s = 0 then some (.sol 0 s, []) else none

def ilKind : Option (IntLimAns (LvlK (QT 0) 0) × List Unit) → String
  | some (.yes m _, _) => s!"yes {m}"
  | some (.no, _) => "no"
  | none => "none"

-- the stand-in's answer is checked: `α = D 0 + s·η₀` and `D s = 0`
#guard (match liStd (cc c / X) (1 / X) with
  | some (.sol b s, _) => decide (cc c / X = DB b + s * (1 / X)) && decide (DB s = 0)
  | _ => false)
-- the reader reaches `none` on `c ∉ ℚ` ...
#guard (ToRat.toRat? (cc c)).isNone
-- ... so `intLimFrom` answers `no` through the `none → .no` exit (completeness, M-2)
#guard ilKind (intLimFrom liStd (cc c / X) (1 / X)) == "no"
-- honest control: `α = 3/x` gives `yes 3`
#guard ilKind (intLimFrom liStd (cc 3 / X) (1 / X)) == "yes 3"
-- `α = (1/2)/x`: read, but not an integer: `no` through the `den ≠ 1` exit
#guard ilKind (intLimFrom liStd (cc (1 / 2) / X) (1 / X)) == "no"
-- `α = x` (not of the form): the stand-in has no answer, `intLimFrom` none
#guard ilKind (intLimFrom liStd X (1 / X)) == "none"

/-! ## M-1: `runXK` leaves exp steps to S2b whatever its parameters (`runXK_exp`): `e^{c·x}` over
`ℚ(c)(x)` (and `x^c = exp(c·log x)` over `ℚ(c)(x)(log x)`, likewise an exp step) is
`.notYetImplemented` -/

abbrev Txc : TowerK (QT 0) 1 := TowerK.base.snoc (.exp (cc c * X))
example (P : RunParamsK (QT 0)) (f : LvlK (QT 0) 1) : runXK P Txc f = .notYetImplemented := rfl


/-! ## v2 (M-2): `dyn`'s level reader (`lvlToConst`; law `lvlToConst_lawful`, goal M1) -/

-- over `ℚ(c)`: `c` is read at level 0 and level 1; `x`, `t` and `c·x` are not constants
#guard lvlToConst (K₀ := QT 0) 0 (cc c) == some c
#guard lvlToConst (K₀ := QT 0) 0 X == none
#guard lvlToConst (K₀ := QT 0) 0 (cc c * X) == none
#guard lvlToConst (K₀ := QT 0) 1 (LvlK.cst 1 c) == some c
#guard lvlToConst (K₀ := QT 0) 1 (LvlK.t 0) == none
-- a constant written as a quotient (`(c·x)/x`) is read after normalization
#guard lvlToConst (K₀ := QT 0) 0 (cc c * X / X) == some c
-- at `ℚ` it is `lvlToRat` (proved: `lvlToConst_ofQ`)
#guard lvlToConst (K₀ := ℚ) 1 (3 : Lvl 1) == some 3
#guard lvlToConst (K₀ := ℚ) 1 (u x0) == none

/-! ## v2 (H-1): a stage's `ok` is checked by the run (review P1, permanent negative controls)

The run recomputes the remainder from `f` and the stage's `(v₀, logs, roots)` (`checkOkK`); a stage
cannot hand IPP a remainder of its choosing. Review P1 (`.ok 0 [] [] ((1/(x+1))·t)` on every input,
which made v1 answer `notElementary` on `∫ D(x)`) is no longer expressible: `LogResC.ok` has no
remainder. Its closest form (`ok 0 [] []` everywhere) and two forgeries are run below. -/

def kindK {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

/-- `∫ D(x) = x` at level 1 of `ℚ(x)(log x)`. -/
abbrev fD : Lvl 1 := Tlog.D (LvlK.x 1)
/-- `D(x·log x) = log x + 1`. -/
abbrev fE : Lvl 1 := Tlog.D (LvlK.x 1 * t1)

/-- Review P1's closest form: a stage answering `ok 0 [] []` on every input. -/
def P1 : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun _ _ _ => .ok 0 [] [] }

/-- A forged root sum (`R = 0`): fails `rootOkC`. -/
def badRS : RootSumC ℚ (Lvl 1) := ⟨0, 0, 0, 0, 0, 1, 0, 1, 0, 0⟩

/-- A stage answering `ok` with the forged root sum. -/
def P1r : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun {n} _ _ _ =>
  match n with
  | 0 => .ok 0 [] [badRS]
  | _ + 1 => .ok 0 [] [] }

/-- A stage answering `ok` with forged logs `(1, x)` and `(−1, x)` (a wrong but harmless split). -/
def P1l : RunParamsK ℚ := { RunParamsK.ofQ with stage := fun {n} _ _ _ =>
  match n with
  | 0 => .ok 0 [(1, LvlK.up (LvlK.x 0)), (-1, LvlK.up (LvlK.x 0))] []
  | _ + 1 => .ok 0 [] [] }

-- honest controls (today's parameters)
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fD) == "integral"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog fE) == "integral"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tlog (u (1 / (x0 + 1)) * t1)) == "notElementary"
-- P1: v1 answered `notElementary` on `∫ D(x)`; v2 recomputes the remainder (`1`) and answers `integral`
#guard kindK (rischK₀ P1 checkQ Tlog fD) == "integral"
#guard kindK (rischK₀ P1 checkQ Tlog fE) == "integral"
-- P1 on `∫ log x/(x+1)`: the remainder is `f` itself, IPP's `no` is sound: `notElementary`
#guard kindK (rischK₀ P1 checkQ Tlog (u (1 / (x0 + 1)) * t1)) == "notElementary"
-- P1 on `∫ 1/log x`: the recomputed remainder `1/t` is not a polynomial: an internal error, never `no`
#guard kindK (rischK₀ P1 checkQ Tlog (1 / t1)) == "unknown"
#guard kindC (runXK P1 Tlog (1 / t1)) == "err"
-- the forged root sum fails `rootOkC`: an internal error, never `no`
#guard kindC (runXK P1r Tlog fD) == "err"
-- the forged logs are checked through the remainder: still a correct, checked `integral`
#guard kindK (rischK₀ P1l checkQ Tlog fD) == "integral"

/-! ## v2 (L-1): `invalidTower` kept at `ℚ` (`TowerRelation.toK`, `checkQ`); S10c's evidence -/

/-- `ℚ(x)(log x)(log 2x)`: `log 2x − log x` is a new constant (irregular). -/
theorem x1_ne : (u (2 * x0)) ≠ 0 :=
  (map_ne_zero (LvlK.up (K := ℚ) (n := 0))).mpr (mul_ne_zero two_ne_zero x0_ne)
abbrev Tbad : Tower 2 := Tlog.snoc (.log (u (2 * x0)) x1_ne)

def kindCk {n : ℕ} {T : Tower n} : TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | .failed => "failed"

#guard kindCk (checkQ Tbad) == "relation"
#guard kindCk (checkQ Tlog) == "regular"
#guard kindK (rischK₀ RunParamsK.ofQ checkQ Tbad (LvlK.t 1)) == "invalidTower"
-- S10c's evidence (`(risch T f).toK` against `rischK₀ ofQ checkQ T f`) moves with `RischResult.toK`
-- and the goal `rischK₀_ofQ` to M2.

/-! ## v3 (re-review L-1, L-3): forged stage logs and `v₀` (permanent negative controls)

The reviewer's forgeries at the log level of `ℚ(x)(log x)` (`cex/Cex2.lean`). A zero log
coefficient or a zero log argument passes `checkOkK` (the remainder is unchanged), so the run answers
`int`, and the certificate check rejects it: `unknown` on an elementary integrand. That is why
`Total.stage_ok` (and `logStageK_dyn_ok`) require nonzero logs. `v₀ = 1/t` leaves a remainder that
is not a polynomial: an internal error on every input, never `no`. -/

abbrev tt : Frac (Lvl 0) := LvlK.t 0

/-- `ofQ` with the level-1 stage replaced by a fixed forged answer (the reviewer's `forge`). -/
def forge (a : LogResC ℚ (Lvl 0)) : RunParamsK ℚ :=
  { RunParamsK.ofQ with stage := fun {n} _ _ _ => match n with
      | 0 => a
      | _ + 1 => .ok 0 [] [] }

/-- the reviewer's elementary (`D x`, `log x + 1`, `1/(x log x)`, `log x`, `1/x`, `0`, `x log x`) and
non-elementary (`1/log x`, `log x/(x+1)`, `log² x/(x+1)`) integrands -/
def elemI : List (Lvl 1) := [fD, fE, 1 / (u x0 * t1), t1, u (1 / x0), 0, u x0 * t1]
def nonelemI : List (Lvl 1) := [1 / t1, u (1 / (x0 + 1)) * t1, u (1 / (x0 + 1)) * t1 ^ 2]

-- zero coefficient `(0, t)`: the run answers `int`, the certificate check rejects it (`unknown`)
#guard kindC (runXK (forge (.ok 0 [(0, tt)] [])) Tlog fD) == "int"
#guard elemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(0, tt)] [])) checkQ Tlog g) == "unknown"
-- zero argument `(1, 0)`: likewise
#guard kindC (runXK (forge (.ok 0 [(1, 0)] [])) Tlog fD) == "int"
#guard elemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(1, 0)] [])) checkQ Tlog g) == "unknown"
-- neither forgery gives a false answer on a non-elementary integrand (never `integral`)
#guard nonelemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(0, tt)] [])) checkQ Tlog g) != "integral"
#guard nonelemI.all fun g => kindK (rischK₀ (forge (.ok 0 [(1, 0)] [])) checkQ Tlog g) != "integral"
-- `v₀ = 1/t`: the remainder is not a polynomial: an internal error on every input, never `no`
#guard (elemI ++ nonelemI).all fun g => kindC (runXK (forge (.ok (1 / tt) [] [])) Tlog g) == "err"
#guard (elemI ++ nonelemI).all fun g =>
  kindK (rischK₀ (forge (.ok (1 / tt) [] [])) checkQ Tlog g) == "unknown"
-- honest control: today's stage on the same integrands is never `unknown` (P10's totality)
#guard (elemI ++ nonelemI).all fun g => kindK (rischK₀ RunParamsK.ofQ checkQ Tlog g) != "unknown"

/-! ## M1: `dyn`'s stage over `K₀` (`logStageK_dyn_ok`, `logStageK0_dyn_ok`)

Honest inputs: `dyn`'s stage answers an `ok` with no logs (no explicit roots) whose check passes
(`checkOkK`), at the base over `ℚ(c)` and `ℚ`, and on a log level over `ℚ(c)` and `ℚ`. Control: a
producer that reads nothing (`noRead`) errs on the same inputs, so the reader conditions of
`logStageK_ok_gen` (`hreadM`, `DynLike.readQ`) are not vacuous. -/

/-- `ok` with no logs, passing the run's check, at the base (`Dx = 1`, `D = 0` on `K₀`). -/
def okChecked0 {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (fp : FactorProducer K₀ K₀)
    (f : LvlK K₀ 0) : String :=
  letI : Differential K₀ := ⟨0⟩
  match logStageK (RingHom.id K₀) fp 1 (show Frac K₀ from f) with
  | .ok v₀ logs roots =>
    if logs.isEmpty && (checkOkK (RingHom.id K₀) 1 (show Frac K₀ from f) v₀ logs roots).isSome then
      "ok-checked"
    else "ok-unchecked"
  | .no => "no"
  | .err => "err"

/-- The same on the log level `T.snoc (log u)`. -/
def okChecked1 {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] (T : TowerK K₀ 0)
    (fp : FactorProducer K₀ (LvlK K₀ 0)) (u : LvlK K₀ 0) (f : LvlK K₀ 1) : String :=
  letI : Differential (LvlK K₀ 0) := ⟨T.D⟩
  match logStageK (LvlK.cst 0) fp (T.D u / u) f with
  | .ok v₀ logs roots =>
    if logs.isEmpty && (checkOkK (LvlK.cst 0) (T.D u / u) f v₀ logs roots).isSome then "ok-checked"
    else "ok-unchecked"
  | .no => "no"
  | .err => "err"

/-- A producer that reads nothing (the reader's control). -/
def noRead (K₀ K : Type) [Field K₀] [DecidableEq K₀] [Field K] [DecidableEq K] [ToConst K₀ K] :
    FactorProducer K₀ K :=
  { FactorProducer.dyn K₀ K with read := fun _ => none }

-- base over `ℚ(c)`: `∫ 1/(x² − c)` (a root sum over `ℚ(c)`), `∫ c/x`, `∫ x`, `∫ (x + c)/(x² + 1)`
#guard okChecked0 (FactorProducer.dyn0 (QT 0)) (1 / (X ^ 2 - cc c)) == "ok-checked"
#guard okChecked0 (FactorProducer.dyn0 (QT 0)) (cc c / X) == "ok-checked"
#guard okChecked0 (FactorProducer.dyn0 (QT 0)) X == "ok-checked"
#guard okChecked0 (FactorProducer.dyn0 (QT 0)) ((X + cc c) / (X ^ 2 + 1)) == "ok-checked"
-- base over `ℚ`
#guard okChecked0 (FactorProducer.dyn0 ℚ) (1 / (x0 ^ 2 + 1)) == "ok-checked"
#guard okChecked0 (FactorProducer.dyn0 ℚ) (1 / x0) == "ok-checked"
-- control: reading nothing errs (a nonconstant resultant must be read)
#guard okChecked0 (@noRead (QT 0) (QT 0) _ _ _ _ (selfConst (QT 0))) (1 / (X ^ 2 - cc c)) == "err"
#guard okChecked0 (@noRead ℚ ℚ _ _ _ _ (selfConst ℚ)) (1 / x0) == "err"

theorem xQ0_ne : (LvlK.x 0 : LvlK (QT 0) 0) ≠ 0 := LvlK.x_ne_zero 0

-- the log level `ℚ(c)(x)(log x)`: `∫ c/(x log x) = c·log log x`, `∫ 1/(x (log x + c))`
#guard okChecked1 TowerK.base (FactorProducer.dyn (QT 0) (LvlK (QT 0) 0)) X
  (LvlK.cst 1 c / (LvlK.up X * LvlK.t 0)) == "ok-checked"
#guard okChecked1 TowerK.base (FactorProducer.dyn (QT 0) (LvlK (QT 0) 0)) X
  (1 / (LvlK.up X * (LvlK.t 0 + LvlK.cst 1 c))) == "ok-checked"
-- the log level `ℚ(x)(log x)`: `∫ 1/(x log x)`, `∫ log x / x`
#guard okChecked1 TowerK.base (FactorProducer.dyn ℚ (Lvl 0)) x0 (1 / (u x0 * t1)) == "ok-checked"
#guard okChecked1 TowerK.base (FactorProducer.dyn ℚ (Lvl 0)) x0 (t1 / u x0) == "ok-checked"
-- control: reading nothing errs on the log level
#guard okChecked1 TowerK.base (noRead (QT 0) (LvlK (QT 0) 0)) X
  (LvlK.cst 1 c / (LvlK.up X * LvlK.t 0)) == "err"

end Risch.S2.T2
