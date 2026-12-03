import Risch.S2b.E2.DynOrcSound
import Risch.Roots.FQ.Roots

/-!
# ADR 0051 (S2b), stage S2b-M: the stand-ins re-run with the real components

Checklist item 6: every stand-in is re-run with the real component at its stage. `Test/S2bF.lean`
(moved from the signed draft's `TestsB`/`TestsC`) ran the exp paths and the mixed tower `x, eˣ, log x`
(H-1) with stub run parameters (`PEs`, `PEn`) and the stand-in `liStub` for `liNonLogK`. Here the same
inputs go through the real `RunParamsE.dyn` over `FQ 0 = ℚ(c₀)`, with ADR 0059's finder
`rootFinderFQ` (the representative is the compiled `Quot.unquot`, ADR 0055's `repT`, as in
`Test/Adr59FQ.lean`), and every answer is the stand-in's where the stand-in decided, and decided where
it did not:
- the exp paths (`PEs`/`PEn`): `∫ eˣ`, `∫ c₀·e^{c₀x}`, `∫ e^{x²}` (the stub `PEs` said `unknown`, the
  stub `PEn` `notElementary`);
- H-1, the mixed tower (`liStub`): `∫ log x`, `∫ (eˣ + log x)`, `∫ 1/log x`, and `∫ eˣ·log x`;
- routing conservativity (checklist item 11): on log towers and at the base, `dyn` gives `PD`'s answer,
  including answers `PD`'s producer gives (log parts);
- the tower check on exp steps.

The generalization S2b-M was scoped for (ADR 0039's `IsLogTower`-only lemmas to mixed towers, for
B-S7) was done on the way: E1b-T1's log-stage siblings on all regular towers (`stage_ok`), E2-a's
`stage_no` for any producer, `liDyn`'s split (E1b-T3), and B-S6/B-S7 (`dyn_sound`, `dyn_total`) on
every regular tower.
-/

namespace Risch.S2b.TestsM
open Risch Risch.S2 Risch.Run Risch.FF Risch.S2b Risch.S2b.E1b Risch.Roots Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : Risch.TB.FQRep := fun x => repTO x

abbrev F1 := FQ 0
def c0 : F1 := FQ.fvar 0 0
def kd {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"
def tkind {n : ℕ} {T : TowerK F1 n} : TowerCheckK T → String
  | .regular => "regular" | .relation _ => "relation" | _ => "other"

/-- The real run parameters: `dyn` with ADR 0059's finder over `ℚ(c₀)`. -/
def DY : RunParamsE F1 := RunParamsE.dyn (rootFinderFQ (k := 0) repT)
def go {n : ℕ} (T : TowerK F1 n) (f : LvlK F1 n) : String := kd (rischK₀E DY checkTowerS T f)

def xK : LvlK F1 0 := LvlK.x 0
def cK (c : F1) : LvlK F1 0 := LvlK.cst 0 c
def up (a : LvlK F1 0) : LvlK F1 1 := Frac.C a

/-! ## The exp paths (`Test/S2bF.lean`'s `PEs`/`PEn`) -/

def TE : TowerK F1 1 := TowerK.base.snoc (.exp xK)
def TEc : TowerK F1 1 := TowerK.base.snoc (.exp (cK c0 * xK))
def TE2 : TowerK F1 1 := TowerK.base.snoc (.exp (xK * xK))
def te : LvlK F1 1 := LvlK.t 0
-- `∫ eˣ = eˣ`
#guard go TE te == "integral"
-- `∫ c₀·e^{c₀x} = e^{c₀x}` (a constant outside `ℚ`)
#guard go TEc (up (cK c0) * te) == "integral"
-- `∫ e^{c₀x} = e^{c₀x}/c₀`
#guard go TEc te == "integral"
-- `∫ e^{x²}`: the stub `PEs` said `unknown`, the stub `PEn` `notElementary`; the real run decides
#guard go TE2 te == "notElementary"
-- `∫ 2x·e^{x²} = e^{x²}`
#guard go TE2 (up (2 * xK) * te) == "integral"
-- `∫ x·eˣ = (x − 1)·eˣ`; `∫ eˣ/x` is not elementary (Ei)
#guard go TE (up xK * te) == "integral"
#guard go TE (te / up xK) == "notElementary"
-- log parts at the exp level: `∫ eˣ/(eˣ + 1) = log(eˣ + 1)`, `∫ 1/(eˣ + 1) = x − log(eˣ + 1)`
#guard go TE (te / (te + 1)) == "integral"
#guard go TE (1 / (te + 1)) == "integral"
-- `∫ eˣ/(eˣ + c₀) = log(eˣ + c₀)`
#guard go TE (te / (te + up (cK c0))) == "integral"

/-! ## The tower check on exp steps -/

#guard tkind (checkTowerS (TowerK.base.snoc (.exp (cK 2)) : TowerK F1 1)) == "relation"
#guard tkind (checkTowerS (TowerK.base.snoc (.exp (cK c0)) : TowerK F1 1)) == "relation"
#guard tkind (checkTowerS TE) == "regular"
#guard tkind (checkTowerS TEc) == "regular"
-- an irregular tower is refused, not answered
#guard go (TowerK.base.snoc (.exp (cK c0)) : TowerK F1 1) te == "invalidTower"

/-! ## H-1: the mixed tower `x, eˣ, log x` (`Test/S2bF.lean`'s `liStub`) -/

def TX2 : TowerK F1 2 := TE.snoc (.log (LvlK.x 1) (LvlK.x_ne_zero 1))
def lg : LvlK F1 2 := LvlK.t 1
def ex : LvlK F1 2 := Frac.C te
#guard tkind (checkTowerS TX2) == "regular"
-- with `PD`'s LI these were `unknown` (CE1, `Test/S2bF.lean`); with `liStub` decided; now with `dyn`
#guard go TX2 lg == "integral"
#guard go TX2 (ex + lg) == "integral"
#guard go TX2 (1 / lg) == "notElementary"
-- `∫ eˣ·log x = eˣ·log x − ∫ eˣ/x`, not elementary (beyond `liStub`'s reach)
#guard go TX2 (ex * lg) == "notElementary"
-- `∫ (eˣ·log x + eˣ/x) = eˣ·log x`
def x2 : LvlK F1 2 := Frac.C (LvlK.x 1 : LvlK F1 1)
#guard go TX2 (ex * lg + ex / x2) == "integral"
-- `∫ c₀·log x = c₀·(x log x − x)`
def c2 : LvlK F1 2 := Frac.C (up (cK c0))
#guard go TX2 (c2 * lg) == "integral"

/-! ## Routing conservativity (checklist item 11): `dyn` keeps `PD`'s answers off exp levels -/

def TL : TowerK F1 1 := TowerK.base.snoc (.log xK (by decide))
def t1 : LvlK F1 1 := LvlK.t 0
def x1 : LvlK F1 1 := LvlK.x 1
def same {n : ℕ} (T : TowerK F1 n) (f : LvlK F1 n) : Bool :=
  go T f == kd (rischK₀ (PD : RunParamsK F1) checkTowerS T f)
-- at the base: a polynomial, and a log part through `PD`'s producer (`∫ 1/(x − c₀) = log(x − c₀)`)
#guard same TowerK.base (cK c0 * xK) && go TowerK.base (cK c0 * xK) == "integral"
#guard same TowerK.base (1 / (xK - cK c0)) && go TowerK.base (1 / (xK - cK c0)) == "integral"
-- a log part with a root sum (`∫ 1/(x² − c₀)`)
#guard same TowerK.base (1 / (xK * xK - cK c0))
-- on the log tower
#guard same TL t1 && go TL t1 == "integral"
#guard same TL (1 / t1) && go TL (1 / t1) == "notElementary"
#guard same TL (up (cK c0 / xK) / t1) && go TL (up (cK c0 / xK) / t1) == "integral"
#guard same TL (1 / x1) && go TL (1 / x1) == "integral"

/-! ## Negative controls (rule 9): the checks above can fail -/

-- a wrong expectation is rejected (each line is `false`)
#guard !(go TE2 te == "integral")
#guard !(go TX2 (1 / lg) == "integral")
#guard !(go TX2 lg == "notElementary")
-- `same` distinguishes: the exp level is where `dyn` and `PD` differ (`PD` cannot integrate `eˣ`)
#guard !(same TE te)

end Risch.S2b.TestsM
