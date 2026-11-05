import Risch

/-!
# P11-iff: the oracle-parameterized run with degenerate oracles (checklist item 2)

`runUWith orc` is `risch`'s run with its element-form oracle replaced by `orc`
(`Risch/Exp/Driver.lean`; `runU = runUWith expFam`, by `rfl`). Degenerate oracles:
* `undecFam` (every answer `undecided`, the empty answer): the run cites more questions where
  `expLogDerivX` decides (`ℚ(x)(eˣ)(e^{x²})`, `∫ eˣ·e^{x²}`: three cited questions instead of
  `no`), and is unchanged on inputs that consult nothing;
* `noFam` (always `no`; decisive but not correct in general) and `completeNo` (`expLogDerivX` with
  `undecided` read as `no`): never `undecided` (`runUWith_decided`). On the inputs below their
  answers agree with `risch`'s; no input found where a wrong `no` gives a wrong definite answer
  (ADR 0005 "P11-iff status 1");
* degenerate `yes` witnesses (`yes 0 0`: `z = 0`; `yes 1 1`: false): the stages' own checks
  (`yesOkX`) reject them, so the run answers `internalError`, never a wrong definite answer, on
  the inputs that consult;
* honest controls: on `ℚ(x)`, `ℚ(x)(eˣ)` every oracle gives `risch`'s answers (nothing consulted).
-/

namespace Risch.Test.UnknownIff

open Risch Risch.Exp Risch.Run

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x
def T3 : Tower 2 := T1.snoc (.exp (X ^ 2))
def φ3 : Lvl 2 := Lvl.t 1
def θ3 : Lvl 2 := Lvl.up θ
def X3 : Lvl 2 := Lvl.up X

def summary {n : ℕ} {T : Tower n} : RunResU T → String
  | .int _ _ _ => "int" | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"

/-- The refactor changes nothing (signed off; `rfl`). -/
example (f : Lvl 2) : runUWith (fun T => expLogDerivX T) T3 f = runU T3 f := runUWith_expLogDerivX T3 f
example (f g : Lvl 2) : rdeXWith (fun T => expLogDerivX T) T3 f g = rdeX T3 f g := rfl

def undecFam : ElemOracleFam := fun _ _ _ => .undecided
def noFam : ElemOracleFam := fun _ _ _ => .no
def zeroWit : ElemOracleFam := fun _ _ _ => .yes 0 0
def wrongYes : ElemOracleFam := fun _ _ _ => .yes 1 1
def completeNo : ElemOracleFam := fun T η α =>
  match expLogDerivX T η α with | .undecided => .no | a => a

/-- `noFam` and `completeNo` are decisive, so `runUWith_decided` applies. -/
theorem noFam_decisive : OracleDecisive noFam := fun _ _ _ h => nomatch h
theorem completeNo_decisive : OracleDecisive completeNo := by
  intro j T η α h
  simp only [completeNo] at h
  revert h
  cases expLogDerivX T η α <;> simp
example (f : Lvl 2) (qs : List (PLDQ T3)) : runUWith completeNo T3 f ≠ .undecided qs :=
  runUWith_decided completeNo completeNo_decisive T3 f qs

/-- The inputs: `∫ x·eˣ` (int), `∫ eˣ/x` (no), `∫ eˣ·e^{x²}` (no, consults at `j = 1`),
`∫ (2x+1)·eˣ·e^{x²}` (int, consults), `∫ e^{2x}` (int), `∫ 1/x` over `ℚ(x)` (int). -/
def row (o : ElemOracleFam) : List String :=
  [summary (runUWith o T1 (X * θ)), summary (runUWith o T1 (θ / X)),
   summary (runUWith o T3 (θ3 * φ3)), summary (runUWith o T3 ((2 * X3 + 1) * θ3 * φ3)),
   summary (runUWith o T1 (θ ^ 2)), summary (runUWith o T0 (1 / x))]

-- `risch`'s oracle
#guard row expFam == ["int", "no", "no", "int", "int", "int"]
-- the empty answer: more questions cited where `expLogDerivX` decides; unchanged elsewhere
#guard row undecFam == ["int", "no", "undecided 3", "int", "int", "int"]
-- decisive oracles: never `undecided`
#guard row noFam == ["int", "no", "no", "int", "int", "int"]
#guard row completeNo == ["int", "no", "no", "int", "int", "int"]
-- **A dropped consultation** (P11-iff (b)): on `∫ (2x+1)·eˣ·e^{x²}` the run does consult (a false
-- `yes` changes its answer, below), yet with every answer `undecided` it still answers `int`: the
-- pending question is dropped because a checked solution was found (`finishWith`).
-- degenerate witnesses: rejected by the stages' checks (`internalError`), never a wrong answer
#guard row zeroWit == ["int", "no", "internalError", "internalError", "int", "int"]
#guard row wrongYes == ["int", "no", "internalError", "internalError", "int", "int"]

-- **The cited RDE** (P11-iff (a), A1): on the three questions the empty-answer oracle cites for
-- `∫ eˣ·e^{x²}`, `inst` is set exactly at the degree-bound site.
def instShape {n : ℕ} {T : Tower n} : RunResU T → List (String × Bool)
  | .undecided qs => qs.map fun q =>
      ((match q.site with | .specialDenom => "sd" | .degreeBound => "db" | .cancel => "c" | .pSpecialDenom => "psd" | .pDegreeBound => "pdb" | .logDeriv => "ld"),
        q.inst.isSome)
  | _ => []
#guard (instShape (runUWith undecFam T3 (θ3 * φ3))).all fun p => (p.1 == "db") == p.2
#guard (instShape (runUWith undecFam T3 (θ3 * φ3))).any fun p => p.1 == "db"
#guard (instShape (runUWith undecFam T3 (θ3 * φ3))).any fun p => p.1 != "db"

end Risch.Test.UnknownIff
