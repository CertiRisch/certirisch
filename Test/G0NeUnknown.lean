import Risch
/-!
# G0-Q's entry points never answer `unknown` (`Risch/G0/NeUnknown.lean`)

Tests of `rischG0_ne_unknown` and `rischSub_ne_unknown` (signed off by the lead, 2026-11-10):
- the statement check (both texts restated as signed off);
- non-vacuity beyond the log-tower theorems: answers on exp towers, where
  `rischG0_correct_logTower` and `rischSub_correct_logTower` say nothing (ADR 0010's log case
  among them);
- negative controls: with a solver that answers `unknown`, the same wrappers pass it through on
  the same inputs, so the property is `risch`'s (`risch_ne_unknown`), not the wrappers'.

The inputs are copies of `Test/G0Checks.lean`'s `P345` and `Test/G0SubChecks.lean`'s `P270` and
`Psqrtlog`. Negative control of this file (run by hand, 2026-11-10): a copy with every guard's
expectation flipped and an extra `IsLogTower` hypothesis on the first restated statement fails at
exactly those 9 lines.
-/

namespace Risch.G0.NeUnknownTests

open Risch Risch.Run Risch.G0 Risch.G0.Sub

abbrev t : Lvl 0 := Lvl.x 0
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
abbrev X' := XYExpr.x
abbrev Y' := XYExpr.y
abbrev G (i : ℕ) := XYExpr.gen i
instance : Add XYExpr := ⟨.add⟩
instance : Mul XYExpr := ⟨.mul⟩
instance : Neg XYExpr := ⟨.neg⟩
instance : Sub XYExpr := ⟨fun a b => .add a (.neg b)⟩
instance : OfNat XYExpr n := ⟨.rat n⟩
def inv' (e : XYExpr) : XYExpr := .inv e

def tagG : {i : G0Input} → G0Result i → String
  | _, .refused _ => "refused"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown _) => "unknown"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"
def tagS : {i : SubInput} → SubResult i → String
  | _, .refused _ => "refused"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown _) => "unknown"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"

/-! ## Statement check: the signed-off texts -/
example : ∀ (prod : G0Input → Option ParamCert) (inp : G0Input)
    (c : ParamCert) (hc : checkParam inp c = true) (hs : checkSrc inp c = true)
    (r : UnknownReason inp.T), rischG0With prod inp ≠ .answer c hc hs (.unknown r) :=
  rischG0_ne_unknown
example : ∀ (prod : SubInput → Option ParamCert) (inp : SubInput)
    (c : ParamCert) (hc : checkParamS inp c = true) (hs : checkSrcS inp c = true)
    (r : UnknownReason inp.T), rischSubWith prod inp ≠ .answer c hc hs (.unknown r) :=
  rischSub_ne_unknown

/-! ## Non-vacuity beyond the log-tower theorems: answers on exp towers -/
-- R-exp-345, `∫ exp(√(3x+5))`: stored tower `ℚ(t)(e^t)`, not a log tower; `rischG0With` answers
def P345 : G0Input := ⟨2, 3 * Lvl.x 0 + 5, [0, 1], ⟨[⟨.exp, Y'⟩], G 0⟩,
  1, Tower.base.snoc (.exp (Lvl.x 0)), Lvl.t 0⟩
def c345 : ParamCert := ⟨(t ^ 2 - 5) / 3, t⟩
#guard !P345.T.isLogB
#guard tagG (rischG0With (fun _ => some c345) P345) == "integral"
-- ADR 0010's log case runs on an exp tower (`x = exp X(t)`): R-log-270 and `∫ √(log x)`
def X270 : Lvl 0 := t ^ 2 - 1
def c270 : ParamCert := ⟨X270, t⟩
def P270 : SubInput :=
  { n := 2, a := t + 1, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y' * inv' X'⟩,
    m := 1, T := Tower.base.snoc (.exp X270), f := tl 1 * (th 1 0)⁻¹ }
def Psqrtlog : SubInput :=
  { n := 2, a := t, coord := [0, 1], kind := .log, src := ⟨[⟨.log, X'⟩], Y'⟩,
    m := 1, T := Tower.base.snoc (.exp (t ^ 2)), f := tl 1 }
def csl : ParamCert := ⟨t ^ 2, t⟩
#guard !P270.T.isLogB && !Psqrtlog.T.isLogB
#guard tagS (rischSubWith (fun _ => some c270) P270) == "integral"
#guard tagS (rischSubWith (fun _ => some csl) Psqrtlog) == "notElementary"

/-! ## Negative controls: the property is `risch`'s, not the wrappers' -/
-- the same wrappers with a solver that answers `unknown` pass it through, on the same inputs
def fakeSolve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g
  | _, _, _ => .unknown .notYetImplemented
#guard tagG (rischG0Core fakeSolve (fun _ => some c345) P345) == "unknown"
#guard tagS (rischSubCore fakeSolve (fun _ => some c270) P270) == "unknown"
#guard tagS (rischSubCore fakeSolve (fun _ => some csl) Psqrtlog) == "unknown"

end Risch.G0.NeUnknownTests
