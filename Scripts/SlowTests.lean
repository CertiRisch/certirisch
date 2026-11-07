import Risch

/-!
# Compiled slow tests: an opt-in tool (ADR 0005 "P10c status 3" and "P10c status 5")

`lake exe slowtests` runs, compiled, the same checks as these `#guard`s in `Test/`:
`Test/P10cAccept.lean`, the last `#guard` of `Test/P10cF1.lean`, and the `risch` call of
`Test/IrregularTower.lean`. With O3 and O4 they take 100 s interpreted, so since "P10c status 5"
they run in `Test/` and **this tool is not run by CI**. It is kept for profiling (about 10 s
compiled) and needs a native build of the dependencies (about 7 min cold). Each check computes an
answer and compares it with the expected one:

- `accept`: `∫ log(log x)` on `ℚ(x)(log x)(log log x)` answers `notElementary` (the P10c
  acceptance test, `Test/P10cAccept.lean`);
- `accept-control`: the honest control `∫ Ds = ∫ 1/(x log x)` answers `integral`;
- `li-level1`: LimitedIntegrate(`1`, `1/(x log x)`) at level 1 answers `sol`, and the solution
  satisfies `1 = Db + c/(x log x)`, `c′ = 0` (the last `#guard` of `Test/P10cF1.lean`);
- `mixed-ex2-int`, `mixed-ex2-erf` (P11b): on `ℚ(x)(eˣ)(log x)(e^{x²})`, `∫ 2x·e^{x²}` answers `int`
  with a checked certificate and `∫ e^{x²}` answers `no` (erf). Over 20 minutes each interpreted
  (P14);
- `mixed-eex-int` (P11b): on `ℚ(x)(eˣ)(log x)(e^{eˣ})`, `∫ eˣ·e^{eˣ}` answers `int` (P14 M3);
- `mixed-weak-unknown` (P11b path test 6): `∫ e^{x²}` with a weak oracle answers `undecided`; every
  cited question is the one left open, at the sites `.logDeriv` and `.pSpecialDenom`;
- `irregular`: on the irregular tower `ℚ(x)(log x)(log x²)`, `∫ κ/(x+1)` answers
  `invalidTower` (the tower check, ADR 0006; as in `Test/IrregularTower.lean`). Before the
  check, `risch` answered `notElementary` here, which was wrong; the flip is recorded in ADR 0006
  ("Changed test expectations at the switch").

Usage:
- `slowtests`: run every check; exit 0 iff all match.
- `slowtests --only NAME`: run one check.
- `slowtests --wrong [--only NAME]`: **negative control** (CLAUDE.md rule 9). Each check is compared
  with a deliberately wrong expectation; the runner must report a mismatch and exit 1.

This is evaluated code, like `#guard` (not a kernel proof), compiled to native code instead of
interpreted.
-/

-- Closed terms such as `risch T2 s` would otherwise be evaluated at program start, for every
-- check, ignoring `--only` and the per-check timings.
set_option compiler.extract_closed false

open Risch Risch.Run
open scoped Differential

namespace SlowTests

def kind {n : ℕ} {T : Tower n} {f : Lvl n} : RischResult T f → String
  | .integral _ _ => "integral"
  | .notElementary => "notElementary"
  | .unknown .internalError => "internalError"
  | .unknown .notYetImplemented => "notYetImplemented"
  | .unknown _ => "unknown"
  | .invalidTower _ => "invalidTower"

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def T1 : Tower 1 := T0.snoc (.log x (Lvl.x_ne_zero 0))
def t : Lvl 1 := Lvl.t 0
/-- `ℚ(x)(log x)(log log x)`. -/
def T2 : Tower 2 := T1.snoc (.log t (Lvl.t_ne_zero 0))
def s : Lvl 2 := Lvl.t 1

/-- The irregular tower `ℚ(x)(t₁ = log x)(t₂ = log x²)` and `κ = t₂ − 2t₁` (see
`Test/IrregularTower.lean`, which keeps the checks `D κ = 0`, `κ ≠ 0`). -/
def X : Lvl 1 := Lvl.up x
def X2 : Lvl 1 := X ^ 2
theorem X2_ne : X2 ≠ 0 := pow_ne_zero _ ((map_ne_zero _).mpr (Lvl.x_ne_zero 0))
def T2i : Tower 2 := T1.snoc (.log X2 X2_ne)
def U (a : Lvl 1) : Lvl 2 := Lvl.up a
def κ : Lvl 2 := Lvl.t 1 - 2 * U t

/-! P11b (ADR 0005 "P11b status 2"): an exp step over the mixed tower `ℚ(x)(eˣ)(log x)`. These
two cases take over 20 minutes each interpreted, so they are not in `Test/` (P14). -/
def Texp : Tower 1 := T0.snoc (.exp x)
def Tel : Tower 2 := Texp.snoc (.log (Lvl.up x) ((_root_.map_ne_zero _).mpr (Lvl.x_ne_zero 0)))
def Xe : Lvl 2 := Lvl.up (Lvl.up x)
/-- `ℚ(x)(eˣ)(log x)(e^{x²})`. -/
def Tq : Tower 3 := Tel.snoc (.exp (Xe ^ 2))
def ψq : Lvl 3 := Lvl.t 2
def kindU {n : ℕ} (T : Tower n) (f : Lvl n) : Risch.Exp.RunResU T → String
  | .int v logs roots => s!"int (cert ok? {checkTowerIntegral T f (certOf v logs roots)})"
  | .no => "no" | .undecided qs => s!"undecided {qs.length}"
  | .internalError => "internalError" | .notYetImplemented => "notYetImplemented"
def mixed (f : Lvl 3) : String := kindU Tq f (Risch.P11b.runUW Risch.Exp.expFam Tq f)

/-- `ℚ(x)(eˣ)(log x)(e^{eˣ})` (P14 M3). -/
def Tee : Tower 3 := Tel.snoc (.exp (Lvl.up (Lvl.t 0)))
def mixedEE (f : Lvl 3) : String := kindU Tee f (Risch.P11b.runUW Risch.Exp.expFam Tee f)

/-- **A deliberately weak oracle** (P11b path test 6): `expFam`, except that the question
`α = −2x` at the base exp step (`j = 0`) is left `undecided`. -/
def weakOrc : {j : ℕ} → Tower j → Lvl j → Lvl j → Risch.Exp.ExpLogDerivAns (Lvl j)
  | 0, T, η, α => if α = -2 * x then .undecided else Risch.Exp.expFam T η α
  | _ + 1, T, η, α => Risch.Exp.expFam T η α

def siteName : Site → String
  | .specialDenom => "sd" | .degreeBound => "db" | .cancel => "c"
  | .pSpecialDenom => "psd" | .pDegreeBound => "pdb" | .logDeriv => "ld"

/-- A cited question's provenance: the base exp step (`j = 0`, `b = x`) and `α = −2x`. -/
def qProv {n : ℕ} {T : Tower n} (q : PLDQ T) : Bool :=
  match q with
  | ⟨0, _, b, _, α, _, _, _⟩ => decide (b = x) && decide (α = -2 * x)
  | _ => false

/-- **Path test 6**: `∫ e^{x²}` on `ℚ(x)(eˣ)(log x)(e^{x²})` with `weakOrc` reaches `undecided`.
Every cited question is the left-open one (provenance), and both new sites are reached: `.logDeriv`
(P9b at the exp level, from the log level's bound p.227) and `.pSpecialDenom` (p.221, from the
primitive rounds (7.22) one level down). -/
def weakUnknown (_ : Unit) : String :=
  match Risch.P11b.runUW weakOrc Tq ψq with
  | .undecided qs =>
    let sites := (qs.map fun q => siteName q.site).dedup
    if qs ≠ [] ∧ qs.all qProv ∧ "ld" ∈ sites ∧ "psd" ∈ sites then "undecided, provenance and sites ok"
    else s!"undecided {qs.length}, prov {qs.all qProv}, sites {sites}"
  | .no => "no" | .int _ _ _ => "int" | .internalError => "internalError"
  | .notYetImplemented => "notYetImplemented"

def liCheck (_ : Unit) : String :=
  letI : Differential (Lvl 1) := ⟨T1.D⟩
  match limitedIntegrateX T1 1 (1 / (Lvl.up x * t)) with
  | .sol b c =>
    if (1 : Lvl 1) == b′ + c * (1 / (Lvl.up x * t)) && c′ == 0 then "sol, checked"
    else "sol, check fails"
  | .no => "no"
  | .fail => "fail"

/-- A check: its name, the computation, the expected answer, and a wrong answer for the negative
control. -/
structure Check where
  name : String
  run : Unit → String
  expected : String
  wrong : String

def checks : List Check :=
  [ ⟨"accept", fun _ => kind (risch T2 s), "notElementary", "integral"⟩,
    ⟨"accept-control", fun _ => kind (risch T2 (T2.D s)), "integral", "notElementary"⟩,
    ⟨"li-level1", fun u => liCheck u, "sol, checked", "fail"⟩,
    -- ADR 0006 switch (2026-11-06): was "notElementary" (wrong on an irregular tower; rule 14)
    ⟨"irregular", fun _ => kind (risch T2i (κ / (U X + 1))), "invalidTower", "notElementary"⟩,
    ⟨"mixed-ex2-int", fun _ => mixed (2 * Lvl.up Xe * ψq), "int (cert ok? true)", "no"⟩,
    ⟨"mixed-ex2-erf", fun _ => mixed ψq, "no", "int (cert ok? true)"⟩,
    ⟨"mixed-eex-int", fun _ => mixedEE (Lvl.up (Lvl.up (Lvl.t 0)) * Lvl.t 2), "int (cert ok? true)",
      "no"⟩,
    ⟨"mixed-weak-unknown", weakUnknown, "undecided, provenance and sites ok", "no"⟩ ]

def parseArgs : List String → Bool × Option String
  | [] => (false, none)
  | "--wrong" :: rest => ((true, (parseArgs rest).2))
  | "--only" :: n :: rest => ((parseArgs rest).1, some n)
  | _ :: rest => parseArgs rest

end SlowTests

open SlowTests in
def main (args : List String) : IO UInt32 := do
  let (wrong, only) := parseArgs args
  let sel := checks.filter fun c => only.all (· == c.name)
  if sel.isEmpty then
    IO.eprintln s!"slowtests: no check named {only}"
    return 2
  let mut ok := true
  for c in sel do
    let t0 ← IO.monoMsNow
    let got := c.run ()
    let want := if wrong then c.wrong else c.expected
    let pass := got == want
    ok := ok && pass
    IO.println s!"{if pass then "PASS" else "FAIL"} {c.name}: got {got}, expected {want} \
      ({(← IO.monoMsNow) - t0} ms)"
  return if ok then 0 else 1
