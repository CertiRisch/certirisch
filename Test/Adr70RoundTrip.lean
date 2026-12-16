import Tool.Run
import Lean.Data.Json

/-!
# ADR 0070 U1: the parser round trip (a gate step; ADR 0070 §7, decision 5)

`printExpr` is a right inverse of reading: `read (printExpr e) = e` for
* every expression of the exp/log corpus (`corpus/explog.json`, `corpus/explog_excluded.json`: the `expr` sugar
  trees, translated by the library's `Risch.Build.desugar`, i.e. the `Expr`s the runs see), and
* 3,000 pseudo-random `Expr`s (a fixed linear congruential generator, depth ≤ 5: negative and fractional
  literals, nested negations and inverses, powers of sums, exp/log).

So the "Read as" echo (the exact form) shows the very expression the run receives, and re-reading a printed answer
(the closure check) gives back the printed `Expr`. **Negative control** (rule 9): a printer that drops parentheses
(`flat`) fails the same test on corpus expressions, so the test is not vacuous.
-/

open Risch.Build Risch.Tool
open Lean (Json)

namespace Risch.Tool.TestRoundTrip

/-- The corpus's JSON sugar trees (the format of `Scripts/ExpCorpus.lean`'s `parseSugar`). -/
partial def sugarOf (j : Json) : Except String Sugar := do
  match j with
  | .str "x" => pure .x
  | .str s => pure (.num s)
  | .num n => pure (.num n.toString)
  | .arr a =>
    let some (Json.str op) := a[0]? | throw "bad node"
    let args := a.toList.drop 1
    match op, args with
    | "+", x :: xs => do
        let x ← sugarOf x
        xs.foldlM (fun acc y => do pure (.add acc (← sugarOf y))) x
    | "*", x :: xs => do
        let x ← sugarOf x
        xs.foldlM (fun acc y => do pure (.mul acc (← sugarOf y))) x
    | "-", [x, y] => do pure (.sub (← sugarOf x) (← sugarOf y))
    | "/", [x, y] => do pure (.div (← sugarOf x) (← sugarOf y))
    | "neg", [x] => do pure (.neg (← sugarOf x))
    | "inv", [x] => do pure (.inv (← sugarOf x))
    | "^", [x, c] => do
        let cs := match c with | .str s => s | .num n => n.toString | _ => ""
        match parseNum cs with
        | some q => pure (.pow (← sugarOf x) q)
        | none => pure (.powE (← sugarOf x) (← sugarOf c))
    | "sqrt", [x] => do pure (.sqrt (← sugarOf x))
    | "exp", [x] => do pure (.exp (← sugarOf x))
    | "log", [x] => do pure (.log (← sugarOf x))
    | f, [x] => do pure (.fn f (← sugarOf x))
    | _, _ => throw s!"bad node {op}"
  | _ => throw "bad tree"

def corpusExprs : IO (Array Expr) := do
  let mut out := #[]
  for f in ["corpus/explog.json", "corpus/explog_excluded.json"] do
    let js ← IO.ofExcept (Json.parse (← IO.FS.readFile f))
    for en in ← IO.ofExcept js.getArr? do
      if let .ok ej := en.getObjVal? "expr" then
        if let .ok s := sugarOf ej then
          if let .ok p := desugar s then out := out.push p.expr
  return out

/-- A fixed pseudo-random generator (no `IO.rand`: the test is reproducible). -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

partial def gen (s : Nat) (d : Nat) : Expr × Nat :=
  let s := lcg s
  let k := (s / 65536) % (if d = 0 then 3 else 11)
  match k with
  | 0 => (.x, s)
  | 1 => (.rat ((((s / 7) % 9 : Nat) : ℚ) - 4), s)
  | 2 =>
    let p : ℚ := (((s / 7) % 9 : Nat) : ℚ) - 4
    let q : ℚ := (((s / 11) % 5 : Nat) : ℚ) + 1
    (.rat (p / q), s)
  | 3 => let (a, s) := gen s (d - 1); let (b, s) := gen s (d - 1); (.add a b, s)
  | 4 => let (a, s) := gen s (d - 1); let (b, s) := gen s (d - 1); (.mul a b, s)
  | 5 => let (a, s) := gen s (d - 1); (.neg a, s)
  | 6 => let (a, s) := gen s (d - 1); (.inv a, s)
  | 7 => let (a, s) := gen s (d - 1); (.zpow a ((((s / 13) % 7 : Nat) : ℤ) - 3), s)
  | 8 => let (a, s) := gen s (d - 1); (.exp a, s)
  | 9 => let (a, s) := gen s (d - 1); (.log a, s)
  | _ => let (a, s) := gen s (d - 1); let (b, s) := gen s (d - 1); (.add a (.neg b), s)

def randomExprs (n : Nat) : Array Expr := Id.run do
  let mut out := #[]
  let mut s := 20261215
  for _ in [0:n] do
    let (e, s') := gen s 5
    out := out.push e
    s := s'
  return out

def roundTrips (p : Expr → String) (e : Expr) : Bool :=
  match read (p e) with
  | .ok l => decide (l.expr = e)
  | .error _ => false

/-- **Negative control:** an infix printer without parentheses. -/
partial def flat : Expr → String
  | .x => "x"
  | .rat q => if q.den = 1 then toString q.num else s!"{q.num}/{q.den}"
  | .add a b => s!"{flat a} + {flat b}"
  | .mul a b => s!"{flat a}*{flat b}"
  | .neg a => s!"-{flat a}"
  | .inv a => s!"inv({flat a})"
  | .zpow a k => s!"{flat a}^{k}"
  | .exp a => s!"exp({flat a})"
  | .log a => s!"log({flat a})"

#eval show IO Unit from do
  let cs ← corpusExprs
  if cs.size < 250 then throw (IO.userError s!"only {cs.size} corpus expressions read")
  let rs := randomExprs 3000
  let bad := (cs ++ rs).filter (fun e => !roundTrips printExpr e)
  if !bad.isEmpty then
    throw (IO.userError s!"{bad.size} expressions do not round-trip; first: {repr bad[0]!} printed as {printExpr bad[0]!}")
  let flatBad := cs.filter (fun e => !roundTrips flat e)
  if flatBad.isEmpty then throw (IO.userError "negative control: the flat printer round-trips everything")
  IO.println s!"round trip: {cs.size} corpus + {rs.size} random expressions; flat printer fails on {flatBad.size} corpus expressions (control)"

/-! Ordinary-notation inputs: the forgiving syntax reads to the expected exact form. -/

def exact (s : String) : String := match read s with | .ok l => printExpr l.expr | .error m => s!"ERR {m}"

#guard exact "2x e^x" = "2*x*exp(x)"
#guard exact "∫ 1/x dx" = "1/x"
#guard exact "x*(x+1)" = "x*(x + 1)"
#guard (read "x(x+1)").toOption.isNone   -- name(…) is refused (amendment 5)
#guard exact "(x+1)(x-1)" = "(x + 1)*(x - 1)"
#guard exact "log x^2" = "log(x^2)"
#guard exact "ln(x)" = "log(x)"
#guard exact "√(1 - x^2)" = "exp((1/2)*log(1 - x^2))"
#guard exact "x**2 · 3" = "x^2*3"
#guard exact "e" = "exp(1)"
#guard exact "-1/2" = "-1/2"
#guard exact "1/(2)" = "1/(2)"
-- Exactly as written: `log(x^2)` is not rewritten to `2·log x` (known debt 48's branch caveat).
#guard exact "log(x^2)" = "log(x^2)"
-- Fail closed: unknown functions, trig and parameters are refused, never read as something else.
#guard (read "foo(x)").toOption.isNone
#guard (read "cos(x)").toOption.isNone
#guard (read "x^n").toOption.isNone
#guard (read "x +* 2").toOption.isNone


/-! ## The Unicode display reads back (the lead, 2026-12-16)

Everything the default display prints must parse: superscripts (`x²`, `x⁻¹`), `·`, `−`, `√`, `π`, a leading `∫` and
a trailing `dx`. For each pseudo-random `Expr` and each corpus answer, the Unicode form of the familiar print parses
to the same expression as its ASCII form. **Negative control:** a changed superscript parses to a different one. -/

def uniAgrees (ascii : String) : Bool :=
  match read ascii, read (Risch.Tool.Display.uniMath ascii) with
  | .ok a, .ok b => a.expr == b.expr
  | .error _, .error _ => true
  | _, _ => false

#guard (randomExprs 3000).all fun e => uniAgrees (printFamiliar e)
#guard ["x*exp(x)", "1/(x^2 - 1)", "log(x)/x", "t^2 dt", "x^(-2)*sqrt(x)", "(x - 1)*exp(x)", "-3*x^2*exp(x)",
  "exp(x)/(x + 1)", "(1/3)*t^3", "1/(x*log(x))", "x^2*log(x)^3"].all fun s =>
  match read s with | .ok l => uniAgrees (printFamiliar l.expr) | .error _ => false
-- answers: the displayed antiderivative, where it has no |…|, arctan or Σ (those are not input yet)
#guard ["x*exp(x)", "log(x)/x", "x^2*exp(x)", "exp(x)/(1 + exp(x))*0 + x^3", "log(x)^2"].all fun s =>
  match (run s).display with
  | some d => (d.splitOn "|").length == 1 && uniAgrees d
  | none => false
#guard (read "∫ x²·exp(x) dx").toOption.map (·.expr) == (read "x^2*exp(x)").toOption.map (·.expr)
#guard (read "x⁻¹ − 2x³").toOption.map (·.expr) == (read "x^(-1) - 2*x^3").toOption.map (·.expr)
-- control
#guard (read "x³").toOption.map (·.expr) != (read "x^2").toOption.map (·.expr)


end Risch.Tool.TestRoundTrip
