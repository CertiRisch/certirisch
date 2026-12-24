import Tool.Repl

/-!
# ADR 0070 UR (§27.2): parity by construction

The principle (the lead, 2026-12-17): every content decision is in the core's structured result (schema 3); front ends
only render it. Checked here on inputs covering every verdict and kind (an integral with a checked form, a trig answer
with a proved form, an interval answer, a ⌊…⌋ answer, `notElementary`, a parse error, `needsInput`, `unsupported`,
a refusal, the time limit):

1. **Round trip:** `render r = render (read (write r))` for the default text (Unicode and ASCII), the expert text,
   and both fronts (`cli`, `repl`). The JSON is the whole result.
2. **The REPL renders the same result:** a REPL session's output for an integrand is the `repl` result laid out.
3. **No renderer wording:** every word of the rendered text is a word of the result's own fields, apart from a fixed
   set of layout tokens ("Read as:", "Hint:", "Details", "=", "Note:" …).
4. **The key set per verdict** is pinned.

**Negative control (3):** a renderer that adds a sentence of its own ("Have a nice day.") is caught.
-/

open Risch.Tool
open Lean (Json ToJson)

namespace Risch.Tool.TestURParity

def inputs : List String :=
  ["1/(x^2-1)", "x*exp(x)", "sin(x)/(2+cos(x))", "1/(1+cos(x))", "1/(2+cos(x))", "tan(x)^2", "exp(x^2)",
   "log(x)/x", "1/log(x)", "x^n", "sqrt(x^3+1)", "1/(", "", "\\frac{1}{x}", "1/(x^4+1)", "exp(x)/(1+exp(x))"]

def results (front : String) : List Result :=
  inputs.map (fun s => (run s).toResult front) ++ [(timeLimitOutcome "1/(x^9+x+1)" 60).toResult front]

def readBack (r : Result) : Option Result := (Result.ofJson? (ToJson.toJson r)).toOption

def renders (r : Result) : List String :=
  [r.toText, r.toText .ascii, r.toText (dim := true) (width := 60), r.toDetails, r.toDetails .ascii]

/-! ## 1. Round trip -/

#guard ["cli", "repl"].all fun f => (results f).all fun r =>
  match readBack r with
  | some r' => renders r' == renders r && (ToJson.toJson r').compress == (ToJson.toJson r).compress
  | none => false

/-! ## 2. The REPL renders the same result -/

#guard ["1/(x^2-1)", "x*exp(x)", "exp(x^2)", "1/(", "tan(x)^2"].all fun s =>
  Repl.session [s] == ((run s).toResult "repl").toText ++ "\n"

/-! ## 3. No renderer wording -/

/-- The words of a text (split at spaces and line breaks). -/
def words (t : String) : List String := (t.replace "\n" " ").splitOn " "

/-- `w` without leading `(` and trailing `)` or `;` (the "Read as" clauses' punctuation). -/
def bare (w : String) : String :=
  String.ofList ((w.toList.dropWhile (· == '(')).reverse.dropWhile (fun c => c == ')' || c == ';')).reverse

/-- The words of the result's own text fields, as printed (`Display.math` applied too). -/
def vocab (r : Result) : List String :=
  let fields : List String :=
    r.read_formula.toList ++ r.read_clauses ++ r.variable_hint.toList ++ r.holds.toList ++
    -- (ADR 0077 B2: a statement headline prints its suffix right after the integral, "∫ … dx: not answered …")
    [r.headline.lhs, r.headline.rhs, r.headline.suffix, r.headline.sentence, r.headline.lhs ++ r.headline.suffix] ++
    (r.refusal.map fun f => [f.message, f.examples]).getD [] ++ r.notes ++
    r.details.flatMap (fun d => [d.label, d.value])
  fields.flatMap fun t => words t ++ words (Display.math .unicode t) ++ words (Display.asciiText t)

/-- Layout tokens a renderer may print (labels and punctuation of the layout). -/
def layout : List String := ["Read", "as:", "Hint:", "=", "Details", "", "(", ")", ";", "Note:"]

/-- The words of `out` that are neither the result's nor layout (ANSI dimming removed). -/
def ownWords (r : Result) (out : String) : List String :=
  let clean := ((out.replace "\x1b[2m" "").replace "\x1b[22m" "")
  let v := vocab r
  (words clean).filter fun w =>
    -- the "Read as" clauses are joined with "; " inside "(…)"
    !layout.contains w && !v.contains w && !v.contains (bare w) && !(v.map bare).contains (bare w)

#guard ["cli", "repl"].all fun f => (results f).all fun r => (renders r).all fun out => (ownWords r out).isEmpty

-- negative control: a renderer that adds a sentence of its own is caught
def badRender (r : Result) : String := r.toText ++ "  Have a nice day.\n"
#guard (results "cli").all fun r => !(ownWords r (badRender r)).isEmpty

/-! ## 4. The key set per verdict -/

/-- The keys with a value (an absent optional field is written as `null`). -/
def keysOf (r : Result) : List String := match ToJson.toJson r with
  | .obj kvs => (kvs.toList.filter fun (_, v) => !v.isNull).map (·.1)
  | _ => []

def always : List String :=
  ["schema", "tool", "front", "input", "read_clauses", "variable", "assumed_positive", "route", "verdict", "kind",
   "headline", "notes", "readings", "caveats", "details"]

-- an integral: the antiderivative and where it holds, never a refusal
#guard (results "cli").all fun r => r.verdict != "integral" ||
  (always.all (keysOf r).contains && (keysOf r).contains "antiderivative" && (keysOf r).contains "holds" &&
    !(keysOf r).contains "refusal")
-- not elementary: no antiderivative, no refusal
#guard (results "cli").all fun r => r.verdict != "notElementary" ||
  (always.all (keysOf r).contains && !(keysOf r).contains "antiderivative" && !(keysOf r).contains "refusal")
-- not answered: a refusal with its kind, no antiderivative
#guard (results "cli").all fun r => r.verdict != "notAnswered" ||
  (always.all (keysOf r).contains && (keysOf r).contains "refusal" && (keysOf r).contains "reason_kind" &&
    !(keysOf r).contains "antiderivative")
-- every verdict occurs in the inputs (the checks above are not vacuous)
#guard ["integral", "notElementary", "notAnswered"].all fun v => (results "cli").any (·.verdict == v)
#guard (results "cli").any (·.kind == "timeLimit") && (results "cli").any (·.kind == "parseError")

end Risch.Tool.TestURParity
