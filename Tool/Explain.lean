/-!
# ADR 0070 §9.1: every output explains itself (untrusted text)

One table of plain-language lines, one per kind of non-obvious feature an answer can show. The default output
prints the line for every feature the answer has, so that nobody needs the docs or the source to see why the answer
looks as it does. No jargon here: "tower", "certificate", "root sum", "realization" and "route" appear only in the
`--details` output. Each entry is pinned by a test (`Test/Adr70Explain.lean`): a run that shows the feature prints
the line.
-/

namespace Risch.Tool.Explain

/-- `log|u|` in an answer. -/
def absLog : String :=
  "log|u| is the logarithm of the absolute value of u: it is the antiderivative on both sides of the points " ++
  "where u is 0, where log u itself would not be a real number."

/-- A `notElementary` verdict. -/
def notElementary : String :=
  "\"Not elementary\" means that no formula built from x, numbers, + − × ÷, powers, roots, exp and log has this " ++
  "derivative. This is proved, not a failure to find one (functions such as erf exist to name integrals like this)."

/-- A sum over the roots of a polynomial. -/
def rootSum : String :=
  "The sum runs over the roots a of the polynomial shown: one term for each root (real or complex). " ++
  "Writing it with arctan or with explicit roots comes in a later version of this tool."

/-- Positivity conditions from roots and fractional powers. -/
def obligations : String :=
  "Roots and fractional powers are read as the usual real values (the principal branch), so the base must be " ++
  "positive where the answer is used."

/-- The answer's logarithms of the input's own: no absolute value. -/
def inputLog : String :=
  "log(…) without bars comes from a log in your integrand, so it is used only where that log is defined."

/-- Why the answer is believed: shown for every verdict the library proves. -/
def proved : String :=
  "This answer comes with a proof checked by Lean; run with --details to see the theorem."

/-! ## Refusals, in plain words -/

def undefined : String :=
  "This expression is undefined for every x (for example it divides by 0 or takes log 0), so there is " ++
  "nothing to integrate."
def logConst : String :=
  "This contains the logarithm of a number, such as log 2. Numbers like that are not supported by this tool yet."
def expConst : String :=
  "This contains e raised to a number, such as e^2. Numbers like that are not supported by this tool yet."
def radical : String :=
  "This contains a root such as √x or a fractional power. Integrals with roots need a part of the integrator " ++
  "that this tool cannot call yet."
def expRelation : String :=
  "This contains exponentials that are powers of a common one (such as e^(x/2) and e^x) in a way this tool " ++
  "cannot handle yet."
def logRelation : String :=
  "This contains logarithms that are related through roots (such as log √x beside log x) in a way this tool " ++
  "cannot handle yet."
def internal : String :=
  "The integrator could not process this expression. This is a limitation of the tool, not a statement about " ++
  "the integral."

def trig (f : String) : String :=
  s!"Trigonometric functions ({f} here) are not supported by this tool yet."
def param (n : String) : String :=
  s!"Symbolic constants (letters standing for unknown numbers, such as {n}) arrive in a later version of this tool."
def pi : String :=
  "π is not supported by this tool yet: the integrand's numbers must be fractions."
/-- An inverse trigonometric function or `abs` in the input (stage U11). -/
def notYetInput (n : String) : String :=
  if n = "abs" then
    "abs (the absolute value) is not supported as input yet; a later version will read it where it makes sense. " ++
    "Answers may still show |…| inside log|…|."
  else
    s!"{n} is not supported as input yet; a later version will read it (as a logarithm with complex numbers, " ++
    "taking care to use the usual real values). Answers may still contain arctan."

def imag : String :=
  "The imaginary unit i (the number with i² = −1) is not supported by this tool yet."

/-! ## The variable of integration and the reserved constants (ADR 0070 amendment 5) -/

/-- What a reserved constant is, for the "Read as" line. -/
def reservedWhat : String → String
  | "e" => "Euler's number, 2.718…"
  | "i" => "the imaginary unit, i² = −1"
  | _ => "the number π = 3.14159…"

/-- The "Read as" clause for a reserved constant used in the input. -/
def reservedClause (n : String) : String := s!"{n} is {reservedWhat n}"

/-- A reserved constant named as the variable of integration. -/
def reservedVar (n : String) : String :=
  s!"{n} is {reservedWhat n}, a constant, so it can't be the variable of integration. " ++
  "Use another letter, e.g. 'x^2 dx'."

/-- A function name named as the variable of integration. -/
def fnVar (n : String) : String :=
  s!"{n} is the name of a function, so it can't be the variable of integration. Use another letter, e.g. 'x^2 dx'."

/-- Several letters, no `x`, no differential: ask (never guess). -/
def needVar (input : String) (letters : List String) : String :=
  let ex := s!"{input.trimAscii} d{letters.getLast!}"
  s!"Several letters ({", ".intercalate letters}) and no x: which is the variable of integration? " ++
  s!"Add it at the end, e.g. '{ex}'."

/-- Edit distance with adjacent transpositions counted as one edit (optimal string alignment), for suggesting the
closest known function (`lgo` → `log`). -/
def editDistance (a b : String) : Nat := Id.run do
  let a := a.toList.toArray; let b := b.toList.toArray
  let mut d : Array (Array Nat) := Array.replicate (a.size + 1) (Array.replicate (b.size + 1) 0)
  for i in [0:a.size + 1] do d := d.set! i (d[i]!.set! 0 i)
  for j in [0:b.size + 1] do d := d.set! 0 (d[0]!.set! j j)
  for i in [1:a.size + 1] do
    for j in [1:b.size + 1] do
      let cost := if a[i - 1]! == b[j - 1]! then 0 else 1
      let mut v := min (min (d[i - 1]![j]! + 1) (d[i]![j - 1]! + 1)) (d[i - 1]![j - 1]! + cost)
      if i ≥ 2 && j ≥ 2 && a[i - 1]! == b[j - 2]! && a[i - 2]! == b[j - 1]! then
        v := min v (d[i - 2]![j - 2]! + 1)
      d := d.set! i (d[i]!.set! j v)
  return d[a.size]![b.size]!

/-- The functions the tool reads (trigonometric ones arrive in stage U4). -/
def knownFunctions : List String :=
  ["exp", "log", "ln", "sqrt", "sinh", "cosh", "tanh", "coth", "sech", "csch",
   "sin", "cos", "tan", "cot", "sec", "csc", "asin", "acos", "atan", "arcsin", "arccos", "arctan"]

/-- The closest known function, if it is close: at most 1 edit for names of up to 4 letters, 2 for longer ones;
ties go to a function that is a prefix of the name (`sinn` → `sin`), then to the shorter one. -/
def closestIn (names : List String) (n : String) : Option String :=
  let m := n.toLower
  let limit := if m.length ≤ 4 then 1 else 2
  let cands := names.filterMap fun f =>
    let d := editDistance m f
    if d ≤ limit then some (d, if m.startsWith f then 0 else 1, f.length, f) else none
  let best := cands.foldl (fun acc c => match acc with
    | none => some c
    | some b =>
      let better := c.1 < b.1 || (c.1 == b.1 && (c.2.1 < b.2.1 || (c.2.1 == b.2.1 && c.2.2.1 < b.2.2.1)))
      if better then some c else acc) none
  best.map (·.2.2.2)

def closest (n : String) : Option String := closestIn knownFunctions n

/-- `name(…)` with `name` not a known function (ADR 0070 amendment 5, the lead, 2026-12-15): refused, never
read as a product. -/
def notAFunction (n arg : String) : String :=
  let hint := match closest n with
    | some f => s!" Did you mean {f}({arg})?"
    | none => if n.length ≤ 1 then "" else
      " The functions are exp, log (ln), sqrt (√), sinh, cosh, tanh, coth, sech and csch (sin, cos, … later)."
  s!"'{n}' is not a function this tool knows." ++ hint ++ s!" If you meant multiplication, write {n}*({arg})."

/-- The variable was chosen by the rule (no differential) and the input has other letters (the lead,
2026-12-15): how to pick another one. The example differentials are the input's own other letters. -/
def varHint (v : String) (others : List String) : String :=
  let ds := (others.take 2).map ("d" ++ ·)
  s!"integrating in {v}; for another variable, add {" or ".intercalate ds} at the end"

/-- The answer holds on separate intervals (isolated excluded points, U2). -/
def pieces : String :=
  "Where the integrand is undefined at isolated points, the answer holds on each interval between them, and the " ++
  "constant C may be different on each interval."

/-- Working examples, printed after an input the tool cannot read. -/
def examples : String :=
  "Examples that work:  certirisch 'x*exp(x)'   certirisch 'exp(x^2)'   certirisch '1/(x^2 - 1)'   " ++
  "certirisch 'log(x)/x'"

end Risch.Tool.Explain
