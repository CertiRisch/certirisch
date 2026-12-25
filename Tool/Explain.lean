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
  "\"Not elementary\" means that no formula built from x, constants (complex too), + − × ÷, powers, roots and " ++
  "other algebraic functions, exp, log, sin, cos, tan and their inverses has this derivative. This is proved, not " ++
  "a failure to find one (functions such as erf exist to name integrals like this)."

/-- A compact sum over the roots of a polynomial whose roots are not all real. -/
def rootSumComplex : String :=
  "A \"sum over the roots a\" has one term for each root of the polynomial shown, and some of those roots are " ++
  "complex numbers: their terms are complex logarithms, which pair up into a real function. Writing them with " ++
  "arctan instead comes in a later version of this tool."

/-- A compact sum over the roots of a polynomial whose roots are all real but have no simple formula. -/
def rootSumReal : String :=
  "A \"sum over the roots a\" has one term a·log|…| for each root of the polynomial shown. Its roots are all " ++
  "real numbers, but they have no simple formula with square roots, so they are left as roots of that polynomial."

/-- Explicit square roots in an answer (from a root sum written out). -/
def sqrtTerms : String :=
  "The square roots in this answer come from the roots of a polynomial that the answer needs; they are " ++
  "written out explicitly."

/-- Positivity conditions from roots and fractional powers. -/
def obligations : String :=
  "Roots and fractional powers are read as the usual real values (the principal branch), so the base must be " ++
  "positive where the answer is used."

/-- The answer's logarithms of the input's own: no absolute value. -/
def inputLog : String :=
  "log(…) without bars: its argument is positive wherever the answer holds (for example x² + 1), or it comes " ++
  "from a log in your integrand and is used where that log is defined."

/-- Why a `notElementary` verdict is believed. -/
def proved : String :=
  "This is proved in Lean; run with --details to see the theorem."

/-- Why an `integral` answer is believed, when the printed formula was read back and checked again. -/
def provedChecked : String :=
  "Proved in Lean: on each interval where this holds, the derivative of the answer is the integrand. The " ++
  "formula printed here was also read back and checked again. --details names the theorems."

/-- The same, when the printed formula could not be read back (it has a sum over roots, or the check refused). -/
def provedNotRechecked : String :=
  "Proved in Lean for the form shown under --details; the formula printed here was rewritten from that form by " ++
  "this tool and was not checked again."

/-- Points inside the domain where the printed formula itself is undefined. -/
def formulaGaps (v pts : String) : String :=
  s!"At {v} = {pts} the formula itself is undefined, although the integrand is defined there; the proved " ++
  "antiderivative continues across, so use limits at that point."

/-! ## Tight lines, tied to the answer (the lead, 2026-12-16: the default output names this answer's own points;
the general paragraphs above stay for `:help` and the tutorial) -/

/-- `["-1", "1"]` as `±1`; otherwise the list. -/
def pmList (pts : List String) : String :=
  match pts with
  | [a, b] => if a = "-" ++ b || a = "−" ++ b then s!"±{b}" else s!"{a} and {b}"
  | _ => ", ".intercalate pts

def absAt (v : String) (pts : List String) : String :=
  s!"The |…| makes it real on both sides of {v} = {pmList pts}."
def absGeneric : String := "The |…| keeps each logarithm real where its argument is negative."
def bareLogs : String := "Logs without |…| come from your integrand, and are used where it is defined."
def provedShort : String := "Proved in Lean (--details for the theorem)."

/-! ### U5: symbolic constants (ADR 0070 §8.2, decision 5) -/

/-- `a`, `a and b`, `a, b and c`. -/
def nameList (ns : List String) : String :=
  match ns.reverse with
  | [] => ""
  | [a] => a
  | l :: rest => s!"{", ".intercalate rest.reverse} and {l}"

def asSymbols (ns : List String) : String := if ns.length == 1 then "a symbol" else "symbols"

/-- Decision 5, an `integral` answer (the lead, 2026-12-17). -/
def paramInt (ns : List String) (excluded : List String) : String :=
  s!"Proved in Lean for {nameList ns} treated as {asSymbols ns}; checked numerically at sample values of " ++
  s!"{nameList ns} (including {if ns.length == 1 then "a negative one" else "negative ones"})." ++
  (if excluded.isEmpty then "" else s!" Excluded: {", ".intercalate excluded}.")

/-- ADR 0073's claim for a parametric `integral` answer (`Risch.Loc.Print.claimText`'s sentence, with the factors in
the tool's notation: the user's letters, Unicode), and the numerical check of the printed form (decision 5). -/
def locClaim (ns : List String) (factors : List String) : String :=
  (match factors with
   | [] => "Proved for all parameter values."
   | fs => s!"Proved for all parameter values with {" and ".intercalate (fs.map (· ++ " ≠ 0"))}; values with " ++
       s!"{" or ".intercalate (fs.map (· ++ " = 0"))} are not covered by this proof.") ++
  s!" Checked numerically at sample values of {nameList ns}."

/-- Decision 5, a `notElementary` answer. -/
def paramNE (ns : List String) : String :=
  s!"Proved in Lean for {nameList ns} treated as {asSymbols ns} (no polynomial relation over ℚ, such as " ++
  s!"{(ns.head?.getD "a")} = π); particular values can differ."

/-- A special answer at an excluded or tried value: `At a = 0: x`. -/
def atNum (q : String) : String := if q.startsWith "-" then "−" ++ q.drop 1 else q

def atValue (n : String) (q : String) (what : String) : String := s!"At {n} = {atNum q}: {what}"

/-- D6: `ranGen`'s hypothesis in plain words. -/
def paramGen (ns : List String) : String :=
  "This answer assumes no unexpected algebraic relation between the constants it introduces (such as log 2 or " ++
  s!"e^a) and {nameList ns}; true except for special values of {nameList ns}."

/-- D4: the sum over the roots, when its explicit form depends on a sign (the lead, 2026-12-17; U5b will split it). -/
def paramSignNote (what : String) (logsWhen arctanWhen : String) : String :=
  s!"The explicit form depends on the sign of {what}: logarithms when {logsWhen}, an arctangent when {arctanWhen}. " ++
  "This version writes it as a sum over the roots."

/-- D4: the sum over the roots of a factor of degree 3 or more. -/
def paramRootSum : String :=
  "A sum over the roots α of the polynomial shown: its explicit form depends on the constants' values."

/-- D5: a value where the integrand itself is undefined (not re-run). -/
def paramUndefined (n q : String) : String := s!"At {n} = {q} the integrand is undefined."

/-- §24.3: the display failed the round trip, so the exact form is shown. -/
def roundTripFailed : String :=
  "The simplified display failed the tool's internal print check, so the exact form is shown."

/-- U6 (§14.5, item 5): a routed `integral` answer's status line. -/
def routedChecked : String :=
  "An antiderivative is proved in Lean to exist near each point where the integrand is defined (--details for the " ++
  "theorem); this formula is checked numerically."

/-- A parametric answer this version cannot print yet (D4 root sums and the rarer shapes). -/
def paramNotPrinted : String :=
  "This integral has an elementary antiderivative for these constants treated as symbols (proved in Lean), but this " ++
  "version cannot print it yet."

/-- UR (the lead, 2026-12-17): the notice on a terminal while a run takes more than about 3 s; cleared when the
answer prints. Never in `--json`, `--format` or non-terminal output. -/
def stillWorking : String := "Still working… (Ctrl-C to stop)"

/-- UR: the line after Ctrl-C stopped a run. -/
def stopped : String := "Stopped."

/-- UR: the one wording of the log(u) note (`--format=ascii` on standard error, `:as ascii` after "Note: "); §27.1
found two. -/
def logFormNote : String := "log(u) is the form the checker reads; on the real line it means log|u|."

/-- UR: an answer the input syntax cannot express (`:as ascii`). -/
def asciiUnreadableRepl : String :=
  "(not readable back: this answer uses something the input syntax cannot express yet: ⌊…⌋, |…| or a " ++
  "sum over the roots of a polynomial)"

/-- UR: the same, for `--format=ascii` (it prints nothing on standard output; exit code 2). -/
def asciiUnreadableCli : String :=
  "This answer uses something the input syntax cannot express yet (⌊…⌋, |…| or a sum over the roots of a " ++
  "polynomial); run without --format to see it. (Not answered in this format: exit code 2.)"
/-- **A separately found formula** (the lead, 2026-12-21): the run proved that an elementary antiderivative exists, but
the formula shown is not the run's answer or a rewrite of it (e.g. found for the input written with principal roots,
`toPrincipal`), and was checked numerically against the integrand. The holds line and its note. -/
def existsProved : String := "An elementary antiderivative is proved in Lean to exist."
def separateChecked : String := "This formula for it was checked numerically."
def provedCompact : String :=
  "Proved in Lean in the form shown by --details; this display rewrites it algebraically."
/-- U4, real singularities (the lead, 2026-12-16): the existence is proved (A6d-C), the printed formula only checked
numerically. Never "Proved in Lean" for it; certified interval versions upgrade it (ADR 0070 §14.3). -/
def existsChecked : String :=
  "An antiderivative is proved to exist on each interval; this formula is checked numerically."
def gapsAt (v : String) (pts : List String) : String :=
  s!"At {v} = {pmList pts} the formula is undefined but the integral is not; take the limit there."
def rootSumLine (deg real : Nat) (poly : String) (av : String := "α") : String :=
  if real == deg then
    s!"Σ runs over the {deg} real roots {av} of {poly} = 0, which have no simple formula."
  else
    let howMany := if real == 0 then (if deg == 2 then "both complex" else "all complex, in conjugate pairs")
      else s!"{real} real"
    s!"Σ runs over the {deg} roots {av} of {poly} = 0 ({howMany})."
def validWhere (conds : List String) : String :=
  s!"Valid where {" and ".intercalate (conds.map (· ++ " > 0"))}: roots and fractional powers take their usual " ++
  "real values."
/-- The not-elementary lines: a claim and a definition (the lead, 2026-12-16). Checked against the theorems:
`IsElementaryOver` allows any algebraic element (not only roots); the constants are complex
(`integrateExpr_sound`: any algebraically closed field of characteristic 0; the interval reading: germs over
`ℂ(z)`), so sin, cos, tan and their inverses (exp and log with complex constants) are elementary too.
The trig part of `elemDef` rests on `Test/Adr70ElemExamples.lean` (the lead's condition): `elementaryOn_sin`,
`elementaryOn_cos`, `elementaryOn_tan`, `elementaryOn_arcsin`, with the library's `AC1.elementaryOn_arctan`. -/
def notElemShort : String := "No elementary formula has this derivative: proved, not a failed search."
/-- U4b: the special function an integral of one of four shapes is usually written with (name only). -/
def special (name : String) : String :=
  -- the lead, 2026-12-23: "Its antiderivative is usually written with erfi, the imaginary error function." (the name
  -- "the imaginary error function erfi" turned around: its symbol first; any trailing ", taken at …" kept)
  let (main, rest) := match name.splitOn ", " with
    | m :: r => (m, if r.isEmpty then "" else ", " ++ ", ".intercalate r)
    | [] => (name, "")
  let ws := main.splitOn " "
  match ws.getLast? with
  | some sym =>
    if sym.length ≤ 4 && sym.all Char.isAlpha && ws.length ≥ 2 then
      s!"Its antiderivative is usually written with {sym}, {" ".intercalate ws.dropLast}{rest}."
    else s!"Its antiderivative is usually written with {name}."
  | none => s!"Its antiderivative is usually written with {name}."
def elemDef : String :=
  "(Elementary: built from x, constants (complex too), + − × ÷, powers, roots and other algebraic functions, exp, " ++
  "log, sin, cos, tan and their inverses.)"

/-! ## Refusals, in plain words -/

/-- The refusals, phrased around the part of the input that caused them (`part`, when found). -/
def undefined (part : Option String) : String :=
  match part with
  | some p => s!"The integrand is undefined for every x: {p} is not defined at any point."
  | none => "The integrand is undefined for every x."
def logConst (part : Option String) : String :=
  match part with
  | some p => s!"{p} brings in the logarithm of a number (a power with a numeric base other than e, such as " ++
      "2^x = e^(x·log 2), or a log of a number). This version cannot work with such constants yet."
  | none => "The integrand brings in the logarithm of a number (from a power such as 2^x, or a log of a " ++
      "number). This version cannot work with such constants yet."
def expConst (part : Option String) : String :=
  match part with
  | some p =>
    if p = "e" then "The constant e (Euler's number, 2.718…) as a factor or term is not supported by this version yet " ++
      "(e^x and exp(x + 1) are)."
    else s!"{p} is e raised to a number. This version cannot work with such constants yet."
  | none => "The integrand contains e raised to a number, such as e^2. This version cannot work with such " ++
      "constants yet."
/-- The shape of a root input that no route answered, for its refusal text (C7b, the lead, 2026-12-21): a root
inside a root, roots together with exp or log, several roots that do not combine into one, or one root. -/
inductive RootCase where
  | nested | mixed | several | single
  deriving BEq, Repr

/-- A root input no route answered, by its shape (`Run.rootCase`). Since C7a and C7b, one root and several roots that
combine into one are decided, so the text says which case this input is (the lead, 2026-12-21). -/
def radical (rc : RootCase) (part : Option String) : String :=
  let what (p : String) := if p.startsWith "√" then "a square root" else if p.startsWith "∛" then "a cube root"
    else if p.startsWith "∜" then "a fourth root" else "a fractional power"
  let nested := "Nested roots (a root inside a root, like √(x + √x)) are not answered by this version yet."
  let mixed := "Roots together with exp or log are answered in many cases where there is a single root that a " ++
    "change of variables removes; this integral is not answered by this version yet."
  let several := "Integrals with several such roots are not answered by this version yet."
  match rc, part with
  | .nested, some p => s!"The integrand contains {p}. " ++ nested
  | .nested, none => nested
  | .mixed, some p => s!"The integrand contains {p}, {what p}, together with exp or log. " ++ mixed
  | .mixed, none => "The integrand has a root together with exp or log. " ++ mixed
  | .several, some p => s!"The integrand contains {p}, {what p}, and other roots that do not combine into one root. " ++
      several
  | .several, none => "The integrand has several roots that do not combine into one root. " ++ several
  | .single, some p => s!"The integrand contains {p}, {what p}, in a form this version does not answer yet."
  | .single, none => "The integrand has a root or a fractional power in a form this version does not answer yet."
/-- **ADR 0070 §13.1 (U6): a radical integral the library decides (milestone 3)** that typed input does not reach yet
(the lead's text, 2026-12-15, with the root, the radicand, the curve and its kind filled in from the scope check). -/
def milestone3 (rootName radicandKind curveKind curve : String) : String :=
  s!"Not available from typed input yet. This integral involves the {rootName} of {radicandKind}, which leads " ++
  s!"to {curveKind} ({curve}), where integrals usually aren't elementary. CertiRisch's library decides such " ++
  "integrals (milestone 3), but the tool can't reach this one from a typed formula yet."

/-- **U6 (§14.12): a routed answer the tool cannot print.** The route proved an elementary antiderivative, but no
printed formula passed the numerical check and the round trip. -/
def routedNotShown : String :=
  "This integral has an elementary antiderivative (proved in Lean), but this version cannot print it yet."

/-- **U6 (§14.12):** the same, when the integrand has no real value at any of the sample points (for example the
square root of an expression that is negative everywhere): there is no real formula to print. -/
def routedNotReal : String :=
  "This integral has an elementary antiderivative (proved in Lean), but the integrand takes no real value at the " ++
  "points tried (for example, the square root of an expression that is negative everywhere), so there is no real " ++
  "formula to print."

/-- **ADR 0070 §14.5 item 8 (U6): the routes whose producers this version lacks** (G0-F, GC/GI5b). The design's
draft said "needs"; "would go on to" is what the trigger shows (§14.12): those routes might still refuse it. -/
def absentRoute : String :=
  "This integral would go on to a part of CertiRisch's library (the routes for general algebraic curves) that " ++
  "this version of the tool doesn't run yet; it is not a statement about the integral."

def expRelation (part : Option String) : String :=
  match part with
  | some p => s!"{p} is a fractional power of an exponential. This version cannot handle it yet."
  -- (the lead, 2026-12-25: not "fractions of one another", since e^x + e^(x/2) is answered)
  | none => "The exponentials in the integrand need a common root (such as e^(x/6) for e^(x/2) and e^(x/3)). " ++
      "This version cannot handle that yet."
def logRelation (part : Option String) : String :=
  match part with
  | some p => s!"{p} is a logarithm of a root or fractional power. This version cannot handle it yet."
  | none => "The integrand has a logarithm of a root or fractional power. This version cannot handle it yet."
def internal : String :=
  "The integrator could not process this expression. This is a limitation of the tool, not a statement about " ++
  "the integral."

/-- The trig scope sentence: the trig route's input (U4, ADR 0070 §14.3) and, since ADR 0076 Q4, the ℚ(i) route's
(`InQI`: sin … csc, exp and log of any such expression in the variable). Shown where neither route answers. -/
def trigScope (v : String) : String :=
  "Trigonometric input in this version: sin, cos, tan, cot, sec, csc and arctan together with exp, log, + − × ÷ " ++
    s!"and integer powers, of any expression in {v} built the same way (such as exp({v})·sin({v}), cos(log({v})) or " ++
    s!"{v}·arctan({v})), with arctan neither inside sin, cos, … nor of a number; roots only of rational functions of " ++
    s!"sin, cos, … of rational multiples of {v} (no {v}, exp or log outside them)."
/-- Trig input with symbolic constants (refused), naming arctan when the input has it (ADR 0076 §13). -/
def trigParams (input : String) : String :=
  if ["arctan", "atan", "arcsin", "asin", "arccos", "acos", "⁻¹", "^-1", "^(-1)"].any fun f => (input.splitOn f).length > 1 then
    "Symbolic constants with trigonometric functions, arctan, arcsin or arccos are not in this version."
  else "Symbolic constants with trigonometric functions are not in this version."
/-- A trig refusal outside `trigOutcome` (a fallback): the scope sentence, naming the function. -/
def trig (f : String) : String :=
  s!"This input uses {f} outside what the tool handles. " ++ trigScope "x"
def param (n : String) : String :=
  s!"{n} is read as a symbolic constant (a letter standing for an unknown number). Symbolic constants arrive " ++
  "in a later version of this tool."
def pi : String :=
  "π is not supported by this tool yet: the integrand's numbers must be fractions."
/-- An inverse trigonometric function or `abs` in the input (stage U11). -/
def notYetInput (n : String) : String :=
  if n = "floor" then
    "⌊…⌋ (floor) in the integrand is not supported yet. Answers may still show ⌊…⌋ (in trigonometric answers)."
  else if n.endsWith "⁻¹" then
    s!"{n} (the inverse of {String.ofList (n.toList.take (n.length - 2))}) in the integrand is not supported yet. Answers may still contain arctan."
  else if n = "abs" then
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
  ["exp", "log", "ln", "sqrt", "cbrt", "sinh", "cosh", "tanh", "coth", "sech", "csch",
   "sin", "cos", "tan", "cot", "sec", "csc", "asin", "acos", "atan", "arcsin", "arccos", "arctan", "arctanh"]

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
      " The functions are exp, log (ln), sinh, cosh, tanh, coth, sech and csch (sin, cos, … later)."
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

/-- A multi-letter name that is not a function (UT-1, D14). -/
def unknownName (n : String) : String :=
  let cmds := ["help", "quit", "exit", "about", "history", "version", "tutorial", "details", "json"]
  if cmds.contains n.toLower then s!"To use a command, type a colon first: :{n.toLower}."
  else if n.length == 2 && n.startsWith "d" then
    s!"'{n}' looks like a differential: write it at the very end of the input (as in 'x^2 {n}'), or, for a " ++
    s!"product, write {"*".intercalate (n.toList.map Char.toString)}."
  else
    let sugg := match closest n with
      | some f => s!" Did you mean the function {f}?"
      | none =>
        if n.length ≤ 4 && n.toList.all Char.isAlpha then
          s!" If you meant a product, write {"*".intercalate (n.toList.map Char.toString)}."
        else ""
    s!"'{n}' is not something this tool knows: variables and constants are single letters (x, t, a, …)." ++ sugg

/-- Working examples to type at the REPL's prompt (no shell quoting). -/
def examplesRepl : String :=
  "Examples to try:  x*exp(x)    exp(x^2)    1/(x^2 - 1)    log(x)/x"

/-- A constant root the tool does not read (the term as typed, in Unicode): a root of a negative number, a negative
power of 0, or a root of a number that is not an exact power (exact ones, such as √4 = 2, are evaluated first). -/
def constRoot (kind t : String) : String :=
  match kind with
  | "negative" => s!"{t} is a root of a negative number, which is not read as a real number here (u^(1/n) means the root for u > 0)."
  | "zeroNeg" => s!"{t} is a negative power of 0, which divides by 0: the integrand is undefined everywhere."
  | _ => s!"{t} is a root of a number that is not an exact power. This version cannot work with such constants yet; " ++
      "exact roots such as √4 = 2, fractions and symbols such as c work."

/-- Working examples as inputs, for the web pages (shown there as buttons that run them; the lead, 2026-12-19). -/
def exampleInputs : List String := ["x*exp(x)", "exp(x^2)", "1/(x^2 - 1)", "log(x)/x"]

/-- The label the web pages show above `exampleInputs`. -/
def examplesWebLabel : String := "Examples that work:"

/-- Working examples, printed after an input the tool cannot read (the one-shot command line's form). -/
def examples : String :=
  "Examples that work:  certirisch 'x*exp(x)'   certirisch 'exp(x^2)'   certirisch '1/(x^2 - 1)'   " ++
  "certirisch 'log(x)/x'"

end Risch.Tool.Explain
