import Tool.Answer
import Tool.Theorems
import Tool.Explain
import Tool.Conditions
import Tool.Display
import Lean.Data.Json

/-!
# ADR 0070 U1: one run, in two levels of output (untrusted)

`run s` reads `s`, dispatches (U1: `integrateExpr` only; trig, parameters and radicals are refused in plain words,
with the stage that adds them under `--details`), and returns an `Outcome`.

Two levels (ADR 0070 §9): the **default** text is for someone who has never thought about these issues (a
plain verdict, `log|u|`, "+ C", one explanation line per non-obvious feature, `Explain`); `--details` adds the expert
view (route, the covering theorem and the other readings, the checked form and the closure check, the
certificate); `--json` has everything. The verdict is the library's run; the words around it are this file's.
-/

namespace Risch.Tool

open Risch Risch.Build
open Lean (Json)

/-- What the tool reports for one input. -/
structure Outcome where
  input : String
  /-- The familiar form of what the run received (`printFamiliar`), and the exact form (`printExpr`, which the
  parser reads back). -/
  readAs : Option String := none
  /-- The "Read as" clauses (the variable, the symbolic and reserved constants), printed after the formula. -/
  readNotes : List String := []
  exact : Option String := none
  /-- Where the answer holds, in words (U2). -/
  holds : String := ""
  /-- The variable hint (the variable was chosen by the rule and other letters occur). -/
  varHint : Option String := none
  /-- The variable of integration, and the integrand printed in it (for the `∫ … dv` line). -/
  var : String := "x"
  integrand : Option String := none
  obligations : List String := []
  route : String := "none"
  /-- `integral`, `notElementary`, `refused`, `unsupported` or `parseError`. -/
  verdict : String
  /-- The default form: real logarithms `log|u|`, `+ C` added when printed. -/
  display : Option String := none
  /-- The checked form (the certificate's `log u`), as `integrateC` reads it. -/
  answer : Option String := none
  checked : Bool := false
  /-- The antiderivative as the run built it, and its parser-readable form in the user's variable (`:as ascii`;
  `none` when the answer has root sums, which the parser cannot read). -/
  answerExpr : Option Expr := none
  asciiForm : Option String := none
  sample : Option ℚ := none
  certificate : Json := Json.null
  /-- The plain-language explanation lines (default output). -/
  notes : List String := []
  /-- The reason, in plain words (default output) and in technical words (`--details`). -/
  plainReason : Option String := none
  reason : Option String := none
  main : Option Reading := none
  also : List Reading := []
  caveats : List String := []

/-- A report's kind: plain words, and the technical ones (ADR 0008 D5; meaning `ReportOut.Holds`). -/
def reportWords : ReportKind → String × String
  | .undefined => (Explain.undefined, "report undefined: an inverse, negative power or log has argument 0")
  | .logConst => (Explain.logConst, "report logConst: a new constant log κ, κ ∈ ℚ (outside this route)")
  | .expConst => (Explain.expConst, "report expConst: a new constant e^q, q ∈ ℚ (outside this route)")
  | .rootOverLog => (Explain.radical, "report rootOverLog: the routed algebraic path (ADR 0070 stage U6)")
  | .expPair => (Explain.expRelation, "report expPair: the routed path (ADR 0070 stage U6)")
  | .logPair => (Explain.logRelation, "report logPair: not handled by ADR 0008's builder")

def towerJson : {n : ℕ} → Tower n → Array Expr → List Json
  | 0, .base, _ => []
  | n + 1, .snoc T s, g => towerJson T g ++ [Json.mkObj [("t", Json.str s!"t{n + 1}"),
      ("is", Json.str (printExpr (g[n]?.getD .x))),
      ("kind", Json.str (match s with | .exp _ => "exp" | .log _ _ => "log"))]]

/-- The plain message for input the tool does not support yet. -/
def unsupportedPlain (input : String) : Unsupported → String
  | .trig f => Explain.trig f
  | .param n => Explain.param n
  | .needVar ls => Explain.needVar input ls
  | .reservedVar n => Explain.reservedVar n
  | .fnVar n => Explain.fnVar n
  | .imag => Explain.imag
  | .pi => Explain.pi
  | .notFunction n a => Explain.notAFunction n a
  | .notYetInput n => Explain.notYetInput n
  | .other m => m

/-- The "Read as" clauses: the variable (when it is not `x`), the symbolic constants, the reserved constants used. -/
def readClauses (v : String) (params reserved : List String) : List String :=
  (if v = "x" then [] else [s!"integrating with respect to {v}"]) ++
  params.map (· ++ " is a constant") ++ reserved.map Explain.reservedClause

def withClauses (txt : String) (cl : List String) : String :=
  if cl.isEmpty then txt else s!"{txt}   ({"; ".intercalate cl})"

/-- The `integral` outcome. -/
def integralOutcome (base : Outcome) (v : String) (e : Expr) {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) :
    Outcome :=
  let g := gensOf T
  let G := antiderivative T f c
  let txt := printExpr G
  let rs := c.roots.map (rootSumText g)
  let absArgs := c.logs.map fun (_, u) => toExpr n g u
  let shown := printReal absArgs G v
  let x₀ := if rs.isEmpty then closure e txt else none
  let rs := if v = "x" then rs else rs.map fun r => r  -- root sums: U3 prints them in the variable
  let join (a : String) : String :=
    if rs.isEmpty then a else (if G = .rat 0 then "" else a ++ " + ") ++ " + ".intercalate rs
  let hasInputLog := (gensOf T).any fun t => match t with | .log _ => true | _ => false
  let w := whereOf e v
  let condTxt := if w.sentence v = "" then "everywhere" else (w.sentence v).drop 10 |>.dropEnd 1 |>.toString
  let notes : List String :=
    (if w.pieces then [Explain.pieces] else []) ++
    (if absArgs.isEmpty then [] else [Explain.absLog]) ++
    (if hasInputLog && !absArgs.isEmpty then [Explain.inputLog] else []) ++
    (if rs.isEmpty then [] else [Explain.rootSum]) ++
    (if base.obligations.isEmpty then [] else [Explain.obligations]) ++
    [Explain.proved]
  let caveats : List String :=
    (if rs.isEmpty then [] else
      ["the root sums are printed as the certificate has them (arctangent forms: ADR 0070 stage U3); " ++
       "the antiderivative is not re-checked by integrateC"]) ++
    (if rs.isEmpty && x₀.isNone then
      ["integrateC accepted the printed antiderivative at no sample point: display only"] else []) ++
    (if absArgs.isEmpty then [] else
      ["log|u| is the real form (realForm_cross_unconditional); the checked form uses log u"])
  { base with
    verdict := "integral"
    display := some (join shown)
    answer := some (join txt)
    checked := x₀.isSome
    sample := x₀
    answerExpr := some G
    asciiForm := if rs.isEmpty then some (pr (fun _ => false) G 0 false v) else none
    notes := notes
    holds := w.sentence v
    main := some rExprInt
    also := [{ rCross with cond := condTxt },
             { rCrossInt with cond := "for a, b in such an interval, off the excluded points (values: stage U7)" }]
    caveats := caveats
    certificate := Json.mkObj [("tower", Json.arr (towerJson T g).toArray),
      ("v", Json.str (printExpr (toExpr n g c.v))),
      ("logs", Json.arr (c.logs.map fun (q, u) =>
        Json.arr #[Json.str (toString q), Json.str (printExpr (toExpr n g u))]).toArray),
      ("root_sums", Json.arr (rs.map Json.str).toArray)] }

/-- **The run** (U1: `integrateExpr`). -/
def run (s : String) : Outcome :=
  match analyze s with
  | .error (_, .inr m) =>
    if m.startsWith "absolute values" then
      { input := s
        verdict := "unsupported"
        reason := some m
        plainReason := some (Explain.notYetInput "abs") }
    else
    { input := s
      verdict := "parseError"
      reason := some m
      plainReason := some s!"I could not read that: {m}." }
  | .error (pa, .inl u) =>
    let ra : Option (String × List String) := match pa, parse s with
      | some p, .ok src => some (srcText src, readClauses (p.var.getD "x") p.params p.reserved)
      | _, _ => none
    let asks := match u with
      | .needVar _ | .reservedVar _ | .fnVar _ | .notFunction _ _ => true
      | _ => false
    let vh : Option String := match pa with
      | some p => if p.byRule && !p.params.isEmpty then some (Explain.varHint (p.var.getD "x") p.params) else none
      | none => none
    { input := s
      readAs := ra.map (·.1)
      readNotes := (ra.map (·.2)).getD []
      varHint := vh
      verdict := if asks then "needsInput" else "unsupported"
      reason := some u.msg
      plainReason := some (unsupportedPlain s u)
      notes := [] }
  | .ok inp =>
    let l := inp.lowered
    let v := inp.var
    let e := l.expr
    let obl := l.obligations.map (printFamiliar · v)
    let base : Outcome :=
      { input := s, readAs := some (printFamiliar e v), readNotes := readClauses v inp.params inp.reserved,
        exact := some (printExpr e), obligations := obl, route := "integrateExpr (ADR 0008)", verdict := "",
        var := v, integrand := some (printFamiliar e v),
        varHint := if inp.byRule && !inp.params.isEmpty then some (Explain.varHint v inp.params) else none }
    match integrateExpr e with
    | .ran _ o _ r =>
      match r with
      | .integral c _ => integralOutcome base v e o.T o.top c
      | .notElementary =>
        { base with
          verdict := "notElementary"
          notes := [Explain.notElementary, Explain.proved]
          main := some rExprNE
          also := [rNEOn, rNEReal]
          certificate := Json.mkObj [("tower", Json.arr (towerJson o.T (gensOf o.T)).toArray)] }
      | .invalidTower _ =>
        { base with
          verdict := "refused"
          plainReason := some Explain.internal
          reason := some "invalidTower: the computed tower is irregular" }
      | .unknown _ =>
        { base with
          verdict := "refused"
          plainReason := some Explain.internal
          reason := some "unknown (not expected on this route: risch_ne_unknown)" }
    | .report _ o _ =>
      let (p, t) := reportWords o.kind
      { base with verdict := "refused", plainReason := some p, reason := some t, main := some rExprReport }
    | .failed m =>
      { base with
        verdict := "refused"
        plainReason := some Explain.internal
        reason := some s!"failed: {m}" }

/-! ## Rendering -/

def readingJson (r : Reading) (main : Bool) : Json :=
  Json.mkObj [("reading", Json.str r.reading), ("theorem", Json.str r.thm), ("file", Json.str r.file),
    ("claim", Json.str r.claim), ("applies", Json.bool r.applies), ("conditions", Json.str r.cond),
    ("main", Json.bool main)]

def optStr (k : String) (v : Option String) : List (String × Json) :=
  match v with | some s => [(k, Json.str s)] | none => []

def Outcome.toJson (o : Outcome) : Json :=
  let anti : List (String × Json) := match o.answer with
    | some a => [("antiderivative", Json.mkObj [("text", Json.str (o.display.getD a)), ("checked_form", Json.str a),
        ("checked", Json.bool o.checked),
        ("sample_point", match o.sample with | some q => Json.str (toString q) | none => Json.null)])]
    | none => []
  let rd := (o.main.map fun r => readingJson r true).toList ++ o.also.map (readingJson · false)
  Json.mkObj ([("schema", Json.num 1), ("tool", Json.str "certirisch (ADR 0070 U1)"), ("input", Json.str o.input)] ++
    optStr "read_as" (o.readAs.map (withClauses · o.readNotes)) ++ optStr "parsed" o.exact ++ [("variable", Json.str o.var)] ++ optStr "variable_hint" o.varHint ++
    (if o.holds = "" then [] else [("holds", Json.str o.holds)]) ++
    [("obligations", Json.arr (o.obligations.map fun a => Json.str s!"{a} > 0").toArray),
     ("route", Json.str o.route), ("verdict", Json.str o.verdict)] ++ anti ++
    [("certificate", o.certificate)] ++ optStr "reason" o.reason ++ optStr "explanation" o.plainReason ++
    [("notes", Json.arr (o.notes.map Json.str).toArray), ("readings", Json.arr rd.toArray),
     ("caveats", Json.arr (o.caveats.map Json.str).toArray)])

/-- **The default text** (ADR 0070 §9): plain words, one explanation line per non-obvious feature. Mathematics in
Unicode, or the whole text in ASCII under the fallback (`Display`, U2r). -/
def Outcome.toText (o : Outcome) (st : Display.Style := .unicode) : String :=
  let m := Display.math st
  let readAs := (match o.readAs with | some r => s!"Read as:  {withClauses (m r) o.readNotes}\n" | none => "") ++
    (match o.varHint with | some h => s!"Hint:     {h}\n" | none => "")
  let cond := if o.obligations.isEmpty then "" else
    s!"Valid where {" and ".intercalate (o.obligations.map (m · ++ " > 0"))}.\n"
  let body := match o.verdict with
    | "integral" => s!"∫ {m (o.integrand.getD o.input)} d{o.var} = {m (o.display.getD "")} + C\n" ++
        (if o.holds = "" then "" else m o.holds ++ "\n") ++ cond
    | "notElementary" => s!"∫ {m (o.integrand.getD o.input)} d{o.var} is not an elementary function.\n"
    | "refused" => s!"Not answered. {o.plainReason.getD ""}\n"
    | "unsupported" => s!"Not supported yet. {o.plainReason.getD ""}\n{Explain.examples}\n"
    | "needsInput" => s!"{o.plainReason.getD ""}\n"
    | _ => s!"{o.plainReason.getD ""}\n{Explain.examples}\n"
  let out := readAs ++ "\n" ++ body ++ String.join (o.notes.map fun n => s!"Note: {n}\n")
  if st == .ascii then Display.asciiText out else out

/-- **The expert text** (`--details`): the default text, then route, theorems, readings, checked form, certificate. -/
def Outcome.toDetails (o : Outcome) (st : Display.Style := .unicode) : String :=
  let line (k v : String) := s!"  {k}{String.ofList (List.replicate (15 - k.length) ' ')}{v}\n"
  let opt (k : String) (v : Option String) := match v with | some s => line k s | none => ""
  let out := o.toText st ++ "\nDetails\n" ++
  opt "exact form" o.exact ++ line "route" o.route ++ line "verdict" o.verdict ++
  opt "reason" o.reason ++
  opt "checked form" o.answer ++
  (if o.answer.isSome then line "checked" (match o.checked, o.sample with
    | true, some q => s!"the printed antiderivative was re-read and checked by Risch.Const.integrateC (sample point x = {q})"
    | _, _ => "not re-checked (display only)") else "") ++
  (match o.main with
    | some r => line "theorem" s!"{r.thm} ({r.file}): {r.claim}{if r.cond = "" then "" else s!"; {r.cond}"}"
    | none => "") ++
  (if o.also.isEmpty then "" else
    line "also proved" ("; ".intercalate (o.also.map fun r => s!"{r.reading}: {r.thm}"))) ++
  String.join (o.also.map fun r => line s!"  {r.reading}" s!"{r.claim}{if r.cond = "" then "" else s!"; {r.cond}"}") ++
  String.join (o.caveats.map (line "caveat")) ++
  (if o.certificate.isNull then "" else line "certificate" o.certificate.compress)
  if st == .ascii then Display.asciiText out else out

end Risch.Tool
