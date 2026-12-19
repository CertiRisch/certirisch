import Tool.Display
import Lean.Data.Json

/-!
# ADR 0070 UR (§27): the structured result, schema 3

**The principle** (the lead, 2026-12-17): every content decision lives in the core and comes out as one structured
result, the `--json` schema; front ends only render it.

- `Result` is that result. Its field names are the JSON keys (schema 2's keys kept, so readers of schema 2 still
  find `verdict`, `antiderivative.text`, `checked_form`, `rechecked`, `readings`, …), and the writer and the reader
  are derived from the one definition (`ToJson`, `FromJson`), so `render (read (write r)) = render r`.
- New in schema 3, so that no renderer composes wording: `headline` (the formula's two sides, or the sentence),
  `refusal` (the message and its examples), `details` (worded label–value lines), `read_formula` and `read_clauses`
  (the "Read as" line in parts), `front` (the front end the wording is for: `cli` or `repl`).
- `Run.lean`'s `Outcome.toResult` fills every field. `Result.toText` and `Result.toDetails` below only lay it out:
  line breaks and wrapping, indentation, dimming, and the Unicode or ASCII choice (`Display.math`, `asciiText`).
-/

open Lean (Json ToJson FromJson)

namespace Risch.Tool

/-- The antiderivative: the printed text, the checked form (the certificate's `log u`, or the proved form of a
rewritten display), whether the printed formula was re-checked, and the witness point of the re-check. -/
structure ResultAnti where
  text : String
  checked_form : Option String := none
  rechecked : Bool := false
  witness_point : Option String := none
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- A reading (schema 2's shape). -/
structure ResultReading where
  reading : String
  «theorem» : String
  file : String
  claim : String
  applies : Bool := true
  conditions : String := ""
  main : Bool := false
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- The first line of the answer: `formula` (`lhs = rhs`), `notElementary` (`lhs` then `sentence`), or `sentence`
alone (not answered). `lhs`, `rhs` and the formula part of `sentence` are mathematics (`Display.math` applies);
`suffix` is words. -/
structure Headline where
  kind : String
  lhs : String := ""
  rhs : String := ""
  suffix : String := ""
  sentence : String := ""
  /-- A parametric `notElementary` answer's qualifier (the lead, 2026-12-19): `"symbolic"`, and its text, e.g.
  "For symbolic n" (the headline then reads "For symbolic n, ∫ … dx is not an elementary function."). -/
  qualifier : Option String := none
  qualifier_text : Option String := none
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- A refusal's message and the examples block printed after it. -/
structure Refusal where
  message : String
  examples : String := ""
  /-- The web front's examples as inputs (buttons on the page), and their label; `none` for the other fronts. -/
  inputs : Option (List String) := none
  inputs_label : Option String := none
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- One `--details` line, worded by the core. -/
structure DetailLine where
  label : String
  value : String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- **The structured result, schema 3.** -/
structure Result where
  schema : Nat := 3
  tool : String
  front : String := "cli"
  input : String
  read_as : Option String := none
  read_formula : Option String := none
  read_clauses : List String := []
  parsed : Option String := none
  «variable» : String := "x"
  variable_hint : Option String := none
  integrand : Option String := none
  holds : Option String := none
  assumed_positive : List String := []
  route : String := "none"
  verdict : String
  reason_kind : Option String := none
  kind : String := ""
  headline : Headline
  antiderivative : Option ResultAnti := none
  ascii_form : Option String := none
  /-- The log(u) note for the ASCII form, when the printed answer and the checked form differ (`log|u|` vs `log u`). -/
  ascii_note : Option String := none
  certificate : Json := Json.null
  reason : Option String := none
  explanation : Option String := none
  refusal : Option Refusal := none
  notes : List String := []
  readings : List ResultReading := []
  caveats : List String := []
  details : List DetailLine := []
  deriving ToJson, FromJson, Inhabited

/-- Read a result back from its JSON (`--json`, or a child process's answer). -/
def Result.ofJson? (j : Json) : Except String Result := FromJson.fromJson? j

/-- **The default text, layout only.** -/
def Result.toText (r : Result) (st : Display.Style := .unicode) (dim : Bool := false) (width : Nat := 100) :
    String :=
  let m := Display.math st
  let w := min width 100
  let readAs := (match r.read_formula with
      | some f => s!"Read as:  {m f}{if r.read_clauses.isEmpty then "" else s!"   ({"; ".intercalate r.read_clauses})"}\n"
      | none => "") ++
    (match r.variable_hint with | some h => s!"Hint:     {h}\n" | none => "")
  -- explanation lines: indented, wrapped at word boundaries, and dim where the terminal shows it
  let expl (l : String) : String := String.join ((Display.wrapWords l w "  ").map fun x =>
    if dim then s!"  \x1b[2m{(x.drop 2).toString}\x1b[22m\n" else x ++ "\n")
  let notes := String.join (r.notes.map expl)
  let holds := match r.holds with
    | some h => String.join ((Display.wrapWords (m h) w "  ").map (· ++ "\n"))
    | none => ""
  let refusal := match r.refusal with
    | some f => s!"{r.headline.sentence} {f.message}\n" ++ (if f.examples = "" then "" else s!"{f.examples}\n")
    | none => s!"{r.headline.sentence}\n"
  let body := match r.headline.kind with
    | "formula" =>
      -- a long answer breaks only between top-level terms, so no term is split
      String.join ((Display.breakFormula s!"{m r.headline.lhs} = " (m r.headline.rhs) w).map (· ++ "\n")) ++ "\n" ++
        holds ++ notes
    | "notElementary" =>
      s!"{match r.headline.qualifier_text with | some q => m q ++ ", " | none => ""}{m r.headline.lhs}{r.headline.suffix}\n\n" ++ notes
    | _ => refusal
  let out := readAs ++ "\n" ++ body
  if st == .ascii then Display.asciiText out else out

/-- **The expert text, layout only:** the default text, then the core's detail lines. -/
def Result.toDetails (r : Result) (st : Display.Style := .unicode) : String :=
  -- the value starts at column 17, and at least one space after a longer label (before UR a label of 15 or more
  -- characters ran into its value, e.g. "(trig)the")
  let line (k v : String) := s!"  {k}{String.ofList (List.replicate (max 1 (15 - k.length)) ' ')}{v}\n"
  let out := r.toText st ++ "\nDetails\n" ++ String.join (r.details.map fun d => line d.label d.value)
  if st == .ascii then Display.asciiText out else out

end Risch.Tool
