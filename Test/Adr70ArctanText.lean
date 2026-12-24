import Tool.Run

/-!
# arctan as input: the tool's wording and its ASCII form (ADR 0070 §28.28; ADR 0076 §13's follow-up)

Since ADR 0076 §13 the tool reads `arctan` (and `atan`) as input. Three texts and one output follow (the lead,
2026-12-22):
- **ASCII form.** An answer whose display was withheld from `--format=ascii` / `:as ascii` only because it had
  `arctan` now has an ASCII form: the display's own text (`asciiOf`), which must parse back and agree with the display
  at the round-trip sample points. Displays with `|…|`, `⌊…⌋` or root sums still have none. The CLI's and the REPL's
  "cannot express yet" texts no longer list arctan, and the `log(u)` note is not attached to these forms (they are
  the display, not the checked form).
- **Scope sentence** (`Explain.trigScope`): names arctan and its two limits (not inside sin, cos, …; not of a number).
- **Parameters:** trig input with symbolic constants names arctan when the input has it (`Explain.trigParams`).

**Controls:** an ASCII text that disagrees with its display is refused by the round trip; displays with `|…|` or
`⌊…⌋` keep no ASCII form; the parameter sentence for `a·sin(x)` is unchanged; the checked-form ASCII answers keep
their `log(u)` note.
-/

open Risch Risch.Tool

namespace Risch.Tool.TestArctanText

def r (s : String) : Outcome := run s

/-! ## The ASCII form, when arctan was the only reason it was withheld

Each input is run once (`run` is the whole tool, in the interpreter here); every guard on it is one `#guard`. The read
back is the parser's alone (`parseRaw`, as "Read as" reads an input), never a second run: integrating the ASCII form
would only test the integrator again (`(1/2)·arctan(x)²` is not elementary, and slow to prove so). -/

/-- The checks on one answer: its ASCII form is `asc`, it parses, its Unicode display reads back to the same tree,
it agrees with the display (`RoundTrip.displayOk`), the parser reads it back to a "Read as" equal to the display, and
it carries no log(u) note (the display's own text). -/
def asciiOk (o : Outcome) (v : String := "x") : Bool :=
  match o.asciiForm, o.display with
  | some a, some d =>
    (Risch.Tool.parse a).toOption.isSome && RoundTrip.unicodeOk d && RoundTrip.displayOk d a v &&
      ((parseRaw a).toOption.map srcText |>.map Display.uniMath) == some (Display.uniMath d) &&
      o.asciiFromDisplay && o.toResult.ascii_note.isNone
  | _, _ => false

#guard let o := r "1/(1+x^2)"; o.asciiForm == some "arctan(x)" && asciiOk o
#guard let o := r "arctan(x)/(1+x^2)"; o.asciiForm == some "(1/2)*arctan(x)^2" && asciiOk o
#guard asciiOk (r "arctan(x)")
#guard asciiOk (r "x*arctan(x)")
#guard asciiOk (r "atan(t)") "t"
-- the CLI and REPL texts no longer say arctan cannot be expressed
#guard (Explain.asciiUnreadableCli.splitOn "arctan").length == 1
#guard (Explain.asciiUnreadableRepl.splitOn "arctan").length == 1

/-! ## Controls -/

-- an ASCII text that disagrees with its display (a constant added, a factor changed) fails the round trip
#guard !RoundTrip.displayOk "(1/2)*arctan(x)^2" "(1/2)*arctan(x)^2 + 1/1000"
#guard !RoundTrip.displayOk "(1/2)*arctan(x)^2" "(1/3)*arctan(x)^2"
-- displays with |…| or ⌊…⌋ keep no ASCII form
#guard (r "tan(x)").asciiForm == none
#guard (r "1/(2+cos(x))").asciiForm == none
#guard asciiOf "log|x|·arctan(x)" "x" == none
#guard asciiOf "arctan(x) + ⌊x⌋" "x" == none
-- (rule 14, the lead, 2026-12-24: the ASCII form is the formula shown in plain letters, so no log(u) note; was
-- "keeps its log(u) note")
#guard let o := r "1/(x^2 - 1)"; !o.asciiFromDisplay && o.toResult.ascii_note.isNone
-- asciiOk is not vacuous: an answer without an ASCII form fails it
#guard !asciiOk (r "tan(x)")

/-! ## The scope sentence and the parameter sentence -/

#guard (Explain.trigScope "x").startsWith "Trigonometric input in this version: sin, cos, tan, cot, sec, csc and arctan"
#guard let p := ((r "sqrt(x)*arctan(x)").plainReason.getD "")
  p.startsWith "This input uses arctan outside what the tool handles." && (p.splitOn "and arctan together with").length == 2
#guard (r "arctan(a*x)").plainReason ==
  some "Symbolic constants with trigonometric functions, arctan, arcsin or arccos are not in this version."
-- control: without arctan the sentence is unchanged (Test/Adr70U5.lean's guard)
#guard (r "a*sin(x)").plainReason == some "Symbolic constants with trigonometric functions are not in this version."

end Risch.Tool.TestArctanText
