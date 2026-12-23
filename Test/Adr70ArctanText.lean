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
def asc (s : String) : String := ((r s).asciiForm).getD ""

/-! ## The ASCII form, when arctan was the only reason it was withheld -/

#guard (r "1/(1+x^2)").asciiForm == some "arctan(x)"
#guard (r "arctan(x)/(1+x^2)").asciiForm == some "(1/2)*arctan(x)^2"
#guard ["1/(1+x^2)", "arctan(x)", "x*arctan(x)", "arctan(x)/(1+x^2)", "atan(t)"].all fun s => (r s).asciiForm.isSome
-- the round trip: each parses, its Unicode display reads back to the same tree, and it agrees with the display
#guard ["1/(1+x^2)", "arctan(x)", "x*arctan(x)", "arctan(x)/(1+x^2)"].all fun s =>
  (Risch.Tool.parse (asc s)).toOption.isSome && RoundTrip.unicodeOk ((r s).display.getD "") &&
    RoundTrip.displayOk ((r s).display.getD "") (asc s)
#guard RoundTrip.displayOk ((r "atan(t)").display.getD "") (asc "atan(t)") "t"
-- read back as input, its "Read as" line is the display itself (the input syntax reads arctan)
#guard ["1/(1+x^2)", "arctan(x)", "x*arctan(x)", "arctan(x)/(1+x^2)"].all fun s =>
  ((r (asc s)).readAs.map Display.uniMath) == ((r s).display.map Display.uniMath)
-- the form is the display's own text: no log(u) note
#guard (r "1/(1+x^2)").asciiFromDisplay && ((r "1/(1+x^2)").toResult.ascii_note).isNone
#guard ((r "arctan(x)").toResult.ascii_note).isNone
-- the CLI and REPL texts no longer say arctan cannot be expressed
#guard (Explain.asciiUnreadableCli.splitOn "arctan").length == 1
#guard (Explain.asciiUnreadableRepl.splitOn "arctan").length == 1

/-! ## Controls -/

-- an ASCII text that disagrees with its display (a constant added, a factor changed) fails the round trip
#guard !RoundTrip.displayOk ((r "arctan(x)/(1+x^2)").display.getD "") (asc "arctan(x)/(1+x^2)" ++ " + 1/1000")
#guard !RoundTrip.displayOk "(1/2)*arctan(x)^2" "(1/3)*arctan(x)^2"
-- displays with |…| or ⌊…⌋ keep no ASCII form
#guard (r "tan(x)").asciiForm == none
#guard (r "1/(2+cos(x))").asciiForm == none
#guard asciiOf "log|x|·arctan(x)" "x" == none
#guard asciiOf "arctan(x) + ⌊x⌋" "x" == none
-- a checked-form ASCII answer keeps its log(u) note (unchanged)
#guard !(r "1/(x^2 - 1)").asciiFromDisplay && ((r "1/(x^2 - 1)").toResult.ascii_note).isSome

/-! ## The scope sentence and the parameter sentence -/

#guard (Explain.trigScope "x").startsWith "Trigonometric input in this version: sin, cos, tan, cot, sec, csc and arctan"
#guard ((r "sqrt(x)*arctan(x)").plainReason.getD "").startsWith "This input uses arctan outside what the tool handles."
#guard (((r "sqrt(x)*arctan(x)").plainReason.getD "").splitOn "and arctan together with").length == 2
#guard (r "arctan(a*x)").plainReason ==
  some "Symbolic constants with trigonometric functions or arctan are not in this version."
-- control: without arctan the sentence is unchanged (Test/Adr70U5.lean's guard)
#guard (r "a*sin(x)").plainReason == some "Symbolic constants with trigonometric functions are not in this version."

end Risch.Tool.TestArctanText
