import Tool.Run

/-!
# ADR 0070 U2: where an answer holds, and its readings

* **Where it holds**, in words, from the integrand's conditions: excluded rational points (`x ≠ -1, 1`), other
  zeros named by their polynomial (`x^2 - 2 ≠ 0`), half-lines from logarithms of linear arguments (`x > 0`,
  `x < 1`), and points outside such a half-line dropped (they are excluded already).
* **The pieces note** (§9.1) exactly when the answer holds on separate intervals.
* **Readings:** the main theorem and the other readings with their conditions, in `--details` and the JSON.

**Negative controls** (rule 9):
- a point outside a log's half-line is not listed (`log(x)/x` has no `x ≠ 0`, and no pieces note);
- a refused input has no readings beyond the report's (no interval or definite reading is claimed for it);
- an answer that holds everywhere prints no "Holds for" line and no pieces note.
-/

open Risch.Tool

namespace Risch.Tool.TestU2

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- excluded points, in order
#guard (r "1/(x^2-1)").holds = "Holds for x ≠ -1, 1."
#guard (r "1/(x^3-x)").holds = "Holds for x ≠ -1, 0, 1."
#guard (r "1/x").holds = "Holds for x ≠ 0."
#guard (r "1/t dt").holds = "Holds for t ≠ 0."
#guard (r "1/(x-1/2)").holds = "Holds for x ≠ 1/2."
-- other zeros, by their polynomial
#guard (r "1/(x^2-2)").holds = "Holds for x^2 - 2 ≠ 0."
-- half-lines from logarithms of linear arguments
#guard (r "log(x)/x").holds = "Holds for x > 0."
#guard (r "log(1-x)").holds = "Holds for x < 1."
#guard (r "log(x+1)*x").holds = "Holds for x > -1."
-- the pieces note exactly when there are separate intervals
#guard (r "1/(x^2-1)").notes.contains Explain.pieces
#guard (r "1/(x*log(x))").notes.contains Explain.pieces
#guard !((r "log(x)/x").notes.contains Explain.pieces)
#guard !((r "log(1-x)").notes.contains Explain.pieces)
-- everywhere: no line, no note
#guard (r "x*exp(x)").holds = ""
#guard !((r "x*exp(x)").notes.contains Explain.pieces)
#guard !(has (r "x*exp(x)").toText "Holds for")
-- the text shows it after the answer
#guard has (r "1/(x^2-1)").toText "+ C\nHolds for x ≠ −1, 1.\n"
-- readings: main, also, with conditions; in details and JSON
#guard ((r "1/x").also.map (·.reading)) = ["interval", "definite"]
#guard ((r "1/x").also.head?.map (·.cond)) = some "x ≠ 0"
#guard has (r "1/x").toDetails "also proved"
#guard has ((r "1/x").toJson.compress) "\"applies\":true"
#guard has ((r "1/x").toJson.compress) "\"holds\":\"Holds for x ≠ 0.\""
#guard ((r "exp(x^2)").also.map (·.reading)) = ["interval", "germ"]
-- negative control: a refused input claims no interval or definite reading
#guard (r "1/(x-x)").also = []
#guard (r "sqrt(x)").also = []

end Risch.Tool.TestU2
