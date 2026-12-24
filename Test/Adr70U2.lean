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
- an answer that holds everywhere says "Holds for every real x." and prints no pieces note;
- conditions true at every real point (`x² + 1 ≠ 0`, `1 + eˣ ≠ 0`) are not printed.
-/

open Risch.Tool

namespace Risch.Tool.TestU2

def r (s : String) : Outcome := run s
def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- excluded points, in order
#guard (r "1/(x^2-1)").holds = "Holds on x < -1, on -1 < x < 1, and on x > 1 (C may differ on each)."
#guard (r "1/(x^3-x)").holds = "Holds on x < -1, on -1 < x < 0, on 0 < x < 1, and on x > 1 (C may differ on each)."
#guard (r "1/x").holds = "Holds on x < 0 and on x > 0 (C may differ on each)."
#guard (r "1/t dt").holds = "Holds on t < 0 and on t > 0 (C may differ on each)."
#guard (r "1/(x-1/2)").holds = "Holds on x < 1/2 and on x > 1/2 (C may differ on each)."
-- irrational points, located and grouped by their polynomial (UT-1, C11)
#guard (r "1/(x^2-2)").holds = "Holds on x < -1.4142…, on -1.4142… < x < 1.4142…, and on x > 1.4142… (the real roots of x^2 - 2; C may differ on each)."
-- (ADR 0077 B2, rule 14: digits before "…" truncated, not rounded; the root is −0.75487…: was "-0.7549…")
#guard (r "1/(x^5+x+1)").holds = "Holds on x < -0.7548… and on x > -0.7548… (a root of x^5 + x + 1; C may differ on each)."
-- conditions that always hold are left out (UT-1, C9), redundant ones too (C10)
#guard (r "1/(x^2+1)").holds = "Holds for every real x."
#guard (r "1/(1+exp(x))").holds = "Holds for every real x."
#guard (r "log(exp(x))").holds = "Holds for every real x."
#guard (r "1/(x^3+1)").holds = "Holds on x < -1 and on x > -1 (C may differ on each)."
#guard (r "1/(x*log(x))").holds = "Holds on 0 < x < 1 and on x > 1 (C may differ on each)."
#guard !((r "1/(x^2+1)").notes.contains Explain.pieces)
-- half-lines from logarithms of linear arguments
#guard (r "log(x)/x").holds = "Holds on x > 0."
#guard (r "log(1-x)").holds = "Holds on x < 1."
#guard (r "log(x+1)*x").holds = "Holds on x > -1."
-- the pieces note exactly when there are separate intervals
#guard has (r "1/(x^2-1)").holds "C may differ on each"
#guard has (r "1/(x*log(x))").holds "C may differ on each"
#guard !(has (r "log(x)/x").holds "C may differ")
#guard !(has (r "log(1-x)").holds "C may differ")
-- everywhere: said so (UT-1, A4), and no pieces note
#guard (r "x*exp(x)").holds = "Holds for every real x."
#guard !((r "x*exp(x)").notes.contains Explain.pieces)
-- the text shows it after the answer
-- (ADR 0077 B2, rule 14: template 1; was "Holds on x < −1, on −1 < x < 1, and on x > 1 (C may differ on each).")
-- (rule 14, the final claim (2026-12-24): the main route's theorem is about log u, so a shown log|u| is proved by ADR
-- 0078's checker, whose set is "each interval where the integrand and the formula shown are both defined"; the explicit
-- intervals need a proof that both are defined on each (an interval version of condLine; brought to the lead))
#guard has (r "1/(x^2-1)").toText "+ C\n\n  Proved in Lean, exactly as shown, on each interval where the integrand and the formula shown are"
-- readings: main, also, with conditions; in details and JSON
-- (rule 14: ADR 0078's checker's reading first, the route's readings after it)
#guard ((r "1/x").also.map (·.reading)).contains "interval" && ((r "1/x").also.map (·.reading)).contains "definite"
#guard ((r "1/x").also.find? (·.reading == "interval")).map (·.cond) == some "x ≠ 0; the formula is defined at every point of such an interval"
#guard has (r "1/x").toDetails "also proved"
#guard has ((r "1/x").toJson.compress) "\"applies\":true"
-- (ADR 0077 B2, rule 14: the claim's first line; was "Holds on x < 0 and on x > 0 (C may differ on each).")
-- (rule 14, the final claim (2026-12-24): the main route's theorem is about log u, so a shown log|u| is proved by ADR
-- 0078's checker, whose set is "each interval where the integrand and the formula shown are both defined"; the explicit
-- intervals need a proof that both are defined on each (an interval version of condLine; brought to the lead))
#guard has ((r "1/x").toJson.compress) "\"holds\":\"Proved in Lean, exactly as shown, on each interval where the integrand and the formula shown are both defined; C may differ on each (see --details).\""
#guard ((r "exp(x^2)").also.map (·.reading)) = ["interval", "germ"]
-- negative control: a refused input claims no interval or definite reading
#guard (r "1/(x-x)").also = []
-- (ADR 0078's final claim, rule 14: `sqrt(x)` is now answered and proved as printed; the refused control is `1/(x-x)`)
#guard (r "sqrt(x)").verdict = "integral"

end Risch.Tool.TestU2
