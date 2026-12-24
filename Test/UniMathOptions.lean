import Tool.Display

/-!
# ADR 0077 B2: command-line options stay ASCII in Unicode output

The status sentences end in "(see --details)" and may advise "--time-limit 25"; `Display.uniMath`, which turns ASCII
minus signs into `−`, leaves a `--` followed by a letter alone. **Negative controls:** a minus sign elsewhere is still
converted (`x - 1`, `-2`, a double minus before a digit or a parenthesis).
-/

open Risch.Tool

#guard Display.uniMath "Proved in Lean (see --details)." == "Proved in Lean (see --details)."
#guard Display.uniMath "try --time-limit 25" == "try --time-limit 25"
#guard Display.uniMath "on x < -1" == "on x < −1"
#guard Display.uniMath "x - 1" == "x − 1"
#guard Display.uniMath "--2" == "−−2"
#guard Display.uniMath "--(x)" == "−−(x)"

-- a power of a root keeps its parentheses (the lead, 2026-12-24): `√x⁷` would read as `√(x⁷)`
#guard Display.uniMath "(2/7)*sqrt(x)^7" == "(2/7)·(√x)⁷"
#guard Display.uniMath "sqrt(x+1)^2" == "(√(x+1))²"
#guard Display.uniMath "cbrt(x)^2" == "(∛x)²"
-- controls: a root of a power, and a root with no power, are unchanged
#guard Display.uniMath "sqrt(x^7)" == "√(x⁷)"
#guard Display.uniMath "2*sqrt(x)" == "2·√x"
