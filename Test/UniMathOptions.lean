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
