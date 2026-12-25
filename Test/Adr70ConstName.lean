import Tool.Run

/-!
# The integration constant never clashes with a symbol of the input (the lead, 2026-12-21)

`C`, unless the input uses `C` (as the variable, a parameter or any symbol); then the first of `C₁`, `C₂`, … whose
Unicode and ASCII spellings (`C₁`, `C1`) are both absent. In the answer and in every note that mentions it, in the
Unicode text, the ASCII text and the JSON. **Controls:** an input without `C` is unchanged; a name that only contains
the letter (`Cx`) is not a clash.
-/

open Risch.Tool

namespace Risch.Tool.TestConstName

def has (hay needle : String) : Bool := (hay.splitOn needle).length ≥ 2

-- the naming rule
#guard constName "x*exp(x)" == "C"
#guard constName "C" == "C₁" && constName "C*x" == "C₁" && constName "x + C" == "C₁"
#guard constName "C1*C" == "C₂" && constName "C₁*C" == "C₂" && constName "C*C1*C2" == "C₃"
#guard constName "Cx*x" == "C"

-- ∫ C dC and ∫ C·x dx: the answer, the note, ASCII and JSON
-- (rule 14, 2026-12-24: the one display rule; was "(1/2)·C² + C₁")
#guard (let t := (run "C dC").toText; has t "(1/2)C² + C₁" && !has t "C² + C\n")
#guard has ((run "C dC").toText .ascii) "+ C1"
#guard ((run "C dC").toResult.headline.rhs).endsWith "+ C₁"
-- (rule 14, the lead's decision for Preview.4: checkA does not prove C·x's formula, so no claim; was "C₁ may differ" in
-- the parametric route's sentence)
#guard (let t := (run "C*x").toText; has t "+ C₁" && has t "This formula is not proved. It was checked numerically at sample points." && !has t "(C may differ")
-- (ADR 0077 B2, rule 14: the claim's line; was "Holds …")
#guard (run "C*x").toResult.holds == some "This formula is not proved. It was checked numerically at sample points."

-- control: no C in the input, unchanged
#guard (let t := (run "x*exp(x)").toText; has t "(x − 1)·exp(x) + C\n" && !has t "C₁")

end Risch.Tool.TestConstName
