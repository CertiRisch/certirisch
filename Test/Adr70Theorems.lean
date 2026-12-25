import Tool.Theorems
import Risch.Display.AtomsSound
import Risch.Display.FloorLine
import Tool.CurvePoint
import Risch.Build.EndToEnd
import Risch.Analytic.Cross
import Risch.Analytic.Coverage
import Risch.Analytic.ComplexReal
import Risch.Analytic.RiobooCheckQ
import Risch.Analytic.FloorForm
import Risch.Analytic.RiobooTrigQ
import Risch.Analytic.TrigCross
import Risch.Trig.Run3
import Risch.S2b.IntegrateESound
import Risch.Analytic.Coverage2b
import Risch.Analytic.HypGerm6

/-!
# ADR 0070 U1: every theorem the tool names exists

The tool prints covering theorems by name (`Tool/Theorems.lean`). Each name must be a declaration of the library,
so the output never cites a theorem that is not there. **Negative control:** a forged name (a real one with a
prime added) is not found, so the check is not vacuous.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  for n in Risch.Tool.allTheoremNames do
    unless env.contains n.toName do throwError "the tool names {n}, which is not a declaration"
  if env.contains "Risch.Build.integrateExpr_sound'".toName then
    throwError "negative control: a forged name was found"
  logInfo m!"{Risch.Tool.allTheoremNames.length} theorem names checked; the forged name is absent (control)"
