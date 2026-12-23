import Tool.Coverage
import Risch.C7b.Bridge
import Risch.Build.EndToEnd
import Risch.Trig.Run3
import Risch.S2b.CanonRun
import Risch.AlgC.M1.RunNEMain
import Risch.AlgC.M2.RB.Run2Total
import Risch.AlgC.M3.CompleteM3
import Risch.AlgC.M4.P8.CompleteM4
import Risch.GC.C6c7.Main
import Risch.Loc.Real
import Risch.Trig.T0
import Risch.Analytic.QI.Route
import Risch.Analytic.QI.Adm
import Risch.GC.C6c7.Main

/-!
# ADR 0070 U2r: every theorem `coverage.json` names exists

The manifest's classes cite their covering theorems by full name (shown by `:about`). Each must be a declaration of
the library. **Negative control:** a forged name (a real one with a prime added) is not found.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let names := Risch.Tool.Coverage.manifest.classes.flatMap (·.library.theorems)
  if names.length < 7 then throwError "expected at least 7 theorem names, found {names.length}"
  for n in names do
    unless env.contains n.toName do throwError "coverage.json names {n}, which is not a declaration"
  if env.contains "Risch.AlgC.M3.completeOn_M3'".toName then
    throwError "negative control: a forged name was found"
  logInfo m!"{names.length} theorem names checked; the forged name is absent (control)"
