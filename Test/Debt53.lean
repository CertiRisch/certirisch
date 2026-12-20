import Risch.Build.Integrate

/-!
# Known debt 53: `∫ log(x)/xⁿ` no longer grows fourfold per unit of `n`

`Risch.Run.stepsWit` (P9's divide/SPDE loop, under P11b's limited integration) passed each level's
coefficients on as closures over the previous level's, which compiled code re-evaluated at every
call: the CLI's time grew about fourfold per unit of `n` (`n = 8`: 63.1 s; `n = 9, 10`: over
150 s). `@[csimp]` lemmas now run copies that store each level's coefficients in arrays
(`stepsWit_eq_stepsWitM`, `Risch.P11b.stepsWitB_eq_stepsWitBM`, through `Risch.Run.arrFn`), equal
by proof, so the definitions and proofs are unchanged.

The guard below runs `n = 10` (0.16 s in the compiled CLI; this file takes about 2 s). The control,
recorded in known debt 53's closing note: with the two `@[csimp]` attributes removed, this file
does not finish within `run_tests.py`'s 300 s default limit.
-/

open Risch.Build

namespace Risch.Debt53Test

/-- `log(x) · x⁻¹⁰`. -/
def e10 : Expr := .mul (.log .x) (.zpow .x (-10))

#guard match integrateExpr e10 with
  | .ran _ _ _ (.integral _ _) => true
  | _ => false

end Risch.Debt53Test
