import Risch.TB.NL.NonVac
import Risch.TB.NL.Complete
import Risch.FF.Canon

/-!
# ADR 0063 step 3: the non-vacuity instance's run half, by evaluation

`logLog_inTransClass` (`Risch/TB/NL/NonVac.lean`) proves `log(log x)` in `InTransClass` and outside
`sfIn`. Its run half, `NoLedgerRun (cfFQ repCanon 0 (nEL logLog)) logLog`, follows from the checked
`noLedgerB` by S2-S5b (`noLedgerB_spec`). The check is evaluated here (`#guard`), not proved in the
kernel: `decide +kernel` cannot reduce `FQ` arithmetic (`notes/mathlib-feedback.md`). Controls:
`log(2x) + log(x + log x)` (probe B2, a ledger) fails the check; `x` passes it.
-/

open Risch Risch.S2 Risch.TB Risch.M2I Risch.FF Risch.TB.NL

#guard noLedgerB (cfFQ repCanon 0 (nEL logLog)) logLog = true
#guard sfIn logLog = false

-- negative control: probe B2 keeps a ledger entry (`log 2`)
def probeB2 : ExprK (FQ 0) :=
  .add (.log (.mul (.cst 2) .x)) (.log (.add .x (.log .x)))
#guard noLedgerB (cfFQ repCanon 0 (nEL probeB2)) probeB2 = false

-- honest control: `x`
#guard noLedgerB (cfFQ repCanon 0 (nEL (ExprK.x : ExprK (FQ 0)))) (ExprK.x : ExprK (FQ 0)) = true

/-- The instance's run half, from the evaluated check. -/
example (h : noLedgerB (cfFQ repCanon 0 (nEL logLog)) logLog = true) :
    NoLedgerRun (cfFQ repCanon 0 (nEL logLog)) logLog :=
  noLedgerB_spec repCanon 0 logLog h
