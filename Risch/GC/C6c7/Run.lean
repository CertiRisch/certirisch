import Risch.GC.C6c.Defs
import Risch.GC.C6c5.Defs
import Risch.AlgC.M3.RunK1
import Risch.AlgC.M4.P8.RbBranchP
import Risch.GK.C6c7.Run

/-!
# ADR 0065 C6c-7 (part 1): the runs `integrateMCc` and `integrateMC` (signed text, draft v1)

Definitions and docstrings verbatim from the signed draft v1 (`~/scratch/adr65/c6c/d7/Draft.lean`, ADR 0065 §28.33):
* D1 `integrateMCc`: class C's own run, `integrateMC0` at genus `0`, `integrateMC1` otherwise (dispatch on `genusMC`).
* D2 `integrateMC`: milestone 3, then milestone 4, each taken only when it does not refuse, then the field-generic
  run at `ℚ`, `integrateMCcQ` (route R's switch, ADR 0065 §28.48 step 3; until the switch the last step was
  `integrateMCc`, §29.2 Q1).

The statements: `Risch/GC/C6c7/Core.lean` (S1–S5), `Main.lean` (T `completeOn_MC`, S6), `Genus0.lean` (S7, S8),
`InSC.lean` (H1 `inSCB`, S10). S9 `integral_of_genus0` is deferred (not built at C6c-7; ADR 0065 §28.33).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GC.C6c7

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M2 Risch.NumField Risch.GC.C6c
open scoped Differential Risch

/-! ## Definitions -/

/-- **C6c-7-D1. Class C's run** (§28.3): `integrateMC0` at genus `0` (C6c-1+2), `integrateMC1` at genus `≥ 1`
(C6c-5). `genusMC` is `0` on curves `absIrrDecide` does not accept, so those go to `integrateMC0`, which refuses them. -/
def integrateMCc (inp : AlgInput) : AlgResult2 inp :=
  if genusMC inp = 0 then integrateMC0 inp else Risch.GC.C6c.D5.integrateMC1 inp

/-- **C6c-7-D2. The class C run `integrateMC`** (§5; §29.2 Q1; route R's switch, §28.48 step 3): milestone 3, then
milestone 4, each taken only when it does not refuse, then class C's field-generic run at `ℚ`, `integrateMCcQ`
(D-K3, `ofK ∘ integrateMCcK ∘ toK`). -/
def integrateMC (inp : AlgInput) : AlgResult2 inp :=
  match Risch.AlgC.M3.integrateM3 inp with
  | .refused _ =>
    match Risch.AlgC.M4.P8.integrateM4 inp with
    | .refused _ => Risch.AlgCK.integrateMCcQ inp
    | r => r
  | r => r

end Risch.GC.C6c7
