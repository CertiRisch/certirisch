import Risch.GK.Defs
import Risch.GK.C6c.Tail
import Risch.GK.C6c.RatK
import Risch.GK.C6c.MixedK
import Risch.GK.C6c5.BaseSearchK
import Risch.GK.C6c5.RBK1

/-!
# ADR 0065 stage 1, D-K2 (signed off; amendment B): the generic run's body

Signed off by the lead (2026-12-22, ADR 0065 §28.54).

D-K2 (signed slot, `~/scratch/adr65/s1/Draft.v1.lean`): "`integrateMCcK` — body at the build: `integrateMCc`'s, with
each stage replaced by its port". The ℚ run is three signed bodies (C6c-7-D1 `integrateMCc`, C6c-2-D8a `genusMC`,
C6c-2-D9 `integrateMC0`, C6c-5-D5 `integrateMC1`; D1 and D5 removed in ADR 0065 §28.59); each is copied here with its stages replaced by their ports over
`K`:

| ℚ stage | port over `K` (on `adr65-gk6`) |
|---|---|
| `C4.resZeroC`, `C4.resRatC` | `Risch.GK.C4.resZeroC`, `Risch.GK.C4.resRatC` |
| `remC`, `residueFreeC` (C6c-1) | `Risch.GK.C6c.remC`, `Risch.GK.C6c.residueFreeC` |
| `ratBranchC0` (C6c-2-D7e) | `ratBranchC0K` (decision 1: per `coordQ` coordinate) |
| `rbBranchC0` (C6c-2-D7d) | `rbBranchC0K` (decisions 5–7) |
| `D5.ratBranchC1` (C6c-5) | `ratBranchC1Ks` (`ratBranchC1K` at `baseSearchK`'s base point; item 17's `useFallbackK`) |
| `D5.rbBranchC1` (C6c-5-D4b) | `rbBranchC1K` |
| `genusMC`, `integrateMC0`, `D5.integrateMC1`, `integrateMCc` (the last two removed in ADR 0065 §28.59) | `genusMCK`, `integrateMC0K`, `integrateMC1K`, `integrateMCcK` (below) |

`R2.absIrrDecide`, `AC.checkAccept`, `C5c.genusC`, `Curve.Valid` are generic already and are used unchanged. The three
services (decision 3) are not named here: the stages read them as `Risch.GK.C4.Fk K = ClassCBase.fs`,
`Sk K = (Fk K).toIrrCert`, `FDk = factorSystemNF`. The genus-≥1 dispatch is ℚ's, with decision 6's rule ("linear"
means linear over `K`): zero residues ↦ C4b, every residue in `K` ↦ the rational branch, otherwise the root-block
branch. Group 4's `logBranchC0K`/`logBranchC1K` are exactly the inner dispatches (`integrateMC0K_logBranch`,
`integrateMC1K_logBranch` in `SK1.lean`, by `rfl`).
-/

set_option autoImplicit false
set_option linter.unusedVariables false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgCK Risch.GK.GCInt

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

omit [PresComplete K] in
/-- **D-K2a `genusMCK`** (C6c-2-D8a over `K`). The genus of the accepted `δ` (`0` when the curve is not accepted). -/
def genusMCK (inp : AlgInputK K) : ℕ :=
  match R2.absIrrDecide inp.C with
  | .accept _ _ _ _ δ => C5c.genusC δ
  | _ => 0

omit [PresComplete K] in
/-- **D-K2b `integrateMC0K`** (C6c-2-D9 over `K`): the genus-0 run. Accepted (`absIrrDecide`), valid curve,
`den ≠ 0`, genus `0`: zero residues ↦ C4b (`residueFreeC`), every residue in `K` ↦ `ratBranchC0K`, otherwise
`rbBranchC0K`. Anything else (not accepted, or genus `> 0`) ↦ `refused .outOfScope`. -/
def integrateMC0K (inp : AlgInputK K) : AlgResult2K K inp :=
  if inp.C.Valid = false then .refused .invalidCurve else
  if inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if AC.checkAccept inp.C B mc Bi mci δ && C5c.genusC δ == 0 then
      if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
      else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC0K inp B mc Bi δ
      else rbBranchC0K inp B mc Bi δ
    else .refused .outOfScope
  | _ => .refused .outOfScope

/-- **D-K2c `integrateMC1K`** (C6c-5-D5 over `K`): the run at genus ≥ 1. Valid curve, `den ≠ 0`, accepted and checked
(dependent: the proof goes down to `xASearchK`, `rbFactorC1K`), genus `≠ 0`: zero residues ↦ C4b, every residue in
`K` ↦ `ratBranchC1Ks`, otherwise `rbBranchC1K`; anything else refused. -/
def integrateMC1K (inp : AlgInputK K) : AlgResult2K K inp :=
  if hv : inp.C.Valid = false then .refused .invalidCurve else
  if hd : inp.den = 0 then .refused .zeroDenominator else
  match R2.absIrrDecide inp.C with
  | .accept B mc Bi mci δ =>
    if hA : AC.checkAccept inp.C B mc Bi mci δ = true then
      if hn : 2 ≤ inp.C.n then
        if hl : inp.C.low.length = inp.C.n then
          if C5c.genusC δ != 0 then
            if Risch.GK.C4.resZeroC inp.C B mc (remC inp B mc) then residueFreeC inp B mc δ
            else if Risch.GK.C4.resRatC inp.C B mc (remC inp B mc) then ratBranchC1Ks inp B mc Bi mci δ hA hn hl
            else rbBranchC1K inp B mc Bi mci δ hA hn hl hd
          else .refused .outOfScope
        else .refused .outOfScope
      else .refused .outOfScope
    else .refused .outOfScope
  | _ => .refused .outOfScope

end Risch.GK.C6c

namespace Risch.AlgCK

open CompPoly Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.GCInt

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ClassCBase K₀] [PresComplete K₀]

/-- **D-K2 (body at the build: `integrateMCc`'s (removed in ADR 0065 §28.59), with each stage replaced by its port; amendment B: the instance
argument `[PresComplete K₀]`, which the genus ≥ 1 base-point search `xASearchK` needs).** `integrateMC0K` at genus
`0`, `integrateMC1K` at genus `≥ 1`. `genusMCK` is `0` on curves `absIrrDecide` does not accept, so those go to
`integrateMC0K`, which refuses them. -/
def integrateMCcK (inp : AlgInputK K₀) : AlgResult2K K₀ inp :=
  if Risch.GK.C6c.genusMCK inp = 0 then Risch.GK.C6c.integrateMC0K inp else Risch.GK.C6c.integrateMC1K inp

/-- **D-K3. The ℚ run through the generic one** (route R). (Amendment B, lead 2026-12-22: no class binder; the
library instances `ClassCBase ℚ` and `presComplete_Q`.) -/
def integrateMCcQ (inp : AlgInput) : AlgResult2 inp := ofK (integrateMCcK (toK inp))

end Risch.AlgCK
