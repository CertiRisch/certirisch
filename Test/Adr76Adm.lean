import Risch.Analytic.QI.Adm

/-!
# ADR 0076 option (a) tests: `AdmQ` (QI-D8) and Q4's wording rule

**QI-D8's sanity guards** (the signed draft `notes/research/analytic-model/adr68/qi/s1/QIAdm.lean`): the failing
classes and their honest neighbours.

**Q4's wording rule** (the lead, 2026-12-22), as the test helper `claimQ` (Q4's tool route must implement it):
- `notElementary`: the interval form (QI-NE, `runQ_notElementary_on`) only when `AdmQ` holds, otherwise only QI-NEg's
  germ form;
- `integral`: the interval reading (QI-RE, whose conditions `runQ_real_nonvacuous` shows can be met) only when `AdmQ`
  holds, otherwise only what QI-I proves.

Each of the six S1 integral entries that fail `AdmQ` (ADR 0076 §7) runs to `integral` and gets the weaker wording;
controls: admissible entries of both kinds get the interval wording, and a non-admissible `notElementary` input
(sin(x·log x)) gets the germ wording.
-/

set_option autoImplicit false

namespace Risch.Analytic.QI.AdmTests

open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.QI

/-! ## QI-D8: sanity -/

#guard !AdmQ (.cos (.log (.add (.mul (.rat 3) .x) (.rat 6))))        -- cos(log(3x+6)): value log 6
#guard !AdmQ (.sin (.log .x))                                        -- sin(log x): singular at 0
#guard !AdmQ (.sin (.mul .x (.log .x)))                              -- sin(x log x)
#guard !AdmQ (.sin (.exp (.add (.mul (.rat 3) .x) (.rat (-1)))))     -- sin(e^{3x−1}): value e⁻¹
#guard !AdmQ (.sin (.sin (.add .x (.rat 1))))                        -- sin(sin(x+1)): value sin 1
#guard !AdmQ (.sin (.tan .x))                                        -- tan: not decided (sufficient test only)
#guard AdmQ (.sin (.add .x (.rat 1)))                                -- sin(x+1): value 1
#guard AdmQ (.mul (.exp .x) (.sin (.exp .x)))                        -- eˣ·sin(eˣ)
#guard AdmQ (.sec (.add (.exp .x) (.rat (-1))))                      -- sec(eˣ − 1)
#guard AdmQ (.sin (.sin .x))                                         -- sin(sin x)
#guard AdmQ (.mul (.log (.sin .x)) (.exp (.sin .x)))                 -- log(sin x)·e^{sin x}: logs are real
#guard AdmQ (.inv (.add (.rat 5) (.mul (.rat 3) (.cos .x))))         -- 1/(5+3cos x)
#guard AdmQ (.mul (.exp .x) (.sin (.zpow .x 2)))                     -- eˣ·sin(x²)
#guard AdmQ (.sin (.mul .x (.inv (.rat 2))))                         -- sin(x/2)
#guard !AdmQ (.sin (.inv (.add .x (.rat 1))))                        -- sin(1/(x+1)): singular at −1
#guard !AdmQ (.sin (.inv (.rat 0)))                                  -- 0⁻¹ refused

/-! ## Q4's wording rule -/

/-- Which statement backs an answer's wording. -/
inductive Claim
  | intervalNE | germNE | intervalInt | germInt | other
  deriving DecidableEq, Repr

/-- **Q4's wording rule** (test helper; the lead, 2026-12-22). -/
def claimQ (e : DExpr) : QResult KI → Claim
  | .ran _ _ _ _ .notElementary => if AdmQ e then .intervalNE else .germNE
  | .ran _ _ _ _ (.integral ..) => if AdmQ e then .intervalInt else .germInt
  | _ => .other

def none' : ExprK KI → RebaseW KI := fun _ => ⟨[], []⟩
def claim (e : DExpr) : Claim := claimQ e (runQ PE ιI none' e)

def X : DExpr := .x
def sub (a b : DExpr) : DExpr := .add a (.neg b)
def div (a b : DExpr) : DExpr := .mul a (.inv b)

/-- `4.7.5:209` cos(log(3x + 6)). -/
def e209 : DExpr := .cos (.log (.add (.mul (.rat 3) X) (.rat 6)))
/-- `4.7.7:69` 1/(x(sin(log x) + 1)). -/
def e69 : DExpr := .inv (.mul X (.add (.sin (.log X)) (.rat 1)))
/-- `4.7.7:1668` sin(log x)²·cos(log x)²/x. -/
def e1668 : DExpr := div (.mul (.zpow (.sin (.log X)) 2) (.zpow (.cos (.log X)) 2)) X
/-- `4.7.7:1767` −x¹⁰(5x⁴ log x + x⁴)·sin(x⁵ log x) + 10x⁹·cos(x⁵ log x). -/
def e1767 : DExpr :=
  .add (.mul (.mul (.neg (.zpow X 10)) (.add (.mul (.mul (.rat 5) (.zpow X 4)) (.log X)) (.zpow X 4)))
      (.sin (.mul (.zpow X 5) (.log X))))
    (.mul (.mul (.rat 10) (.zpow X 9)) (.cos (.mul (.zpow X 5) (.log X))))
/-- `3.5:282` sin(log x)²/x. -/
def e282 : DExpr := div (.zpow (.sin (.log X)) 2) X
/-- `3.5:531` log x·sin(x log x) + sin(x log x). -/
def e531 : DExpr := .add (.mul (.log X) (.sin (.mul X (.log X)))) (.sin (.mul X (.log X)))

-- the six failing integral entries: inadmissible, answered `integral`, the weaker wording
#guard !AdmQ e209 && !AdmQ e69 && !AdmQ e1668 && !AdmQ e1767 && !AdmQ e282 && !AdmQ e531
#guard claim e209 = .germInt
#guard claim e69 = .germInt
#guard claim e1668 = .germInt
#guard claim e1767 = .germInt
#guard claim e282 = .germInt
#guard claim e531 = .germInt

-- controls: admissible `integral` (`4.7.6:118` x·eˣ·sin x) and `notElementary` (eˣ·sin(x²)) get the interval wording
#guard claim (.mul (.mul X (.exp X)) (.sin X)) = .intervalInt
#guard claim (.mul (.exp X) (.sin (.zpow X 2))) = .intervalNE
-- control: an inadmissible `notElementary` input, sin(x·log x), gets the germ wording
#guard claim (.sin (.mul X (.log X))) = .germNE

end Risch.Analytic.QI.AdmTests
