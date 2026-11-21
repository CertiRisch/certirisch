import Risch.Super.EvenPart

/-! # ADR 0019 amendment F (draft): tests

Super's `integral` answers carry a complete certificate (`fullCert`) whose `y⁰` component `a₀`
is integrated by ADR 0011 amendment A's `baseInt` (amendment A's pattern). Here: Rubi
1.3.2:1691 (`a₀ = 0`, the empty certificate; the `y^k` coefficients, `k ≥ 1`, are the signed-off
ones), `x + Rubi 1691` (`a₀ = x`: `x²/2`), `1/x + Rubi 1691` (`log x`), the constructed control
`D(y/x) + x` (`h₁ = 1/x`), and no complete certificate on `notElementary` (Rubi 1.1.2.2:1182)
or refused answers.

Inputs are copied from `Test/SupPath.lean` (the computed certificates).
-/

namespace Risch.Super.Adr19FTests

open Risch Risch.G0 Risch.Super Risch.Hyp.EvenPart

local notation "X" => Lvl.x 0

/-! ## Super -/

def inpOf (n : ℕ) (T : Lvl 0) (s : XYExpr) : SupInput := ⟨n, T, s, ((toS n T s).getD [])⟩
def kind {inp : SupInput} : SupResult inp → String
  | .integral .. => "integral"
  | .notElementary _ k _ => s!"notElementary {k}"
  | .refused _ => "refused"

-- Rubi 1.3.2:1691  (3 + x)/(x**2 + 6*x)**(1/3) (`Test/SupPath.lean`).
def T1691 : Lvl 0 := (1 : Lvl 0) * X ^ 2 + (6 : Lvl 0) * X ^ 1
def s1691 : XYExpr := (.mul (.mul (.add (.rat (3 : ℚ)) (.pow .x 1)) (.inv (.add (.mul (.rat (6 : ℚ)) (.pow .x 1)) (.pow .x 2)))) (.pow .y 2))
def c1691 : SupCert := ⟨((-1/9 : Lvl 0)), ((1/18 : Lvl 0) * X ^ 1 + (1/6 : Lvl 0)), [⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol ((3/4 : Lvl 0))⟩]⟩
def run1691 (s : XYExpr) := rischSup (fun _ => some c1691) (inpOf 3 T1691 s)
def ssh (s : XYExpr) : Option (Lvl 0 × ℕ × ℕ × List (ℕ × Lvl 0)) :=
  (run1691 s).fullCert.map fun f => (f.base.v, f.base.logs.length, f.base.roots.length, f.coeffs)

#guard kind (run1691 s1691) == "integral"
#guard ssh s1691 == some (0, 0, 0, [(1, 0), (2, 3/4)])
#guard kind (run1691 (.add s1691 (.pow .x 1))) == "integral"
#guard (inpOf 3 T1691 (.add s1691 (.pow .x 1))).a.getD 0 0 == X
#guard ssh (.add s1691 (.pow .x 1)) == some (X ^ 2 / 2, 0, 0, [(1, 0), (2, 3/4)])
#guard kind (run1691 (.add s1691 (.inv (.pow .x 1)))) == "integral"
#guard ssh (.add s1691 (.inv (.pow .x 1))) == some (0, 1, 0, [(1, 0), (2, 3/4)])
-- `D(y/x) + x` on `y³ = x² + 1` (constructed; certificate from `scripts/sup_frontend.py`): a
-- Hermite part `h₁ = 1/x` (no corpus `integral` has `h_k ≠ 0`; mutation S2) and `a₀ = x`.
def TN3 : Lvl 0 := (1 : Lvl 0) * X ^ 2 + (1 : Lvl 0)
def sH : XYExpr := (.add ((.pow .x 1)) (.mul (.mul (.add (.rat (-1 : ℚ)) (.mul (.rat (-1/3 : ℚ)) (.pow .x 2))) (.inv (.add (.pow .x 2) (.pow .x 4)))) (.y)))
def cH : SupCert := ⟨((1 : Lvl 0)), ((-1/2 : Lvl 0) * X ^ 1), [⟨(((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1)), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩]⟩
def runH := rischSup (fun _ => some cH) (inpOf 3 TN3 sH)
#guard kind runH == "integral"
#guard (runH.fullCert.map fun f => (f.base.v, f.base.logs.length, f.base.roots.length, f.coeffs)) ==
    some (X ^ 2 / 2, 0, 0, [(1, X⁻¹), (2, 0)])
-- refused (no certificate): none.
#guard kind (rischSup (fun _ => none) (inpOf 3 T1691 s1691)) == "refused"
#guard (rischSup (fun _ => none) (inpOf 3 T1691 s1691)).fullCert.isNone

-- Rubi 1.1.2.2:1182  1/(3*x**2 + 2)**(1/4): notElementary 3 (`Test/SupPath.lean`); none.
def T1182 : Lvl 0 := (3 : Lvl 0) * X ^ 2 + (2 : Lvl 0)
def s1182 : XYExpr := (.mul (.mul (.rat (1/3 : ℚ)) (.inv (.add (.rat (2/3 : ℚ)) (.pow .x 2)))) (.pow .y 3))
def c1182 : SupCert := ⟨((1/2 : Lvl 0)), ((-1/4 : Lvl 0) * X ^ 1), [⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .sol (0 : Lvl 0)⟩, ⟨(0 : Lvl 0), .incons [(1 : ℚ)]⟩]⟩
def run1182 := rischSup (fun _ => some c1182) (inpOf 4 T1182 s1182)
#guard kind run1182 == "notElementary 3"
#guard run1182.fullCert.isNone

end Risch.Super.Adr19FTests
