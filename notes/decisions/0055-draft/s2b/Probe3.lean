import Risch.TB.Builder
/-! Machine check (ADR 0055 stage 2b): which of the gap examples are in `sfIn`. -/
namespace Risch.TB.Probe3
open Risch Risch.TB Risch.M2I
abbrev E := ExprK ℚ
def q (r : ℚ) : E := .cst r
def X : E := .x
-- gap 1, example 1: exp(½·log a), a = ((x − 1)eˣ + 1)²
def g1 : E := .exp (.mul (q (1/2)) (.log (.zpow (.add (.mul (.add X (q (-1))) (.exp X)) (q 1)) 2)))
-- gap 1, example 2: exp(½·log a), a = ((eˣ − 1)/x)²
def g2 : E := .exp (.mul (q (1/2)) (.log (.zpow (.mul (.add (.exp X) (q (-1))) (.inv X)) 2)))
-- gap 2's example: exp(½·log A₁) + exp(½·log A₂), A₁ = (x(x+1))², A₂ = (x(x+2))²
def A (c : ℚ) : E := .zpow (.mul X (.add X (q c))) 2
def g3 : E := .add (.exp (.mul (q (1/2)) (.log (A 1)))) (.exp (.mul (q (1/2)) (.log (A 2))))
#eval (sfIn g1, sfIn g2, sfIn g3)
end Risch.TB.Probe3
