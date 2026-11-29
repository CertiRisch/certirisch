import Risch.TB.Interface
/-! Machine check (ADR 0055 stage 2b, option (A)): `inv(exp(½·log(x²)) − x)` over `FQ 0`. Off `sfIn`;
the split pushes a witness generator, after which the argument of `inv` is formally `0`, while at
real `r < 0` its actual value is `|x| − x = −2x ≠ 0`. -/
namespace Risch.TB.Probe8
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
def y : E := .exp (.mul (q (1/2)) (.log (.zpow .x 2)))
def e₀ : E := .inv (.add y (.neg .x))
def e₁ : E := .inv (.add .x (.neg .x))
def res (e : E) : String := match buildFQ repT 0 e with
  | .ok _ => "ok" | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"
#eval (sfIn e₀, res e₀, sfIn e₁, res e₁)
def bad : E := .log (.add .x (.exp .x))
def e₂ : E := .add (.inv (.add y (.neg y))) bad
def e₃ : E := .inv (.add y (.neg y))
def e₄ : E := .add bad (.inv (.add y (.neg y)))
def e₅ : E := .add (.inv (.add .x (.neg .x))) bad
def gw (e : E) : Bool := (traceC (cfFQ repT 0 (nEL e)) e).anns.any fun pa => match pa.2 with | .genW .. => true | _ => false
#eval [e₂, e₃, e₄, e₅].map fun e => (sfIn e, res e, gw e)
end Risch.TB.Probe8
