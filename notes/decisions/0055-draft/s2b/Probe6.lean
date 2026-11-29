import Risch.TB.Interface
/-! Machine check (ADR 0055 stage 2b): `inv(exp(½·log(x²)) − x)` over `FQ 0`. After the split the
formal value of `exp(½·log(x²))` is `x`; at real `r < 0` the actual value is `|x| = −x`. -/
namespace Risch.TB.Probe6
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
def y : E := .exp (.mul (q (1/2)) (.log (.zpow .x 2)))
def e₀ : E := .inv (.add y (.neg .x))
def res (e : E) : String := match buildFQ repT 0 e with
  | .ok _ => "ok" | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"
def W : E := .mul y (.inv .x)
def A1 : E := .log (.mul y (.mul (q (-1)) (.inv .x)))
def e₁ : E := .inv (.add W (.neg (.exp A1)))
#eval (sfIn e₁, res e₁)
end Risch.TB.Probe6
namespace Risch.TB.Probe6
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
def ledgerS (e : E) : String := match buildFQ repT 0 e with
  | .ok c =>
    let cf := cfFQ repT 0 (nEL e)
    toString (c.ledger.map fun en => match en with
      | .logK i cc b ab => s!"logK {i} c1={decide (cc = 1)} b1={decide (b = 1)} abs={ab}"
      | .expK i a => s!"expK {i} a=σ0/2:{decide (a = cf.σ.getD 0 0 / 2)}")
  | .error _ => "-"
#eval ledgerS e₁

end Risch.TB.Probe6

