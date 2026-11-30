import Risch.TB.Interface
/-! Machine check (ADR 0055 stage 2b): before any witness generator, can a ledger entry's constant
involve an earlier symbol? Input `x · log(1 + exp 2)`: the exp entry `σ₀ = E(2)`, then the log of
the constant `1 + σ₀`. -/
namespace Risch.TB.Probe7
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
def e₀ : E := .mul .x (.log (.add (q 1) (.exp (q 2))))
def e₁ : E := .inv (.add (.log (.add (q 1) (.exp (q 2)))) (.neg .x))
def info (e : E) : String := match buildFQ repT 0 e with
  | .ok c =>
    let cf := cfFQ repT 0 (nEL e)
    let s0 := cf.σ.getD 0 0
    let gw := c.visit.any fun pa => match pa.2 with | .genW .. => true | _ => false
    s!"ok sfIn={sfIn e} genW={gw} " ++ toString (c.ledger.map fun en => match en with
      | .logK i cc b ab => s!"logK {i} c=1:{decide (cc = 1)} b=1+σ0:{decide (b = 1 + s0)} b=(1+σ0)^2:{decide (b = (1 + s0)^2)} abs={ab}"
      | .expK i a => s!"expK {i} a=2:{decide (a = 2)}")
  | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"
#eval info e₀
#eval info e₁
end Risch.TB.Probe7
