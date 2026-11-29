import Risch.TB.Interface
/-! Machine check (ADR 0055 stage 2b, argument (ii)): a candidate in-class `sfIn` input on which the
builder refuses `outOfScope "repeat"` at a re-basing. `γ` is `FQ 1`'s variable 1 (transcendental). -/
namespace Risch.TB.Probe4
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF
instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x
abbrev K0 := FQ 1
abbrev E := ExprK K0
def γ : K0 := FQ.fvar 1 ⟨1, by decide⟩
def q (r : ℚ) : E := .cst (r : K0)
-- L = log(e·x²); p' = exp(L + γ); p'' = exp(γ/2); p''' = exp(½·L)
def L : E := .log (.mul (.exp (q 1)) (.zpow .x 2))
def p₁ : E := .exp (.add L (.cst γ))
def p₂ : E := .exp (.cst (γ / 2))
def p₃ : E := .exp (.mul (q (1/2)) L)
def e₀ : E := .add (.add p₁ p₂) p₃
def res (e : E) : String := match buildFQ repT 1 e with
  | .ok _ => "ok" | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"
#eval sfIn e₀
#eval res e₀
#eval passesC (cfFQ repT 1 (nEL e₀)) e₀
end Risch.TB.Probe4
