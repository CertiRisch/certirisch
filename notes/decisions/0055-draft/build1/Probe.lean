import Risch.TB.Interface

/-! TB-S7 probe: a checked certificate with a descent whose ledger has an unused entry about a
symbol (`logK 0 1 σ₀`). `repOfC` accepts it; `LedgerDefined` would need `σ₀ = ι b₀`. -/

namespace Risch.TB.ProbeS7
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
def e₀ : ExprK K0 := .exp .x
def cf := cfFQ repT 0 (nEL e₀)
abbrev K1 := FQ (0 + nEL e₀)
def σ0 : K1 := cf.σ.getD 0 0
def cert : RepCertC K0 K1 :=
  { visit := [(0, .plain), (1, .genE 1 [] 0 [])]
    ledger := [.logK 0 1 σ0]
    descent := some ⟨1, TowerK.base.snoc (.exp (LvlK.x 0)), LvlK.t 0⟩ }

def report : String :=
  match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) cert with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} ledger={o.ledger.length} J={cf.J} hasW={cert.hasW}"

#eval report
#eval (nEL e₀, e₀.subterms.length)
#eval decide (σ0 = 0)

/-- The `exp(0)` variant: `Defined` holds at once (`0 ∈ A`); the walk rewrites `exp 0` (`rwE`, no
generator), the descent is the base tower, and the ledger's one entry (`nEL = 1`) is about `σ₀`. -/
def e₁ : ExprK K0 := .exp (.cst 0)
def cf₁ := cfFQ repT 0 (nEL e₁)
def cert₁ : RepCertC K0 (FQ (0 + nEL e₁)) :=
  { visit := [(0, .plain), (1, .rwE [] [])]
    ledger := [.logK 0 1 (cf₁.σ.getD 0 0)]
    descent := some ⟨0, TowerK.base, 1⟩ }
def report₁ : String :=
  match repOfC cf₁.ι cf₁.J cf₁.σ (e₁.mapC cf₁.ι) cert₁ with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} ledger={o.ledger.length} J={cf₁.J} hasW={cert₁.hasW}"
#eval report₁

/-- Symbol-free but negative: `exp(0)`, ledger `[logK 0 1 (−1)]` (unused), descent `(0, base, 1)`. -/
def cert₂ : RepCertC K0 (FQ (0 + nEL e₁)) :=
  { visit := [(0, .plain), (1, .rwE [] [])]
    ledger := [.logK 0 1 (-1)]
    descent := some ⟨0, TowerK.base, 1⟩ }
def report₂ : String :=
  match repOfC cf₁.ι cf₁.J cf₁.σ (e₁.mapC cf₁.ι) cert₂ with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} ledger={o.ledger.length}"
#eval report₂
end Risch.TB.ProbeS7
