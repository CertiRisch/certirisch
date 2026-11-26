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
    descent := some ⟨1, TowerK.base.snoc (.exp (LvlK.x 0)), LvlK.t 0, [.logK 0 1 0]⟩ }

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
    descent := some ⟨0, TowerK.base, 1, [.logK 0 1 0]⟩ }
def report₁ : String :=
  match repOfC cf₁.ι cf₁.J cf₁.σ (e₁.mapC cf₁.ι) cert₁ with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} ledger={o.ledger.length} J={cf₁.J} hasW={cert₁.hasW}"
#eval report₁

/-- Symbol-free but negative: `exp(0)`, ledger `[logK 0 1 (−1)]` (unused), descent `(0, base, 1)`. -/
def cert₂ : RepCertC K0 (FQ (0 + nEL e₁)) :=
  { visit := [(0, .plain), (1, .rwE [] [])]
    ledger := [.logK 0 1 (-1)]
    descent := some ⟨0, TowerK.base, 1, [.logK 0 1 (-1)]⟩ }
def report₂ : String :=
  match repOfC cf₁.ι cf₁.J cf₁.σ (e₁.mapC cf₁.ι) cert₂ with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} ledger={o.ledger.length}"
#eval report₂

/-- A shift outside the symbols' subring: `log x + (−log x)` (one position `log x`), the log
generator shifted by `h = 1/σ₀`; the two values cancel, so the descent `(1, base.snoc (log x), 0)`
passes whatever `h` is. -/
def e₃ : ExprK K0 := .add (.log .x) (.neg (.log .x))
def cf₃ := cfFQ repT 0 (nEL e₃)
def σ₃ : FQ (0 + nEL e₃) := cf₃.σ.getD 0 0
def cert₃ : RepCertC K0 (FQ (0 + nEL e₃)) :=
  { visit := [(0, .plain), (1, .genL σ₃⁻¹), (2, .plain), (3, .plain)]
    ledger := []
    descent := some ⟨1, TowerK.base.snoc (.log (LvlK.x 0) (LvlK.x_ne_zero 0)), 0, []⟩ }
def report₃ : String :=
  match repOfC cf₃.ι cf₃.J cf₃.σ (e₃.mapC cf₃.ι) cert₃ with
  | .error m => s!"rejected: {m}"
  | .ok o => s!"accepted: n={o.n} descent={o.descent.isSome} shifts={o.sh.length}"
#eval (e₃.subterms.length, nEL e₃)
#eval report₃
end Risch.TB.ProbeS7
