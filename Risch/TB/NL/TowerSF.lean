import Risch.TB.NL.LX

/-!
# ADR 0063 S2-S2: TB-S8a widened

On `sfIn` inputs and on runs whose pass 1 keeps an empty ledger and pushes no witness generator
(`NoLedgerRun`), every built certificate's checked tower lifts from `FQ k`. The `sfIn` case is
`sfIn_towerSF_sf`; the other is `towerSF_of_pass` with S2-S5a's pass-end lemma (`NL.noSymRun_of`).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I

/-- **TB-S8a (v3, R1; widened, ADR 0063 S2-S2). On inputs in class the tower is symbol-free:** every
`wⱼ` of a built certificate's tower lifts from `K₀`, for `sfIn` inputs (`sfIn_towerSF_sf`) and for
runs in `NoLedgerRun` (pass 1's final tower, `NL.noSymRun_of`, through `towerSF_of_pass`). -/
theorem sfIn_towerSF (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (hsf : sfIn e₀ = true ∨ NoLedgerRun (cfFQ rep k (nEL e₀)) e₀)
    (c : RepCertC (FQ k) (FQ (k + nEL e₀))) (hb : buildFQ rep k e₀ = .ok c)
    (o : RepOutC (FQ k) (FQ (k + nEL e₀)))
    (h : repOfC (cfFQ rep k (nEL e₀)).ι (nEL e₀) (cfFQ rep k (nEL e₀)).σ
      (e₀.mapC (cfFQ rep k (nEL e₀)).ι) c = .ok o) :
    ∀ j : Fin o.n, ∃ w₀ : LvlK (FQ k) o.n, LvlK.mapF (cfFQ rep k (nEL e₀)).ι o.n w₀ = o.T.w j := by
  rcases hsf with hsf | hsf
  · exact sfIn_towerSF_sf rep k e₀ hsf c hb o h
  · refine towerSF_of_pass rep k e₀ (fun rn b1 hr hbp => ?_) c hb o h
    have := NL.noSymRun_of (liftHom k (nEL e₀)).injective rfl hsf rn hr
    rw [hbp] at this
    exact this

end Risch.TB
