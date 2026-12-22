
namespace Risch.Analytic.QI
open Filter Topology Risch Risch.M2I Risch.Analytic
section
variable {K : Type} [Field K] [DecidableEq K]
theorem kbridgeκ_signed (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) :
    e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L e) z₀,
      e.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L e) hF.meromorphicAt :=
  kbridgeκ_proof κ z₀ L D e hk
end
section
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstCoords K]
theorem rebase_germ_signed (w : RebaseW K) (k : ExprK K) (hco : coordsIn w k = true) (rc : RepCertK) (o : RepOutK K)
    (h : repOfK (chkQ w) rc = .ok o) (hz : idsZero w (chkQ w) o = true)
    (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsκ κ k z₀ L D) :
    ∃ (L' : ExprK K → ℂ → ℂ), KHypsκ κ (rebase w k) z₀ L' D ∧ ∀ᶠ z in 𝓝 z₀,
      cvalκ κ L' (rebase w k) z = cvalκ κ L k z :=
  rebase_germ_proof κ z₀ D w k hco rc o h hz L hk
end
end Risch.Analytic.QI
#print axioms Risch.Analytic.QI.rebase_germ_signed
#print axioms Risch.Analytic.QI.kbridgeκ_signed
