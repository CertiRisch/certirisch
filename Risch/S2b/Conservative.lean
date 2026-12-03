import Risch.S2b.IntegrateE
import Risch.S2b.Log

/-!
# ADR 0051 S2b-C2: C-S3, conservativity on log towers

**C-S3 `integrateE_conservative`** (the signed text, moved verbatim from the draft and proved):
where ADR 0044's checked producer gives a log tower, S2b's answer is ADR 0044's, for any run
parameters agreeing with `PD` on log towers (B-S4′ `rischK₀E_log`).
-/

namespace Risch.S2b

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.TB Risch.M2I

variable {k : ℕ}

/-- **C-S3 (goal; v2, H-1: agreement on log towers).** Where ADR 0044's checked producer gives a
log tower, S2b's answer is ADR 0044's, for any run parameters agreeing with `PD` on log towers. -/
theorem integrateE_conservative (P : (m : ℕ) → RunParamsE (FQ m)) (rel : RelProp)
    (zr : ZeroRebuild k) (pp : PtProp) (kummer : Bool)
    (hag : AgreeOnLog (P k) PD) (B : TowerBuilderFQ k) (rep : FQRep) (e₀ : ExprK (FQ k))
    (c : RepCertK) (o : RepOutK (FQ k)) (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true)
    (hb : buildS e₀ = some c) :
    integrateE P rel zr pp kummer B rep e₀ = .viaP c o h (rischK₀ PD checkTowerS o.T o.top) := by
  rw [← rischK₀E_log (P k) PD hag checkTowerS o.T ((logTowerB_iff o.T).mp hL) o.top]
  unfold integrateE
  split
  · next c' hc' =>
    rw [hb] at hc'
    cases hc'
    split
    · next o' h' =>
      have : o' = o := by rw [h] at h'; cases h'; rfl
      subst this
      rfl
    · next m h' => rw [h] at h'; cases h'
  · next hc' => rw [hb] at hc'; cases hc'

end Risch.S2b
