import Risch.B1.Root

/-!
# B1 (ADR 0007, signed off 2026-11-07): D2, integration one level down, and S1 (the not-elementary exit)

Ported verbatim from the signed-off draft v3 (`notes/decisions/0007-partB-integration-oracle.md`,
Appendix A; branch `partB-adr`, `94078c4`), stage P1 of the approved proof plan. Proofs marked
"adopted" were written by the ADR 0007 reviews (attribution in each docstring and in the ADR).
-/

namespace Risch.B1

open Risch Risch.Exp Risch.Run Risch.P11b CompPoly.CPolynomial
open scoped Differential

/-- **D2a.** The outcome of integrating one level down, with the checked certificate. -/
inductive IntOut {n : ℕ} (T : Tower n) (f : Lvl n) where
  | int (c : TowerIntegralCert T f)
  | no
  | other

/-- **D2.** Integrate with a given oracle family (`runUW`), the certificate checked as in
`risch'`. -/
def integrateWith (orc : ElemOracleFam) {n : ℕ} (T : Tower n) (f : Lvl n) : IntOut T f :=
  match runUW orc T f with
  | .int v logs roots =>
    if checkTowerIntegral T f (certOf v logs roots) = true then .int (certOf v logs roots) else .other
  | .no => .no
  | _ => .other

theorem hasElemAny_intMul {F : Type} [Field F] [Differential F] (m : ℤ) {f : F}
    (h : HasElementaryIntegralAnyConstants F f) :
    HasElementaryIntegralAnyConstants F ((m : F) * f) := by
  obtain ⟨L, i₁, i₂, i₃, i₄, hT, g, hg⟩ := h
  refine ⟨L, i₁, i₂, i₃, i₄, hT, (m : L) * g, ?_⟩
  have hm : ((m : ℤ) : L)′ = 0 := by
    rw [← zsmul_one, map_zsmul, Derivation.map_one_eq_zero, smul_zero]
  rw [Derivation.leibniz, hg, hm, smul_zero, add_zero, smul_eq_mul, map_mul, map_intCast]

theorem integrateWith_no {orc : ElemOracleFam} {n : ℕ} {T : Tower n} {f : Lvl n}
    (h : integrateWith orc T f = .no) : runUW orc T f = .no := by
  unfold integrateWith at h
  split at h
  · split at h <;> cases h
  · assumption
  · cases h

theorem integrateWith_int {orc : ElemOracleFam} {n : ℕ} {T : Tower n} {f : Lvl n}
    {c : TowerIntegralCert T f} (h : integrateWith orc T f = .int c) :
    checkTowerIntegral T f c = true := by
  unfold integrateWith at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h
  · cases h

end Risch.B1
