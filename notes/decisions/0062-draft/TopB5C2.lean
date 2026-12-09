import Risch.AlgC.M4.Top

/-!
# ADR 0062 §2.17: B5 and C2, signed off, not yet proved (kept off `Risch/` so that T1 lands; lead, 2026-12-09)

Moved verbatim from `Risch/AlgC/M4/Top.lean` (commit before the move: 95337840). Neither is used by T1's proof
(`pkPrime`). Each returns to `Top.lean` with its proof. Not built by `lake build`; not scanned for `sorry` (only
`Risch/` and `Test/` are).
-/

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain

namespace Risch.AlgC.M4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- **M4-C2 (§2.12 (c), internal; number fields only).** For a class P curve over a number field `K` and a base point
with H6 that is not a Weierstrass point in characteristic 0 (`det M_g ≠ 0`), the checks hold at every service prime
`find B 1` past some bound (`n = 1`: class P has no roots-of-unity condition). -/
theorem primeSearch_cofinite [NumberField K] (S : Risch.GC.K.DegOnePrimeSystem K) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (hC : ClassPShape C)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hsep : (fibre C xA).Separable)
    (hW : Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2)) ≠ 0) :
    ∃ B₀, ∀ B, B₀ ≤ B →
      letI : Fact (S.find B 1).p.Prime := ⟨S.prime B 1⟩
      ∀ σ : K →+* ℚ_[(S.find B 1).p], (S.find B 1).Realizes σ →
        (S.find B 1).p ≠ 2 ∧ BivIntK (S.find B 1) C.toPoly ∧ SmoothProjP C.n (redBivσ σ C.toPoly) ∧
        Risch.GC.K.pIntK (S.find B 1) xA = true ∧ Risch.GC.K.pIntK (S.find B 1) yA = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (evalAt (derivative C.toPoly) xA yA) = true ∧
        Risch.GC.K.pUnitK (S.find B 1) (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true := by
  sorry

/-- **M4-B5 (§2.12 (c)'s consumer; review M5).** At a degree-one prime where `F` and `A` are integral, `F_y(A)` and
`det M_g` are units, the Taylor matrix has a left inverse mod `p` for every `d ≤ g` (H9 at every `d`; milestone 3's
`hL`). -/
theorem leftInv_of_det_unit (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p])
    (hR : R.Realizes σ) (C : Curve K) (hC : ClassPShape C) (hint : BivIntK R C.toPoly)
    (xA yA : K) (hA : evalAt C.toPoly xA yA = 0) (hxA : Risch.GC.K.pIntK R xA = true)
    (hyA : Risch.GC.K.pIntK R yA = true)
    (hchart : Risch.GC.K.pUnitK R (evalAt (derivative C.toPoly) xA yA) = true)
    (hdet : Risch.GC.K.pUnitK R (Risch.GC.K.detK (taylorP C xA yA ((C.n - 1) * (C.n - 2) / 2))) = true) :
    ∀ d, 1 ≤ d → d ≤ (C.n - 1) * (C.n - 2) / 2 →
      ∃ L : List (List K), Risch.GC.K.leftInvPK R L (taylorP C xA yA d) d = true := by
  sorry

end Risch.AlgC.M4
