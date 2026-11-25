import Risch.G5.K.RedOverPl

/-!
# K0-3 step 4: the three declarations of G5 `RedPrincipal` that scope (a) reaches, over `K`

* `Place.val_mul'K`, `Place.val_ne_zero'K`: the place valuations are multiplicative and nonzero off `0`
  (no map).
* `overPl_onCurveσ`: a point over a place lies on the curve (`OverPl` → `OverPlσ (embσ σ₀)`; class σ
  (kind 1), for every `σ₀`).
`main`'s D-S3e (`red_principal`) and its helpers are not reached by scope (a) and are not ported.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly IsDedekindDomain

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma Place.val_mul'K (v : Risch.GC.K.Place C) (x y : FF C) :
    Risch.GC.K.Place.val C v (x * y) = Risch.GC.K.Place.val C v x * Risch.GC.K.Place.val C v y := by
  rcases v with v | w <;> simp [Risch.GC.K.Place.val, map_mul]

lemma Place.val_ne_zero'K (v : Risch.GC.K.Place C) {x : FF C} (hx : x ≠ 0) :
    Risch.GC.K.Place.val C v x ≠ 0 := by
  rcases v with v | w
  · exact (Valuation.ne_zero_iff _).2 hx
  · show w.1.valuation (FF C.atInf) (Risch.GC.K.phiInf C x) ≠ 0
    exact (Valuation.ne_zero_iff _).2 ((map_ne_zero_iff _ (Risch.GC.K.phiInf C).injective).2 hx)

lemma overPl_onCurveσ {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) {f : Poly K}
    (v : Risch.GC.K.Place C) (P : G5.PtK (PadicAlgCl p)) (h : OverPlσ (embσ σ₀) C f v P) :
    G5.onCurveK C.n (toKKσ σ₀ (CPolynomial.toPoly f)) P := by
  rcases v with v | w <;> rcases P with _ | ⟨ξ, η⟩
  · exact (show False from h).elim
  · exact ((overPl_inl_iffσ C σ₀ v ξ η).1 h).1
  · trivial
  · exact (show False from h).elim

end Risch.G5.K
