import Risch.G5.DiscKernel
import Risch.G5.K.SheetHom
import Risch.K0.G5Compat

/-!
# ADR 0038 P2: sheet expansions as ring maps

`sheetHom`: on a branch `Y` (`Yⁿ = f(x_A + t)`), `ℚ[x][Y]/(Yⁿ − f) → ℚ_p⟦t⟧`, `x ↦ x_A + t`,
`Y ↦ Y`. `toFF` maps the same ring into `FF C` (`Y ↦ y`). For `Q ∈ ℚ[x][Y]`, the coordinates of
`Q` (the coefficients of `Q mod (Yⁿ − f)`, `coords`) are coordinates of `toFF Q` (`Risch.G5.K.inR_coordsK`), and
their sheet expansion is `sheetHom Q` (`Risch.G5.K.sheetExp_coordsσ`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable {p : ℕ} [Fact p.Prime]

/-- `q(x) ↦ q(x_A + t)` as a power series over `ℚ_p`. -/
noncomputable def shHom (xA : ℚ) : ℚ[X] →+* PowerSeries ℚ_[p] :=
  (Polynomial.coeToPowerSeries.ringHom.comp
    (Polynomial.compRingHom (X + Polynomial.C ((xA : ℚ) : ℚ_[p])))).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))

lemma shHom_apply (xA : ℚ) (q : ℚ[X]) :
    shHom (p := p) xA q = (((q.map (algebraMap ℚ ℚ_[p])).comp
      (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) : ℚ_[p][X]) : PowerSeries ℚ_[p]) := rfl

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- **The sheet map.** -/
noncomputable def sheetHom (f : PQ) (hf : superF C = some f) (xA : ℚ) (Y : PowerSeries ℚ_[p])
    (hY : Y ^ C.n = shiftQp p f xA) : AdjoinRoot C.toPoly →+* PowerSeries ℚ_[p] :=
  AdjoinRoot.lift (shHom xA) Y (by
    rw [toPoly_of_superF C hf, eval₂_sub, eval₂_X_pow, eval₂_C, hY, shiftQp, shHom_apply, qpPoly,
      sub_self])

/-- `ℚ[x][Y]/(Yⁿ − f) → FF C`, `Y ↦ y`. -/
noncomputable def toFF : AdjoinRoot C.toPoly →+* FF C :=
  AdjoinRoot.lift (algebraMap ℚ[X] (FF C)) (yF C) (by rw [← aeval_def]; exact aeval_yF_toPoly C)

/-- The coordinates of `Q` modulo `Yⁿ − f`. -/
noncomputable def coords (Q : ℚ[X][X]) : Fin C.n → ℚ[X] := fun j => (Q %ₘ C.toPoly).coeff j

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_toPoly : C.toPoly.natDegree = C.n :=
  Risch.G5.K.natDegree_toPolyK C

omit [Fact (Irreducible C.toPolyK)] in
lemma natDegree_mod_lt (f : PQ) (hf : superF C = some f) (Q : ℚ[X][X]) :
    (Q %ₘ C.toPoly).natDegree < C.n :=
  Risch.G5.K.natDegree_mod_ltK C f hf Q

end Risch.G5
