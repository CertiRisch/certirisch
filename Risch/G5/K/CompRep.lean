import Risch.GC.K.RepExt
import Risch.G5.K.NilDisc
import Risch.G5.K.DiscRoots

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): composing replacements; what `Risch.GC.K.exists_rep` keeps

* `repS_extS_comp`: a replacement `r₂` of `Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext` is a replacement `r″` of `s`
  followed by the fibres `ext″` (`Risch.GC.K.repFibre (Risch.GC.K.repFibre fw o₁) o₂ = Risch.GC.K.repFibre fw (o₂ <|> o₁)`).
* `Risch.GC.K.extW` keeps `μ`, `α`, `e` and the prefix of `ys`; so `inDisc` (when `ys ≠ []`) and `ratPt`
  (likewise) are unchanged (`inDisc_extW`, `ratPt_extW`), and `inDisc` with a `p`-unit `y_A` forces
  `ys ≠ []` (`ys_ne_nil_of_inDisc`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K

open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Polynomial Risch.GC CompPoly

lemma repFibre_repFibre (fw : (FibreWK K W)) (o₁ o₂ : Option (List (PlaceWK K W))) :
    Risch.GC.K.repFibre (Risch.GC.K.repFibre fw o₁) o₂ = Risch.GC.K.repFibre fw (o₂.or o₁) := by
  cases o₁ <;> cases o₂ <;> rfl

/-- The composite replacement. -/
def compRep (n : ℕ) (r₁ r₂ : (SRepK K W)) : (SRepK K W) :=
  ⟨(List.range n).map fun i => (r₂.fin.getD i none).or (r₁.fin.getD i none), r₂.inf.or r₁.inf⟩

/-- The new fibres after the second replacement. -/
def compExt (n : ℕ) (r₂ : (SRepK K W)) (ext : List (FibreWK K W)) : List (FibreWK K W) :=
  ext.mapIdx fun j fw => Risch.GC.K.repFibre fw (r₂.fin.getD (n + j) none)

/-- **Composing replacements.** -/
theorem repS_extS_comp (s : (WSuppK K W)) (r₁ r₂ : (SRepK K W)) (ext : List (FibreWK K W)) :
    Risch.GC.K.repS (Risch.GC.K.extS (Risch.GC.K.repS s r₁) ext) r₂ =
      Risch.GC.K.extS (Risch.GC.K.repS s (compRep s.fins.length r₁ r₂)) (compExt s.fins.length r₂ ext) := by
  simp only [Risch.GC.K.repS, Risch.GC.K.extS, compRep, compExt, repFibre_repFibre]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_mapIdx, List.length_append] at h1
    rw [List.getElem_mapIdx]
    by_cases hi : i < s.fins.length
    · rw [List.getElem_append_left (by simpa using hi), List.getElem_append_left (by simpa using hi),
        List.getElem_mapIdx, List.getElem_mapIdx, repFibre_repFibre]
      congr 1
      simp [List.getD_eq_getElem?_getD, hi]
    · rw [List.getElem_append_right (by simpa using hi), List.getElem_append_right (by simpa using hi),
        List.getElem_mapIdx]
      simp only [List.length_mapIdx]
      congr 2
      omega

/-- `Risch.GC.K.extW` keeps the shape of the places list under a replacement by `Risch.GC.K.extend`. -/
lemma lget_zero_extW {w : (PlaceWK K W)} (Z : PowerSeries (Risch.GC.K.Kμ w.μ)) (k : ℕ) (hys : w.ys ≠ []) :
    lget (Risch.GC.K.extW w Z k).ys 0 = lget w.ys 0 := by
  obtain ⟨y, ys, h⟩ := List.exists_cons_of_ne_nil hys
  simp [Risch.GC.K.extW, lget, h]

lemma inDisc_extW (R : DegOnePrime K) (xA yA : K) {w : (PlaceWK K W)} (Z : PowerSeries (Risch.GC.K.Kμ w.μ))
    (k : ℕ) (hys : w.ys ≠ []) :
    inDiscK R xA yA (Risch.GC.K.extW w Z k) = inDiscK R xA yA w := by
  simp only [inDiscK, lget_zero_extW Z k hys]

lemma ratPt_extW {w : (PlaceWK K W)} (Z : PowerSeries (Risch.GC.K.Kμ w.μ)) (k : ℕ) (hys : w.ys ≠ []) :
    ratPtK (Risch.GC.K.extW w Z k) = ratPtK w := by
  simp only [ratPtK, lget_zero_extW Z k hys]

section Ys

variable (R : DegOnePrime K) [Fact R.p.Prime] {σ₀ : K →+* ℚ_[R.p]}

local notation "𝕂" => PadicAlgCl R.p

/-- **`inDiscK` with a `p`-unit `y_A` forces `ys ≠ []`** (a nonconstant `μ`: `σ₀ y_A` would be
topologically nilpotent at a root of `μ`). -/
lemma ys_ne_nil_of_inDiscσ (hR : R.Realizes σ₀) (xA yA : K) (w : (PlaceWK K W))
    (hdeg : (CPolynomial.toPoly w.μ).degree ≠ 0)
    (hy : pUnitK R yA = true) (h : inDiscK R xA yA w = true) : w.ys ≠ [] := by
  intro hnil
  simp only [inDiscK, Bool.and_eq_true] at h
  have hnil' := h.2
  rw [hnil, show lget ([] : List (Poly K)) 0 = 0 from rfl] at hnil'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root ((CPolynomial.toPoly w.μ).map (embσ σ₀))
    (by rw [Polynomial.degree_map_eq_of_injective (embσ σ₀).injective]; exact hdeg)
  rw [Polynomial.IsRoot, Polynomial.eval_map] at hθ
  have hlt := norm_lt_one_of_nilPσ R hR _ _ hnil' θ hθ
  rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_zero, pCK, CPolynomial.C_toPoly, zero_sub,
    Polynomial.eval₂_neg, norm_neg, Polynomial.eval₂_C, norm_eq_one_of_pUnitσ R hR _ hy] at hlt
  exact lt_irrefl _ hlt

end Ys

end Risch.G5.K
