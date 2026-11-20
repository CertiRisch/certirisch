import Risch.G5.RepExt
import Risch.G5.NilDisc
import Risch.G5.DiscRoots

/-!
# G5c milestone 4 (C5a-3, ADR 0038 amendment F): composing replacements; what `exists_rep` keeps

* `repS_extS_comp`: a replacement `r₂` of `extS (repS s r₁) ext` is a replacement `r″` of `s`
  followed by the fibres `ext″` (`repFibre (repFibre fw o₁) o₂ = repFibre fw (o₂ <|> o₁)`).
* `extW` keeps `μ`, `α`, `e` and the prefix of `ys`; so `inDisc` (when `ys ≠ []`) and `ratPt`
  (likewise) are unchanged (`inDisc_extW`, `ratPt_extW`), and `inDisc` with a `p`-unit `y_A` forces
  `ys ≠ []` (`ys_ne_nil_of_inDisc`).
-/

namespace Risch.G5

open Polynomial Risch.GC CompPoly

lemma repFibre_repFibre (fw : FibreW) (o₁ o₂ : Option (List PlaceW)) :
    repFibre (repFibre fw o₁) o₂ = repFibre fw (o₂.or o₁) := by
  cases o₁ <;> cases o₂ <;> rfl

/-- The composite replacement. -/
def compRep (n : ℕ) (r₁ r₂ : SRep) : SRep :=
  ⟨(List.range n).map fun i => (r₂.fin.getD i none).or (r₁.fin.getD i none), r₂.inf.or r₁.inf⟩

/-- The new fibres after the second replacement. -/
def compExt (n : ℕ) (r₂ : SRep) (ext : List FibreW) : List FibreW :=
  ext.mapIdx fun j fw => repFibre fw (r₂.fin.getD (n + j) none)

/-- **Composing replacements.** -/
theorem repS_extS_comp (s : WSupp) (r₁ r₂ : SRep) (ext : List FibreW) :
    repS (extS (repS s r₁) ext) r₂ =
      extS (repS s (compRep s.fins.length r₁ r₂)) (compExt s.fins.length r₂ ext) := by
  simp only [repS, extS, compRep, compExt, repFibre_repFibre]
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

/-- `extW` keeps the shape of the places list under a replacement by `extend`. -/
lemma lget_zero_extW {w : PlaceW} (Z : PowerSeries (Kμ w.μ)) (k : ℕ) (hys : w.ys ≠ []) :
    lget (extW w Z k).ys 0 = lget w.ys 0 := by
  obtain ⟨y, ys, h⟩ := List.exists_cons_of_ne_nil hys
  simp [extW, lget, h]

lemma inDisc_extW (p : ℕ) (xA yA : ℚ) {w : PlaceW} (Z : PowerSeries (Kμ w.μ)) (k : ℕ) (hys : w.ys ≠ []) :
    inDisc p xA yA (extW w Z k) = inDisc p xA yA w := by
  simp only [inDisc, lget_zero_extW Z k hys]

lemma ratPt_extW {w : PlaceW} (Z : PowerSeries (Kμ w.μ)) (k : ℕ) (hys : w.ys ≠ []) :
    ratPt (extW w Z k) = ratPt w := by
  simp only [ratPt, lget_zero_extW Z k hys]

section Ys

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- **`inDisc` with a `p`-unit `y_A` forces `ys ≠ []`** (a nonconstant `μ`: `y_A` would be
topologically nilpotent at a root of `μ`). -/
lemma ys_ne_nil_of_inDisc (xA yA : ℚ) (w : PlaceW) (hdeg : (CPolynomial.toPoly w.μ).degree ≠ 0)
    (hy : pUnit p yA = true) (h : inDisc p xA yA w = true) : w.ys ≠ [] := by
  intro hnil
  simp only [inDisc, Bool.and_eq_true] at h
  have hnil' := h.2
  rw [hnil, show lget ([] : List PQ) 0 = 0 from rfl] at hnil'
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_aeval_eq_zero 𝕂 (CPolynomial.toPoly w.μ) hdeg
  have hlt := norm_lt_one_of_nilP (p := p) _ _ hnil' θ hθ
  rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_zero, pC, CPolynomial.C_toPoly, zero_sub, map_neg, norm_neg,
    aeval_C, norm_eq_one_of_pUnit _ hy] at hlt
  exact lt_irrefl _ hlt

end Ys

end Risch.G5
