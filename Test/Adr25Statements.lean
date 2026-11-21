import Risch.GC.Div.G4c
import Risch.GC.Places.PlaceInv

/-!
# ADR 0025's signed-off statements, machine-checked against the repository

The statements of ADR 0025 (accepted 2026-11-13, Appendix A) proved so far: S2
(`irreducible_of_checkIrrQ`) and S1 (`irreducible_of_checkIrr`), stage G1a; S3
(`mem_span_of_checkMaxAt`), S4 (`span_eq_integralClosure`) and S5 (`irreducible_atInf`,
`atInf_equiv`), stage G1b; S6 (`exists_expansion`), stage G2a; S7 (`place_ideal`), S8 (`fibre_complete`) and S9
(`fibre_complete_atInf`), stage G2b. Each copy is the
signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0023's check). If a
repository statement drifts from its signed-off text, this file stops compiling. The file grows
with each stage (G1b: S3–S5; G2: S6–S9). Negative control: `scripts/test_adr25_statements.py`.
Docstrings are not compared.
-/

universe u

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"


namespace Adr25Check

open Risch.GC CompPoly

-- irreducible_of_checkIrrQ (S2): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem irreducible_of_checkIrrQ (g : PQ) (c : IrrCert) (h : checkIrrQ g c = true) :
    Irreducible (CPolynomial.toPoly g) := by
  exact _root_.Risch.GC.irreducible_of_checkIrrQ g c h

example : type_of% @irreducible_of_checkIrrQ = type_of% @_root_.Risch.GC.irreducible_of_checkIrrQ := rfl
#same_binders irreducible_of_checkIrrQ _root_.Risch.GC.irreducible_of_checkIrrQ

-- irreducible_of_checkIrr (S1): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem irreducible_of_checkIrr (C : Curve) (a : ℚ) (c : IrrCert) (h : checkIrr C a c = true) :
    Irreducible C.toPolyK := by
  exact _root_.Risch.GC.irreducible_of_checkIrr C a c h

example : type_of% @irreducible_of_checkIrr = type_of% @_root_.Risch.GC.irreducible_of_checkIrr := rfl
#same_binders irreducible_of_checkIrr _root_.Risch.GC.irreducible_of_checkIrr

section G1b

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- mem_span_of_checkMaxAt (S3): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem mem_span_of_checkMaxAt (B : OrderBasis) (c : MaxCert) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial ℚ) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C := by
  exact _root_.Risch.GC.mem_span_of_checkMaxAt C B c h z hz hk

example : type_of% @mem_span_of_checkMaxAt = type_of% @_root_.Risch.GC.mem_span_of_checkMaxAt := rfl
#same_binders mem_span_of_checkMaxAt _root_.Risch.GC.mem_span_of_checkMaxAt

-- span_eq_integralClosure (S4): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem span_eq_integralClosure (B : OrderBasis) (c : MaxCert) (h : checkMax C B c = true) :
    B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule := by
  exact _root_.Risch.GC.span_eq_integralClosure C B c h

example : type_of% @span_eq_integralClosure = type_of% @_root_.Risch.GC.span_eq_integralClosure := rfl
#same_binders span_eq_integralClosure _root_.Risch.GC.span_eq_integralClosure

-- irreducible_atInf (S5): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by
  exact _root_.Risch.GC.irreducible_atInf C

example : type_of% @irreducible_atInf = type_of% @_root_.Risch.GC.irreducible_atInf := rfl
#same_binders irreducible_atInf _root_.Risch.GC.irreducible_atInf

-- atInf_equiv (S5): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem atInf_equiv [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  exact _root_.Risch.GC.atInf_equiv C

example : type_of% @atInf_equiv = type_of% @_root_.Risch.GC.atInf_equiv := rfl
#same_binders atInf_equiv _root_.Risch.GC.atInf_equiv

end G1b

section G2a

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- exists_expansion (S6): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem exists_expansion (B : OrderBasis) (π : PQ) (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  exact _root_.Risch.GC.exists_expansion C B π w h

example : type_of% @exists_expansion = type_of% @_root_.Risch.GC.exists_expansion := rfl
#same_binders exists_expansion _root_.Risch.GC.exists_expansion

-- place_ideal (S7): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem place_ideal (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true) (π : PQ)
    (w : PlaceW) (h : checkPlace C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial ℚ) = w.e ∧
      P.inertiaDeg (Polynomial ℚ) = w.μ.natDegree / π.natDegree := by
  exact _root_.Risch.GC.place_ideal C B mc hB π w h

example : type_of% @place_ideal = type_of% @_root_.Risch.GC.place_ideal := rfl
#same_binders place_ideal _root_.Risch.GC.place_ideal

-- fibre_complete (S8): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem fibre_complete (B : OrderBasis) (mc : MaxCert) (hB : checkMax C B mc = true)
    (fw : FibreW) (h : checkFibre C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  exact _root_.Risch.GC.fibre_complete C B mc hB fw h

example : type_of% @fibre_complete = type_of% @_root_.Risch.GC.fibre_complete := rfl
#same_binders fibre_complete _root_.Risch.GC.fibre_complete

-- fibre_complete_atInf (S9): text of ADR 0025 Appendix A (accepted 2026-11-13), amended (lead,
-- 2026-11-14): the unused hypothesis `hp : mc.p = pX` dropped
theorem fibre_complete_atInf [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C.atInf B mc = true) (fw : FibreW) (hπ : fw.π = pX)
    (h : checkFibre C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) ∧
        (P i).ramificationIdx (Polynomial ℚ) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial ℚ) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (OC C.atInf), Q.IsPrime → Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial ℚ)}) →
        ∃ i, Q = P i := by
  exact _root_.Risch.GC.fibre_complete_atInf C B mc hB fw hπ h

example : type_of% @fibre_complete_atInf = type_of% @_root_.Risch.GC.fibre_complete_atInf := rfl
#same_binders fibre_complete_atInf _root_.Risch.GC.fibre_complete_atInf

end G2a

end Adr25Check
