import Risch.GC.K.Fibre
import Risch.GC.K.G3a

/-!
# ADR 0057's amended generic texts, machine-checked against the repository

These are the generic (`Risch.GC.K`) texts that ADR 0057's amendments B and C changed, as signed off
(2026-11-24), together with S9's K-linearity conjunct, which the amendments review (L-1) kept. K0-3
builds on them. Pinning them here keeps any of them from drifting (the lead, 2026-11-24, after the
amendments review).
- **Amendment B:** `IsExpansion`, a body pin (`Iff.rfl`) with its fourth conjunct written out.
- **Amendment C:** S5 `atInf_equiv` with its third conjunct; `phiInf`, a body pin (`rfl`: chosen from
  the amended S5); D-S0 `phiInf_unique` with K-linearity among its conditions.
- **L-1:** S9 `fibre_complete_atInf` with φ's K-linearity.

Each statement copy is proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0025's check).
Docstrings are not compared. Negative control: `scripts/test_adr57_statements.py`.
-/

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

namespace Adr57Check

open Risch.GC Risch.GC.K CompPoly
open Risch.AlgC (IrrCertSystem)

/-! ## Body pins -/

-- IsExpansion (K0-E7, amendment B): the fourth conjunct, ε K-linear
example {K : Type} [Field K] (C : Curve K) [Fact (Irreducible C.toPolyK)] [DecidableEq K]
    {W R : Type} [CommRing R] (w : PlaceWK K W) (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R)
    (ε : FF C →+* LaurentSeries R) :
    Risch.GC.K.IsExpansion C w ι ε ↔
      (ε (xF C) = HahnSeries.map w.xSeries ι.toRingHom ∧
        (∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) =
          ι (AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)))) ∧
        (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0)) ∧
        ∀ a : K, ε (algebraMap K (FF C) a) =
          HahnSeries.C (ι (algebraMap K (AdjoinRoot (CPolynomial.toPoly w.μ)) a))) := Iff.rfl

-- phiInf (G3-D1 over K, amendment C): chosen from the amended S5
example {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] :
    Risch.GC.K.phiInf C = Classical.choose (Risch.GC.K.atInf_equiv (C := C)) := rfl

/-! ## Statements -/

-- atInf_equiv (S5 over K, amendment C)
theorem atInf_equiv {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a := by
  exact _root_.Risch.GC.K.atInf_equiv C

example : type_of% @atInf_equiv = type_of% @_root_.Risch.GC.K.atInf_equiv := rfl
#same_binders atInf_equiv _root_.Risch.GC.K.atInf_equiv

-- phiInf_unique (D-S0 over K, amendment C)
theorem phiInf_unique {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ↔
      φ = Risch.GC.K.phiInf C := by
  exact _root_.Risch.GC.K.phiInf_unique C φ

example : type_of% @phiInf_unique = type_of% @_root_.Risch.GC.K.phiInf_unique := rfl
#same_binders phiInf_unique _root_.Risch.GC.K.phiInf_unique

-- fibre_complete_atInf (S9 over K, with φ's K-linearity; amendments review L-1)
theorem fibre_complete_atInf {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type}
    [Inhabited W] (S : IrrCertSystem K W) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible C.atInf.toPolyK)] (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMaxAt C.atInf B mc = true) (fw : FibreWK K W) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (Risch.GC.K.OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      (∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        Risch.GC.K.IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧
          Risch.GC.K.IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (Risch.GC.K.OC C.atInf), Q.IsPrime →
        Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) → ∃ i, Q = P i := by
  exact _root_.Risch.GC.K.fibre_complete_atInf S C B mc hB fw hπ h

example : type_of% @fibre_complete_atInf = type_of% @_root_.Risch.GC.K.fibre_complete_atInf := rfl
#same_binders fibre_complete_atInf _root_.Risch.GC.K.fibre_complete_atInf

end Adr57Check
