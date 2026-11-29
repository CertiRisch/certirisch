import Risch.G5.K.PlaceWit
import Risch.G5.K.PlaceWitDisc
import Risch.G5.K.CompleteDefs

/-!
# ADR 0058 part A S2: the ADR 0057 Appendix D texts S2 ports, machine-checked

The texts of ADR 0057 Appendix D (amendment D, signed off 2026-11-25; K0-H15 as amended 2026-11-29, amendment
H15: `main`'s `hpn`) that ADR 0058 part A's S2 ports, as signed: K0-H5 `ringHom_ext_OCK`, K0-H6
`exists_checked_of_resMapK`, K0-H8 `hom_eq_evKK`, K0-H9 `overPl_of_homK`, K0-H9′ `close_of_homK`, K0-H13
`exists_resFieldK`, K0-H14 `exists_kmu_equivK`, K0-H15 `exists_resMap_piK`; and F-D2 `degWK` (body). Each
statement copy is proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl`
and `#same_binders copy repo` (as `Test/Adr57K03Statements.lean`). Names are qualified where the repository's
namespaces need it (spelling only). Docstrings are not compared. Negative control:
`scripts/test_adr58as2_statements.py`.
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

set_option linter.unusedVariables false
set_option autoImplicit false

namespace Adr58AS2Check

universe u v

open Risch Risch.GC Risch.GC.K CompPoly Polynomial
open Risch.AlgC (IrrCertSystem)

section Homs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable {S : IrrCertSystem K W}

-- K0-H5
theorem ringHom_ext_OCK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {R : Type*} [CommRing R] {g₁ g₂ : OC C →+* R}
    (h₁ : ∀ a : Polynomial K, g₁ (algebraMap (Polynomial K) (OC C) a) =
      g₂ (algebraMap (Polynomial K) (OC C) a))
    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ :=
  _root_.Risch.G5.K.ringHom_ext_OCK C f hf gw hgw h₁ h₂

-- universes explicit: `Type*` makes one level parameter
example : type_of% @ringHom_ext_OCK.{u} = type_of% @_root_.Risch.G5.K.ringHom_ext_OCK.{u} := rfl
#same_binders ringHom_ext_OCK _root_.Risch.G5.K.ringHom_ext_OCK

-- K0-H6
theorem exists_checked_of_resMapK {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc)
    (hspan : OrderBasis.span C B = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)))
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1)
    (μ : Poly K) (cμ : W) (hμ : S.check μ cμ = true) (hμm : μ.leadingCoeff = 1)
    (φ : OC C →+* Risch.GC.K.Kμ μ) (hφs : Function.Surjective φ)
    (hK : ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ μ) a)
    (hπ0 : φ (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly π)) = 0)
    (α y0 : Poly K) (hx : φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = Risch.GC.K.ev μ α)
    (hy : φ (yOC C) = Risch.GC.K.ev μ y0) (hy0 : Risch.GC.K.ev μ y0 ≠ 0) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ Risch.GC.K.ev μ (lget w.ys 0) = Risch.GC.K.ev μ y0 :=
  _root_.Risch.G5.K.exists_checked_of_resMapK hf gw hgw hmax hspan π cπ hπ hπm μ cμ hμ hμm φ hφs hK hπ0 α y0 hx hy hy0 N₀

example : type_of% @exists_checked_of_resMapK = type_of% @_root_.Risch.G5.K.exists_checked_of_resMapK := rfl
#same_binders exists_checked_of_resMapK _root_.Risch.G5.K.exists_checked_of_resMapK

-- K0-H8
theorem hom_eq_evKK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (ψ : OC C →+* T) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ) (a : OC C) :
    ψ a = Risch.G5.K.evKσ σ (Risch.G5.K.coOCK C hf gw hgw a) ξ (ψ (yOC C)) :=
  _root_.Risch.G5.K.hom_eq_evKK σ C hf gw hgw ψ ξ hξ a

-- universes explicit: `Type*` makes one level parameter
example : type_of% @hom_eq_evKK.{u} = type_of% @_root_.Risch.G5.K.hom_eq_evKK.{u} := rfl
#same_binders hom_eq_evKK _root_.Risch.G5.K.hom_eq_evKK

-- K0-H9
theorem overPl_of_homK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ψ : OC C →+* T)
    (hker : RingHom.ker ψ = v.asIdeal) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ)
    (hon : ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ) :
    Risch.G5.K.OverPlσ σ C f (.inl v) (some (ξ, ψ (yOC C))) :=
  _root_.Risch.G5.K.overPl_of_homK σ C hf gw hgw v ψ hker ξ hξ hon

-- universes explicit: `Type*` makes one level parameter
example : type_of% @overPl_of_homK.{u} = type_of% @_root_.Risch.G5.K.overPl_of_homK.{u} := rfl
#same_binders overPl_of_homK _root_.Risch.G5.K.overPl_of_homK

-- K0-H13
theorem exists_resFieldK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
        ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ μ) a :=
  _root_.Risch.G5.K.exists_resFieldK C hf gw hgw π hπm v hv

example : type_of% @exists_resFieldK = type_of% @_root_.Risch.G5.K.exists_resFieldK := rfl
#same_binders exists_resFieldK _root_.Risch.G5.K.exists_resFieldK

-- K0-H14
theorem exists_kmu_equivK (κ : Type*) [Field κ] [Algebra K κ] [FiniteDimensional K κ] :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      Nonempty (Kμ μ ≃ₐ[K] κ) :=
  _root_.Risch.G5.K.exists_kmu_equivK κ

-- universes explicit: `Type*` makes one level parameter
example : type_of% @exists_kmu_equivK.{u} = type_of% @_root_.Risch.G5.K.exists_kmu_equivK.{u} := rfl
#same_binders exists_kmu_equivK _root_.Risch.G5.K.exists_kmu_equivK

-- K0-H15
theorem exists_resMap_piK {p : ℕ} [Fact p.Prime]
    (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (hpn : ‖((C.n : ℕ) : PadicAlgCl p)‖ = 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, Risch.G5.K.OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ φ : OC C →+* Kμ π, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
      φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) ∧
      ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ π) a :=
  _root_.Risch.G5.K.exists_resMap_piK σ₀ C hf gw hgw hfi hpn xA yA hx hy v hV π hπm hπ hv

example : type_of% @exists_resMap_piK = type_of% @_root_.Risch.G5.K.exists_resMap_piK := rfl
#same_binders exists_resMap_piK _root_.Risch.G5.K.exists_resMap_piK

-- K0-H9′
theorem close_of_homK {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : Risch.GC.K.superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, Risch.G5.K.OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (ψ : OC C →+* PadicAlgCl p) (hker : RingHom.ker ψ = v.asIdeal) (ξ : PadicAlgCl p)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) =
      a.eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ) :
    ‖ξ‖ ≤ 1 ∧ ‖ξ - algebraMap ℚ_[p] _ (σ₀ xA)‖ < 1 ∧ ‖ψ (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)‖ < 1 ∧
      ‖ψ (yOC C)‖ = 1 ∧
      ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ ∧
      Risch.G5.K.OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) (some (ξ, ψ (yOC C))) :=
  _root_.Risch.G5.K.close_of_homK σ₀ C hf gw hgw hfi xA yA hx hy v hV ψ hker ξ hξ

example : type_of% @close_of_homK = type_of% @_root_.Risch.G5.K.close_of_homK := rfl
#same_binders close_of_homK _root_.Risch.G5.K.close_of_homK

end Homs

section Completeness

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

-- F-D2 `degWK` (body)
example (s : WSuppK K W) (Dm : Mults) :
    degWK s Dm = degEK s Dm + ((s.inf.places.zip Dm.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum := rfl

end Completeness

end Adr58AS2Check
