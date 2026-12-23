import Risch.GC.C6a.BCDefs
import Risch.AlgC.M2.RB.ResDivKSep
import Risch.G5.K.WFibre2
import Risch.AlgC.M2.LocalBC
import Risch.GK.BC.LocalC
import Risch.GK.BC.RatC6a

/-!
# ADR 0065 C6a-3 (b): the local facts of base-changed places, algebraically (§26.2, §27.2 (b))

Class C's replacement for class P's smooth `place_complete_P` / `place_distinct_P`: no point model, any curve.

For a witnessed ℚ-place `P` (witness `w`, residue generator `r = z(w.resgen)`) and its base change `s = z(w.resgen ↦ K)`:
* `exists_res`: every element of `OC` is `g(r)` modulo `P` (the residue map `z ↦ σ(z)(0)` has values in
  `ℚ[t]/(μ_w)`, and `r ↦ t`);
* `exists_gen`: hence every element of `OC_K` (spanned by `bc B`, `hspK`) is `g(s)` modulo every prime over `P`, with
  `g ∈ K[X]` independent of the prime (the elements with this property form a `K`-subalgebra containing `x` and the
  basis);
* `mem_Q`: `μₖ(s)` lies in the named place `Q μₖ` (the residue generator's value is a root of `μₖ`);
  `exists_mem_Q'`: some `μₖ(s)` lies in any prime over `P` (`∏ μₖ(s) = μ_w(r)`, mapped, lies in `P`);
* `eq_of_gen`: two maximal ideals containing `μₖ(s)` (`μₖ` irreducible) in which every element is `g(s)` are equal.

Completeness (`place_complete_C`, C6a-3-S4) and distinctness (`place_distinct_C`, C6a-3-S5, by coprimality) follow.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option autoImplicit false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open scoped Risch.GK.BC.RatInst
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

section Alg

/-- Two maximal ideals of an `F`-algebra, both containing `μ(s)` for an irreducible `μ`, are equal if every element of
the first is `g(s)` modulo both (`F[s]/(μ(s))` is a field). -/
lemma eq_of_gen {F R : Type} [Field F] [CommRing R] [Algebra F R] {Q₁ Q₂ : Ideal R}
    (h1m : Q₁.IsMaximal) (h2m : Q₂.IsMaximal) (s : R) {μ : F[X]} (hμ : Irreducible μ)
    (h₁ : aeval s μ ∈ Q₁) (h₂ : aeval s μ ∈ Q₂)
    (hgen : ∀ z ∈ Q₁, ∃ g : F[X], z - aeval s g ∈ Q₁ ∧ z - aeval s g ∈ Q₂) : Q₁ = Q₂ :=
  Risch.GK.BC.eq_of_gen h1m h2m s hμ h₁ h₂ hgen

lemma exists_mem_of_list_prod {R : Type} [CommRing R] {Q : Ideal R} (hQ : Q.IsPrime) (l : List R)
    (h : l.prod ∈ Q) : ∃ a ∈ l, a ∈ Q :=
  Risch.GK.BC.exists_mem_of_list_prod hQ l h

end Alg

section Res

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W} {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- **The residue generator generates.** At a checked witness's place, every element of `OC` is a polynomial in the
residue generator `z(x.resgen)`, modulo the place. -/
lemma exists_res (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : Risch.GC.K.PlaceWK K W}
    (hx : Risch.GC.K.checkPlaceK S C B π x = true) {Q : Ideal (Risch.GC.K.OC C)}
    (hQ : Risch.GC.K.PlaceIs C x Q) (z : Risch.GC.K.OC C) :
    ∃ g : K[X], z - eval₂ (algebraMap K (Risch.GC.K.OC C)) (Risch.GC.K.zOC hmax x.resgen) g ∈ Q :=
  Risch.GK.BC.exists_res hmax hx hQ z

end Res

section Main

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- An element mapping (by `bcMap`) to one of `P` lies in every prime over `P`. -/
lemma mem_of_liesOver (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {P : HeightOneSpectrum (OC C)} {Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {e : ℕ}
    (hlo : LiesOver C K (.inl Q) (.inl P) e) {b : OC C} {b' : Risch.GC.K.OC (C.baseChange K)}
    (hb : (b' : FF (C.baseChange K)) = bcMap K C (b : FF C)) (hP : b ∈ P.asIdeal) : b' ∈ Q.asIdeal :=
  Risch.GK.BC.mem_of_liesOver (Rat.castHom K) C hlo hb hP

/-- Base change of `h(z_u)` is `h(z_{u ↦ K})` (any `f : ℚ →+* OC`: the instances of `algebraMap ℚ` differ). -/
lemma coe_aeval_bc (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc)) (u : List PQ)
    (f : ℚ →+* OC C) (h : ℚ[X]) :
    ((aeval (Risch.GC.K.zOC hmaxK (u.map (mapP (K := K)))) (h.map (Rat.castHom K)) :
        Risch.GC.K.OC (C.baseChange K)) : FF (C.baseChange K)) =
      bcMap K C ((eval₂ f (Risch.GC.K.zOC hmax u) h : OC C) : FF C) :=
  (Risch.GK.BC.coe_aeval_bc (Rat.castHom K) C hmax hmaxK u h).trans
    (congrArg (fun g => bcMap K C ((eval₂ g (Risch.GC.K.zOC hmax u) h : OC C) : FF C)) (Subsingleton.elim _ _))

variable (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (C : Curve) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- **K1.** A named place `Q ν` lies over `P` (index 1). -/
lemma liesOver_named (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    {π : PQ} {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    {ν πν : Poly K} (hν : ν.leadingCoeff = 1) (hνirr : Irreducible (CPolynomial.toPoly ν))
    (hdvd : CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ))
    (hπ : πν.leadingCoeff = 1) (hπirr : Irreducible (CPolynomial.toPoly πν))
    (hroot : nred ν (sevalQ ν 1 πν [mapP w.α]).head! = 0)
    (Qν : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQν : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν πν) Qν.asIdeal) :
    LiesOver C K (.inl Qν) (.inl P) 1 :=
  Risch.GK.BC.liesOver_named (Rat.castHom K) S₀ S C hmaxK hspK hw hP hν hνirr hdvd hπ hπirr hroot Qν hQν

/-- **K2.** `ν(s)` lies in the named place `Q ν`. -/
lemma mem_named (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    {π : PQ} {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {ν πν : Poly K} (hν : ν.leadingCoeff = 1) (hνirr : Irreducible (CPolynomial.toPoly ν))
    (hdvd : CPolynomial.toPoly ν ∣ CPolynomial.toPoly (mapP w.μ))
    (hπ : πν.leadingCoeff = 1) (hπirr : Irreducible (CPolynomial.toPoly πν))
    (hroot : nred ν (sevalQ ν 1 πν [mapP w.α]).head! = 0)
    (Qν : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K)))
    (hQν : Risch.GC.K.PlaceIs (C.baseChange K) (PlaceWK.bcAt S w ν πν) Qν.asIdeal) :
    aeval (Risch.GC.K.zOC hmaxK (w.resgen.map (mapP (K := K)))) (CPolynomial.toPoly ν) ∈ Qν.asIdeal :=
  Risch.GK.BC.mem_named (Rat.castHom K) S₀ S C hmaxK hw hν hνirr hdvd hπ hπirr hroot Qν hQν

/-- **K3.** Some factor `μₖ(s)` lies in any prime over `P`. -/
lemma exists_mem_over (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    {π : PQ} {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (μs : List (Poly K)) (hprod : CPolynomial.toPoly (mapP w.μ) = (μs.map CPolynomial.toPoly).prod)
    {Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {e : ℕ}
    (hlo : LiesOver C K (.inl Q') (.inl P) e) :
    ∃ ν ∈ μs, aeval (Risch.GC.K.zOC hmaxK (w.resgen.map (mapP (K := K)))) (CPolynomial.toPoly ν) ∈
      Q'.asIdeal :=
  Risch.GK.BC.exists_mem_over (Rat.castHom K) S₀ C hmax hmaxK hw hP μs hprod hlo

/-- **K4.** Every element of `OC_K` is `g(s)` modulo every prime over `P`, for one `g ∈ K[X]`. -/
lemma exists_gen (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    {π : PQ} {w : Risch.GC.K.PlaceWK ℚ W₀} (hw : Risch.GC.K.checkPlaceK S₀ C B π w = true)
    {P : HeightOneSpectrum (OC C)} (hP : Risch.GC.K.PlaceIs C w P.asIdeal)
    (z : Risch.GC.K.OC (C.baseChange K)) :
    ∃ g : K[X], ∀ (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))) (e : ℕ),
      LiesOver C K (.inl Q') (.inl P) e →
        z - aeval (Risch.GC.K.zOC hmaxK (w.resgen.map (mapP (K := K)))) g ∈ Q'.asIdeal :=
  Risch.GK.BC.exists_gen (Rat.castHom K) S₀ C hmax hmaxK hspK hw hP z

/-- **C6a-3-S4. Completeness, algebraically** (any curve, smooth or not): `OC_K` and `OC` are both spanned by `B`,
so `OC_K/P·OC_K ≅ κ(P) ⊗_ℚ K ≅ ∏ₖ K[t]/(μₖ)`. -/
theorem place_complete_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    CompleteBC S₀ S C B :=
  (Risch.GK.BC.RatC6a.completeBC_iff _ _ C B).2
    (Risch.GK.BC.place_complete_C (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S C B mc hmax hsp hmaxK hspK)

/-- **C6a-3-S5. Distinctness, algebraically.** -/
theorem place_distinct_C (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (mc : MaxCert) (hmax : Risch.GC.K.BasisFacts C B mc)
    (hsp : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule) :
    DistinctBC S₀ S C B :=
  Risch.GK.BC.place_distinct_C (Rat.castHom K) (Risch.GK.BC.RatC6a.isAlgebraic_rat hK) S₀ S C B mc hmax hsp hmaxK hspK

end Main

end Risch.GC.C6a
