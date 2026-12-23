import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M2.RB.ResDivKFib
import Risch.GK.BC.ResDivKSep

/-!
# ADR 0058 part B, B3: the semantics of `resDivNF`'s separators (S19K)

* `bcMap_vecL`: base change commutes with the coordinate map (`bcMap (vecL u) = vecL (u mapped)`);
  so a ℚ separator, mapped, lies in a `K`-place iff it lies in the ℚ-place below (`mapSep_mem_iff`);
* `vecL_polyAtCoords`: `polyAtCoords` computes `g(rg)` in coordinates; `polyAt_mem_iff`: at a checked
  witness's place, `g(rg)` is in the place iff `μ ∣ g` (the residue generator's value is `θ`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 IsDedekindDomain
open scoped Risch.GK.BC.RatInst

namespace Risch.AlgC.M2
section BC
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma bcMap_iota (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (p : Polynomial ℚ) :
    bcMap K C (algebraMap (Polynomial ℚ) (FF C) p) =
      algebraMap (Polynomial K) (FF (C.baseChange K)) (p.map (Rat.castHom K)) :=
  Risch.GK.BC.bcMap_iota (Rat.castHom K) C p

lemma bcMap_yval (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (u : List PQ) : bcMap K C (Risch.GC.K.yval C u) = Risch.GC.K.yval (C.baseChange K) (u.map (mapP (K := K))) :=
  Risch.GK.BC.bcMap_yval (Rat.castHom K) C u

lemma bcMap_bE (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (j : ℕ) :
    bcMap K C (Risch.GC.K.bE C B j) = Risch.GC.K.bE (C.baseChange K) (OrderBasis.bc (K := K) B) j :=
  Risch.GK.BC.bcMap_bE (Rat.castHom K) C B j

lemma bcMap_vecL (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (u : List PQ) :
    bcMap K C (vecL B C u) = Risch.GC.K.vecL (OrderBasis.bc (K := K) B) (C.baseChange K) (u.map (mapP (K := K))) :=
  Risch.GK.BC.bcMap_vecL (Rat.castHom K) C B u
end BC

section Poly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma vecL_ladd (u v : List (Poly K)) :
    Risch.GC.K.vecL B C (ladd u v) = Risch.GC.K.vecL B C u + Risch.GC.K.vecL B C v :=
  Risch.GK.BC.vecL_ladd u v

lemma vecL_zeros (n : ℕ) : Risch.GC.K.vecL B C ((List.range n).map fun _ => (0 : Poly K)) = 0 :=
  Risch.GK.BC.vecL_zeros n

lemma polyAt_foldl (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) (m : ℕ)
    (acc : List (Poly K)) :
    Risch.GC.K.vecL B C ((List.range m).reverse.foldl (fun acc t =>
      ladd (prodCoords C.n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one)) acc) =
      Risch.GC.K.vecL B C acc * Risch.GC.K.vecL B C rg ^ m +
        ∑ t ∈ Finset.range m, algebraMap K (FF C) (g.coeff t) * Risch.GC.K.vecL B C rg ^ t :=
  Risch.GK.BC.polyAt_foldl hmax g rg m acc

/-- **`polyAtCoords` computes `g(rg)`** in coordinates. -/
lemma vecL_polyAtCoords (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) :
    Risch.GC.K.vecL B C (polyAtCoords C.n mc g rg) =
      (CPolynomial.toPoly g).eval₂ (algebraMap K (FF C)) (Risch.GC.K.vecL B C rg) :=
  Risch.GK.BC.vecL_polyAtCoords hmax g rg
end Poly

section Mem
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma zOC_polyAtCoords (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) :
    Risch.GC.K.zOC hmax (polyAtCoords C.n mc g rg) =
      (CPolynomial.toPoly g).eval₂ (algebraMap K (Risch.GC.K.OC C)) (Risch.GC.K.zOC hmax rg) :=
  Risch.GK.BC.zOC_polyAtCoords hmax g rg

/-- **Membership of `g(rg)` at a checked witness's place:** iff `g` vanishes at the residue
generator's value `θ` (the root of `μ`). -/
lemma polyAt_mem_iff (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : Risch.GC.K.PlaceWK K W}
    (hx : Risch.GC.K.checkPlaceK S C B π x = true) {Q : Ideal (Risch.GC.K.OC C)}
    (hQ : Risch.GC.K.PlaceIs C x Q) (g : Poly K) :
    Risch.GC.K.zOC hmax (polyAtCoords C.n mc g x.resgen) ∈ Q ↔
      AdjoinRoot.mk (CPolynomial.toPoly x.μ) (CPolynomial.toPoly g) = 0 :=
  Risch.GK.BC.polyAt_mem_iff hmax hx hQ g

/-- **A mapped ℚ separator** lies in a `K`-place over `P` iff the ℚ separator lies in `P`. -/
lemma mapSep_mem_iff (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc (K := K) B) (MaxCert.bc mc))
    {Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {P : HeightOneSpectrum (OC C)} {e : ℕ}
    (hlo : LiesOver C K (.inl Q) (.inl P) e) (u : List PQ) :
    Risch.GC.K.zOC hmaxK (u.map (mapP (K := K))) ∈ Q.asIdeal ↔ Risch.GC.K.zOC hmax u ∈ P.asIdeal :=
  Risch.GK.BC.mapSep_mem_iff (Rat.castHom K) C hmax hmaxK
    ⟨hlo.1, fun z => by rw [Risch.K0.Wrap.placeVal_eq]; exact hlo.2 z⟩ u

end Mem

end Risch.AlgC.M2
