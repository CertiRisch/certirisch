import Risch.AlgC.M2.RB.ResDivK
import Risch.AlgC.M2.RB.ResDivKFib

/-!
# ADR 0058 part B, B3: the semantics of `resDivNF`'s separators (S19K)

* `bcMap_vecL`: base change commutes with the coordinate map (`bcMap (vecL u) = vecL (u mapped)`);
  so a ℚ separator, mapped, lies in a `K`-place iff it lies in the ℚ-place below (`mapSep_mem_iff`);
* `vecL_polyAtCoords`: `polyAtCoords` computes `g(rg)` in coordinates; `polyAt_mem_iff`: at a checked
  witness's place, `g(rg)` is in the place iff `μ ∣ g` (the residue generator's value is `θ`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 IsDedekindDomain

namespace Risch.AlgC.M2
section BC
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma bcMap_iota (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (p : Polynomial ℚ) :
    bcMap K C (algebraMap (Polynomial ℚ) (FF C) p) =
      algebraMap (Polynomial K) (FF (C.baseChange K)) (p.map (Rat.castHom K)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C),
    bcMap_algebraMap, ratBC_algebraMap, ← IsScalarTower.algebraMap_apply]

lemma bcMap_yval (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (u : List PQ) : bcMap K C (Risch.GC.K.yval C u) = Risch.GC.K.yval (C.baseChange K) (u.map (mapP (K := K))) := by
  rw [Risch.GC.K.yval_eq_sum C u u.length le_rfl,
    Risch.GC.K.yval_eq_sum (C.baseChange K) _ u.length (by simp), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, bcMap_y, bcMap_iota, cbc_lget_map, ebc_toPoly_mapP]

lemma bcMap_bE (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (j : ℕ) :
    bcMap K C (Risch.GC.K.bE C B j) = Risch.GC.K.bE (C.baseChange K) (OrderBasis.bc (K := K) B) j := by
  unfold Risch.GC.K.bE
  rw [map_mul, map_inv₀, bcMap_yval, bcMap_iota]
  have h1 : (OrderBasis.bc (K := K) B).den = B.den.map mapP := rfl
  have h2 : (OrderBasis.bc (K := K) B).num = B.num.map (·.map mapP) := rfl
  rw [h1, h2, cbc_lget_map, ebc_toPoly_mapP]
  congr 3
  rw [show ([] : List (Poly K)) = List.map (mapP (K := K)) [] from rfl, List.getD_map]

lemma bcMap_vecL (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (B : OrderBasis) (u : List PQ) :
    bcMap K C (vecL B C u) = Risch.GC.K.vecL (OrderBasis.bc (K := K) B) (C.baseChange K) (u.map (mapP (K := K))) := by
  unfold vecL Risch.GC.K.vecL
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, bcMap_iota, cbc_lget_map, ebc_toPoly_mapP]
  congr 1
  exact bcMap_bE C B i
end BC

section Poly
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma vecL_ladd (u v : List (Poly K)) :
    Risch.GC.K.vecL B C (ladd u v) = Risch.GC.K.vecL B C u + Risch.GC.K.vecL B C v := by
  simp only [Risch.GC.K.vecL, Risch.GC.K.lget_ladd, CPolynomial.toPoly_add, add_smul,
    Finset.sum_add_distrib]

lemma vecL_zeros (n : ℕ) : Risch.GC.K.vecL B C ((List.range n).map fun _ => (0 : Poly K)) = 0 := by
  simp only [Risch.GC.K.vecL]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : lget ((List.range n).map fun _ => (0 : Poly K)) i = 0 := by
    unfold lget; by_cases h : (i : ℕ) < n
    · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
    · rw [List.getD_eq_default _ _ (by simpa using h)]
  rw [this, CPolynomial.toPoly_zero, zero_smul]

lemma polyAt_foldl (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) (m : ℕ)
    (acc : List (Poly K)) :
    Risch.GC.K.vecL B C ((List.range m).reverse.foldl (fun acc t =>
      ladd (prodCoords C.n mc acc rg) (lscale (CPolynomial.C (g.coeff t)) mc.one)) acc) =
      Risch.GC.K.vecL B C acc * Risch.GC.K.vecL B C rg ^ m +
        ∑ t ∈ Finset.range m, algebraMap K (FF C) (g.coeff t) * Risch.GC.K.vecL B C rg ^ t := by
  induction m generalizing acc with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, vecL_ladd, show prodCoords C.n mc acc rg = cmul mc C.n acc rg from rfl,
      Risch.GC.K.vecL_cmul hmax, Risch.GC.K.vecL_lscale, Risch.GC.K.vecL_one hmax, mul_one,
      CPolynomial.C_toPoly, Finset.sum_range_succ]
    have : algebraMap (Polynomial K) (FF C) (Polynomial.C (g.coeff m)) = algebraMap K (FF C) (g.coeff m) := by
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    rw [this]; ring

/-- **`polyAtCoords` computes `g(rg)`** in coordinates. -/
lemma vecL_polyAtCoords (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) :
    Risch.GC.K.vecL B C (polyAtCoords C.n mc g rg) =
      (CPolynomial.toPoly g).eval₂ (algebraMap K (FF C)) (Risch.GC.K.vecL B C rg) := by
  unfold polyAtCoords
  rw [polyAt_foldl hmax, vecL_zeros, zero_mul, zero_add, Polynomial.eval₂_eq_sum_range,
    ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [CPolynomial.coeff_toPoly]
end Poly

section Mem
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {S : IrrCertSystem K W}
variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

lemma zOC_polyAtCoords (hmax : Risch.GC.K.BasisFacts C B mc) (g : Poly K) (rg : List (Poly K)) :
    Risch.GC.K.zOC hmax (polyAtCoords C.n mc g rg) =
      (CPolynomial.toPoly g).eval₂ (algebraMap K (Risch.GC.K.OC C)) (Risch.GC.K.zOC hmax rg) := by
  apply Subtype.ext
  show Risch.GC.K.vecL B C _ = _
  rw [vecL_polyAtCoords hmax]
  change _ = (Risch.GC.K.OC C).val.toRingHom _
  rw [Polynomial.hom_eval₂]
  rfl

/-- **Membership of `g(rg)` at a checked witness's place:** iff `g` vanishes at the residue
generator's value `θ` (the root of `μ`). -/
lemma polyAt_mem_iff (hmax : Risch.GC.K.BasisFacts C B mc) {π : Poly K} {x : Risch.GC.K.PlaceWK K W}
    (hx : Risch.GC.K.checkPlaceK S C B π x = true) {Q : Ideal (Risch.GC.K.OC C)}
    (hQ : Risch.GC.K.PlaceIs C x Q) (g : Poly K) :
    Risch.GC.K.zOC hmax (polyAtCoords C.n mc g x.resgen) ∈ Q ↔
      AdjoinRoot.mk (CPolynomial.toPoly x.μ) (CPolynomial.toPoly g) = 0 := by
  have pc := Risch.GC.K.placeCheck_of hx
  have : Fact (Irreducible (CPolynomial.toPoly x.μ)) := ⟨S.sound _ _ pc.μIrr⟩
  have hμm := Risch.GC.K.monic_of_lc pc.μlc
  obtain ⟨ε, hε, hv⟩ := hQ
  rw [Risch.GC.K.eq_placeW hmax pc hε hv, Risch.GC.K.mem_placeIdeal_iff, zOC_polyAtCoords hmax,
    Polynomial.hom_eval₂, Polynomial.hom_eval₂ _ _ PowerSeries.constantCoeff]
  have hT : x.ys.length ≤ max (x.M + 1) (x.ys.length + 1) := by omega
  have hr := Risch.GC.K.resgen_value hε hmax hμm hT x.resgen pc.resgen.1.1 pc.resgen.2
  rw [show (PowerSeries.constantCoeff : PowerSeries (Risch.GC.K.Kμ x.μ) →+* _).comp
      ((Risch.GC.K.sigmaW hε).comp (algebraMap K (Risch.GC.K.OC C))) = algebraMap K (Risch.GC.K.Kμ x.μ) from ?_]
  · erw [hr]
    rw [← Polynomial.aeval_def, AdjoinRoot.aeval_eq]
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [IsScalarTower.algebraMap_apply K (Polynomial K) (Risch.GC.K.OC C), Risch.GC.K.sigma_algebraMap]
    simp only [Risch.GC.K.rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← Polynomial.C_eq_algebraMap, Polynomial.aeval_C, PowerSeries.algebraMap_apply,
      PowerSeries.constantCoeff_C]

/-- **A mapped ℚ separator** lies in a `K`-place over `P` iff the ℚ separator lies in `P`. -/
lemma mapSep_mem_iff (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    {B : OrderBasis} {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc)
    (hmaxK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc (K := K) B) (MaxCert.bc mc))
    {Q : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange K))} {P : HeightOneSpectrum (OC C)} {e : ℕ}
    (hlo : LiesOver C K (.inl Q) (.inl P) e) (u : List PQ) :
    Risch.GC.K.zOC hmaxK (u.map (mapP (K := K))) ∈ Q.asIdeal ↔ Risch.GC.K.zOC hmax u ∈ P.asIdeal := by
  rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF (C.baseChange K)),
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := FF C)]
  have h1 : ((Risch.GC.K.zOC hmaxK (u.map (mapP (K := K))) : FF (C.baseChange K))) =
      bcMap K C ((Risch.GC.K.zOC hmax u : FF C)) := by
    show Risch.GC.K.vecL _ _ _ = bcMap K C (Risch.GC.K.vecL B C u)
    rw [← bcMap_vecL]; rfl
  have hne : e ≠ 0 := by have := hlo.1; omega
  convert (pow_lt_one_iff_of_nonneg zero_le hne :
    (P.valuation (FF C) (Risch.GC.K.zOC hmax u : FF C)) ^ e < 1 ↔ _) using 2
  have h2 := hlo.2 ((Risch.GC.K.zOC hmax u : FF C))
  change Q.valuation (FF (C.baseChange K)) _ = P.valuation (FF C) _ ^ e at h2
  · rw [← h2, ← h1]
    rfl
  · rfl
end Mem

end Risch.AlgC.M2
