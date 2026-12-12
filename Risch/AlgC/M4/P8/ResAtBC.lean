import Risch.AlgC.M4.P8.ResReadPK
import Risch.AlgC.M4.P8.ResDivPKEntry
import Risch.AlgC.M4.P7.WitKP

/-!
# ADR 0062 P8 (P8-S1): the residue at a place over a listed finite `Kᵢ`-place

At a `DPlace` `p` over the finite `K`-place `v` of `C_K` (via `τ`, index `e`), named by the base-changed witness
`bcAt w μₖ π` of a ℚ-place witness `w`: there is a root `θ` of `τ(μₖ)` (hence of `μ_w`) with `res_p g = e·r_w(θ)`,
`r_w = resPolyFinP inp w`. No descent to the ℚ-place: the multiplicity comes from the `K`-place check
(`ord φ(π(x)) = e·e_w`) and the root from P6's points (`overPlσP_iff_root` over `K`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt IsDedekindDomain Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7 Risch.AlgC.M4.P3 Risch.AlgC.M4.P4

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]
variable (K : Type) [Field K] [DecidableEq K] [CharZero K] [Fact (Irreducible (inp.C.baseChange K).toPolyK)]
  {W₀ W : Type} [Inhabited W₀] [Inhabited W]

lemma eval₂_mapP (τ : K →+* Ck) (q : PQ) (θ : Ck) :
    (tp (mapP (K := K) q)).eval₂ τ θ = (tp q).eval₂ (algebraMap ℚ Ck) θ := by
  rw [ebc_toPoly_mapP, eval₂_map, RingHom.ext_rat (τ.comp (Rat.castHom K)) (algebraMap ℚ Ck)]

lemma lget_map_mapP (l : List PQ) : lget (l.map (mapP (K := K))) 0 = mapP (lget l 0) := by
  cases l with
  | nil => simp [lget]
  | cons a t => simp [lget]

lemma eval₂_zero_of_dvd {A B : Type*} [CommRing A] [CommRing B] (τ : A →+* B) {q r : A[X]} (h : q ∣ r) (θ : B)
    (hq : q.eval₂ τ θ = 0) : r.eval₂ τ θ = 0 := by
  obtain ⟨c, rfl⟩ := h; rw [eval₂_mul, hq, zero_mul]

/-- **The residue at a place over a listed finite `K`-place.** -/
theorem res_at_bc (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (τ : K →+* Ck) (p : DPlace Ck L)
    (v : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange K))) {e : ℕ} (hpQ : DOverK K R τ p (.inl v) e)
    (S : IrrCertSystem K W) (B : OrderBasis K) (mc : MaxCert K)
    (hmax : Risch.GC.K.BasisFacts (inp.C.baseChange K) B mc) (π : Poly K) (hπirr : Irreducible (tp π))
    (hπV : tp π ∣ (tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ K))
    (w : Risch.GC.K.PlaceWK ℚ W₀) (hwm : (tp w.μ).Monic) (μk : Poly K)
    (hμ : tp μk ∣ (tp w.μ).map (algebraMap ℚ K))
    (pc : Risch.GC.K.PlaceCheck S (inp.C.baseChange K) B π (PlaceWK.bcAt S w μk π))
    (hpl : Risch.GC.K.PlaceIs (inp.C.baseChange K) (PlaceWK.bcAt S w μk π) v.asIdeal) :
    ∃ θ : Ck, ((tp μk).map τ).eval θ = 0 ∧ (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 ∧
      p.res R.gVal = (e : Ck) * (tp (resPolyFinP inp w)).eval₂ (algebraMap ℚ Ck) θ := by
  classical
  have hsmK : SmoothProjP (inp.C.baseChange K).n
      ((inp.C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
    have h := smoothProjP_curveMap (algebraMap ℚ K) inp.C hC
    rwa [← baseChange_eq_curveMap] at h
  obtain ⟨hx, -, hover⟩ := center_over_fin_K K R τ p v hpQ
  obtain ⟨θ, hθ, hαθ, hβθ⟩ := (overPlσP_iff_root τ (inp.C.baseChange K) hsmK B mc hmax π _ pc v hpl _ _).1 hover
  change (tp μk).eval₂ τ θ = 0 at hθ
  change _ = (tp (mapP w.α)).eval₂ τ θ at hαθ
  change _ = (tp (lget (w.ys.map mapP) 0)).eval₂ τ θ at hβθ
  rw [eval₂_mapP] at hαθ
  rw [lget_map_mapP, eval₂_mapP] at hβθ
  -- `θ` is a root of `μ_w`
  have hθw : (tp w.μ).eval₂ (algebraMap ℚ Ck) θ = 0 := by
    have := eval₂_zero_of_dvd τ hμ θ hθ
    rwa [eval₂_map, RingHom.ext_rat (τ.comp (algebraMap ℚ K)) (algebraMap ℚ Ck)] at this
  refine ⟨θ, by rw [eval_map]; exact hθ, hθw, ?_⟩
  -- the multiplicity of `x − x₀`
  obtain ⟨mp, hmp1, hmpo, -⟩ := (res_root_P hC hd R p).1 hx
  have hres := res_g_fin R hC hd p hx hmp1 hmpo
  -- `π(x)` at `p`: order `e·e_w`, value `0`
  have hval := val_pi_pc (inp.C.baseChange K) B π (PlaceWK.bcAt S w μk π) pc v hpl
  have hz0 : algebraMap (RatFunc K) (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (tp π)) ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply]
    exact (_root_.map_ne_zero_iff _ (Risch.GC.K.algebraMap_injective _)).2 hπirr.ne_zero
  have hord := hpQ.2 _ _ hz0 hval
  have hlt : Risch.GC.K.Place.val (inp.C.baseChange K) (.inl v)
      (algebraMap (RatFunc K) (FF (inp.C.baseChange K)) (algebraMap K[X] (RatFunc K) (tp π))) < 1 := by
    rw [hval, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]; exact_mod_cast pc.e_pos
  have hc0 := coeff_zero_of_DOverK K R τ p v hpQ _ hlt
  have hphi : p.φ (embRK K R τ (algebraMap (RatFunc K) (FF (inp.C.baseChange K))
      (algebraMap K[X] (RatFunc K) (tp π)))) = ((tp π).map τ).eval₂ HahnSeries.C (p.φ R.x) := by
    rw [← IsScalarTower.algebraMap_apply, embRK_poly, phi_poly, eval₂_map]
  rw [hphi] at hord hc0
  have hroot : ((tp π).map τ).eval ((p.φ R.x).coeff 0) = 0 := by
    rw [eval₂_map, (Risch.AlgC.M1.coeff_zero_eval₂ τ (p.φ R.x) hx (tp π)).2] at hc0
    rw [eval_map]; exact hc0
  have hsimple : (derivative ((tp π).map τ)).eval ((p.φ R.x).coeff 0) ≠ 0 := by
    have := (hπirr.separable.map (f := τ)).aeval_derivative_ne_zero (x := (p.φ R.x).coeff 0)
      (by rw [aeval_def, Algebra.algebraMap_self, eval₂_id]; exact hroot)
    rwa [aeval_def, Algebra.algebraMap_self, eval₂_id] at this
  have hne : p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0) ≠ 0 := by
    intro h0; rw [h0, HahnSeries.orderTop_zero] at hmpo; exact WithTop.top_ne_coe hmpo
  have hord2 := order_eval_simple (p.φ R.x) hx _ _ rfl hroot hsimple hne
  rw [hord2] at hord
  have hmpk : (mp : ℤ) = e * w.e := by
    have := hmpo; rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at this
    have h2 : (p.φ R.x - HahnSeries.C ((p.φ R.x).coeff 0)).order = mp := by exact_mod_cast this
    rw [← h2, hord]; rfl
  -- `V(x₀) = 0`
  have hVα : ((tp (hermP inp.C (gP inp)).r.d).map (algebraMap ℚ Ck)).eval ((p.φ R.x).coeff 0) = 0 := by
    have h := eval₂_zero_of_dvd τ hπV ((p.φ R.x).coeff 0) (by rw [← eval_map]; exact hroot)
    rwa [eval₂_map, RingHom.ext_rat (τ.comp (algebraMap ℚ K)) (algebraMap ℚ Ck), ← eval_map] at h
  have hres' : p.res R.gVal = (mp : Ck) * aEvalP inp ((p.φ R.x).coeff 0) ((p.φ R.y).coeff 0) := by
    rw [hres, if_pos hVα, aEvalP_eq hC hd _ _ hVα]; ring
  have hmpC : (mp : Ck) = (e : Ck) * (w.e : Ck) := by exact_mod_cast hmpk
  rw [hres', hmpC, resPolyFinP, CPolynomial.toPoly_mul, eval₂_mul, pC, CPolynomial.C_toPoly, eval₂_C,
    eval_modByMonic_root _ _ hwm θ hθw, eval_aList, ← hαθ, ← hβθ, map_natCast]
  ring

section Avg

open Risch.NumField

/-- **The averaging step**: at a root `θ` of `τ(μₖ)`, `π_ρ(e·r(θ)) = τ(e·Tr(r mod μₖ)/deg μₖ)`. -/
theorem avg_step (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (τ : NF P →+* Ck)
    (μk : Poly (NF P)) (hlc : μk.leadingCoeff = 1) (hirr : Irreducible (tp μk)) (θ : Ck)
    (hθ : ((tp μk).map τ).eval θ = 0) (hθint : IsIntegral ℚ θ) (r : PQ) (e : ℕ) :
    τ ((e : NF P) * (trK μk (nred μk (mapP r)) / (μk.natDegree : NF P))) =
      avgOver (τ NF.gen) ((e : Ck) * (tp r).eval₂ (algebraMap ℚ Ck) θ) := by
  classical
  have hρ : aeval (τ NF.gen) P.poly = 0 := by
    have h := congrArg τ (aeval_gen_poly P)
    rw [map_zero, aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_rat (τ.comp (algebraMap ℚ (NF P))) (algebraMap ℚ Ck)] at h
    rwa [aeval_def]
  have hτ := eq_embAt P τ hρ
  have hcast : τ.comp (Rat.castHom (NF P)) = algebraMap ℚ Ck := RingHom.ext_rat _ _
  have hvalg : IsAlgebraic ℚ (aeval θ (tp r)) := (isIntegral_aeval_rat hθint _).isAlgebraic
  have hρalg : IsAlgebraic ℚ (τ NF.gen) := ⟨P.poly, (Fact.out : Irreducible P.poly).ne_zero, hρ⟩
  rw [show ((e : ℕ) : Ck) = ((e : ℚ) : Ck) by push_cast; rfl, ← aeval_def, avgOver_smul _ _ _ hρalg hvalg]
  have hβ : ((tp μk).map (embAt P (τ NF.gen) hρ)).eval θ = 0 := by rw [← hτ]; exact hθ
  rw [avgOver_poly_root P (τ NF.gen) hρ μk hlc hirr θ hβ (tp r), ← hτ]
  have hfun : (fun y => ((tp (mapP (K := NF P) r)).map τ).eval y) = fun y => aeval y (tp r) := by
    funext y
    rw [ebc_toPoly_mapP, Polynomial.map_map, hcast, eval_map, aeval_def]
  rw [map_mul, map_natCast, map_div₀, map_natCast, trK_nred_map τ hlc hirr, hfun]
  push_cast; ring

end Avg

end Risch.AlgC.M4.P8
