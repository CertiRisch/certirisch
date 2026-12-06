import Risch.AlgC.M3.ResDivNF3Basic
import Risch.AlgC.M3.ResDivInfPlK3

/-!
# ADR 0060 stage S3: M3-K1 `res_resDivNFU3` (M2-S19K's residue relation on K1, over the joined list)

At a finite `Kᵢ`-place: milestone 2's argument (`res_listed_gen_of`, `res_zero_unlisted_of`, `b2_local_w_of`,
generalized in place) on `resDivOf3`'s finite fibres. At a `Kᵢ`-place at infinity `(w_q, μₖ)`: the
residue is `e·β(u_p)`, `u_p` a root of `τ(μₖ)` (or the place's constant value), and the averaged reading is
`Tr(r_q mod μₖ)/deg μₖ`.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain
open scoped Differential

namespace Risch.AlgC.M3

local notation "tp" => CPolynomial.toPoly

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]

set_option maxHeartbeats 1600000 in
/-- **The residue relation at a `Kᵢ`-place at infinity.** -/
theorem res_resDivNFU3'_inf (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField3 inp i) →+* Ck)
    (p : DPlace Ck L) (w : Risch.GC.K.InfPlace (inp.C.baseChange (NF (resField3 inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (resField3 inp i)) R τ p (.inr w) e) :
    ∃ a : NF (resField3 inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
      ((resDivNFU3' F inp i).1 : ℚ) *
          (if hk : k < (resField3 inp i).d then a.coord ⟨k, hk⟩ else 0) =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i)))
          (resDivNFU3' F inp i).2.1 ((resDivNFU3' F inp i).2.2.getD k default) (.inr w) : ℚ) := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  -- the checked support over `Kᵢ` names the place
  have hsK := suppFacts_resDivNFU3 F inp i hS (F (resField3 inp i)).toIrrCert
  have hmK := resDivNFU3'_checkMults F inp i hS.1 k hk
  obtain ⟨i0, hi0, hw0⟩ := Risch.GC.K.inf_listed_of _ hsK w
  rw [Risch.GC.K.wdivFun_inr_of _ hsK hmK i0 hi0 w hw0]
  have hws := plK_ws (F (resField3 inp i)).toIrrCert (F (resField3 inp i))
    ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) pXK
  have hinf := resDivNFU3'_inf F inp i
  have hpl_len : (plK (F (resField3 inp i)) ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf,
      (resDivOf3 F inp).2.2.inf) pXK).length = (resDivNFU3' F inp i).2.1.inf.places.length := by
    rw [hinf]; show _ = (List.map Prod.fst (b2_H _ _ _ pXK)).length; rw [hws, List.length_map]
  have hi0' : i0 < (plK (F (resField3 inp i)) ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf,
      (resDivOf3 F inp).2.2.inf) pXK).length := by rw [hpl_len]; exact hi0
  obtain ⟨A, hA⟩ : ∃ A, A = (plK (F (resField3 inp i)) ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf,
      (resDivOf3 F inp).2.2.inf) pXK).getD i0 (0, 0) := ⟨_, rfl⟩
  obtain ⟨hA1, hA2, hA3⟩ := mem_plK (getD_mem_of_lt (d := (0, 0)) hi0')
  rw [← hA] at hA1 hA2 hA3
  have hplace : (resDivNFU3' F inp i).2.1.inf.places.get ⟨i0, hi0⟩ =
      PlaceWK.bcAt (F (resField3 inp i)).toIrrCert
        ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.getD A.1 default) A.2 pXK := by
    have h1 : (resDivNFU3' F inp i).2.1.inf.places = (List.map Prod.fst (b2_H (F (resField3 inp i)).toIrrCert
        (F (resField3 inp i)) ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) pXK)) := by
      rw [hinf]
    simp only [List.get_eq_getElem]
    rw [List.getElem_of_eq h1, List.getElem_of_eq hws, List.getElem_map, hA, List.getD_eq_getElem _ _ hi0']
  -- the ℚ witness: the place of the factor `q`
  have hlenQ : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length = (infFactors3 (infData3 inp.C)).length := by
    simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, resDivOf3_s, fibreInfOf3_places]
  have hAq : A.1 < (infFactors3 (infData3 inp.C)).length := by rw [← hlenQ]; exact hA1
  have hzq : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.getD A.1 default =
      Risch.GC.K.PlaceW.toK (infWq3 (infData3 inp.C) (infN3 (infData3 inp.C)) ((infFactors3 (infData3 inp.C))[A.1])) := by
    rw [List.getD_eq_getElem _ _ hA1]
    simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, resDivOf3_s, fibreInfOf3_places]
  obtain ⟨T, s0, t0, hT, hbT, hn2, hd2⟩ := kumSqf_data hS.1
  obtain ⟨hfac, -, -⟩ := infFactors3_facts hS.1
  obtain ⟨hqlc, hqirr, hqK⟩ := hfac _ (List.getElem_mem hAq)
  obtain ⟨-, hDn, he1, heg, -⟩ := inf3_ctx hS.1
  have hg1 : 0 < (infData3 inp.C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  obtain ⟨μ, B, rg, heq, hμlc, hμirr, hμd, h0, hrg⟩ := infWq3_spec (C := inp.C) (infN3 (infData3 inp.C)) _ hqlc hqirr hqK hDn hg1
  have hβ : ev μ B ^ (infData3 inp.C).g = algebraMap ℚ (Kμ μ) (infData3 inp.C).ℓ := by
    obtain ⟨c, hc⟩ := hqK
    have := congrArg (Polynomial.aeval (ev μ B)) hc
    rw [map_mul, h0, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact sub_eq_zero.1 this
  haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hA2' : A.2 ∈ b2_facs (F (resField3 inp i)) (mapP μ) := by
    have := hA2; rw [show ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf).1 =
      (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf from rfl, hzq, heq] at this; exact this
  have hne := b2_mapP_ne_zero (K := NF (resField3 inp i)) hμlc
  have hX : (resDivNFU3' F inp i).2.1.inf.places.get ⟨i0, hi0⟩ =
      PlaceWK.bcAt (F (resField3 inp i)).toIrrCert (Risch.GC.K.PlaceW.toK (infW3 (infData3 inp.C) (infN3 (infData3 inp.C)) μ B rg)) A.2 pXK := by
    rw [hplace, hzq, heq]
  obtain ⟨v0, εK, hεK, -, huniq, hbr⟩ := Risch.GC.K.val_bridge_of _ _ _ hsK.inf _ hsK.fibInf ⟨i0, hi0⟩
  have hv : w.1 = v0 := (huniq w.1).1 hw0
  obtain ⟨hxv, hqv⟩ := infK_witness_vals hS.1 hT (F (resField3 inp i)).toIrrCert _ μ B rg hμlc hβ h0 A.2
    (b2_facs_lc _ hne hA2') (b2_facs_irr _ hne hA2') (b2_facs_dvd _ hne hA2') hsK.inf v0 _ hX εK hεK hbr
  have hval : ∀ a : FF (inp.C.baseChange (NF (resField3 inp i))),
      Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) a =
        Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))).atInf (.inl v0)
          (Risch.GC.K.phiInf (inp.C.baseChange (NF (resField3 inp i))) a) := by
    intro a; rw [← hv]; rfl
  -- `x`: order `−e·e_q` at `p`
  have hembx : embRK (NF (resField3 inp i)) R τ (xF (inp.C.baseChange (NF (resField3 inp i)))) = R.x := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, eval₂_X]
  have hx0 : xF (inp.C.baseChange (NF (resField3 inp i))) ≠ 0 := Risch.GC.K.xF_ne_zero _
  have hxord := hpQ.2 (xF (inp.C.baseChange (NF (resField3 inp i)))) (-((infData3 inp.C).e : ℤ)) hx0 (by
    rw [hval, Risch.GC.K.phiInf_xF]
    show v0.valuation _ (xF _)⁻¹ = _
    have hxv' : v0.valuation (FF (inp.C.baseChange (NF (resField3 inp i))).atInf)
        (xF (inp.C.baseChange (NF (resField3 inp i))).atInf) = WithZero.exp (-((infData3 inp.C).e : ℤ)) := hxv
    rw [map_inv₀, hxv', ← WithZero.exp_neg, neg_neg])
  rw [hembx] at hxord
  have hφx0 : p.φ R.x ≠ 0 := by
    rw [← hembx]; exact (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hx0)
  have he1' : 1 ≤ e := hpQ.1
  have hneg : (p.φ R.x).order < 0 := by
    rw [hxord]; have : (1 : ℤ) ≤ (infData3 inp.C).e := by exact_mod_cast he1
    have : (1 : ℤ) ≤ e := by exact_mod_cast he1'
    nlinarith
  obtain ⟨E', hE'1, hEe, hres⟩ := res_inf_eq hS.1 hS.2 hlen hT R p hneg
  obtain ⟨T', hT', -, -, -, hD3⟩ := infData3_facts hS.1
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hDe : (infData3 inp.C).e = inp.C.n / Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hDg : (infData3 inp.C).g = Nat.gcd inp.C.n T'.natDegree := by rw [hD3]
  have hE'e : E' = e := by
    rw [hxord, ← hDe] at hEe
    have : ((infData3 inp.C).e : ℤ) * E' = ((infData3 inp.C).e : ℤ) * e := by rw [← hEe]; ring
    exact_mod_cast (Int.eq_of_mul_eq_mul_left (by omega) this)
  -- `V` and `u_p`
  have hEpos : 0 < -(p.φ R.x).order := by omega
  have hxT : (p.φ R.x).orderTop = ((-(-(p.φ R.x).order) : ℤ) : WithTop ℤ) := by
    rw [neg_neg]; exact (HahnSeries.order_eq_orderTop_of_ne_zero hφx0).symm
  obtain ⟨-, hVo, -, hug⟩ := infV_facts hS.1 hT' R p hEpos hxT
  have hV0 : (0 : WithTop ℤ) ≤ (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
      p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))).orderTop := by rw [hVo]
  have hphiQ : ∀ (P0 : ℚ[X]) (z : FF (inp.C.baseChange (NF (resField3 inp i)))),
      p.φ (embRK (NF (resField3 inp i)) R τ (P0.eval₂ (algebraMap ℚ _) z)) =
        P0.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck)) (p.φ (embRK _ R τ z)) := by
    intro P0 z
    rw [show p.φ (embRK _ R τ (P0.eval₂ (algebraMap ℚ _) z)) =
      (p.φ.comp (embRK _ R τ)) (P0.eval₂ (algebraMap ℚ _) z) from rfl, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_rat _ _
  have hembu : p.φ (embRK (NF (resField3 inp i)) R τ (yF (inp.C.baseChange (NF (resField3 inp i))) ^ (infData3 inp.C).e *
      ((xF (inp.C.baseChange (NF (resField3 inp i)))) ^ (T'.natDegree / (infData3 inp.C).g))⁻¹)) =
      p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
        p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ)) := by
    rw [map_mul, map_pow, map_inv₀, map_pow, map_mul, map_pow, map_inv₀, map_pow, embRK_y, hembx, hDe, hDg,
      zpow_neg, zpow_natCast]
  -- `q(u_p) = 0`
  have hqu : (tp ((infFactors3 (infData3 inp.C))[A.1])).eval₂ (algebraMap ℚ Ck)
      ((p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
        p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))).coeff 0) = 0 := by
    have hqdeg : ((infFactors3 (infData3 inp.C))[A.1]).natDegree ≤ (infData3 inp.C).g := by
      have h1 := Polynomial.natDegree_le_of_dvd hqK (Polynomial.X_pow_sub_C_ne_zero hg1 _)
      rw [Polynomial.natDegree_X_pow_sub_C] at h1
      rw [CPolynomial.natDegree_toPoly]; exact h1
    rcases Nat.lt_or_ge ((infFactors3 (infData3 inp.C))[A.1]).natDegree (infData3 inp.C).g with hlt | hge
    · set a := (tp ((infFactors3 (infData3 inp.C))[A.1])).eval₂ (algebraMap ℚ (FF (inp.C.baseChange (NF (resField3 inp i)))))
        (yF (inp.C.baseChange (NF (resField3 inp i))) ^ (infData3 inp.C).e *
          ((xF (inp.C.baseChange (NF (resField3 inp i)))) ^ (T'.natDegree / (infData3 inp.C).g))⁻¹) with ha
      have hφa : p.φ (embRK _ R τ a) = (tp ((infFactors3 (infData3 inp.C))[A.1])).eval₂
          ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp (algebraMap ℚ Ck))
          (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
            p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))) := by
        rw [ha, hphiQ, hembu]
      obtain ⟨-, hφac⟩ := coeff_zero_eval₂ (algebraMap ℚ Ck) _ hV0 (tp ((infFactors3 (infData3 inp.C))[A.1]))
      rw [← hφa] at hφac
      rw [← hφac]
      by_cases ha0 : a = 0
      · rw [ha0, map_zero, map_zero, HahnSeries.coeff_zero]
      have hvne : Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) a ≠ 0 := by
        simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 ha0)
      have hord := hpQ.2 a (-WithZero.log (Risch.GC.K.Place.val _ (.inr w) a)) ha0
        (by rw [neg_neg, WithZero.exp_log hvne])
      have hlt1 : Risch.GC.K.Place.val _ (.inr w) a < 1 := by rw [hval]; exact hqv hlt
      have hj : 0 < -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) a) := by
        have : WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) a) < 0 := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_log hvne, WithZero.exp_zero]; exact hlt1
        omega
      have hφ0 : p.φ (embRK _ R τ a) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 ha0)
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, hord]
      have : (1 : ℤ) ≤ e := by exact_mod_cast he1'
      exact_mod_cast (show (0 : ℤ) < e * -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i)))
        (.inr w) a) by positivity)
    · have hqe : tp ((infFactors3 (infData3 inp.C))[A.1]) = X ^ (Nat.gcd inp.C.n T'.natDegree) -
          Polynomial.C T'.leadingCoeff := by
        have hDℓ : (infData3 inp.C).ℓ = T'.leadingCoeff := by rw [hD3]
        have hqK' := hqK
        rw [hDg, hDℓ] at hqK'
        have hm : (tp ((infFactors3 (infData3 inp.C))[A.1])).Monic := monic_of_lc hqlc
        have hdq : (tp ((infFactors3 (infData3 inp.C))[A.1])).natDegree = Nat.gcd inp.C.n T'.natDegree := by
          rw [← CPolynomial.natDegree_toPoly, ← hDg]; omega
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hm
          (Polynomial.monic_X_pow_sub_C _ (by rw [← hDg]; omega)) hqK' (by rw [Polynomial.natDegree_X_pow_sub_C, hdq])).symm
      rw [hqe, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hug, sub_self]
  -- the `K`-polynomial `μₖ` at `p`
  have hphiK : ∀ (P0 : (NF (resField3 inp i))[X]) (z : FF (inp.C.baseChange (NF (resField3 inp i)))),
      p.φ (embRK (NF (resField3 inp i)) R τ (P0.eval₂ (algebraMap (NF (resField3 inp i)) _) z)) =
        P0.eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ) (p.φ (embRK _ R τ z)) := by
    intro P0 z
    rw [show p.φ (embRK _ R τ (P0.eval₂ (algebraMap _ _) z)) =
      (p.φ.comp (embRK _ R τ)) (P0.eval₂ (algebraMap _ _) z) from rfl, Polynomial.hom_eval₂]
    congr 1
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply]
    rw [show algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i)))) c =
      algebraMap (NF (resField3 inp i))[X] (FF _) (Polynomial.C c) from
      (IsScalarTower.algebraMap_apply _ (NF (resField3 inp i))[X] _ c), embRK_poly, eval₂_C,
      RingHom.comp_apply, p.φ_C]
  obtain ⟨θ, hθμ, hθint, hθval⟩ : ∃ θ : Ck, ((tp A.2).map τ).eval θ = 0 ∧ IsIntegral ℚ θ ∧
      evθ θ (evK ((infFactors3 (infData3 inp.C))[A.1]) pX (ofList (betaInf3 inp))) =
        evalU (Nat.gcd inp.C.n T'.natDegree) (betaInf3 inp)
          ((p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
            p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))).coeff 0) := by
    have hqm : (tp ((infFactors3 (infData3 inp.C))[A.1])).Monic := monic_of_lc hqlc
    have hlenβ : (betaInf3 inp).length = Nat.gcd inp.C.n T'.natDegree := by
      rw [betaInf3_eq hT', List.length_map, List.length_range]
    -- `r(u_p) = β(u_p)` at the root `u_p` of `q`
    have hrup : evθ ((p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
        p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))).coeff 0)
          (evK ((infFactors3 (infData3 inp.C))[A.1]) pX (ofList (betaInf3 inp))) =
        evalU (Nat.gcd inp.C.n T'.natDegree) (betaInf3 inp)
          ((p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
            p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))).coeff 0) := by
      rw [eval_evK hqm hqu, evalU_eq_cval _ _ hlenβ]
      simp only [evθ, M1.toPoly_pX, eval₂_X, eval_map, cval]
    rcases hrg with ⟨hμX, -⟩ | ⟨hev, hrgu, hg2⟩
    · -- linear `q`: `μₖ = x`, `θ = 0`, `r` a constant
      have hAX : A.2 = pXK := by
        have := hA2'; rw [hμX, b2_facs_pX, List.mem_singleton] at this; exact this
      have hq1 : ((infFactors3 (infData3 inp.C))[A.1]).natDegree = 1 := by rw [← hμd, hμX]; exact pX_natDegree
      refine ⟨0, by rw [hAX, show tp (pXK : Poly (NF (resField3 inp i))) = X from CPolynomial.X_toPoly,
        Polynomial.map_X, eval_X], isIntegral_zero, ?_⟩
      rw [← hrup]
      have hr0 : (tp (evK ((infFactors3 (infData3 inp.C))[A.1]) pX (ofList (betaInf3 inp)))).natDegree = 0 := by
        unfold M1.evK
        rw [toPoly_nred_monic hqlc]
        have hq1' : (tp ((infFactors3 (infData3 inp.C))[A.1])).natDegree = 1 := by
          rw [← CPolynomial.natDegree_toPoly]; exact hq1
        have := Polynomial.natDegree_modByMonic_lt (tp (((List.range ((ofList (betaInf3 inp)).natDegree + 1)).map
          fun i => pC ((ofList (betaInf3 inp)).coeff i) * pX ^ i).sum)) hqm (by
            intro h1; rw [h1, natDegree_one] at hq1'; omega)
        omega
      unfold evθ
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr0, eval₂_C, eval₂_C]
    · -- `deg q ≥ 2`: `θ = u_p`, a root of `τ(μₖ)` (the residue generator `u` at the place)
      refine ⟨_, ?_, ⟨_, hqm, hqu⟩, hrup⟩
      obtain ⟨X', hX'def⟩ : ∃ X', X' = (resDivNFU3' F inp i).2.1.inf.places.get ⟨i0, hi0⟩ := ⟨_, rfl⟩
      have hXX : X' = PlaceWK.bcAt (F (resField3 inp i)).toIrrCert
          (Risch.GC.K.PlaceW.toK (infW3 (infData3 inp.C) (infN3 (infData3 inp.C)) μ B rg)) A.2 pXK := hX'def.trans hX
      have hXμ : X'.μ = A.2 := by rw [hXX]; rfl
      have hXrg : X'.resgen = (uvec inp.C.n (infData3 inp.C).e 1).map (mapP (K := NF (resField3 inp i))) := by
        rw [hXX, ← hrgu]; rfl
      have hxc : Risch.GC.K.checkPlaceK (F (resField3 inp i)).toIrrCert (inp.C.baseChange (NF (resField3 inp i))).atInf
          (OrderBasis.bc (biInf inp.C)) (resDivNFU3' F inp i).2.1.inf.π X' = true := by
        rw [hX'def]; exact (Risch.GC.K.checkFibre_spec hsK.fibInf).1 _ (List.get_mem _ _)
      have hvμ : Risch.GC.K.PlaceIs (inp.C.baseChange (NF (resField3 inp i))).atInf X' w.1.asIdeal := by
        rw [hX'def]; exact hw0
      have hmem := (polyAt_mem_iff hsK.inf hxc hvμ A.2).2 (by rw [hXμ]; exact AdjoinRoot.mk_self)
      rw [hXrg] at hmem
      -- `z_rg = wᵉ/t^{r'}`
      obtain ⟨-, hDn', he1'', heg', -, -, -, -, -, -, -, -, -, hdenT, -, hmul, -⟩ := inf3_ctx hS.1
      have hen : (infData3 inp.C).e < inp.C.n := by
        rw [← hDn', ← heg']; exact lt_mul_of_one_lt_right (by omega) (by omega)
      have hzrg : ((Risch.GC.K.zOC hsK.inf ((uvec inp.C.n (infData3 inp.C).e 1).map (mapP (K := NF (resField3 inp i))))) :
          FF (inp.C.baseChange (NF (resField3 inp i))).atInf) =
          yF (inp.C.baseChange (NF (resField3 inp i))).atInf ^ (infData3 inp.C).e *
            ((xF (inp.C.baseChange (NF (resField3 inp i))).atInf) ^ (infData3 inp.C).r')⁻¹ := by
        show Risch.GC.K.vecL _ _ _ = _
        rw [Risch.GC.K.vecL, Risch.GC.K.bv_eq_elem hsK.inf]
        rw [Finset.sum_eq_single ⟨(infData3 inp.C).e, hen⟩]
        · rw [biInf_elemK _ ((infData3 inp.C).r') (by
            rw [hdenT _ hen]; have := hmul 1; rw [one_mul, one_mul] at this; rw [this])]
          simp [lget, uvec, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hen]
        · intro j _ hj
          have hj' : (j : ℕ) ≠ (infData3 inp.C).e := fun h => hj (Fin.ext h)
          simp [lget, uvec, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (show (j : ℕ) < inp.C.n from j.2), hj']
        · intro h; exact absurd (Finset.mem_univ _) h
      -- the element `μₖ(yᵉ/x^{d'})` of `FF C_K` lies in the place
      set b := yF (inp.C.baseChange (NF (resField3 inp i))) ^ (infData3 inp.C).e *
        ((xF (inp.C.baseChange (NF (resField3 inp i)))) ^ (T'.natDegree / (infData3 inp.C).g))⁻¹ with hb
      set c := (tp A.2).eval₂ (algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i))))) b
        with hc
      have hphic : Risch.GC.K.phiInf (inp.C.baseChange (NF (resField3 inp i))) c =
          ((Risch.GC.K.zOC hsK.inf (polyAtCoords (inp.C.baseChange (NF (resField3 inp i))).atInf.n
            (MaxCert.bc (mcInf inp.C)) A.2 ((uvec inp.C.n (infData3 inp.C).e 1).map (mapP (K := NF (resField3 inp i)))))) :
              FF (inp.C.baseChange (NF (resField3 inp i))).atInf) := by
        rw [hc]
        show (Risch.GC.K.phiInf (inp.C.baseChange (NF (resField3 inp i))) :
          FF (inp.C.baseChange (NF (resField3 inp i))) →+* FF (inp.C.baseChange (NF (resField3 inp i))).atInf) _ =
          Risch.GC.K.vecL _ _ _
        rw [Polynomial.hom_eval₂, vecL_polyAtCoords hsK.inf]
        rw [show (Risch.GC.K.phiInf (inp.C.baseChange (NF (resField3 inp i))) :
            FF (inp.C.baseChange (NF (resField3 inp i))) →+* FF (inp.C.baseChange (NF (resField3 inp i))).atInf).comp
            (algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i))))) =
            algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i))).atInf) from
          RingHom.ext fun a => Risch.GC.K.phiInf_const _ a]
        erw [phiInf_uK hS.1 hT']
        rw [← hzrg]
        rfl
      have hcval : Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) c < 1 := by
        have hlt := (w.1.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange (NF (resField3 inp i))).atInf) _).2 hmem
        simp only [Risch.GC.K.Place.val]
        rw [hphic]
        exact hlt
      have hφc : p.φ (embRK _ R τ c) = (tp A.2).eval₂ ((HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ)
          (p.φ R.y ^ (inp.C.n / Nat.gcd inp.C.n T'.natDegree) *
            p.φ R.x ^ (-((T'.natDegree / Nat.gcd inp.C.n T'.natDegree : ℕ) : ℤ))) := by
        rw [hc, hphiK, hb, hembu]
      obtain ⟨-, hφcc⟩ := coeff_zero_eval₂ τ _ hV0 (tp A.2)
      rw [← hφc] at hφcc
      rw [eval_map, ← hφcc]
      by_cases hc0 : c = 0
      · rw [hc0, map_zero, map_zero, HahnSeries.coeff_zero]
      have hvne : Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) c ≠ 0 := by
        simp only [Risch.GC.K.Place.val]; exact (Valuation.ne_zero_iff _).2 ((_root_.map_ne_zero _).2 hc0)
      have hord := hpQ.2 c (-WithZero.log (Risch.GC.K.Place.val _ (.inr w) c)) hc0
        (by rw [neg_neg, WithZero.exp_log hvne])
      have hj : 0 < -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) c) := by
        have : WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i))) (.inr w) c) < 0 := by
          rw [← WithZero.exp_lt_exp, WithZero.exp_log hvne, WithZero.exp_zero]; exact hcval
        omega
      have hφ0 : p.φ (embRK _ R τ c) ≠ 0 := (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 hc0)
      apply HahnSeries.coeff_eq_zero_of_lt_orderTop
      rw [← HahnSeries.order_eq_orderTop_of_ne_zero hφ0, hord]
      have : (1 : ℤ) ≤ e := by exact_mod_cast he1'
      exact_mod_cast (show (0 : ℤ) < e * -WithZero.log (Risch.GC.K.Place.val (inp.C.baseChange (NF (resField3 inp i)))
        (.inr w) c) by positivity)
  -- the residue, read
  set r := evK ((infFactors3 (infData3 inp.C))[A.1]) pX (ofList (betaInf3 inp)) with hr
  have hres' : p.res (R.gVal - g0Val R) = (e : Ck) * evθ θ r := by
    rw [hres, hE'e, hθval, ← betaInf3_eq hT']
  have hρ : aeval (τ NF.gen) (resField3 inp i).poly = 0 := by
    have h := congrArg τ (aeval_gen_poly (resField3 inp i))
    rw [map_zero, aeval_def, Polynomial.hom_eval₂,
      RingHom.ext_rat (τ.comp (algebraMap ℚ (NF (resField3 inp i)))) (algebraMap ℚ Ck)] at h
    rwa [aeval_def]
  have hτ := eq_embAt (resField3 inp i) τ hρ
  have hcast : τ.comp (Rat.castHom (NF (resField3 inp i))) = algebraMap ℚ Ck := RingHom.ext_rat _ _
  have hlcμ := b2_facs_lc _ hne hA2'
  have hirrμ := b2_facs_irr _ hne hA2'
  -- the averaged reading at the place
  have hrs : (infResPolys3 inp).getD A.1 0 = r := by
    rw [infResPolys3, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hAq), List.getElem_map]
  have hms : (resDivOf3 F inp).2.2.inf.length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
    have hlen' := checkMults_resDivOf3 F inp
    simp only [checkMults, Bool.and_eq_true, beq_iff_eq] at hlen'
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hlen'.2
  have hrsl : (infResPolys3 inp).length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
    rw [hlenQ, infResPolys3, List.length_map]
  have hlenI : i0 < (avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf
      (infResPolys3 inp) pXK).length := by
    rw [avgInfK_length (F (resField3 inp i)).toIrrCert _ _ _ _ hms hrsl pXK]
    have := hi0; rw [hinf] at this; exact this
  have havgI : (avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf (infResPolys3 inp) pXK).getD
      i0 0 = trK A.2 (nred A.2 (mapP r)) / (A.2.natDegree : NF (resField3 inp i)) := by
    rw [avgInfK_plK _ _ _ _ hms hrsl, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi0'),
      List.getElem_map, ← List.getD_eq_getElem _ (0, 0) hi0', ← hA, hrs]
  refine ⟨((e : ℚ) : NF (resField3 inp i)) * (trK A.2 (nred A.2 (mapP r)) / (A.2.natDegree : NF (resField3 inp i))),
    ?_, ?_⟩
  · have hvalg : IsAlgebraic ℚ (evθ θ r) := (isIntegral_aeval_rat hθint _).isAlgebraic
    have hρalg : IsAlgebraic ℚ (τ NF.gen) :=
      ⟨(resField3 inp i).poly, (Fact.out : Irreducible (resField3 inp i).poly).ne_zero, hρ⟩
    rw [hres', show ((e : ℕ) : Ck) = ((e : ℚ) : Ck) by push_cast; rfl, avgOver_smul _ _ _ hρalg hvalg]
    have hβ' : ((tp A.2).map (embAt (resField3 inp i) (τ NF.gen) hρ)).eval θ = 0 := by
      rw [← hτ]; exact hθμ
    rw [show evθ θ r = aeval θ (tp r) from (aeval_def _ _).symm,
      avgOver_poly_root (resField3 inp i) (τ NF.gen) hρ A.2 hlcμ hirrμ θ hβ' (tp r), ← hτ]
    have hfun : (fun y => ((tp (mapP (K := NF (resField3 inp i)) r)).map τ).eval y) = fun y => aeval y (tp r) := by
      funext y
      rw [ebc_toPoly_mapP, Polynomial.map_map, hcast, eval_map, aeval_def]
    rw [map_mul, map_ratCast, map_div₀, map_natCast, trK_nred_map τ hlcμ hirrμ, hfun]
  · have hmult : ((resDivNFU3' F inp i).2.2.getD k default).inf.getD i0 0 =
        (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
          (trK A.2 (nred A.2 (mapP r)) / (A.2.natDegree : NF (resField3 inp i))) k).num := by
      rw [resDivNFU3'_inf_mults F inp i k hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlenI),
        List.getElem_map, ← List.getD_eq_getElem _ 0 hlenI, havgI]
    rw [hmult]
    have hmem : trK A.2 (nred A.2 (mapP r)) / (A.2.natDegree : NF (resField3 inp i)) ∈
        avgInfK (F (resField3 inp i)) (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf (infResPolys3 inp) pXK := by
      rw [← havgI]; exact getD_mem_of_lt hlenI
    have hdvd := resDivNFU3'_den_dvd_inf F inp i hmem hk
    set qq := crdK (resField3 inp i) (trK A.2 (nred A.2 (mapP r)) / (A.2.natDegree : NF (resField3 inp i))) k with hqq
    have hden : (((resDivNFU3' F inp i).1 : ℚ) * qq).den = 1 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, Nat.cast_mul, mul_comm (qq.den : ℚ), mul_assoc, mul_comm (qq.den : ℚ), Rat.mul_den_eq_num,
        show (c : ℚ) * (qq.num : ℚ) = ((c * qq.num : ℤ) : ℚ) by push_cast; ring]
      exact Rat.den_intCast _
    rw [Rat.coe_int_num_of_den_eq_one hden]
    change ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) _ k = _
    rw [crdK_ratMul, ← hqq]
    ring

theorem res_resDivNFU3' (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((resFactors3 inp).getD i 0).natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (resField3 inp i) →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField3 inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (resField3 inp i)) R τ p Q e) :
    ∃ a : NF (resField3 inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
      ((resDivNFU3' F inp i).1 : ℚ) *
          (if hk : k < (resField3 inp i).d then a.coord ⟨k, hk⟩ else 0) =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField3 inp i)))
          (resDivNFU3' F inp i).2.1 ((resDivNFU3' F inp i).2.2.getD k default) Q : ℚ) := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  obtain ⟨T, s0, t0, hT, hbT, hn2, hd2⟩ := kumSqf_data hS.1
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS.1
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hd1 : 1 ≤ T'.natDegree := by omega
  have hirr : Irreducible R.fK := fK_irreducible3 R hS.1
  have hzero : ((resDivNFU3' F inp i).1 : ℚ) *
      (if hk : k < (resField3 inp i).d then (0 : NF (resField3 inp i)).coord ⟨k, hk⟩ else 0) = 0 := by
    rw [show (if hk : k < (resField3 inp i).d then (0 : NF (resField3 inp i)).coord ⟨k, hk⟩ else 0) =
      crdK (resField3 inp i) 0 k from rfl, crdK_zero, mul_zero]
  cases Q with
  | inr w => exact res_resDivNFU3'_inf F inp i hS hlen k hk Ck L R τ p w e hpQ
  | inl v =>
    obtain ⟨Pq, e', he', -, hval⟩ := exists_under (NF.isAlgebraic) inp.C
      (inp.C.baseChange (NF (resField3 inp i))) (bcMap (NF (resField3 inp i)) inp.C)
      (bcMap_algebraMap (NF (resField3 inp i)) inp.C) v
    have hlo : LiesOver inp.C (NF (resField3 inp i)) (.inl v) (.inl Pq) e' := ⟨he', hval⟩
    have hDO := dover_of_DOverK _ R τ p hpQ hlo
    have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
    -- the ℚ-place of a listed witness, and its base changes
    have hQplace : ∀ z ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins, ∀ w' ∈ z.places,
        ∃ P' : HeightOneSpectrum (OC inp.C), Risch.GC.K.PlaceIs inp.C w' P'.asIdeal ∧
          Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ inp.C (powB inp.C.n) z.π w' = true := by
      intro z hz w' hw'
      have hfz := hs.fibs z hz
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw'
      obtain ⟨v0, -, -, -, hu0, -⟩ := Risch.GC.K.val_bridge_of inp.C (powB inp.C.n) (mcPow inp.C) hs.fin z hfz ⟨j, hj⟩
      exact ⟨v0, (hu0 v0).2 rfl, (Risch.GC.K.checkFibre_spec hfz).1 _ (List.getElem_mem hj)⟩
    rcases listed_or (resDivOf3 F inp).2.1 Pq with ⟨kf, hkf, ii, hii, hv⟩ | hun
    · -- the ℚ-witness `w` of `Pq`
      have hkf' : kf < (factorQ (hermOf inp.C (gOf inp)).r.d).length := by
        have := hkf; rw [resDivOf3_s] at this; simpa using this
      have hpe : (factorQ (hermOf inp.C (gOf inp)).r.d)[kf] ∈ factorQ (hermOf inp.C (gOf inp)).r.d :=
        List.getElem_mem hkf'
      have hfk : (resDivOf3 F inp).2.1.fins[kf] =
          fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1 := by
        simp only [resDivOf3_s, List.getElem_map]
      have hii' : ii < (fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.length := by
        rw [← hfk]; exact hii
      have hv' : PlaceIs inp.C ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get
          ⟨ii, hii'⟩) Pq.asIdeal := by
        have := hv; simp only [hfk] at this; exact this
      -- the same witness in the `K`-form support
      have hmQ : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true :=
        by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
      have hmQ' := hmQ
      simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmQ'
      have hkfZ : kf < ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin).length := by
        rw [List.length_zip, hmQ'.1.1]; simpa [Risch.GC.K.WSupp.toK] using hkf
      set z := ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin)[kf] with hzdef
      have hz : z ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin :=
        List.getElem_mem hkfZ
      have hz1 : z.1 = Risch.GC.K.FibreW.toK (fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1) := by
        rw [hzdef, List.getElem_zip]
        simp only [Risch.GC.K.WSupp.toK, List.getElem_map, hfk]
      have hlenz : z.2.length = z.1.places.length := hmQ'.1.2 z hz
      have hiiz : ii < z.1.places.length := by
        rw [hz1]; simpa [Risch.GC.K.FibreW.toK] using hii'
      have hwz : z.1.places.getD ii default = Risch.GC.K.PlaceW.toK
          ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩) := by
        rw [List.getD_eq_getElem _ _ hiiz]
        simp only [hz1, Risch.GC.K.FibreW.toK, List.getElem_map, List.get_eq_getElem]
      have hwK : Risch.GC.K.PlaceIs inp.C (z.1.places.getD ii default) Pq.asIdeal := by
        rw [hwz]; exact (Risch.K0.Wrap.placeIs_iff inp.C _ _).2 hv'
      have hwc : Risch.GC.K.checkPlaceK Risch.GC.K.irrQZ inp.C (powB inp.C.n) z.1.π
          (z.1.places.getD ii default) = true :=
        (Risch.GC.K.checkFibre_spec (hs.fibs _ (List.of_mem_zip hz).1)).1 _
          (by rw [List.getD_eq_getElem _ _ hiiz]; exact List.getElem_mem hiiz)
      obtain ⟨h1, h2, -⟩ := b2_local_w_of NF.isAlgebraic Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert
        (F (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1) hT' hsq z.1.π _ hwc Pq hwK
      obtain ⟨μk, hμk, hvμ⟩ := h2 v e' hlo
      obtain ⟨Qh, hloQ, hQ⟩ := h1 μk hμk
      have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hvμ)
      subst hvQ
      have he1 : e' = 1 := (liesOver_unique hlo hloQ).2
      have hD1 : DOver R p (.inl Pq) e := by have := hDO; rwa [he1, mul_one] at this
      obtain ⟨θ, hθdef, hθμ, hθα, hθβ, hres⟩ :=
        res_listed_gen_of F hT' hsq hd1 hbT hS.2 hlen R hirr p _ hpe ⟨ii, hii'⟩ Pq hv' e hD1.1 hD1.2
      -- `θ` is a root of `τ(μₖ)`: `μₖ(z_rg)` lies in `v`
      have hBK := cb_basisFacts_powB_of (NF (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1)
      have pcQ := Risch.GC.K.placeCheck_of hwc
      have hne := b2_mapP_ne_zero (K := NF (resField3 inp i)) pcQ.μlc
      have hpiF := b2_piOf_facts (F (resField3 inp i)) hwc hμk
      have hneπ := b2_mapP_ne_zero (K := NF (resField3 inp i))
        (b2_fibre_pi (hs.fibs _ (List.of_mem_zip hz).1) (by omega)).1
      have hxc := checkPlaceK_bcAt Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert inp.C (powB inp.C.n) z.1.π
        _ hwc μk _ (b2_facs_lc _ hne hμk) (b2_facs_irr _ hne hμk) (b2_facs_dvd _ hne hμk)
        (b2_facs_lc _ hneπ hpiF.1) (b2_facs_irr _ hneπ hpiF.1) hpiF.2
      have hmemμ := (polyAt_mem_iff hBK hxc hvμ μk).2 AdjoinRoot.mk_self
      have hlt := (v.valuation_lt_one_iff_mem (K := FF (inp.C.baseChange (NF (resField3 inp i)))) _).2 hmemμ
      have h0 := coeff_zero_of_DOverK _ R τ p v hpQ _ hlt
      set zrg := Risch.GC.K.zOC hBK ((z.1.places.getD ii default).resgen.map mapP) with hzrg
      have hev : (((Risch.GC.K.zOC hBK (polyAtCoords (inp.C.baseChange (NF (resField3 inp i))).n
          (MaxCert.bc (mcPow inp.C)) μk ((z.1.places.getD ii default).resgen.map mapP)) :
            Risch.GC.K.OC (inp.C.baseChange (NF (resField3 inp i))))) : FF (inp.C.baseChange (NF (resField3 inp i)))) =
          (CPolynomial.toPoly μk).eval₂ (algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i)))))
            (zrg : FF (inp.C.baseChange (NF (resField3 inp i)))) := by
        rw [zOC_polyAtCoords hBK]
        change (Risch.GC.K.OC _).val.toRingHom _ = _
        rw [Polynomial.hom_eval₂]
        rfl
      change (p.φ (embRK _ R τ (((Risch.GC.K.zOC hBK (polyAtCoords _ _ μk
        ((z.1.places.getD ii default).resgen.map mapP)) : Risch.GC.K.OC _)) : FF _))).coeff 0 = 0 at h0
      rw [hev, Polynomial.hom_eval₂, Polynomial.hom_eval₂] at h0
      have hτc : ((p.φ.comp (embRK (NF (resField3 inp i)) R τ)).comp
          (algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i)))))) =
          (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ := by
        refine RingHom.ext fun c => ?_
        simp only [RingHom.comp_apply]
        rw [show algebraMap (NF (resField3 inp i)) (FF (inp.C.baseChange (NF (resField3 inp i)))) c =
          algebraMap (NF (resField3 inp i))[X] (FF _) (Polynomial.C c) from
          (IsScalarTower.algebraMap_apply _ (NF (resField3 inp i))[X] _ c), embRK_poly, eval₂_C,
          RingHom.comp_apply, p.φ_C]
      rw [show (p.φ).comp ((embRK (NF (resField3 inp i)) R τ).comp (algebraMap (NF (resField3 inp i))
          (FF (inp.C.baseChange (NF (resField3 inp i)))))) = (HahnSeries.C (Γ := ℤ) (R := Ck)).comp τ from hτc] at h0
      have hzrg0 : (0 : WithTop ℤ) ≤ (p.φ (embRK _ R τ (zrg : FF _))).orderTop := by
        exact orderTop_nonneg_of_DOverK _ R τ p v hpQ _
          (HeightOneSpectrum.valuation_le_one (K := FF (inp.C.baseChange (NF (resField3 inp i)))) v zrg)
      obtain ⟨-, hc0⟩ := coeff_zero_eval₂ τ _ hzrg0 (CPolynomial.toPoly μk)
      rw [hc0] at h0
      -- the value of `z_rg` at `p` is `θ`
      have e1 : (zrg : FF (inp.C.baseChange (NF (resField3 inp i)))) =
          bcMap (NF (resField3 inp i)) inp.C (vecL (powB inp.C.n) inp.C
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩).resgen) := by
        rw [bcMap_vecL, hzrg, hwz]
        rfl
      have hzθ : (p.φ (embRK _ R τ (zrg : FF _))).coeff 0 = θ := by
        rw [e1, embRK_bcMap, hθdef]
        rfl
      have hθτ : ((CPolynomial.toPoly μk).map τ).eval θ = 0 := by
        rw [eval_map, ← hzθ]; exact h0
      -- the embedding is `τ_ρ`
      have hρ : aeval (τ NF.gen) (resField3 inp i).poly = 0 := by
        have h := congrArg τ (aeval_gen_poly (resField3 inp i))
        rw [map_zero, aeval_def, Polynomial.hom_eval₂,
          RingHom.ext_rat (τ.comp (algebraMap ℚ (NF (resField3 inp i)))) (algebraMap ℚ Ck)] at h
        rwa [aeval_def]
      have hτ := eq_embAt (resField3 inp i) τ hρ
      have hcast : τ.comp (Rat.castHom (NF (resField3 inp i))) = algebraMap ℚ Ck := RingHom.ext_rat _ _
      have hlcμ := b2_facs_lc _ hne hμk
      have hirrμ := b2_facs_irr _ hne hμk
      have hdeg0 : (μk.natDegree : NF (resField3 inp i)) ≠ 0 := by
        rw [Nat.cast_ne_zero, CPolynomial.natDegree_toPoly]
        exact (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_irreducible hirrμ)).ne'
      have hr : resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) =
          Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩) := by
        rw [hwz]; rfl
      refine ⟨((e : ℚ) : NF (resField3 inp i)) *
        avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk, ?_, ?_⟩
      · -- `τ(a) = π_ρ(res)`
        have hμeq : (z.1.places.getD ii default).μ =
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩).μ := by
          rw [hwz]; rfl
        have hθint : IsIntegral ℚ θ := ⟨_, hμeq ▸ Risch.GC.K.monic_of_lc pcQ.μlc, hθμ⟩
        have hvalg : IsAlgebraic ℚ (evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩))) :=
          (isIntegral_aeval_rat hθint _).isAlgebraic
        have hρalg : IsAlgebraic ℚ (τ NF.gen) :=
          ⟨(resField3 inp i).poly, (Fact.out : Irreducible (resField3 inp i).poly).ne_zero, hρ⟩
        rw [hres, show ((e : ℕ) : Ck) = ((e : ℚ) : Ck) by push_cast; rfl,
          avgOver_smul _ _ _ hρalg hvalg]
        have hβ : ((CPolynomial.toPoly μk).map (embAt (resField3 inp i) (τ NF.gen) hρ)).eval θ = 0 := by
          rw [← hτ]; exact hθτ
        rw [show evθ θ (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩)) =
          aeval θ (CPolynomial.toPoly (Risch.AlgC.M2.resPolyAt inp.C.n (hermOf inp.C (gOf inp))
            ((fibreOf F inp.C ((factorQ (hermOf inp.C (gOf inp)).r.d)[kf]).1).places.get ⟨ii, hii'⟩))) from
          (aeval_def _ _).symm,
          avgOver_poly_root (resField3 inp i) (τ NF.gen) hρ μk hlcμ hirrμ θ hβ, ← hτ]
        have hfun : (fun y => ((CPolynomial.toPoly (mapP (K := NF (resField3 inp i))
            (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default)))).map τ).eval y) =
            fun y => aeval y (CPolynomial.toPoly
              (resPolyAtW inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default))) := by
          funext y
          rw [ebc_toPoly_mapP, Polynomial.map_map, hcast, eval_map, aeval_def]
        rw [map_mul, map_ratCast, avgResK, map_div₀, map_natCast, trK_nred_map τ hlcμ hirrμ, hfun, hr]
      · -- `m·coord_k(a) = e·Δ(Q)`
        have hsK := suppFacts_resDivNFU3 F inp i hS (F (resField3 inp i)).toIrrCert
        have hmK := resDivNFU3'_checkMults F inp i hS.1 k hk
        have hzb : (z.1, z.2, b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk) ∈
            zbOf3 F inp i := List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, hpiF.1, rfl⟩⟩
        obtain ⟨kf', hkf'', hzbk⟩ := List.getElem_of_mem hzb
        have hpl : (ii, μk) ∈ plK (F (resField3 inp i)) z
            (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk) :=
          mem_plK_of _ hiiz hlenz hμk rfl
        obtain ⟨i', hi', hpli⟩ := List.getElem_of_mem hpl
        have hfl : kf' < (resDivNFU3' F inp i).2.1.fins.length := by
          rw [resDivNFU3'_fins, List.length_map]; exact hkf''
        have hfk' : (resDivNFU3' F inp i).2.1.fins[kf'] =
            ⟨b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk,
              (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) z
                (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk)).map Prod.fst,
              sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) z
                (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk)⟩ := by
          simp only [resDivNFU3'_fins, List.getElem_map, hzbk]
        have hws := plK_ws (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) z
          (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk)
        have hil : i' < ((resDivNFU3' F inp i).2.1.fins[kf']).places.length := by
          rw [hfk']; show i' < ((b2_H _ _ _ _).map Prod.fst).length
          rw [hws, List.length_map]; exact hi'
        have hxe : ((resDivNFU3' F inp i).2.1.fins[kf']).places[i'] =
            PlaceWK.bcAt (F (resField3 inp i)).toIrrCert (z.1.places.getD ii default) μk
              (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk) := by
          simp only [hfk', hws, List.getElem_map, hpli]
        rw [Risch.GC.K.wdivFun_inl_of _ hsK hmK kf' hfl i' hil v (by rw [hxe]; exact hvμ)]
        have hav := plK_avg (F (resField3 inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
          (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk)
        have hmult : (((resDivNFU3' F inp i).2.2.getD k default).fin.getD kf' []).getD i' 0 =
            (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i)
              (avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk) k).num := by
          have hinner : ((resDivNFU3' F inp i).2.2.getD k default).fin.getD kf' [] =
              (avgK (F (resField3 inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
                (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk)).map fun a =>
                  (((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) a k).num := by
            rw [resDivNFU3'_mults F inp i k hk, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hkf''),
              List.getElem_map, hzbk]
          rw [hinner, hav, List.map_map, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi'),
            List.getElem_map, hpli]
          rfl
        rw [hmult]
        have hmem : avgResK inp.C.n (hermOf inp.C (gOf inp)) (z.1.places.getD ii default) μk ∈
            avgK (F (resField3 inp i)) inp.C.n (hermOf inp.C (gOf inp)) z
              (b2_piOf (F (resField3 inp i)) z.1.π (z.1.places.getD ii default).α μk) := by
          rw [hav]; exact List.mem_map.2 ⟨(ii, μk), hpl, rfl⟩
        have hdvd := resDivNFU3'_den_dvd_fin F inp i hz hpiF.1 hmem hk
        set q := crdK (resField3 inp i) (avgResK inp.C.n (hermOf inp.C (gOf inp))
          (z.1.places.getD ii default) μk) k with hq
        have hden : (((resDivNFU3' F inp i).1 : ℚ) * q).den = 1 := by
          obtain ⟨c, hc⟩ := hdvd
          rw [hc, Nat.cast_mul, mul_comm (q.den : ℚ), mul_assoc, mul_comm (q.den : ℚ), Rat.mul_den_eq_num,
            show (c : ℚ) * (q.num : ℚ) = ((c * q.num : ℤ) : ℚ) by push_cast; ring]
          exact Rat.den_intCast _
        rw [Rat.coe_int_num_of_den_eq_one hden]
        change ((resDivNFU3' F inp i).1 : ℚ) * crdK (resField3 inp i) _ k = _
        rw [crdK_ratMul, ← hq]
        ring
    · refine ⟨0, ?_, ?_⟩
      · rw [res_zero_unlisted_of F hT' hsq hd1 hbT hS.2 hlen R hirr p Pq _ hDO hun, map_zero, avgOver_zero']
      · rw [hzero, Risch.GC.K.wdivFun_inl_zero _ v ?_, Int.cast_zero, mul_zero]
        intro fw hfw x hx hPx
        rw [resDivNFU3'_fins] at hfw
        obtain ⟨zb, hzb, rfl⟩ := List.mem_map.1 hfw
        obtain ⟨w', hw', μk, hμk, hpi, rfl⟩ := b2_mem_ws _ _ hx
        obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hzb'
        have hzs := (List.of_mem_zip hz).1
        obtain ⟨P', hP', hwc⟩ := hQplace z.1 hzs w' hw'
        obtain ⟨h1, -, -⟩ := b2_local_w_of NF.isAlgebraic Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert
          (F (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1) hT' hsq z.1.π w' hwc P' hP'
        obtain ⟨Qh, hloQ, hQ⟩ := h1 μk hμk
        rw [hpi] at hQ
        have hvQ : v = Qh := HeightOneSpectrum.ext ((hQ _).1 hPx)
        subst hvQ
        have hPP : Pq = P' := Sum.inl_injective (liesOver_unique hlo hloQ).1
        subst hPP
        obtain ⟨fw0, hfw0, hz1⟩ : ∃ fw0 ∈ (resDivOf3 F inp).2.1.fins, Risch.GC.K.FibreW.toK fw0 = z.1 := by
          simpa [Risch.GC.K.WSupp.toK] using hzs
        rw [← hz1] at hw'
        obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw'
        exact hun fw0 hfw0 w0 hw0 ((Risch.K0.Wrap.placeIs_iff inp.C w0 _).1 hP')

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open IsDedekindDomain
open Risch.AlgC.M3
variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
set_option quotPrecheck false in
local notation "tp" => CPolynomial.toPoly
/-- **M3-K1-res_resDivNFU (`res_resDivNFU`; source: M2-S19K, the residue relation).** Generated K1 text (ADR 0060 part 2). -/
theorem res_resDivNFU3 (hS : S2K inp) (hlen : inp.num.length ≤ inp.C.n)
    (k : ℕ) (hk : k < ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (τ : NF (Risch.AlgC.M3.resField3 inp i) →+* Ck)
    (p : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))) (e : ℕ)
    (hpQ : DOverK (NF (Risch.AlgC.M3.resField3 inp i)) R τ p Q e) :
    ∃ a : NF (Risch.AlgC.M3.resField3 inp i), τ a = avgOver (τ NF.gen) (p.res (R.gVal - g0Val R)) ∧
      ((resDivNFU3 F inp i).1 : ℚ) *
          (if hk : k < (Risch.AlgC.M3.resField3 inp i).d then a.coord ⟨k, hk⟩ else 0) =
        (e : ℚ) * (Risch.GC.K.wdivFun (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))
          (resDivNFU3 F inp i).2.1 ((resDivNFU3 F inp i).2.2.getD k default) Q : ℚ) := by
  rw [resDivNFU3_eq]
  exact res_resDivNFU3' F inp i hS hlen k hk Ck L R τ p Q e hpQ
end Risch.AlgC.M2
end
