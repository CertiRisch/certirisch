import Risch.AlgC.M3.ResDivInfAlg3
import Risch.AlgC.M3.ResInfRead3
import Risch.AlgC.M3.ResRational3
import Risch.AlgC.M1.PrinVal

/-!
# ADR 0060 stage S3: the places at infinity of `resDivOf3` (for `resDiv_forall3`, `resDiv_spec3`)

**Cyclic-specific.** The facts the residue divisor's proofs read at infinity:
* `infFactors3_facts`: the factors `q` of `Yᵍ − ℓ` over `ℚ` are monic, irreducible, distinct, with
  product `Yᵍ − ℓ`;
* `beta_rat3`: on `S₁` (`resRational3`), `β(θ)` is rational at every root `θ` of `Yᵍ − ℓ` (`β(θ)` is a
  root of `R∞ = charpolyU β`, whose factors over `ℚ` are linear);
* `inf_place_vals`: at the place `P` of `fibreInfOf3`'s `i`-th witness (factor `q`), `x` has value
  `exp e` and, for `deg q < g`, `q(yᵉ/x^{d'}) ∈ P` (the S2 reading `infW3_sep_reading` with GC's
  `sep_mem`, through `phiInf`).
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **The factors of `Yᵍ − ℓ`.** -/
lemma infFactors3_facts {C : Curve} (h : kumSqf C = true) :
    (∀ q ∈ infFactors3 (infData3 C), q.leadingCoeff = 1 ∧ Irreducible (tp q) ∧
      tp q ∣ X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ) ∧
    (infFactors3 (infData3 C)).Nodup ∧
    ((infFactors3 (infData3 C)).map tp).prod = X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ := by
  classical
  obtain ⟨hn2, hDn, he1, heg, -, -, -, -, -, hℓ, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have hg1 : 0 < D.g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  have hKt := toPoly_kummerQ D.g D.ℓ
  set K := pX ^ D.g - pC D.ℓ with hK
  have hKm : (tp K).Monic := by rw [hKt]; exact Polynomial.monic_X_pow_sub_C D.ℓ (by omega)
  have hK0 : K ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hKm; exact hKm.ne_zero rfl
  obtain ⟨hexp, hnd, hmem⟩ := factorQ_spec K hK0
  rw [CPolynomial.leadingCoeff_toPoly, hKm.leadingCoeff] at hexp
  set L := factorQ K with hL
  have hprod : tp K = (L.map fun qe => tp qe.1 ^ qe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul, Risch.Poly.toPoly_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun qe _ => CPolynomial.toPoly_pow _ _)
  have hsq : Squarefree (tp K) := by
    rw [hKt]; exact (Polynomial.separable_X_pow_sub_C D.ℓ (by norm_cast; omega) hℓ).squarefree
  have hdvdK : ∀ qe ∈ L, tp qe.1 ^ qe.2 ∣ tp K := fun qe hqe => by
    rw [hprod]; exact List.dvd_prod (List.mem_map_of_mem hqe)
  have he1' : ∀ qe ∈ L, qe.2 = 1 := by
    intro qe hqe
    obtain ⟨-, hirr, he⟩ := hmem qe hqe
    by_contra hne
    have h2 : tp qe.1 * tp qe.1 ∣ tp K :=
      (by rw [← sq]; exact pow_dvd_pow _ (by omega) : tp qe.1 * tp qe.1 ∣ tp qe.1 ^ qe.2).trans (hdvdK qe hqe)
    exact hirr.not_isUnit (hsq _ h2)
  have hgK : ∀ qe ∈ L, tp qe.1 ∣ X ^ D.g - Polynomial.C D.ℓ := fun qe hqe => by
    rw [← hKt]; exact (dvd_pow_self _ (by have := (hmem qe hqe).2.2; omega)).trans (hdvdK qe hqe)
  have hgs_def : infFactors3 D = L.map (·.1) := rfl
  refine ⟨fun q hq => ?_, ?_, ?_⟩
  · rw [hgs_def] at hq
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hq
    exact ⟨(hmem qe hqe).1, (hmem qe hqe).2.1, hgK qe hqe⟩
  · rw [hgs_def]; exact hnd
  · rw [hgs_def, ← hKt, hprod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun qe hqe => by
      simp only [Function.comp_apply, he1' qe hqe, pow_one])

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

local notation "mC" => Polynomial.map (algebraMap ℚ Ck)

/-- **`β(θ)` is rational on `S₁`** at every root `θ` of `Yᵍ − ℓ`. -/
lemma beta_rat3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hR : resRational3 inp = true) {T : PQ}
    (hT : superF inp.C = some T) {θ : Ck}
    (hθ : θ ^ Nat.gcd inp.C.n T.natDegree = algebraMap ℚ Ck T.leadingCoeff) :
    cval θ (ofList (betaInf3 inp)) ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  obtain ⟨hn2, -, hd2⟩ := Risch.AlgC.M2.kumSqf_shape hk hT
  have hg1 : 1 ≤ Nat.gcd inp.C.n T.natDegree := Nat.gcd_pos_of_pos_left _ (by omega)
  have hlen : (betaInf3 inp).length = Nat.gcd inp.C.n T.natDegree := by rw [betaInf3_eq hT]; simp
  rw [← evalU_eq_cval _ _ hlen]
  have hroot := charpolyU_root (Ck := Ck) _ hg1 T.leadingCoeff (betaInf3 inp) θ hθ
  have hrInf : rInf (upper (red inp)) = charpolyU (Nat.gcd inp.C.n T.natDegree) T.leadingCoeff (betaInf3 inp) := by
    rw [betaInf3_eq hT]
    simp only [rInf, show superF (upper (red inp)).C = some T from hT]
    rfl
  rw [← hrInf] at hroot
  simp only [resRational3, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hR
  have hR0 : rInf (upper (red inp)) ≠ 0 := by
    intro h0
    haveI : NeZero ((Nat.gcd inp.C.n T.natDegree : ℕ) : Ck) := ⟨by exact_mod_cast (show Nat.gcd inp.C.n T.natDegree ≠ 0 by omega)⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ck (Nat.gcd inp.C.n T.natDegree)
    exact (rInf_roots hT hg1 hζ θ hθ).1 h0
  obtain ⟨pe, hpe, hπ⟩ := factor_root (Ck := Ck)
    (α := evalU (Nat.gcd inp.C.n T.natDegree) (betaInf3 inp) θ) hR0 (by rw [eval_map]; exact hroot)
  have hd1 := hR.2 pe hpe
  obtain ⟨-, hirr, -⟩ := (factorQ_spec _ hR0).2.2 pe hpe
  -- a linear factor's root is rational
  rw [CPolynomial.natDegree_toPoly] at hd1
  rw [Polynomial.eq_X_add_C_of_natDegree_le_one hd1.le, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_C, eval_add, eval_mul, eval_C, eval_X, eval_C] at hπ
  have hc1 : (tp pe.1).coeff 1 ≠ 0 := by
    have : (tp pe.1).leadingCoeff = (tp pe.1).coeff 1 := by rw [Polynomial.leadingCoeff, hd1]
    rw [← this]; exact Polynomial.leadingCoeff_ne_zero.2 hirr.ne_zero
  refine ⟨-(tp pe.1).coeff 0 / (tp pe.1).coeff 1, ?_⟩
  have hc1' : algebraMap ℚ Ck ((tp pe.1).coeff 1) ≠ 0 := (_root_.map_ne_zero _).2 hc1
  rw [map_div₀, map_neg, div_eq_iff hc1']
  linear_combination (-1 : Ck) * hπ

lemma fibreInfOf3_places (C : Curve) :
    (fibreInfOf3 C).places = (infFactors3 (infData3 C)).map (infWq3 (infData3 C) (infN3 (infData3 C))) := rfl

lemma fibreInfOf3_length (C : Curve) :
    (fibreInfOf3 C).places.length = (infFactors3 (infData3 C)).length := by
  rw [fibreInfOf3_places, List.length_map]

/-- The values at a place at infinity, read through its witness `infW3 D μ B rg` (for `q(θ) = 0`). -/
lemma inf_witness_vals {C : Curve} [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true) {T : PQ}
    (hT : superF C = some T) (q μ B : PQ) (rg : List PQ) (hμlc : μ.leadingCoeff = 1)
    [Fact (Irreducible (tp μ))]
    (hβ : ev μ B ^ (infData3 C).g = algebraMap ℚ (Kμ μ) (infData3 C).ℓ)
    (h0 : Polynomial.aeval (ev μ B) (tp q) = 0)
    (hmax : BasisFacts C.atInf (biInf C) (mcInf C)) (v0 : IsDedekindDomain.HeightOneSpectrum (OC C.atInf))
    (W : PlaceW) (hW : W = infW3 (infData3 C) (infN3 (infData3 C)) μ B rg)
    (ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (tp W.μ))) (hε : IsExpansion C.atInf W (RingEquiv.refl _) ε)
    (hbr : ∀ (z : FF C.atInf) (k : ℤ), Place.val C.atInf (.inl v0) z ≤ WithZero.exp k ↔
      (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop) :
    Place.val C.atInf (.inl v0) (xF C.atInf) = WithZero.exp (-((infData3 C).e : ℤ)) ∧
    (q.natDegree < (infData3 C).g →
      Place.val C.atInf (.inl v0) (phiInf C ((tp q).eval₂ (algebraMap ℚ (FF C))
        (yF C ^ (infData3 C).e * ((xF C) ^ (T.natDegree / (infData3 C).g))⁻¹))) < 1) := by
  classical
  subst hW
  obtain ⟨hn2, hDn, he1, heg, hrg', hab', hae, hU, hUr, hℓ, hrr, hrN, -⟩ := inf3_ctx h
  have hμm : (tp μ).Monic := monic_of_lc hμlc
  haveI : Fact (Irreducible (tp (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ)) := ‹Fact (Irreducible (tp μ))›
  have hWm : (tp (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ).Monic := hμm
  obtain ⟨Sk, hxPS, hcB, -⟩ := infW3_series (infData3 C) hn2 he1 heg hrg' (fun he2 => (hab' he2).2) hae hU hUr hℓ
    _ (hrr.trans hrN.le) μ B rg hμm hβ
  refine ⟨?_, fun hq => ?_⟩
  · -- `x`: `ε(t) = c·sᵉ`, `c ≠ 0`
    have hc0' : ev μ (infc3 (infData3 C) μ B) ≠ 0 := fun h0' => by rw [h0', zero_mul] at hcB; exact zero_ne_one hcB
    have hc0 : ev (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).c ≠ 0 := hc0'
    have hα : ev (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).α = 0 := map_zero (ev μ)
    have hεx : ε (xF C.atInf) = HahnSeries.single ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).e : ℤ) (ev (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).c) := by
      rw [xF_eq_algebraMap (C := C.atInf), eps_algebraMap hε, rhoW, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X, xPS, hα, map_zero, zero_add, map_mul, HahnSeries.ofPowerSeries_C,
        HahnSeries.ofPowerSeries_X_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
    have hord : (ε (xF C.atInf)).orderTop = (((infData3 C).e : ℤ) : WithTop ℤ) := by
      rw [hεx, HahnSeries.orderTop_single hc0]; rfl
    exact val_eq_of_bridge ((infData3 C).e : ℤ) hord (hbr (xF C.atInf))
  · -- `q(u)`: the S2 reading and `sep_mem`
    obtain ⟨hd, hl, hz, -⟩ := infW3_sep_reading h _ le_rfl μ B rg hμlc hβ q hq
    have hd' : sord (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ (max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1)) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).elemSeries C.atInf (biInf C) (max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1)) (coordsInf3 (infData3 C) q)).2 =
        (infData3 C).e * (infData3 C).sumA := hd
    have hz' : (infData3 C).e * (infData3 C).sumA + 1 ≤
        sord (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).μ (max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1)) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).elemSeries C.atInf (biInf C) (max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1)) (coordsInf3 (infData3 C) q)).1 := hz h0
    have hl' : (infData3 C).e * (infData3 C).sumA + 1 < (infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length := hl
    have hmem := sep_mem hε hmax hWm (T := (max ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).M + 1) ((infW3 (infData3 C) (infN3 (infData3 C)) μ B rg).ys.length + 1))) (le_trans (Nat.le_succ _) (le_max_right _ _))
      (coordsInf3 (infData3 C) q) (by omega) (by omega)
    rw [mem_placeIdeal_iff] at hmem
    have hX : PowerSeries.X ^ 1 ∣ sigmaW hε (zOC hmax (coordsInf3 (infData3 C) q)) := by
      rw [pow_one]; exact PowerSeries.X_dvd_iff.2 hmem
    have hord := (ofPS_order_iff _ 1).2 hX
    rw [ofPS_sigma] at hord
    have hphi : phiInf C ((tp q).eval₂ (algebraMap ℚ (FF C)) (yF C ^ (infData3 C).e *
        ((xF C) ^ (T.natDegree / (infData3 C).g))⁻¹)) = (zOC hmax (coordsInf3 (infData3 C) q)).1 := by
      show (phiInf C : FF C →+* FF C.atInf) _ = _
      rw [Polynomial.hom_eval₂, show (phiInf C : FF C →+* FF C.atInf).comp (algebraMap ℚ (FF C)) =
        algebraMap ℚ (FF C.atInf) from RingHom.ext_rat _ _]
      erw [phiInf_u h hT]
      rw [← vecL_coordsInf3 h hmax q hq]
      rfl
    have hle : Place.val C.atInf (.inl v0) (phiInf C ((tp q).eval₂ (algebraMap ℚ (FF C))
        (yF C ^ (infData3 C).e * ((xF C) ^ (T.natDegree / (infData3 C).g))⁻¹))) ≤ WithZero.exp (-1) := by
      rw [hphi, hbr]
      rcases hord with h0' | h1'
      · rw [h0', HahnSeries.orderTop_zero]; exact le_top
      · have hne : ε (zOC hmax (coordsInf3 (infData3 C) q)).1 ≠ 0 := by
          intro h0'; rw [h0', HahnSeries.order_zero] at h1'; norm_num at h1'
        rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne, neg_neg]; exact_mod_cast h1'
    exact lt_of_le_of_lt hle (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)

/-- **At the place of `fibreInfOf3`'s `i`-th witness** (the factor `q`): `x` has value `exp e`, and for
`deg q < g`, `q(yᵉ/x^{d'})` lies in the place. -/
lemma inf_place_vals {C : Curve} [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true) {T : PQ}
    (hT : superF C = some T) (i : ℕ) (hi : i < (infFactors3 (infData3 C)).length) (w' : InfPlace C)
    (hw : PlaceIs C.atInf ((fibreInfOf3 C).places[i]'(by rw [fibreInfOf3_length]; exact hi)) w'.1.asIdeal) :
    Place.val C (.inr w') (xF C) = WithZero.exp ((infData3 C).e : ℤ) ∧
    (((infFactors3 (infData3 C))[i]).natDegree < (infData3 C).g →
      Place.val C (.inr w') ((tp (infFactors3 (infData3 C))[i]).eval₂ (algebraMap ℚ (FF C))
        (yF C ^ (infData3 C).e * ((xF C) ^ (T.natDegree / (infData3 C).g))⁻¹)) < 1) := by
  classical
  obtain ⟨hn2, hDn, he1, heg, hrg', hab', hae, hU, hUr, hℓ, hrr, hrN, -⟩ := inf3_ctx h
  have hi' : i < (fibreInfOf3 C).places.length := by rw [fibreInfOf3_length]; exact hi
  set q := (infFactors3 (infData3 C))[i] with hqdef
  obtain ⟨hfac, -, -⟩ := infFactors3_facts h
  obtain ⟨hqlc, hqirr, hqK⟩ := hfac q (List.getElem_mem hi)
  have hg1 : 0 < (infData3 C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  obtain ⟨μ, B, rg, heq, hμlc, hμirr, -, h0, -⟩ := infWq3_spec (C := C) (infN3 (infData3 C)) q hqlc hqirr hqK hDn hg1
  have hβ : ev μ B ^ (infData3 C).g = algebraMap ℚ (Kμ μ) (infData3 C).ℓ := by
    obtain ⟨k, hk⟩ := hqK
    have := congrArg (Polynomial.aeval (ev μ B)) hk
    rw [map_mul, h0, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact sub_eq_zero.1 this
  haveI : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
  have hμm : (tp μ).Monic := monic_of_lc hμlc
  have hfw := checkFibre_fibreInfOf3 C h
  have hmax := checkC01_basis (checkC01_mcInf3 C h)
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := val_bridge_of C.atInf (biInf C) (mcInf C) hmax (fibreInfOf3 C) hfw ⟨i, hi'⟩
  have hv : w'.1 = v0 := (huniq w'.1).1 hw
  have hget : (fibreInfOf3 C).places.get ⟨i, hi'⟩ = infW3 (infData3 C) (infN3 (infData3 C)) μ B rg := by
    rw [← heq]; simp [fibreInfOf3_places, hqdef]
  have hval : ∀ z : FF C, Place.val C (.inr w') z = Place.val C.atInf (.inl v0) (phiInf C z) := by
    intro z; rw [← hv]; rfl
  obtain ⟨hx, hqu⟩ := inf_witness_vals h hT q μ B rg hμlc hβ h0 hmax v0 _ hget ε hε hbr
  refine ⟨?_, fun hq => ?_⟩
  · have hx' : v0.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-((infData3 C).e : ℤ)) := hx
    rw [hval, phiInf_xF]
    show v0.valuation (FF C.atInf) (xF C.atInf)⁻¹ = _
    rw [map_inv₀, hx', ← WithZero.exp_neg, neg_neg]
  · rw [hval]; exact hqu hq

end Risch.AlgC.M3
