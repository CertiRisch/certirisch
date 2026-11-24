import Risch.GC.K.Fibre
import Risch.GC.K.G3a
import Risch.GC.K.BaseChange
import Risch.AlgC.F2.Deliver
import Risch.NumField.Embed

/-!
# ADR 0057 amendment B: the twisted expansion (a permanent negative control)

Over `K = ℚ(i)`, on the base-changed curve `y² = x² + 5`, the place over `π = x − i` at `(i, 2)`:
* its witness passes `checkPlaceK` (with F2's `irrCertNF`), so S6 gives an expansion `ε` (amended
  `IsExpansion`, `K`-linear);
* composing `ε` with the automorphism `τ̃` of the function field that conjugates the constants
  (`i ↦ −i`) and fixes `x` and `y` gives `ε'`, which satisfies the first three conjuncts of
  `IsExpansion` (the unamended definition), fails amendment B's conjunct, and sends `x + i` to `t`:
  `ε'` lands at the conjugate place, over `x + i`.
* `conjugate_place` (the amendments review L-2): `τ̃` restricts to an automorphism of `OC`, and for
  any prime `P` whose place valuation `ε` is, `ε'` is the place valuation of `P′ = τ̃⁻¹(P) ≠ P`.
Without amendment B, `PlaceIs C w P` would hold for both places (D-S2's uniqueness false).
-/

namespace Risch.GC.K0B

open CompPoly Polynomial Risch.NumField Risch.AlgC
open Risch.GC.K (checkPlaceK PlaceWK IsExpansion)

def mi : PQ := ofList [1, 0, 1]
theorem mid' : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid'
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid' (zcertOf mi) (by native_decide)

abbrev Ki := NF Pi
def i : Ki := NF.gen

/-- `y² = x² + 5` over ℚ. -/
def C0 : Curve := ⟨2, [ofList [-5, 0, -1], 0]⟩
def f0 : PQ := ofList [5, 0, 1]

theorem superF_C0 : G5.superF C0 = some f0 := by native_decide
theorem sq_f0 : Squarefree (CPolynomial.toPoly f0) :=
  G5.squarefree_of_bezout f0 ⟨ofList [1/5], ofList [0, -1/10]⟩ (by native_decide)
theorem deg_f0 : 0 < f0.natDegree := by native_decide

abbrev CK : Curve Ki := C0.baseChange Ki
instance factCK : Fact (Irreducible CK.toPolyK) := ⟨irreducible_baseChange_superF Ki C0 f0 superF_C0 sq_f0 deg_f0⟩

def cz (a : Ki) : Poly Ki := CPolynomial.C a
def zK : Poly Ki := CPolynomial.X
def q (a : ℚ) : Ki := (a : Ki)

/-- The place over `x = i`, `y = 2`: `y = 2 + (i/2)t + (5/16)t² + t³Z`, `h(Z) = 4Z + 5i/16`. -/
def wI : PlaceWK Ki Unit :=
  ⟨(), zK, (), cz i, 1, 1, 1, [cz (q 2), cz (i * q (1/2)), cz (q (5/16))], 3, cz (-(i * q (5/64))),
   cz (q (1/4)), [zK - cz i, 0], [0, 0]⟩

def piI : Poly Ki := zK - cz i

#guard checkPlaceK (F2.irrCertNF Pi) CK (powBK 2) piI wI
theorem check_wI : checkPlaceK (F2.irrCertNF Pi) CK (powBK 2) piI wI = true := by native_decide

/-! ## Conjugation `τ : i ↦ −i` on `ℚ(i)`, and `τ̃` on the function field -/

theorem d_Pi : Pi.d = 2 := by native_decide
theorem lc0 : Pi.lowerCoeff ⟨0, by rw [d_Pi]; decide⟩ = 1 := by native_decide
theorem lc1 : Pi.lowerCoeff ⟨1, by rw [d_Pi]; decide⟩ = 0 := by native_decide
theorem poly_Pi : Pi.poly = X ^ 2 + 1 := by
  rw [CompPoly.Extension.ExtensionParams.poly]
  have : ∀ (n : ℕ) (h : n = 2) (c : Fin n → ℚ), c ⟨0, by omega⟩ = 1 → c ⟨1, by omega⟩ = 0 →
      (X ^ n + ∑ i : Fin n, Polynomial.C (c i) * X ^ (i : ℕ) : ℚ[X]) = X ^ 2 + 1 := by
    intro n h c h0 h1; subst h
    have e0 : c 0 = 1 := h0
    have e1 : c 1 = 0 := h1
    simp [Fin.sum_univ_two, e0, e1]
  exact this _ d_Pi _ lc0 lc1

theorem root_sq : AdjoinRoot.root Pi.poly ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root Pi.poly
  rw [show Polynomial.eval₂ (AdjoinRoot.of Pi.poly) (AdjoinRoot.root Pi.poly) Pi.poly =
      Polynomial.eval₂ (AdjoinRoot.of Pi.poly) (AdjoinRoot.root Pi.poly) (X ^ 2 + 1) from
      congrArg _ poly_Pi] at h
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h
  exact eq_neg_of_add_eq_zero_left h

noncomputable def τA : AdjoinRoot Pi.poly →+* AdjoinRoot Pi.poly :=
  AdjoinRoot.lift (AdjoinRoot.of Pi.poly) (-AdjoinRoot.root Pi.poly) (by
    have key : ∀ q : ℚ[X], q = X ^ 2 + 1 → q.eval₂ (AdjoinRoot.of Pi.poly) (-AdjoinRoot.root Pi.poly) = 0 := by
      intro q hq; subst hq
      simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_one, neg_sq, root_sq, neg_add_cancel]
    exact key _ poly_Pi)

noncomputable def τ : Ki →+* Ki :=
  (NF.equivAdjoinRoot Pi).symm.toRingHom.comp (τA.comp (NF.equivAdjoinRoot Pi).toRingHom)

theorem τ_i : τ i = -i := by
  apply (NF.equivAdjoinRoot Pi).injective
  simp only [τ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply, i, equivAdjoinRoot_gen, τA, AdjoinRoot.lift_root, map_neg]

theorem i_ne_zero : i ≠ 0 := by
  intro h
  have h2 : (NF.equivAdjoinRoot Pi i) ^ 2 = -1 := by rw [i, equivAdjoinRoot_gen, root_sq]
  rw [h, map_zero, zero_pow two_ne_zero] at h2
  exact zero_ne_one (neg_eq_zero.1 h2.symm).symm |>.elim

theorem neg_i_ne : -i ≠ i := by
  intro h
  have : (2 : Ki) * i = 0 := by rw [two_mul]; nth_rewrite 1 [← h]; exact neg_add_cancel i
  rcases mul_eq_zero.1 this with h2 | h2
  · exact two_ne_zero h2
  · exact i_ne_zero h2

/-- `τ` on `Ki[X]` and `Ki(x)` (coefficientwise). -/
noncomputable abbrev τP : Ki[X] →+* Ki[X] := Polynomial.mapRingHom τ
theorem hτP : nonZeroDivisors Ki[X] ≤ (nonZeroDivisors Ki[X]).comap τP := fun p hp => by
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
  rw [mem_nonZeroDivisors_iff_ne_zero] at hp
  exact (Polynomial.map_ne_zero_iff τ.injective).2 hp
noncomputable abbrev τK : RatFunc Ki →+* RatFunc Ki := RatFunc.mapRingHom τP hτP

theorem τK_algebraMap (p : Ki[X]) : τK (algebraMap Ki[X] (RatFunc Ki) p) = algebraMap Ki[X] (RatFunc Ki) (τP p) := by
  have h := RatFunc.map_apply_div τP hτP p 1
  simp only [map_one, div_one] at h
  exact h

/-- `τ` fixes the image of ℚ. -/
theorem τ_comp_cast : τ.comp (Rat.castHom Ki) = Rat.castHom Ki := RingHom.ext_rat _ _

theorem τP_toPoly : CK.toPoly.map τP = CK.toPoly := by
  rw [toPoly_baseChange, Polynomial.map_map, Polynomial.mapRingHom_comp, τ_comp_cast]

theorem τK_toPolyK : CK.toPolyK.map τK = CK.toPolyK := by
  rw [Curve.toPolyK, Polynomial.map_map]
  conv_rhs => rw [← τP_toPoly]
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun p => τK_algebraMap p

/-- `τ̃ : FF CK → FF CK`: constants by `τ`, `x ↦ x`, `y ↦ y`. -/
noncomputable def τF : FF CK →+* FF CK :=
  AdjoinRoot.lift ((AdjoinRoot.of CK.toPolyK).comp τK) (AdjoinRoot.root CK.toPolyK) (by
    rw [← Polynomial.eval₂_map, τK_toPolyK]
    exact AdjoinRoot.eval₂_root _)

theorem τF_xF : τF (xF CK) = xF CK := by
  rw [xF, AdjoinRoot.algebraMap_eq, τF, AdjoinRoot.lift_of, RingHom.comp_apply,
    ← RatFunc.algebraMap_X, τK_algebraMap]
  simp [τP, RatFunc.algebraMap_X]

theorem τF_yF : τF (yF CK) = yF CK := by
  rw [yF, τF, AdjoinRoot.lift_root]

theorem τF_const (a : Ki) : τF (algebraMap Ki (FF CK) a) = algebraMap Ki (FF CK) (τ a) := by
  rw [IsScalarTower.algebraMap_apply Ki (RatFunc Ki) (FF CK), AdjoinRoot.algebraMap_eq, τF,
    AdjoinRoot.lift_of, RingHom.comp_apply, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C,
    τK_algebraMap, IsScalarTower.algebraMap_apply Ki (RatFunc Ki) (FF CK), AdjoinRoot.algebraMap_eq,
    RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C]
  simp [τP]

/-! ## The twisted expansion -/

/-- **The negative control.** From S6's expansion `ε` at the place over `x − i`, `ε' = ε ∘ τ̃`
satisfies the three conjuncts of the unamended `IsExpansion`, fails amendment B's, and sends `x + i`
to `t`: it is an expansion at the conjugate place. -/
theorem twisted_expansion :
    ∃ ε' : FF CK →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly wI.μ)),
      (ε' (xF CK) = HahnSeries.map wI.xSeries (RingEquiv.refl _).toRingHom ∧
        (∀ j < wI.ys.length, (ε' (yF CK)).coeff (j : ℤ) =
          (RingEquiv.refl _) (AdjoinRoot.mk _ (CPolynomial.toPoly (lget wI.ys j)))) ∧
        (ε' (yF CK)).coeff (wI.ys.length : ℤ) =
          (RingEquiv.refl _) (AdjoinRoot.mk _ (CPolynomial.toPoly wI.z0))) ∧
      ¬ Risch.GC.K.IsExpansion CK wI (RingEquiv.refl _) ε' ∧
      ε' (xF CK + algebraMap Ki (FF CK) i) = ε' (xF CK) - HahnSeries.C (algebraMap Ki _ i) := by
  have : Fact (Irreducible (CPolynomial.toPoly wI.μ)) :=
    ⟨(F2.irrCertNF Pi).sound wI.μ () (by native_decide)⟩
  obtain ⟨ε, hε⟩ := Risch.GC.K.exists_expansion (F2.irrCertNF Pi) CK (powBK 2) piI wI check_wI
  refine ⟨ε.comp τF, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [RingHom.comp_apply, τF_xF]; exact hε.1
  · intro j hj; rw [RingHom.comp_apply, τF_yF]; exact hε.2.1 j hj
  · rw [RingHom.comp_apply, τF_yF]; exact hε.2.2.1
  · intro h
    have h1 := h.2.2.2 i
    rw [RingHom.comp_apply, τF_const, τ_i, hε.2.2.2] at h1
    have h2 := HahnSeries.C_injective h1
    exact neg_i_ne ((algebraMap Ki (AdjoinRoot (CPolynomial.toPoly wI.μ))).injective h2)
  · rw [map_add, RingHom.comp_apply, RingHom.comp_apply, τF_const, τ_i, hε.2.2.2, τF_xF, map_neg,
      map_neg, sub_eq_add_neg, map_neg]
    rfl

/-- The twisted expansion sends `x + i` to the uniformizer `t`: it lands at the conjugate place. -/
theorem twisted_lands_conjugate :
    ∃ ε' : FF CK →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly wI.μ)),
      ¬ Risch.GC.K.IsExpansion CK wI (RingEquiv.refl _) ε' ∧
      ε' (xF CK) = HahnSeries.map wI.xSeries (RingEquiv.refl _).toRingHom ∧
      ε' (xF CK + algebraMap Ki (FF CK) i) = HahnSeries.single 1 1 := by
  obtain ⟨ε', ⟨hx, -, -⟩, hne, hplus⟩ := twisted_expansion
  refine ⟨ε', hne, hx, ?_⟩
  rw [hplus, hx]
  have hα : AdjoinRoot.mk (CPolynomial.toPoly wI.μ) (CPolynomial.toPoly wI.α) =
      algebraMap Ki _ i := by
    show AdjoinRoot.mk _ (CPolynomial.toPoly (cz i)) = _
    rw [cz, CPolynomial.C_toPoly, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hc : AdjoinRoot.mk (CPolynomial.toPoly wI.μ) (CPolynomial.toPoly wI.c) = 1 := by
    show AdjoinRoot.mk _ (CPolynomial.toPoly (1 : Poly Ki)) = 1
    rw [CPolynomial.toPoly_one, map_one]
  have he : wI.e = 1 := rfl
  ext n
  simp only [Risch.GC.K.PlaceWK.xSeries, hα, hc, he, RingEquiv.toRingHom_eq_coe, HahnSeries.map_coeff,
    RingEquiv.coe_toRingHom, RingEquiv.refl_apply, map_one, one_mul, pow_one, HahnSeries.coeff_sub,
    map_add, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.coeff_add,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

/-! ## Amendment C: `phiInf` is not determined by `x` and `y` alone over `K`

`τ̃` is an automorphism (`τ̃ ∘ τ̃ = id`), so `ψ = phiInf ∘ τ̃` is an isomorphism `FF C ≃ FF C∞` with the
same images of `x` and `y` as `phiInf` (D-S0's unamended conditions), and `ψ ≠ phiInf`: it conjugates
the constants. -/

theorem τA_τA : τA.comp τA = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
  · simp [τA, AdjoinRoot.lift_of]
  · simp [τA, AdjoinRoot.lift_root, map_neg]

theorem τ_τ (a : Ki) : τ (τ a) = a := by
  simp only [τ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  rw [show τA (τA (NF.equivAdjoinRoot Pi a)) = NF.equivAdjoinRoot Pi a from
    RingHom.congr_fun τA_τA _, RingEquiv.symm_apply_apply]

theorem τK_τK : τK.comp τK = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors Ki[X]) (RingHom.ext fun p => ?_)
  simp only [RingHom.comp_apply, τK_algebraMap, RingHom.id_apply, τP, Polynomial.coe_mapRingHom,
    Polynomial.map_map]
  congr 1
  rw [show τ.comp τ = RingHom.id Ki from RingHom.ext τ_τ, Polynomial.map_id]

theorem τF_τF : τF.comp τF = RingHom.id _ := by
  refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
  · simp only [RingHom.comp_apply, τF, AdjoinRoot.lift_of, RingHom.id_apply]
    rw [show τK (τK r) = r from RingHom.congr_fun τK_τK r]
  · simp only [RingHom.comp_apply, τF, AdjoinRoot.lift_root, RingHom.id_apply]

noncomputable def τE : FF CK ≃+* FF CK := RingEquiv.ofRingHom τF τF τF_τF τF_τF

/-- **The negative control for amendment C.** -/
theorem phiInf_not_unique_without_K_linearity :
    ∃ ψ : FF CK ≃+* FF CK.atInf, ψ (xF CK) = (xF CK.atInf)⁻¹ ∧
      ψ (yF CK) = yF CK.atInf * ((xF CK.atInf) ^ CK.infExp)⁻¹ ∧ ψ ≠ Risch.GC.K.phiInf CK := by
  have hspec := Classical.choose_spec (Risch.GC.K.atInf_equiv (C := CK))
  refine ⟨τE.trans (Risch.GC.K.phiInf CK), ?_, ?_, fun h => ?_⟩
  · show Risch.GC.K.phiInf CK (τF (xF CK)) = _
    rw [τF_xF]; exact hspec.1
  · show Risch.GC.K.phiInf CK (τF (yF CK)) = _
    rw [τF_yF]; exact hspec.2.1
  · have h1 := congrArg (fun φ : FF CK ≃+* FF CK.atInf => φ (algebraMap Ki (FF CK) i)) h
    change Risch.GC.K.phiInf CK (τF (algebraMap Ki (FF CK) i)) = Risch.GC.K.phiInf CK _ at h1
    rw [τF_const, τ_i] at h1
    have h2 := (Risch.GC.K.phiInf CK).injective h1
    exact neg_i_ne ((algebraMap Ki (FF CK)).injective h2)


/-! ## Amendment B: the conjugate place (review L-2)

`τ̃` maps integral elements to integral elements, so it restricts to an automorphism `τO` of `OC`.
For any amended expansion `ε` at the place over `x − i` and any prime `P` it is the place valuation
of, `ε ∘ τ̃` is the place valuation of `P′ = τO⁻¹(P)`, and `P′ ≠ P` (`x + i ∈ P′ \ P`). So, without
amendment B, `PlaceIs` would hold for the two distinct primes `P` and `P′`. -/

instance factμ : Fact (Irreducible (CPolynomial.toPoly wI.μ)) :=
  ⟨(F2.irrCertNF Pi).sound wI.μ () (by native_decide)⟩

theorem τF_algebraMapP (p : Ki[X]) :
    τF (algebraMap Ki[X] (FF CK) p) = algebraMap Ki[X] (FF CK) (τP p) := by
  rw [IsScalarTower.algebraMap_apply Ki[X] (RatFunc Ki) (FF CK) p,
    IsScalarTower.algebraMap_apply Ki[X] (RatFunc Ki) (FF CK) (τP p), AdjoinRoot.algebraMap_eq,
    τF, AdjoinRoot.lift_of, RingHom.comp_apply, τK_algebraMap]

theorem τF_integral {z : FF CK} (hz : IsIntegral Ki[X] z) : IsIntegral Ki[X] (τF z) := by
  obtain ⟨p, hm, hp⟩ := hz
  refine ⟨p.map τP, hm.map τP, ?_⟩
  have h : (algebraMap Ki[X] (FF CK)).comp τP = τF.comp (algebraMap Ki[X] (FF CK)) :=
    RingHom.ext fun q => (τF_algebraMapP q).symm
  rw [Polynomial.eval₂_map, h, ← Polynomial.hom_eval₂, hp, map_zero]

noncomputable def τOh : Risch.GC.K.OC CK →+* Risch.GC.K.OC CK :=
  (τF.comp (Risch.GC.K.OC CK).val.toRingHom).codRestrict (Risch.GC.K.OC CK)
    (fun z => (mem_integralClosure_iff _ _).2 (τF_integral ((mem_integralClosure_iff _ _).1 z.2)))

theorem τOh_val (z : Risch.GC.K.OC CK) : (τOh z).1 = τF z.1 := rfl

theorem τOh_τOh : τOh.comp τOh = RingHom.id _ := by
  ext z; simp only [RingHom.comp_apply, τOh_val, RingHom.id_apply]
  exact RingHom.congr_fun τF_τF z.1

noncomputable def τO : Risch.GC.K.OC CK ≃+* Risch.GC.K.OC CK :=
  RingEquiv.ofRingHom τOh τOh τOh_τOh τOh_τOh

theorem mem_comap_pow (P : Ideal (Risch.GC.K.OC CK)) (k : ℕ) (z : Risch.GC.K.OC CK) :
    z ∈ (P.comap τO) ^ k ↔ τO z ∈ P ^ k := by
  rw [← Ideal.map_symm, ← Ideal.map_pow, Ideal.map_symm, Ideal.mem_comap]

/-- `x + a` in `OC`. -/
noncomputable def xa (a : Ki) : Risch.GC.K.OC CK := algebraMap Ki[X] (Risch.GC.K.OC CK) (X + C a)

theorem xa_val (a : Ki) : (xa a).1 = xF CK + algebraMap Ki (FF CK) a := by
  show algebraMap Ki[X] (FF CK) (X + C a) = _
  rw [map_add, IsScalarTower.algebraMap_apply Ki[X] (RatFunc Ki) (FF CK) X, RatFunc.algebraMap_X,
    ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  rfl

theorem τO_xa : τO (xa i) = xa (-i) := by
  apply Subtype.ext
  show τF (xa i).1 = (xa (-i)).1
  rw [xa_val, xa_val, map_add, τF_xF, τF_const, τ_i]

theorem eps_xa (ε : FF CK →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly wI.μ)))
    (hε : Risch.GC.K.IsExpansion CK wI (RingEquiv.refl _) ε) (a : Ki) :
    ε (xF CK + algebraMap Ki (FF CK) a) =
      HahnSeries.C (algebraMap Ki _ (i + a)) + HahnSeries.single 1 1 := by
  rw [map_add, hε.1, hε.2.2.2]
  have hα : AdjoinRoot.mk (CPolynomial.toPoly wI.μ) (CPolynomial.toPoly wI.α) =
      algebraMap Ki _ i := by
    show AdjoinRoot.mk _ (CPolynomial.toPoly (cz i)) = _
    rw [cz, CPolynomial.C_toPoly, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq]
  have hc : AdjoinRoot.mk (CPolynomial.toPoly wI.μ) (CPolynomial.toPoly wI.c) = 1 := by
    show AdjoinRoot.mk _ (CPolynomial.toPoly (1 : Poly Ki)) = 1
    rw [CPolynomial.toPoly_one, map_one]
  have he : wI.e = 1 := rfl
  ext n
  simp only [Risch.GC.K.PlaceWK.xSeries, hα, hc, he, RingEquiv.toRingHom_eq_coe, HahnSeries.map_coeff,
    RingEquiv.coe_toRingHom, RingEquiv.refl_apply, map_one, one_mul, pow_one, map_add,
    HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X, HahnSeries.coeff_add,
    HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp_all

theorem two_i_ne : (algebraMap Ki (AdjoinRoot (CPolynomial.toPoly wI.μ))) (i + i) ≠ 0 := by
  rw [(_root_.map_ne_zero _)]
  intro h
  exact i_ne_zero (by linear_combination h / 2)

/-- **The conjugate place, machine-checked (review L-2).** For any amended expansion `ε` at the place
over `x − i` and any prime `P` whose place valuation it is, `ε ∘ τ̃` is the place valuation of
`P′ = τO⁻¹(P)`, and `P′ ≠ P`. With `twisted_expansion`, `ε ∘ τ̃` meets the unamended `IsExpansion`, so
without amendment B `PlaceIs CK wI` would hold for two distinct primes. -/
theorem conjugate_place (ε : FF CK →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly wI.μ)))
    (hε : Risch.GC.K.IsExpansion CK wI (RingEquiv.refl _) ε) (P : Ideal (Risch.GC.K.OC CK))
    (hP : Risch.GC.K.IsPlaceValuation CK ε P) :
    Risch.GC.K.IsPlaceValuation CK (ε.comp τF) (P.comap τO) ∧ P.comap τO ≠ P := by
  have hval : Risch.GC.K.IsPlaceValuation CK (ε.comp τF) (P.comap τO) := fun z k => by
    rw [mem_comap_pow, hP]; rfl
  refine ⟨hval, fun h => ?_⟩
  have hin : xa i ∈ P.comap τO := by
    have := (hval (xa i) 1).2
    rw [pow_one] at this
    refine this (Or.inr ?_)
    rw [RingHom.comp_apply, xa_val, map_add, τF_xF, τF_const, τ_i, ← xa_val, xa_val, eps_xa ε hε,
      add_neg_cancel, map_zero, HahnSeries.C_zero, zero_add, HahnSeries.order_single one_ne_zero]
    rfl
  rw [h] at hin
  have := (hP (xa i) 1).1 (by rwa [pow_one])
  rw [xa_val, eps_xa ε hε] at this
  have h0 : (HahnSeries.C (algebraMap Ki (AdjoinRoot (CPolynomial.toPoly wI.μ)) (i + i)) +
      HahnSeries.single (1 : ℤ) (1 : AdjoinRoot (CPolynomial.toPoly wI.μ))).coeff 0 ≠ 0 := by
    simpa [HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single] using two_i_ne
  rcases this with h1 | h1
  · exact h0 (by rw [h1]; rfl)
  · have := HahnSeries.order_le_of_coeff_ne_zero h0
    omega

end Risch.GC.K0B
