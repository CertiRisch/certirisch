import Risch.AlgC.M2.RB.DivBCK

/-!
# ADR 0058 part B, B5: every place of `C'` lies over a place of `C` (M2-S7Kd)

Part A's `Under.lean` and `PlaceOver.lean` one level up (`K → K'` along `ι`):

* `exists_underK`: for `K'` algebraic over ℚ and `ψ : FF C → FF D` extending `ratBCK ι`, every
  height-one prime of `OC D` contracts to a height-one prime of `OC C`, with `v ∘ ψ = v_P^e`, `e ≥ 1`
  (`K'[X]` is integral over `K[X]`: every element of `K'` is integral over ℚ);
* **M2-S7Kd `exists_place_overK`** (signed text verbatim): `C' = curveMap ι C` (`hC`), `ιF = bcMapK`
  (`bcMapK_unique`); finite places by `exists_underK` for `bcMapK`, infinite ones by `exists_underK`
  for `bcMapInfK` on the charts at infinity (`phiInf_bcMapK`), whose contraction contains `t`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain

set_option linter.unusedSectionVars false

section UnderK

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K'] (ι : K →+* K')

/-- The two ring homs `K[X] → FF D` (through `FF C` by `ψ`, or through `K'[X]`) agree. -/
lemma un_comp_eqK (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Curve K')
    [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D) (ratBCK ι r)) :
    (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C)) := by
  refine RingHom.ext fun p => ?_
  simp only [RingHom.comp_apply, coe_mapRingHom]
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C), hψ, ratBCK_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- `ψ` maps `OC C` into `OC D`. -/
lemma un_memK (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Curve K')
    [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hcomp : (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C)))
    (a : Risch.GC.K.OC C) :
    (ψ.comp (algebraMap (Risch.GC.K.OC C) (FF C))) a ∈ Risch.GC.K.OC D :=
  (mem_integralClosure_iff _ _).2
    (IsIntegral.map_of_comp_eq (mapRingHom ι) ψ hcomp ((mem_integralClosure_iff _ _).1 a.2))

/-- `ψ` restricted to the integral closures. -/
noncomputable def un_psiOK (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Curve K')
    [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hcomp : (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C))) :
    Risch.GC.K.OC C →+* Risch.GC.K.OC D :=
  (ψ.comp (algebraMap (Risch.GC.K.OC C) (FF C))).codRestrict _ (un_memK ι C D ψ hcomp)

/-- Every nonzero ideal of `OC D` meets `K[X]` (through `ι`) nontrivially: `K'` is algebraic. -/
lemma un_exists_cK (hK' : Algebra.IsAlgebraic ℚ K') (D : Curve K') [Fact (Irreducible D.toPolyK)]
    (I : Ideal (Risch.GC.K.OC D)) (hI : I ≠ ⊥) :
    ∃ c : K[X], c ≠ 0 ∧ algebraMap K'[X] (Risch.GC.K.OC D) (c.map ι) ∈ I := by
  let _ : Algebra K[X] K'[X] := (mapRingHom ι).toAlgebra
  let _ : Algebra K[X] (Risch.GC.K.OC D) :=
    ((algebraMap K'[X] (Risch.GC.K.OC D)).comp (mapRingHom ι)).toAlgebra
  have : IsScalarTower K[X] K'[X] (Risch.GC.K.OC D) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hC : ∀ k : K', IsIntegral K[X] (Polynomial.C k) := by
    intro k
    have hk : IsIntegral ℚ k := (hK'.isAlgebraic k).isIntegral
    exact IsIntegral.map_of_comp_eq ((Polynomial.C : K →+* K[X]).comp (Rat.castHom K))
      (Polynomial.C : K' →+* K'[X]) (RingHom.ext_rat _ _) hk
  have hX : IsIntegral K[X] (X : K'[X]) := by
    have h := isIntegral_algebraMap (R := K[X]) (A := K'[X]) (x := X)
    rwa [RingHom.algebraMap_toAlgebra, coe_mapRingHom, Polynomial.map_X] at h
  have : Algebra.IsIntegral K[X] K'[X] := ⟨fun p => by
    induction p using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact hp.add hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact h.mul hX⟩
  obtain ⟨r, hr, hr0⟩ := I.ne_bot_iff.mp hI
  have hint : IsIntegral K[X] r := isIntegral_trans r (Algebra.IsIntegral.isIntegral (R := K'[X]) r)
  obtain ⟨c, hc, hc0⟩ := (Ideal.under K[X] I).ne_bot_iff.mp
    (Ideal.under_ne_bot_of_integral_mem hr0 hr hint)
  exact ⟨c, hc0, hc⟩

/-- Under `ψ : FF C → FF D` extending `ratBCK ι`, with `K'` algebraic over ℚ, every height-one prime
`v` of `OC D` contracts to a height-one prime `P` of `OC C`, and `v`'s valuation along `ψ` is `P`'s to a
power `e ≥ 1`. -/
theorem exists_underK (hK' : Algebra.IsAlgebraic ℚ K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (D : Curve K') [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hψ : ∀ r : RatFunc K, ψ (algebraMap (RatFunc K) (FF C) r) =
      algebraMap (RatFunc K') (FF D) (ratBCK ι r))
    (v : HeightOneSpectrum (Risch.GC.K.OC D)) :
    ∃ (P : HeightOneSpectrum (Risch.GC.K.OC C)) (e : ℕ), 1 ≤ e ∧
      (∀ a : Risch.GC.K.OC C, a ∈ P.asIdeal ↔
        v.valuation (FF D) (ψ (algebraMap (Risch.GC.K.OC C) (FF C) a)) < 1) ∧
      ∀ z : FF C, v.valuation (FF D) (ψ z) = P.valuation (FF C) z ^ e := by
  have hcomp := un_comp_eqK ι C D ψ hψ
  let ψO := un_psiOK ι C D ψ hcomp
  let P₀ : Ideal (Risch.GC.K.OC C) := v.asIdeal.comap ψO
  have hP₀ : P₀ ≠ ⊥ := by
    obtain ⟨c, hc0, hc⟩ := un_exists_cK ι hK' D v.asIdeal v.ne_bot
    rw [Ne, Submodule.eq_bot_iff]
    intro h
    have hmem : algebraMap K[X] (Risch.GC.K.OC C) c ∈ P₀ := by
      rw [Ideal.mem_comap]
      convert hc using 1
      apply Subtype.ext
      have := congrArg (fun f => f c) hcomp
      simp only [RingHom.comp_apply, coe_mapRingHom] at this
      exact this.symm
    have h0 := congrArg (fun x : Risch.GC.K.OC C => (x : FF C)) (h _ hmem)
    simp only [ZeroMemClass.coe_zero] at h0
    change algebraMap K[X] (FF C) c = 0 at h0
    rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF C),
      map_eq_zero_iff _ (algebraMap (RatFunc K) (FF C)).injective,
      map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))] at h0
    exact hc0 h0
  let P : HeightOneSpectrum (Risch.GC.K.OC C) := ⟨P₀, Ideal.IsPrime.comap ψO, hP₀⟩
  let w := (v.valuation (FF D)).comap ψ
  have hψO : ∀ a : Risch.GC.K.OC C, ψ (algebraMap (Risch.GC.K.OC C) (FF C) a) =
      algebraMap (Risch.GC.K.OC D) (FF D) (ψO a) := fun _ => rfl
  have hwa : ∀ a : Risch.GC.K.OC C, w (algebraMap (Risch.GC.K.OC C) (FF C) a) =
      v.valuation (FF D) (algebraMap (Risch.GC.K.OC D) (FF D) (ψO a)) := by
    intro a
    rw [← hψO]
    rfl
  have hle : ∀ a : Risch.GC.K.OC C, w (algebraMap (Risch.GC.K.OC C) (FF C) a) ≤ 1 := by
    intro a
    rw [hwa]
    exact v.valuation_le_one (ψO a)
  have hlt : ∀ a : Risch.GC.K.OC C,
      w (algebraMap (Risch.GC.K.OC C) (FF C) a) < 1 ↔ a ∈ P.asIdeal := by
    intro a
    rw [hwa]
    exact v.valuation_lt_one_iff_mem (ψO a)
  obtain ⟨e, he, hw⟩ := valuation_eq_pow_of_le_one P w hle hlt
  exact ⟨P, e, he, fun a => (hlt a).symm, fun z => hw z⟩

end UnderK

/-- **M2-S7Kd (new; `exists_place_over` (part A) relative to `K ⊆ K'`; review 2's M-2).** Every
`K'`-place lies over a `K`-place, with an index `e ≥ 1`. -/
theorem exists_place_overK {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K']
    [DecidableEq K'] [CharZero K'] (hK' : Algebra.IsAlgebraic ℚ K') (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (ιF : FF C →+* FF C') (hx : ιF (xF C) = xF C') (hy : ιF (yF C) = yF C')
    (hc : ∀ c : K, ιF (algebraMap K (FF C) c) = algebraMap K' (FF C') (ι c))
    (Q' : Risch.GC.K.Place C') :
    ∃ (Q : Risch.GC.K.Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val C' Q' (ιF z) = Risch.GC.K.Place.val C Q z ^ e := by
  obtain rfl := curve_eq_curveMap ι C C' hC
  rw [bcMapK_unique ι C ιF hx hy hc]
  rcases Q' with v | w
  · obtain ⟨P, e, he, -, hval⟩ := exists_underK ι hK' C (curveMap ι C) (bcMapK ι C)
      (bcMapK_algebraMap ι C) v
    exact ⟨.inl P, e, he, hval⟩
  · obtain ⟨P, e, he, hmem, hval⟩ := exists_underK ι hK' C.atInf (curveMap ι C).atInf
      (bcMapInfK ι C) (bcMapInfK_algebraMap ι C) w.1
    have hX : algebraMap K[X] (Risch.GC.K.OC C.atInf) X ∈ P.asIdeal := by
      rw [hmem, ← xF_eq_algebraMapK, bcMapInfK_x, xF_eq_algebraMapK]
      exact (w.1.valuation_lt_one_iff_mem _).2 w.2
    refine ⟨.inr ⟨P, hX⟩, e, he, fun z => ?_⟩
    have hc' := RingHom.congr_fun (phiInf_bcMapK ι C) z
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at hc'
    simp only [Risch.GC.K.Place.val, hc']
    exact hval _

end Risch.AlgC.M2
