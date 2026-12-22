import Risch.AlgC.M2.RB.DivBCK
import Risch.GK.BC.PlaceOver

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
    (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C)) :=
  Risch.GK.BC.un_comp_eq ι C D ψ hψ

/-- `ψ` maps `OC C` into `OC D`. -/
lemma un_memK (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Curve K')
    [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hcomp : (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C)))
    (a : Risch.GC.K.OC C) :
    (ψ.comp (algebraMap (Risch.GC.K.OC C) (FF C))) a ∈ Risch.GC.K.OC D :=
  Risch.GK.BC.un_mem ι C D ψ hcomp a

/-- `ψ` restricted to the integral closures. -/
noncomputable def un_psiOK (C : Curve K) [Fact (Irreducible C.toPolyK)] (D : Curve K')
    [Fact (Irreducible D.toPolyK)] (ψ : FF C →+* FF D)
    (hcomp : (algebraMap K'[X] (FF D)).comp (mapRingHom ι) = ψ.comp (algebraMap K[X] (FF C))) :
    Risch.GC.K.OC C →+* Risch.GC.K.OC D :=
  (ψ.comp (algebraMap (Risch.GC.K.OC C) (FF C))).codRestrict _ (un_memK ι C D ψ hcomp)

/-- Every nonzero ideal of `OC D` meets `K[X]` (through `ι`) nontrivially: `K'` is algebraic. -/
lemma un_exists_cK (hK' : Algebra.IsAlgebraic ℚ K') (D : Curve K') [Fact (Irreducible D.toPolyK)]
    (I : Ideal (Risch.GC.K.OC D)) (hI : I ≠ ⊥) :
    ∃ c : K[X], c ≠ 0 ∧ algebraMap K'[X] (Risch.GC.K.OC D) (c.map ι) ∈ I :=
  Risch.GK.BC.un_exists_c ι (Risch.GK.BC.isAlgebraic_of_rat ι hK') D I hI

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
      ∀ z : FF C, v.valuation (FF D) (ψ z) = P.valuation (FF C) z ^ e :=
  Risch.GK.BC.exists_under ι (Risch.GK.BC.isAlgebraic_of_rat ι hK') C D ψ hψ v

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
  have : Fact (Irreducible (CM.mapC ι C).toPolyK) := ‹Fact (Irreducible (curveMap ι C).toPolyK)›
  exact Risch.GK.BC.exists_place_over ι (Risch.GK.BC.isAlgebraic_of_rat ι hK') C ιF hx hy
    (fun a => by rw [Risch.GK.BC.const_eq, Risch.GK.BC.const_eq]; exact hc a) Q'

end Risch.AlgC.M2
