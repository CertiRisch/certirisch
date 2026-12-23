import Risch.AlgC.M2.DivBC
import Risch.AlgC.M2.Under
import Risch.GK.BC.PlaceOver

/-!
# ADR 0058 part A, S3: every place of the base change lies over a place of `C` (M2-S7a)

**M2-S7a `exists_place_over`** (`K` algebraic over ℚ): at a finite place, `exists_under` for `bcMap`;
at an infinite place, `exists_under` for `bcMapInf` on the charts at infinity (`phiInf_bcMap`), whose
contraction contains `t = 1/x` (so it is an infinite place of `C`).
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC IsDedekindDomain
open scoped Risch.GK.BC.RatInst

lemma xF_eq_algebraMapK {K : Type} [Field K] [DecidableEq K] [CharZero K] (D : Curve K)
    [Fact (Irreducible D.toPolyK)] :
    xF D = algebraMap (Risch.GC.K.OC D) (FF D) (algebraMap K[X] (Risch.GC.K.OC D) X) := by
  rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K[X] (RatFunc K) (FF D),
    RatFunc.algebraMap_X]
  rfl

/-- **M2-S7a (new; every place of the base change lies over a place of `C`, review M-5).** `ι` is
the map `FF C → FF (C.baseChange K)` with `x ↦ x`, `y ↦ y` (unique: a ring map out of a field of
characteristic 0 fixes ℚ). `Q` lies over `P` with index `e` iff `v_Q ∘ ι = v_P^e`. `K` algebraic over ℚ (confirmation M-A2: for
`K = ℚ(t)` a place over `x − t` is trivial on `ℚ(C)`). -/
theorem exists_place_over (K : Type) [Field K] [DecidableEq K] [CharZero K]
    (hK : Algebra.IsAlgebraic ℚ K) (C : Curve)
    [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) (Q : Risch.GC.K.Place (C.baseChange K)) :
    ∃ (P : Place C) (e : ℕ), 1 ≤ e ∧
      ∀ z : FF C, Risch.GC.K.Place.val (C.baseChange K) Q (ι z) = Place.val C P z ^ e := by
  obtain ⟨P, e, he, hval⟩ := Risch.GK.BC.exists_place_over (Rat.castHom K)
    (by convert hK; exact Subsingleton.elim _ _) C ι hx hy (fun a => RingHom.congr_fun (RingHom.ext_rat
      ((ι.comp (algebraMap (RatFunc ℚ) (FF C))).comp ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))
      (((algebraMap (RatFunc K) (FF (C.baseChange K))).comp ((algebraMap K[X] (RatFunc K)).comp Polynomial.C)).comp
        (Rat.castHom K))) a) Q
  refine ⟨P, e, he, fun z => ?_⟩
  have h := hval z
  rw [Risch.K0.Wrap.placeVal_eq] at h
  exact h

end Risch.AlgC.M2
