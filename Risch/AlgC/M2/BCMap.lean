import Risch.GC.K.BaseChange
import Risch.GC.K.DivDefs
import Risch.GC.Div.Defs
import Risch.GC.Div.InfLocal
import Risch.AlgC.M2.Scale
import Risch.GK.BC.BCMap

/-!
# ADR 0058 part A, S3: the base-change map of function fields (for `divBC`, M2-D10)

`bcMap K C : FF C →+* FF (C.baseChange K)`, `x ↦ x`, `y ↦ y`: `ℚ(x) → K(x)` (`ratBC`) followed by
`AdjoinRoot.lift` at `y` (`f`'s coefficients map to the base change's, `toPolyK_baseChange`). It is the
only ring hom with `x ↦ x`, `y ↦ y` (`bcMap_unique`): a ring hom out of `ℚ(x)` is fixed by `x` (ring
homs out of ℚ agree), and one out of `AdjoinRoot` by the base and the root. So the `ι` of M2-S7a,
M2-S7b is `bcMap`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC
open scoped Risch.GK.BC.RatInst

variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

lemma mapRingHom_nonZeroDivisors_le :
    nonZeroDivisors ℚ[X] ≤ Submonoid.comap
      ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
      (nonZeroDivisors (RatFunc K)) :=
  Risch.GK.BC.mapRingHom_nonZeroDivisors_le (Rat.castHom K)

/-- `ℚ(x) → K(x)`, `x ↦ x`. -/
noncomputable def ratBC : RatFunc ℚ →+* RatFunc K :=
  RatFunc.liftRingHom ((algebraMap K[X] (RatFunc K)).comp (Polynomial.mapRingHom (Rat.castHom K)))
    (mapRingHom_nonZeroDivisors_le K)

lemma ratBC_algebraMap (p : ℚ[X]) :
    ratBC K (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap K[X] (RatFunc K) (p.map (Rat.castHom K)) :=
  Risch.GK.BC.ratBC_algebraMap (Rat.castHom K) p

lemma ratBC_X : ratBC K RatFunc.X = RatFunc.X :=
  Risch.GK.BC.ratBC_X (Rat.castHom K)

lemma toPolyK_baseChange (C : Curve) :
    C.toPolyK.map (ratBC K) = (C.baseChange K).toPolyK :=
  Risch.GK.BC.toPolyK_mapC (Rat.castHom K) C

variable (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]

lemma eval₂_bc_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (ratBC K))
      (yF (C.baseChange K)) C.toPolyK = 0 :=
  Risch.GK.BC.eval₂_bc_root (Rat.castHom K) C

/-- **The base-change map** `FF C → FF (C.baseChange K)`: `x ↦ x`, `y ↦ y`. -/
noncomputable def bcMap : FF C →+* FF (C.baseChange K) :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (C.baseChange K))).comp (ratBC K))
    (yF (C.baseChange K)) (eval₂_bc_root K C)

lemma bcMap_y : bcMap K C (yF C) = yF (C.baseChange K) :=
  Risch.GK.BC.bcMap_y (Rat.castHom K) C

lemma bcMap_algebraMap (r : RatFunc ℚ) :
    bcMap K C (algebraMap (RatFunc ℚ) (FF C) r) =
      algebraMap (RatFunc K) (FF (C.baseChange K)) (ratBC K r) :=
  Risch.GK.BC.bcMap_algebraMap (Rat.castHom K) C r

lemma bcMap_x : bcMap K C (xF C) = xF (C.baseChange K) :=
  Risch.GK.BC.bcMap_x (Rat.castHom K) C

/-- **`bcMap` is the only ring hom with `x ↦ x`, `y ↦ y`.** -/
theorem bcMap_unique (ι : FF C →+* FF (C.baseChange K)) (hx : ι (xF C) = xF (C.baseChange K))
    (hy : ι (yF C) = yF (C.baseChange K)) : ι = bcMap K C :=
  Risch.GK.BC.bcMap_unique (Rat.castHom K) C ι (fun a => RingHom.congr_fun (RingHom.ext_rat
    ((ι.comp (algebraMap (RatFunc ℚ) (FF C))).comp ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))
    (((algebraMap (RatFunc K) (FF (C.baseChange K))).comp ((algebraMap K[X] (RatFunc K)).comp Polynomial.C)).comp
      (Rat.castHom K))) a) hx hy

/-! ### Generic ring homs out of `FF C`, and the chart at infinity -/

/-- A ring hom out of `FF C` is fixed by the images of `x` and `y`. -/
theorem ffHom_ext_Q {T : Type*} [Semiring T] (ψ₁ ψ₂ : FF C →+* T) (hx : ψ₁ (xF C) = ψ₂ (xF C))
    (hy : ψ₁ (yF C) = ψ₂ (yF C)) : ψ₁ = ψ₂ :=
  Risch.GK.BC.ffHom_ext C ψ₁ ψ₂ (fun a => RingHom.congr_fun (RingHom.ext_rat
    ((ψ₁.comp (algebraMap (RatFunc ℚ) (FF C))).comp ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))
    ((ψ₂.comp (algebraMap (RatFunc ℚ) (FF C))).comp ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C))) a) hx hy

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] in
lemma mapRingHom_eq_zero_iff (a : PQ) : CPolynomial.mapRingHom (Rat.castHom K) a = 0 ↔ a = 0 :=
  Risch.GK.BC.mapRingHom_eq_zero_iff (Rat.castHom K) a

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] in
lemma infExp_baseChange : (C.baseChange K).infExp = C.infExp :=
  Risch.GK.BC.infExp_mapC (Rat.castHom K) C

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] in
lemma recip_map (a : PQ) (k : ℕ) :
    recip (CPolynomial.mapRingHom (Rat.castHom K) a) k = CPolynomial.mapRingHom (Rat.castHom K) (recip a k) :=
  Risch.GK.BC.recip_map (Rat.castHom K) a k

omit [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)] in
/-- The chart at infinity commutes with base change. -/
lemma atInf_baseChange : (C.baseChange K).atInf = C.atInf.baseChange K :=
  Risch.GK.BC.atInf_mapC (Rat.castHom K) C

lemma eval₂_bcInf_root :
    Polynomial.eval₂ ((algebraMap (RatFunc K) (FF (C.baseChange K).atInf)).comp (ratBC K))
      (yF (C.baseChange K).atInf) C.atInf.toPolyK = 0 :=
  Risch.GK.BC.eval₂_bcInf_root (Rat.castHom K) C

/-- **The base-change map on the charts at infinity** `FF C.atInf → FF (C.baseChange K).atInf`. -/
noncomputable def bcMapInf : FF C.atInf →+* FF (C.baseChange K).atInf :=
  AdjoinRoot.lift ((algebraMap (RatFunc K) (FF (C.baseChange K).atInf)).comp (ratBC K))
    (yF (C.baseChange K).atInf) (eval₂_bcInf_root K C)

lemma bcMapInf_y : bcMapInf K C (yF C.atInf) = yF (C.baseChange K).atInf :=
  Risch.GK.BC.bcMapInf_y (Rat.castHom K) C

lemma bcMapInf_x : bcMapInf K C (xF C.atInf) = xF (C.baseChange K).atInf :=
  Risch.GK.BC.bcMapInf_x (Rat.castHom K) C

/-- **`bcMap` and the charts at infinity commute** (`phiInf` on both sides). -/
theorem phiInf_bcMap :
    (Risch.GC.K.phiInf (C.baseChange K)).toRingHom.comp (bcMap K C) =
      (bcMapInf K C).comp (phiInf C).toRingHom :=
  by
  rw [← Risch.K0.Wrap.phiInf_eq]
  exact Risch.GK.BC.phiInf_bcMap (Rat.castHom K) C

end Risch.AlgC.M2
