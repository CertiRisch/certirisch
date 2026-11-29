import Risch.G5.PsiReg
import Risch.G5.K.OCEquiv
import Risch.K0.G5Compat
import Risch.K0.DivToK

/-!
# ADR 0038 P4, part 4: `OC C ≅ ℚ[x][Y]/(Yⁿ − f)` and evaluation at points

By P3a the map `ℚ[x][Y]/(Yⁿ − f) → OC C`, `Y ↦ y`, is onto, and it is injective because
`1, y, …, y^{n−1}` are independent over `ℚ(x)` (`ocEquiv`). So every point `(a, b)` of
`bⁿ = f(a)` in a field `L` gives a ring hom `OC C → L`, `x ↦ a`, `y ↦ b` (`evPt`).
-/

namespace Risch.G5

open Risch.GC Polynomial IsDedekindDomain CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma yOC_root : aeval (yOC C) C.toPoly = 0 :=
  Risch.G5.K.yOC_rootK C

/-- `ℚ[x][Y]/(Yⁿ − f) → OC C`, `Y ↦ y`. -/
noncomputable def ocHom : AdjoinRoot C.toPoly →+* OC C :=
  AdjoinRoot.lift (algebraMap ℚ[X] (OC C)) (yOC C) (by rw [← aeval_def]; exact yOC_root C)

lemma ocHom_root : ocHom C (AdjoinRoot.root _) = yOC C :=
  Risch.G5.K.ocHom_rootK C

lemma ocHom_of (a : ℚ[X]) : ocHom C (AdjoinRoot.of _ a) = algebraMap ℚ[X] (OC C) a :=
  Risch.G5.K.ocHom_ofK C a


lemma ocHom_surjective (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : Function.Surjective (ocHom C) :=
  Risch.G5.K.ocHom_surjectiveK C f hf ⟨gw.s, gw.t⟩ hgw

lemma ocHom_injective (f : PQ) (hf : superF C = some f) : Function.Injective (ocHom C) :=
  Risch.G5.K.ocHom_injectiveK C f hf


/-- **`OC C ≅ ℚ[x][Y]/(Yⁿ − f)`** (P3a). -/
noncomputable def ocEquiv (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) : AdjoinRoot C.toPoly ≃+* OC C :=
  RingEquiv.ofBijective (ocHom C) ⟨ocHom_injective C f hf, ocHom_surjective C f hf gw hgw⟩

/-- **Evaluation at a point** `(a, b)`, `bⁿ = f(a)`, of a field `L`. -/
noncomputable def evPt (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) : OC C →+* L :=
  (AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap ℚ L) a) b (by
    rw [toPoly_of_superF C hf, eval₂_sub, eval₂_X_pow, eval₂_C, coe_eval₂RingHom, ← aeval_def, hab,
      sub_self])).comp (ocEquiv C f hf gw hgw).symm.toRingHom

lemma evPt_yOC (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) :
    evPt C f hf gw hgw a b hab (yOC C) = b := by
  have : (ocEquiv C f hf gw hgw).symm (yOC C) = AdjoinRoot.root _ := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_root C).symm
  simp only [evPt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_root]

lemma evPt_algebraMap (f : PQ) (hf : superF C = some f) (gw : GoodW)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) {L : Type*} [Field L] [CharZero L]
    (a b : L) (hab : b ^ C.n = aeval a (CPolynomial.toPoly f)) (q : ℚ[X]) :
    evPt C f hf gw hgw a b hab (algebraMap ℚ[X] (OC C) q) = aeval a q := by
  have : (ocEquiv C f hf gw hgw).symm (algebraMap ℚ[X] (OC C) q) = AdjoinRoot.of _ q := by
    rw [RingEquiv.symm_apply_eq]; exact (ocHom_of C q).symm
  simp only [evPt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this,
    AdjoinRoot.lift_of, coe_eval₂RingHom, aeval_def]

end Risch.G5
