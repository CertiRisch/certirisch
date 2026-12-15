import Risch.GC.K.Sep

/-!
# ADR 0065 C5c-1, L0: a curve whose `checkMax` passes is separable over `K(x)`, in any characteristic (§19.3)

`checkMaxAt` tests `det T = a·w` (`T` the trace matrix of the basis) and `a·a₂ = pᵉ` with `p ≠ 0` (Bézout with
`p′`); `checkMax` adds `w ≠ 0`. So the discriminant `κ(det T)` of the basis is nonzero (`discr_bK`). An inseparable
finite extension has zero trace (`Algebra.trace_eq_zero_of_not_isSeparable`), hence zero discriminant. This is what
rules out `y^p = x` over `𝔽_p` (§19.3).
-/

namespace Risch.GC.K

open Polynomial CompPoly Risch.GC.KR

variable {K : Type} [Field K] [DecidableEq K]

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)

/-- **L0 (local form).** `checkMaxAt` with `w ≠ 0` gives separability. -/
theorem isSeparable_of_checkMaxAt (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (c : MaxCert K)
    (h : checkMaxAt C B c = true) (hw : c.w ≠ 0) : Algebra.IsSeparable (RatFunc K) (FF C) := by
  by_contra hns
  have hb := checkMaxAt_basis h
  have cf := checkMaxAt_cert h
  have hn : 0 < C.n := by have := hb.order.valid.2; omega
  have h0 : Algebra.discr (RatFunc K) (bK hb) = 0 := by
    rw [Algebra.discr_def]
    have htm : Algebra.traceMatrix (RatFunc K) (bK hb) = 0 := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_zero_of_not_isSeparable hns]
      rfl
    have : Nonempty (Fin C.n) := ⟨⟨0, hn⟩⟩
    rw [htm, Matrix.det_zero]
  rw [discr_bK hb, cf.disc, CPolynomial.toPoly_mul, map_mul] at h0
  have ha : CPolynomial.toPoly c.a ≠ 0 := by
    intro ha0
    have := congrArg CPolynomial.toPoly cf.aa
    rw [CPolynomial.toPoly_mul, ha0, zero_mul, CPolynomial.toPoly_pow] at this
    exact p_ne_zero h (pow_eq_zero_iff'.1 this.symm).1
  have hw' : CPolynomial.toPoly c.w ≠ 0 := by
    intro h0'; exact hw (CPolynomial.toPoly_injective (by rw [h0', CPolynomial.toPoly_zero]))
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact ha ((map_eq_zero_iff κ (IsFractionRing.injective _ _)).1 h1)
  · exact hw' ((map_eq_zero_iff κ (IsFractionRing.injective _ _)).1 h1)

/-- **L0.** A curve whose `checkMax` passes is separable over `K(x)`, in any characteristic. -/
theorem isSeparable_of_checkMax (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) (c : MaxCert K)
    (h : checkMax C B c = true) : Algebra.IsSeparable (RatFunc K) (FF C) := by
  simp only [checkMax, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact isSeparable_of_checkMaxAt C B c h.1.1 h.2

end Risch.GC.K
