import Risch.GC.C6.C5b.BP
import Risch.AlgC.M4.PointCount

/-!
# ADR 0065 C5b-2, amendment B, B3.1: the points of `E` lie in A's disc

For a place `v` with `E(v) > 0` and a ring homomorphism `χ : O → ℂ_p` killing `v`: `χ(c)` is a root of
`charpolyAt(v, c)` (through `O/v`), hence of `normCoord(E, c)`, and check (i) (`CheckI`) gives `|χ(c) − a| < 1`
(M4's plane-free `checkI_root`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
  {C : Curve K} [Fact (Irreducible C.toPolyK)]

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {p : ℕ} [Fact p.Prime] (τ : K →+* ℂ_[p])
  (D : Curve K) [Fact (Irreducible D.toPolyK)]

/-- `χ(c)` is a root of `charpolyAt(v, c)`, for `χ : O → ℂ_p` extending `τ` and killing `v`. -/
theorem charpolyAt_root_hom (v : HeightOneSpectrum (Risch.GC.K.OC D)) (χ : Risch.GC.K.OC D →+* ℂ_[p])
    (hχK : χ.comp (algebraMap K (Risch.GC.K.OC D)) = τ) (hχv : ∀ g ∈ v.asIdeal, χ g = 0)
    (c : Risch.GC.K.OC D) : (Risch.AlgC.M4.charpolyAt D v c).eval₂ τ (χ c) = 0 := by
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have := Risch.AlgC.M4.kappa_finite D v
  set φ := Ideal.Quotient.lift v.asIdeal χ hχv
  have hroot : (minpoly K (Ideal.Quotient.mk v.asIdeal c)).eval₂ τ (χ c) = 0 := by
    have h := congrArg φ (minpoly.aeval K (Ideal.Quotient.mk v.asIdeal c))
    rw [map_zero, aeval_def, hom_eval₂] at h
    have hq : φ.comp (algebraMap K (Risch.GC.K.OC D ⧸ v.asIdeal)) = τ := by
      ext k
      rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply K (Risch.GC.K.OC D) (Risch.GC.K.OC D ⧸ v.asIdeal),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.lift_mk, ← RingHom.comp_apply, hχK]
    rw [hq, Ideal.Quotient.lift_mk] at h
    exact h
  have hk : Module.finrank K (Risch.GC.K.OC D ⧸ v.asIdeal) /
      (minpoly K (Ideal.Quotient.mk v.asIdeal c)).natDegree ≠ 0 := by
    intro h0
    have := Risch.AlgC.M4.natDegree_charpolyAt D v c
    rw [Risch.AlgC.M4.charpolyAt, h0, pow_zero, natDegree_one] at this
    exact (Module.finrank_pos (R := K) (M := Risch.GC.K.OC D ⧸ v.asIdeal)).ne' this.symm
  rw [Risch.AlgC.M4.charpolyAt, eval₂_pow, hroot, zero_pow hk]

end Generic

/-- `χ(c)` is a root of `charpolyAt(v, c)` (over `K`, `χ` is automatically `K`-linear). -/
theorem charpolyAt_root_chi (v : HeightOneSpectrum (Risch.GC.K.OC C)) (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)]
    (hχv : ∀ g ∈ v.asIdeal, χ g = 0) (c : Risch.GC.K.OC C) :
    (Risch.AlgC.M4.charpolyAt C v c).eval₂ (Risch.AlgC.M4.embC σ) (χ c) = 0 :=
  charpolyAt_root_hom (Risch.AlgC.M4.embC σ) C v χ hχK.out hχv c

/-- `χ(c)` is a root of `normCoord(E, c)` when `E(v) > 0`. -/
theorem normCoord_root_chi (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : E (.inl v) ≠ 0) (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (hχv : ∀ g ∈ v.asIdeal, χ g = 0) (c : Risch.GC.K.OC C) :
    (Risch.AlgC.M4.normCoord C E c).eval₂ (Risch.AlgC.M4.embC σ) (χ c) = 0 := by
  rw [Risch.AlgC.M4.normCoord, eval₂_finsetProd]
  refine Finset.prod_eq_zero (i := v) (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 hv)) ?_
  have hpos : 0 < (E (.inl v)).toNat := by
    have : (0 : ℤ) ≤ E (.inl v) := hE0 (.inl v)
    omega
  rw [eval₂_pow, charpolyAt_root_chi R σ v χ hχv c, zero_pow hpos.ne']

include hR in
/-- **B3.1**: check (i) puts `χ(c)` in the disc around `a`. -/
theorem disc_chi (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (v : HeightOneSpectrum (Risch.GC.K.OC C))
    (hv : E (.inl v) ≠ 0) (χ : Risch.GC.K.OC C →+* ℂ_[R.p]) [hχK : Fact (χ.comp (algebraMap K (Risch.GC.K.OC C)) = Risch.AlgC.M4.embC σ)] (hχv : ∀ g ∈ v.asIdeal, χ g = 0) (c : Risch.GC.K.OC C)
    (a : K) (ha : R.isInt a = true) (d : ℕ) (hchk : Risch.AlgC.M4.CheckI R (Risch.AlgC.M4.normCoord C E c) a d) :
    ‖χ c - Risch.AlgC.M4.embC σ a‖ < 1 :=
  Risch.AlgC.M4.checkI_root R σ hR _ (Risch.AlgC.M4.normCoord_monic C E c) a ha d hchk (χ c)
    (normCoord_root_chi R σ E hE0 v hv χ hχv c)

end Risch.GC.C5b.OverK
