import Risch.QLog.Residue
import Risch.TB.Absorbed
import Risch.DifferentialAlgebra.MonomialDerivation

/-!
# ADR 0051 (S2b), E1b-i′: `isK₀LogForm_not_c1`

The separating non-membership fact (v3, re-review M-2): at `K₀ = FQ 0 = ℚ(c₀)`,
`k' = ℚ(c₀, c₁)(x)` with `d/dx`, `c₁/x` is not in `K₀`-log form. Proof: E1b-K2's residue lemma
`exists_k0_residue` at `p = X` gives `c₁ = liftHom 0 1 q` for some `q ∈ FQ 0`, which
`symEval_injective` excludes (`X 0 ≠ C q`).
-/

set_option autoImplicit false

namespace Risch.S2b

open Risch Risch.FF Polynomial
open scoped Differential

open scoped Risch in
/-- **(v3, re-review M-2) The separating non-membership fact** at `K₀ = FQ 0 = ℚ(c₀)`,
`k' = ℚ(c₀, c₁)(x)` (the project's derivation `d/dx`, constants `FQ 1`), `ι` the inclusion:
`c₁/x` is **not** in `K₀`-log form. -/
theorem isK₀LogForm_not_c1 [Differential (FQ 1)] [Fact (∀ c : FQ 1, c′ = 0)] :
    ¬ Risch.QLog.IsK₀LogForm ((algebraMap (FQ 1) (RatFunc (FQ 1))).comp (Risch.TB.liftHom 0 1))
      (algebraMap (FQ 1) (RatFunc (FQ 1)) (FQ.fvar 1 1) / RatFunc.X) := by
  intro hf
  -- the scoped `d/dX` is `Δ (C 1)` pointwise
  have hmd : ∀ z : RatFunc (FQ 1),
      monomialDerivation (algebraMap (FQ 1)[X] (RatFunc (FQ 1)) (Polynomial.C 1)) z = z′ := by
    intro z
    rw [Polynomial.C_1, map_one, monomialDerivation_one]
    rfl
  obtain ⟨c, hs, h0, he⟩ := hf
  have hf' : letI : Differential (RatFunc (FQ 1)) :=
        ⟨monomialDerivation (algebraMap (FQ 1)[X] (RatFunc (FQ 1)) (Polynomial.C 1))⟩
      Risch.QLog.IsK₀LogForm ((algebraMap (FQ 1) (RatFunc (FQ 1))).comp (Risch.TB.liftHom 0 1))
        (algebraMap (FQ 1)[X] (RatFunc (FQ 1)) 0 +
          algebraMap (FQ 1)[X] (RatFunc (FQ 1)) (Polynomial.C (FQ.fvar 1 1)) /
            algebraMap (FQ 1)[X] (RatFunc (FQ 1)) Polynomial.X + 0) := by
    refine ⟨c, hs, h0, ?_⟩
    change _ = monomialDerivation _ c +
      (hs.map fun p => _ * (monomialDerivation _ p.2 / p.2)).sum
    simp only [hmd]
    rw [map_zero, zero_add, add_zero, RatFunc.algebraMap_C, RatFunc.algebraMap_X, ← he,
      RatFunc.algebraMap_eq_C]
  obtain ⟨q, hq⟩ := Risch.QLog.exists_k0_residue (Risch.TB.liftHom 0 1) Polynomial.irreducible_X
    (Polynomial.C 1) (Polynomial.C (FQ.fvar 1 1)) Polynomial.X 0 0 hf'
    (by
      rw [Differential.implicitDeriv_X, Polynomial.X_dvd_iff, Polynomial.coeff_C_zero]
      exact one_ne_zero)
    dvd_rfl Polynomial.irreducible_X.squarefree (by simp)
  rw [Differential.implicitDeriv_X, Polynomial.C_1, mul_one, ← Polynomial.C_sub, Polynomial.X_dvd_iff,
    Polynomial.coeff_C_zero, sub_eq_zero] at hq
  -- `c₁ = liftHom 0 1 q` is excluded by `symEval_injective`
  have h1 : Risch.TB.symEval 0 1 (MvPolynomial.X 0) = Risch.TB.symEval 0 1 (MvPolynomial.C q) := by
    rw [Risch.TB.symEval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X,
      MvPolynomial.eval₂_C, ← hq]
    simp [Risch.TB.symsFQ]
  have h2 := congrArg MvPolynomial.totalDegree (Risch.TB.symEval_injective 0 1 h1)
  rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C] at h2
  exact one_ne_zero h2

end Risch.S2b
