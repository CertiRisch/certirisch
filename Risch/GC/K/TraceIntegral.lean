import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Trace integrality for a finite free algebra (ADR 0065, C1, D-C1-3 (ii))

Mathlib's `Algebra.isIntegral_trace` needs the extension to be a field. L2
(`span_eq_integralClosure_red`) works in `AdjoinRoot C.toPolyK` with no irreducibility assumed, a finite
free `RatFunc K`-algebra that need not be a field. This file proves the trace of an integral element is
integral there.

*Proof.* With `M` the matrix of multiplication by `x`, any monic `f ∈ A[X]` with `f(x) = 0` annihilates `M`.
Over a splitting field `T` of `charpoly M`, each root `r` is an eigenvalue, so `f(r) = 0` and `r` is integral
over `A`. The coefficients of the split monic `charpoly M` are then integral
(`Polynomial.isIntegral_coeff_of_factors`), and `trace = −coeff_{n−1}`.
-/

open Polynomial Matrix

/-- An eigenvalue of `M` (over a field) is a root of every polynomial annihilating `M`. -/
lemma Matrix.aeval_eigen_eq_zero {T n : Type*} [Field T] [Fintype n] [DecidableEq n] (M : Matrix n n T)
    {r : T} (hr : (M.charpoly).IsRoot r) (f : T[X]) (hf : aeval M f = 0) : f.eval r = 0 := by
  rw [IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hr
  have hMv : M *ᵥ v = r • v := by
    have := hv
    rw [Matrix.sub_mulVec, sub_eq_zero] at this
    rw [← this, Matrix.scalar_apply]
    ext i; simp [Matrix.mulVec_diagonal]
  have key : ∀ g : T[X], aeval M g *ᵥ v = g.eval r • v := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
    | monomial k a =>
      simp only [aeval_monomial, eval_monomial, Matrix.algebraMap_eq_diagonal, Pi.algebraMap_def,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [← Matrix.mulVec_mulVec]
      have hpow : ∀ j : ℕ, (M ^ j) *ᵥ v = r ^ j • v := by
        intro j
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, pow_succ, mul_comm]
      rw [hpow]
      ext i; simp [Matrix.mulVec_diagonal, mul_assoc]
  have h0 := key f
  rw [hf, Matrix.zero_mulVec] at h0
  by_contra hne
  exact hv0 (by
    have := congrArg (fun w => (f.eval r)⁻¹ • w) h0
    simpa [smul_smul, inv_mul_cancel₀ hne] using this.symm)

/-- **Trace integrality for a finite free algebra** (not necessarily a field; ADR 0065 D-C1-3 (ii)). -/
theorem isIntegral_trace_of_free {A K L : Type*} [CommRing A] [Field K] [CommRing L] [Algebra A K] [Algebra K L]
    [Algebra A L] [IsScalarTower A K L] [Module.Free K L] [Module.Finite K L] {x : L} (hx : IsIntegral A x) :
    IsIntegral A (Algebra.trace K L x) := by
  classical
  let b := Module.Free.chooseBasis K L
  set M := Algebra.leftMulMatrix b x with hM
  rw [Algebra.trace_eq_matrix_trace b]
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex K L) with hι | hι
  · simp [Matrix.trace]; exact isIntegral_zero
  rw [Matrix.trace_eq_neg_charpoly_coeff]
  refine IsIntegral.neg ?_
  obtain ⟨f, hfm, hfx⟩ := hx
  -- `M` is annihilated by `f` (mapped to `K`)
  have hx0 : aeval x f = 0 := by rw [aeval_def]; exact hfx
  have h1 : aeval M f = 0 := by
    rw [hM, show Algebra.leftMulMatrix b x = ((Algebra.leftMulMatrix b).restrictScalars A) x from rfl,
      aeval_algHom_apply, hx0, map_zero]
  let T := (M.charpoly).SplittingField
  have hsplit : (M.charpoly.map (algebraMap K T)).Splits := SplittingField.splits _
  have hint : ∀ i, IsIntegral A ((M.charpoly.map (algebraMap K T)).coeff i) := by
    intro i
    refine isIntegral_coeff_of_factors _ ?_ hsplit ?_ i
    · rw [(M.charpoly_monic.map _).leadingCoeff]; exact isIntegral_one
    · intro r hr
      have hr' : ((M.map (algebraMap K T)).charpoly).IsRoot r := by rwa [Matrix.charpoly_map]
      have hfM' : aeval (M.map (algebraMap K T)) (f.map (algebraMap A T)) = 0 := by
        have e : M.map (algebraMap K T) = (IsScalarTower.toAlgHom A K T).mapMatrix M := rfl
        rw [aeval_map_algebraMap, e, aeval_algHom_apply, h1, map_zero]
      have := Matrix.aeval_eigen_eq_zero _ hr' _ hfM'
      exact ⟨f, hfm, by rwa [eval_map] at this⟩
  have := hint (Fintype.card (Module.Free.ChooseBasisIndex K L) - 1)
  rw [coeff_map] at this
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K T) (algebraMap K T).injective).1 this

/-- With `A` integrally closed and `K` its fraction field, the trace lands in `A`. -/
theorem trace_mem_range_of_free {A K L : Type*} [CommRing A] [IsDomain A] [Field K] [CommRing L] [Algebra A K]
    [IsFractionRing A K] [IsIntegrallyClosed A] [Algebra K L] [Algebra A L] [IsScalarTower A K L]
    [Module.Free K L] [Module.Finite K L] {x : L} (hx : IsIntegral A x) :
    ∃ a : A, algebraMap A K a = Algebra.trace K L x :=
  IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_trace_of_free hx)
