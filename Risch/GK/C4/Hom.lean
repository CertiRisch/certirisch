import Risch.GC.C4.Hom
import Risch.GC.C4.Hom

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S2, the abstract step: an eigenvalue gives a point (§15.3 "⊇")

Ported from `Risch/GC/C4/Hom.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

For a finite free `K[x]`-algebra `O` with basis `b`, an algebraically closed `Ck`, a point `α′ ∈ Ck` and `A ∈ O`: if `λ` is
an eigenvalue of `M_A(α′)` (the matrix of multiplication by `A`, evaluated at `x = α′`), then **some ring map
`φ : O → Ck` has `φ(x) = α′` and `φ(A) = λ`**. Proof: `1⊗A − λ` is a non-unit of `Ck ⊗_{K[x]} O` (its matrix is
singular), so it lies in a maximal ideal `m`; `Ck → (Ck ⊗ O)/m` is bijective (finite over an algebraically closed field).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding exists_hom_of_eigen


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial TensorProduct

variable {O : Type} [CommRing O] [Algebra K[X] O] {n : ℕ} (b : Module.Basis (Fin n) K[X] O)
variable {Ck : Type} [Field Ck] [Algebra K Ck] [IsAlgClosed Ck] [Algebra K Ck]

/-- **An eigenvalue gives a point.** -/
theorem exists_hom_of_eigen (α' : Ck) (A : O) (lam : Ck)
    (hdet : ((Matrix.scalar (Fin n) lam) -
      (Algebra.leftMulMatrix b A).map (Polynomial.aeval α' : K[X] →ₐ[K] Ck)).det = 0) :
    ∃ φ : O →+* Ck, φ (algebraMap K[X] O X) = α' ∧ φ A = lam := by
  classical
  letI : Algebra K[X] Ck := (Polynomial.aeval α' : K[X] →ₐ[K] Ck).toRingHom.toAlgebra
  set T := Ck ⊗[K[X]] O
  set b' : Module.Basis (Fin n) Ck T := Algebra.TensorProduct.basis Ck b
  set y : T := (1 : Ck) ⊗ₜ A - algebraMap Ck T lam
  -- the matrix of `y` is `M_A(α′) − λ`
  have hM : Algebra.leftMulMatrix b' ((1 : Ck) ⊗ₜ A) =
      (Algebra.leftMulMatrix b A).map (Polynomial.aeval α' : K[X] →ₐ[K] Ck) := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
    change ((Algebra.TensorProduct.basis Ck b).repr ((1 : Ck) ⊗ₜ A * Algebra.TensorProduct.basis Ck b j)) i = _
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      Algebra.TensorProduct.basis_repr_tmul, one_smul, Finsupp.mapRange_apply, RingHom.algebraMap_toAlgebra]
    rfl
  have hy : ¬ IsUnit y := by
    intro hu
    have h1 := (Matrix.isUnit_iff_isUnit_det _).1 (hu.map (Algebra.leftMulMatrix b'))
    simp only [y, map_sub, AlgHom.commutes, hM] at h1
    have : (algebraMap Ck (Matrix (Fin n) (Fin n) Ck) lam) = Matrix.scalar (Fin n) lam := rfl
    rw [this, ← neg_sub, Matrix.det_neg, hdet, mul_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨m, hm, hym⟩ := Ideal.exists_le_maximal (Ideal.span {y}) (by
    rwa [Ne, Ideal.span_singleton_eq_top])
  letI := Ideal.Quotient.field m
  haveI : Module.Finite Ck T := Module.Finite.of_basis b'
  haveI : Module.Finite Ck (T ⧸ m) := Module.Finite.of_surjective
    (Ideal.Quotient.mkₐ Ck m).toLinearMap Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral Ck (T ⧸ m) := Algebra.IsIntegral.of_finite Ck (T ⧸ m)
  have hbij := IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Ck) (K := T ⧸ m)
  set e := RingEquiv.ofBijective (algebraMap Ck (T ⧸ m)) hbij
  set χ : T →+* Ck := e.symm.toRingHom.comp (Ideal.Quotient.mk m)
  have hχ : ∀ c : Ck, χ (algebraMap Ck T c) = c := fun c => by
    simp only [χ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact e.symm_apply_apply c
  have hχy : χ y = 0 := by
    simp only [χ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hym (Ideal.mem_span_singleton_self y)),
      map_zero]
  refine ⟨χ.comp (Algebra.TensorProduct.includeRight : O →ₐ[K[X]] T).toRingHom, ?_, ?_⟩
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply,
      AlgHom.commutes]
    rw [IsScalarTower.algebraMap_apply K[X] Ck T, hχ, RingHom.algebraMap_toAlgebra]
    exact Polynomial.aeval_X α'
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    have : (1 : Ck) ⊗ₜ[K[X]] A = y + algebraMap Ck T lam := by simp [y]
    rw [this, map_add, hχy, hχ, zero_add]

end Risch.GK.C4
