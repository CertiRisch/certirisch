import Risch.GC.C6.C5b.Defs
import Risch.AlgC.M4.PKSteps

/-!
# ADR 0065 C5b-1: Lemmas C3 and C4 over `K` (§10.3)

* **Lemma C3 (the dual basis; replaces Euler's formula).** With `wᵢ*` the dual basis of C1's basis for the trace
  form, `Tr(z·wᵢ*) = bᵢ` for `z = Σ b_j w_j`.
* **Lemma C4 (trace over an unramified fibre).** For `n` pairwise distinct ring homomorphisms `ι_P : K → Ω` over one
  `ι₀ : K(x) → Ω`, `ι₀(Tr ρ) = Σ_P ι_P(ρ)`. A homomorphism out of `K = K(x)[y]/(F)` is fixed by `ι₀` and the image of
  `y`, so distinct `ι_P` send `y` to distinct roots and M4's `lemma4_trace` applies. At a singular point of the plane
  model several `ι_P` may send `(x, y)` to the same point, but never `y` to the same series.
-/

open Polynomial Risch.GC

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

section Dual

variable {B : OrderBasis K} {mc : MaxCert K}

omit [Fact (Irreducible C.toPolyK)] in
theorem nontrivial_of_checkMax (hmax : checkMax C B mc = true) : Nontrivial (FF C) := by
  have hv : C.Valid = true := by
    simp only [checkMax, checkMaxAt, Bool.and_eq_true] at hmax
    exact hmax.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact Risch.GC.KR.nontrivial_FF C hv.2 (by omega)

/-- C1's basis as a `K(x)`-basis of `K`. -/
noncomputable def basisK (hmax : checkMax C B mc = true) : Module.Basis (Fin C.n) (RatFunc K) (FF C) :=
  haveI := nontrivial_of_checkMax C hmax
  Risch.GC.KR.bK (Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1))

theorem basisK_apply (hmax : checkMax C B mc = true) (i : Fin C.n) : basisK C hmax i = B.elemR C i := by
  have := nontrivial_of_checkMax C hmax
  have hf := Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  unfold basisK
  rw [Risch.GC.KR.bK_apply, congrFun (Risch.GC.KR.bv_eq_elem hf) i, Risch.GC.KR.elemR_eq_elem]

/-- **The dual basis `wᵢ*`** for the trace form (`Tr(wᵢ*·w_j) = [i = j]`). -/
noncomputable def dualB (hmax : checkMax C B mc = true) : Module.Basis (Fin C.n) (RatFunc K) (FF C) :=
  (Algebra.traceForm (RatFunc K) (FF C)).dualBasis (traceForm_nondegenerate (RatFunc K) (FF C)) (basisK C hmax)

theorem trace_dualB_elemR (hmax : checkMax C B mc = true) (i j : Fin C.n) :
    Algebra.trace (RatFunc K) (FF C) (dualB C hmax i * B.elemR C j) = if j = i then 1 else 0 := by
  rw [← basisK_apply C hmax, ← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ i j

/-- **Lemma C3.** `Tr(z·wᵢ*) = bᵢ` for `z = Σ_j b_j w_j`. -/
theorem trace_mul_dualB (hmax : checkMax C B mc = true) (z : FF C) (b : Fin C.n → Polynomial K) (hz : InBK C B z b)
    (i : Fin C.n) :
    Algebra.trace (RatFunc K) (FF C) (z * dualB C hmax i) = algebraMap (Polynomial K) (RatFunc K) (b i) := by
  rw [hz, Finset.sum_mul, map_sum]
  have h : ∀ j : Fin C.n, Algebra.trace (RatFunc K) (FF C) ((b j • B.elemR C j) * dualB C hmax i) =
      if i = j then algebraMap (Polynomial K) (RatFunc K) (b j) else 0 := by
    intro j
    rw [smul_mul_assoc, ← algebraMap_smul (RatFunc K), LinearMap.map_smul, mul_comm, trace_dualB_elemR]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [h]
  rw [Finset.sum_ite_eq]
  simp

end Dual

/-- **Lemma C4.** -/
theorem trace_eq_sum_branches (hlen : C.low.length = C.n) {Ω : Type*} [Field Ω] (ι₀ : RatFunc K →+* Ω)
    (ι : Fin C.n → (FF C →+* Ω)) (hι₀ : ∀ i r, ι i (algebraMap (RatFunc K) (FF C) r) = ι₀ r)
    (hinj : Function.Injective ι) (ρ : FF C) :
    ι₀ (Algebra.trace (RatFunc K) (FF C) ρ) = ∑ i, ι i ρ := by
  refine Risch.AlgC.M4.lemma4_trace C hlen ι₀ ι hι₀ (fun i j h => hinj ?_) ρ
  refine AdjoinRoot.ringHom_ext ?_ h
  ext r
  simp only [RingHom.comp_apply]
  rw [← AdjoinRoot.algebraMap_eq, hι₀, hι₀]

end Risch.GC.C5b.OverK
