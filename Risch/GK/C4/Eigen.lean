import Risch.GK.C4.ReadRes

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S1, the eigenvector step (§15.3 "⊆")

Ported from `Risch/GC/C4/Eigen.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

At a place `w` with an expansion `ε`, let `β_j` be the constant term of `ε(b_j)` (each `b_j` is integral) and `A(P)` that
of `ε(A)`, `A = Σ Aₖ bₖ`. Then `M_A(α)·β = A(P)·β` (from `A·bᵢ = Σⱼ Mᵢⱼ bⱼ`, C1's table) and `β ≠ 0` (`1 ∈ span B`),
so **`det(A(P)·I − M_A(α)) = 0`**.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding det_eigen vecL_mul_bE


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly Risch.GC.K Risch.GC.K
open Risch.GC hiding BasisFacts Kμ bE hinj hk vecL vecL_one

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `A·bᵢ = Σⱼ (M_A)ᵢⱼ bⱼ` in `FF C`. -/
lemma vecL_mul_bE (hmax : BasisFacts C B mc) (A : List (Poly K)) {i : ℕ} (hi : i < C.n) :
    vecL B C A * bE C B i = ∑ j ∈ Finset.range C.n, ιA (tp (mget (multMat mc C.n A) i j)) * bE C B j := by
  have hA : vecL B C A = ∑ k ∈ Finset.range C.n, ιA (tp (lget A k)) * bE C B k := by
    rw [vecL, ← Fin.sum_univ_eq_sum_range (fun k => ιA (tp (lget A k)) * bE C B k)]
    exact Finset.sum_congr rfl fun k _ => by rw [Algebra.smul_def]; rfl
  have hM : ∀ j < C.n, mget (multMat mc C.n A) i j = ((List.range C.n).map fun k => lget A k * m3 mc k i j).sum :=
    fun j hj => by simp [multMat, mget, List.getD_eq_getElem?_getD, List.getElem?_range hi, List.getElem?_range hj]
  rw [hA, Finset.sum_mul]
  calc ∑ k ∈ Finset.range C.n, ιA (tp (lget A k)) * bE C B k * bE C B i
      = ∑ k ∈ Finset.range C.n, ιA (tp (lget A k)) *
          ∑ j ∈ Finset.range C.n, ιA (tp (m3 mc k i j)) * bE C B j := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mul_assoc, hmax.order.mul k (Finset.mem_range.1 hk) i hi]
    _ = ∑ j ∈ Finset.range C.n, ιA (tp (mget (multMat mc C.n A) i j)) * bE C B j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hM j (Finset.mem_range.1 hj), Risch.GC.toPoly_list_sum, List.map_map, list_sum_range, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Function.comp_apply, CPolynomial.toPoly_mul, map_mul]; ring

/-- **The eigenvector step.** With `ε(A) = sA`, `ε(b_j) = s_j` (power series), `det(A(P)·I − M_A(α)) = 0` in `Kμ`, where
`A(P) = sA(0)` and `α` is the witness's root. -/
theorem det_eigen (hmax : BasisFacts C B mc) (A : List (Poly K)) {μ : (Poly K)} [Fact (Irreducible (tp μ))] (α : AdjoinRoot (tp μ))
    (ε : FF C →+* LaurentSeries (AdjoinRoot (tp μ))) (Xs : PowerSeries (AdjoinRoot (tp μ)))
    (hεx : ε (xF C) = ofPS _ Xs) (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K _ a))
    (hX0 : PowerSeries.constantCoeff Xs = α)
    (sA : PowerSeries (AdjoinRoot (tp μ))) (hsA : ε (vecL B C A) = ofPS _ sA)
    (s : ℕ → PowerSeries (AdjoinRoot (tp μ))) (hs : ∀ j < C.n, ε (bE C B j) = ofPS _ (s j)) :
    (Matrix.of fun i j : Fin C.n => (if i = j then PowerSeries.constantCoeff sA else 0) -
      Polynomial.aeval α (tp (mget (multMat mc C.n A) i j))).det = 0 := by
  classical
  have hK' : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K (AdjoinRoot (tp μ)) a) :=
    fun a => by simpa only [eq_ratCast] using hεK a
  have hpoly : ∀ p : K[X], ε (ιA p) = ofPS _ (Polynomial.aeval Xs p) := fun p =>
    Risch.GC.C2.eps_poly ε Xs hεx (fun a => by simpa only [eq_ratCast] using hK' a) p
  have hcc : ∀ p : K[X], PowerSeries.constantCoeff (Polynomial.aeval Xs p) = Polynomial.aeval α p := fun p =>
    (Risch.AlgC.M4.P6.cc_aeval (μ := μ) Xs p).trans (by subst hX0; rfl)
  have hinj : ∀ a b : PowerSeries (AdjoinRoot (tp μ)), ofPS _ a = ofPS _ b → a = b :=
    fun a b h => HahnSeries.ofPowerSeries_injective h
  set β : Fin C.n → AdjoinRoot (tp μ) := fun j => PowerSeries.constantCoeff (s j)
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨β, ?_, ?_⟩
  · -- `1 = Σ oneₖ(α)·βₖ`
    intro h0
    have h1 := congrArg ε (vecL_one (C := C) (B := B) (c := mc) hmax)
    rw [map_one, vecL, map_sum] at h1
    have h2 : (1 : PowerSeries (AdjoinRoot (tp μ))) =
        ∑ k : Fin C.n, Polynomial.aeval Xs (tp (lget mc.one k)) * s k := by
      apply hinj
      rw [map_one, ← h1, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, map_mul, hpoly, map_mul]
      change _ * ε (bE C B k) = _
      rw [hs k k.2]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_one, map_sum] at h3
    simp only [map_mul, hcc] at h3
    have : ∑ k : Fin C.n, Polynomial.aeval α (tp (lget mc.one k)) * β k = 0 := by
      simp [h0]
    exact one_ne_zero (h3.trans (by rw [← this]))
  · funext i
    have h1 := congrArg ε (vecL_mul_bE hmax A i.2)
    rw [map_mul, hsA, hs i i.2, map_sum] at h1
    have h2 : sA * s i = ∑ j ∈ Finset.range C.n, Polynomial.aeval Xs (tp (mget (multMat mc C.n A) i j)) * s j := by
      apply hinj
      rw [map_mul, h1, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_mul, hpoly, hs j (Finset.mem_range.1 hj), map_mul]
    have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_mul, map_sum] at h3
    simp only [map_mul, hcc] at h3
    rw [← Fin.sum_univ_eq_sum_range (fun j => Polynomial.aeval α (tp (mget (multMat mc C.n A) i j)) *
      PowerSeries.constantCoeff (s j))] at h3
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, Pi.zero_apply, β]
    rw [h3, sub_self]

end Risch.GK.C4
