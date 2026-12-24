import Risch.GK.C4b.Sound
import Risch.Algebraic.Generic.GC.C4b.Bound
import Risch.Algebraic.Generic.GC.C4b.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): C4b-S2's pieces that do not need the fibre

Ported from `Risch/GC/C4b/Bound.lean` (ADR 0065 §28.49, route R): `le_kC`, `bE_eq_elemR`, `val_eq`,
`algPartC_of_coeffs`, with a constant field `K` for `ℚ`; same proofs. Reused: `Risch.GC.C4b.{le_foldl_max,
zip_map_self,sum_flatMap'}` (no field in them). **Not ported:** C4b-S2 itself, `algPart_of_deriv`: it uses
`antideriv_bound`, whose proof reads every finite prime's fibre from C2's `fibreC2` (`mem_OC_of_deriv`) and the fibre
at infinity (`val_w_le`, `inf_place_series`): blocked on the fibre producer's degree `≥ 2` branch (D-K1). The ℚ file
is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt
open Risch.GC (Curve OrderBasis MaxCert FF lget list_sum_range)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local instance instFactMonicC4bb (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

/-- `kC` bounds every coordinate. -/
lemma le_kC (n : ℕ) (r : (BElt K)) (δ : List ℤ) {j : ℕ} (hj : j < n) :
    ((lget r.c j).natDegree : ℤ) + δ.getD j 0 - r.d.natDegree + 1 ≤ kC n r δ := by
  have h := (Risch.GC.C4b.le_foldl_max ((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0) 0).2 _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  unfold kC
  have := Int.self_le_toNat ((((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0).foldl max 0)
    - r.d.natDegree + 1)
  omega

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma bE_eq_elemR {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc) {j : ℕ} (hj : j < C.n) :
    Risch.GC.K.bE C B j = B.elemR C ⟨j, hj⟩ := by
  rw [Risch.GC.KR.elemR_eq_elem]
  exact congrFun (Risch.GC.K.bv_eq_elem hmax) ⟨j, hj⟩

/-- `BElt.val` in `antideriv_bound`'s form. -/
lemma val_eq {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc) (r : (BElt K)) : BElt.val C B r =
    (∑ j : Fin C.n, tp (lget r.c j) • B.elemR C j) * (ιA (tp r.d))⁻¹ := by
  rw [BElt.val, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, ← bE_eq_elemR hmax j.2]

/-- `algPartC` of coefficients read off polynomials `a_j` of degree `≤ K − δ_j` is `Σ a_j(x) b_j`. -/
lemma algPartC_of_coeffs {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc) (Kb : ℕ) (δ : List ℤ)
    (a : Fin C.n → K[X]) (ha : ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kb) :
    algPartC C B (Risch.GC.C4b.unkC C.n Kb δ) ((Risch.GC.C4b.unkC C.n Kb δ).map fun ij =>
      if h : ij.2 < C.n then (a ⟨ij.2, h⟩).coeff ij.1 else 0) = ∑ j : Fin C.n, a j • B.elemR C j := by
  classical
  rw [algPartC, Risch.GC.C4b.zip_map_self, List.map_map, Risch.GC.C4b.unkC, Risch.GC.C4b.sum_flatMap', list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map, list_sum_range]
  simp only [Function.comp_apply, dif_pos j.2]
  rw [Algebra.smul_def, ← bE_eq_elemR hmax j.2, ← Finset.sum_mul, ← map_sum]
  congr 2
  by_cases h0 : a j = 0
  · simp [h0]
  have hd := ha j h0
  rw [(a j).as_sum_range' (((Kb : ℤ) - δ.getD j 0 + 1).toNat) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial]


end Risch.GK.C4b
