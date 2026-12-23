import Risch.GC.C4b.Iff
import Risch.GK.C4b.Bound

/-!
# ADR 0065 GK group 3 (over a field `K`): coordinates in C1's basis are unique

Ported from `Risch/GC/C4b/Iff.lean` (ADR 0065 §28.49, route R): `coord_eq_of_sum`, with a constant field `K` for `ℚ`;
same proof. **Not ported:** C4b-S3 `sysC_iff`: its proof uses C4b-S2 (`algPart_of_deriv`), blocked on the fibre
producer's degree `≥ 2` branch (D-K1). The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Polynomial CompPoly Risch.GC.K
open Risch.GC (Curve OrderBasis MaxCert FF)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local instance instFactMonicC4bi (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- Coordinates in C1's basis are unique over `K[x]`. -/
lemma coord_eq_of_sum {mc : MaxCert K} (hmax : Risch.GC.K.BasisFacts C B mc) (P Q : ℕ → K[X])
    (h : ∑ l ∈ Finset.range C.n, ιA (P l) * Risch.GC.K.bE C B l = ∑ l ∈ Finset.range C.n, ιA (Q l) * Risch.GC.K.bE C B l) :
    ∀ l < C.n, P l = Q l := by
  classical
  have hli := (Risch.GC.K.bK hmax).linearIndependent
  have hsum : ∑ l : Fin C.n, (algebraMap K[X] (RatFunc K) (P l - Q l)) • Risch.GC.K.bK hmax l = 0 := by
    simp only [Algebra.smul_def, Risch.GC.K.bK_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [← IsScalarTower.algebraMap_apply, Risch.GC.K.bv]
    rw [Fin.sum_univ_eq_sum_range (fun l => ιA (P l) * Risch.GC.K.bE C B l),
      Fin.sum_univ_eq_sum_range (fun l => ιA (Q l) * Risch.GC.K.bE C B l), h, sub_self]
  intro l hl
  have := (Fintype.linearIndependent_iff.1 hli) _ hsum ⟨l, hl⟩
  rw [map_sub, sub_eq_zero] at this
  exact RatFunc.algebraMap_injective K this

end Risch.GK.C4b
