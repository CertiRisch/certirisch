import Risch.AlgC.M2.PlaceOver

/-!
# ADR 0058 part A, S3: `divBC` is linear and keeps principal divisors (for M1-S12ᵃ)

* `divBC_nsmul`: `divBC (N • D) = N • divBC D` (both read `e·D(P)` at a place over `P`, `0` elsewhere).
* `divBC_principal`: if every place of the base change lies over a place of `C` (M2-S7a, `K` algebraic)
  and `div a = D`, then `div (bcMap a) = divBC D`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC

variable (K : Type) [Field K] [DecidableEq K] [CharZero K] (C : Curve) [Fact (Irreducible C.toPolyK)]
  [Fact (Irreducible (C.baseChange K).toPolyK)]

lemma divBC_apply (D : Divisor C) (Q : Risch.GC.K.Place (C.baseChange K)) :
    divBC K C D Q = divBCFun C K D Q := by
  rw [divBC, Finsupp.onFinset_apply]

lemma divBC_nsmul (N : ℕ) (D : Divisor C) : divBC K C (N • D) = N • divBC K C D := by
  classical
  ext Q
  rw [divBC_apply, Finsupp.smul_apply, divBC_apply, nsmul_eq_mul]
  by_cases hex : ∃ P e, LiesOver C K Q P e
  · obtain ⟨P, e, h⟩ := hex
    rw [divBCFun_eq C K _ h, divBCFun_eq C K _ h, Finsupp.smul_apply, nsmul_eq_mul]
    ring
  · unfold divBCFun
    rw [dif_neg hex, dif_neg hex, mul_zero]

lemma divBC_principal (hK : Algebra.IsAlgebraic ℚ K) (D : Divisor C) (a : FF C)
    (ha : PrincipalRel C D 0 a) :
    Risch.GC.K.PrincipalRel (C.baseChange K) (divBC K C D) 0 (bcMap K C a) := by
  refine ⟨(map_ne_zero_iff _ (bcMap K C).injective).2 ha.1, fun Q => ?_⟩
  obtain ⟨P, e, he, hval⟩ := exists_place_over K hK C (bcMap K C) (bcMap_x K C) (bcMap_y K C) Q
  rw [hval, ha.2 P, divBC_apply, divBCFun_eq C K D ⟨he, hval⟩, ← WithZero.exp_nsmul]
  congr 1
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_sub, nsmul_eq_mul, mul_neg]

end Risch.AlgC.M2
