import Risch.GK.GCInt5.Defs
import Risch.GK.GCInt.Lin

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0035 (GI5a): soundness (GI5-S3, GI5-S3b, GI5-S8)

Ported from `Risch/GCInt5/Sound.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

The base path is ADR 0032's GI-S7. On the log path the run's remainder `g₁ = remG …` is ADR 0032's
input `toInput C B g₁` over the same curve, so every realization `R` of `inp` is one of it
(`GReal.toRem`, the same `x`, `y`); its source check gives `R.gVal(inp₁) = eVal g₁`, and `remG`'s
algebra with GI5-S2 gives `eVal g₁ = gVal − logPart`. Then GI-S7 on `inp₁`, and for
`notElementary` `hasElemAny_sub_list` (rational coefficients are constants).
-/

set_option autoImplicit false

universe u

open Polynomial CompPoly
open scoped Differential

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.GC hiding hk lget_map_range

local notation "tp" => CPolynomial.toPoly

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]

/-! ## The remainder's realization -/

/-! ## Values -/

lemma GReal.vx_sub (R : GReal inp Ck L) (p q : (Poly K)) : R.vx (p - q) = R.vx p - R.vx q := by
  simp [GReal.vx, CPolynomial.toPoly_sub]

lemma GReal.vx_pC (R : GReal inp Ck L) (a : K) : R.vx (pCK a) = algebraMap K L a := by
  simp [GReal.vx, pCK, CPolynomial.C_toPoly]

lemma GReal.vx_ne (R : GReal inp Ck L) {p : (Poly K)} (hp : p ≠ 0) : R.vx p ≠ 0 := by
  have : tp p ≠ 0 := fun h0 => hp (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  simpa [GReal.vx, ← Polynomial.aeval_def] using R.aeval_x_ne_zero this

/-- `bsub`'s value: `g − a·e`. -/
lemma GReal.eVal_bsub (R : GReal inp Ck L) (B : OrderBasis K) (g e : BElt K) (a : K) (hg : g.d ≠ 0)
    (he : e.d ≠ 0) :
    R.eVal B (bsub inp.C.n g e a) = R.eVal B g - algebraMap K L a * R.eVal B e := by
  have hg' := R.vx_ne hg
  have he' := R.vx_ne he
  simp only [GReal.eVal, bsub]
  have hl : ∀ k ∈ Finset.range inp.C.n,
      R.vx (lget ((List.range inp.C.n).map fun k => lget g.c k * e.d - pCK a * lget e.c k * g.d) k) *
        R.bL B k = (R.vx (lget g.c k) * R.vx e.d - algebraMap K L a * R.vx (lget e.c k) * R.vx g.d) *
          R.bL B k := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [lget_map_range _ hk, R.vx_sub, R.vx_mul, R.vx_mul, R.vx_mul, R.vx_pC]
  rw [R.vx_mul, Finset.sum_congr rfl hl]
  have e1 : ∀ k ∈ Finset.range inp.C.n, (R.vx (lget g.c k) * R.vx e.d -
      algebraMap K L a * R.vx (lget e.c k) * R.vx g.d) * R.bL B k =
      R.vx e.d * (R.vx (lget g.c k) * R.bL B k) -
        (algebraMap K L a * R.vx g.d) * (R.vx (lget e.c k) * R.bL B k) := fun k _ => by ring
  rw [Finset.sum_congr rfl e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  field_simp

end Risch.GK.GCInt
