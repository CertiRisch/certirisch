import Risch.AlgC.M1.P2

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0054 stage P2: integral bases in closed form, the entry points

Ported from `Risch/AlgC/M1/P2.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

M1-D7a–D7d (`checkC01`, `mcDiag`, `infA`, `biInf`, `mcPow`, `mcInf`), M1-S4, M1-S4b, M1-S4c,
M1-D18a–D18c (`checkSuppP`, `checkLP`, `checkPrinP`), M1-S16 (`prinP_sound`), M1-S17 (`LP_basis`);
statements and definitions verbatim from ADR 0054 Appendix A (v3). The entry points' soundness goes
through `SuppFacts` (`Risch/GC/Div/G3a.lean`), `LSpec` and `checkPrinRest`: what the signed-off
checkers' soundness proofs read, with the global maximality as the span equality (M1-S4).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M1

open Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch.GC Risch.GCInt Risch.NumField Risch.AlgC Risch.G5 IsDedekindDomain Polynomial
open scoped Differential

/-! ### P2. Integral bases, both sides, in closed form (review H-1 option (a), M-1)

The signed-off checkers (`checkSupp`, `checkL`, `checkPrin`) are **unchanged**. Milestone 1 calls
new entry points that take the closed-form bases, `powBK` at the finite places and `biInf` at
infinity, with computed structure constants `mcPow`, `mcInf` checked by Round-2's cheap parts
(c0) and (c1). Their soundness goes through the span equality (M1-S4) and the local maximality at
infinity (M1-S4b) in place of `checkMax` / `checkMaxAt`'s (c2)–(c5). -/

local notation "tp" => CPolynomial.toPoly

section C01

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- Two coordinate lists of length `≤ n` with the same value in `FF C` pass `leqN`
(`1, y, …, y^{n−1}` are linearly independent over `K(x)`). -/
lemma leqN_of_yval (hv : C.low.length = C.n) {u v : List (Poly K)} (hu : u.length ≤ C.n)
    (hv' : v.length ≤ C.n) (h : yval C u = yval C v) : leqN C.n u v = true := by
  have e : ∑ i ∈ Finset.range C.n,
      (algebraMap K[X] (RatFunc K) (tp (lget u i) - tp (lget v i))) • yF C ^ i = 0 := by
    rw [yval_eq_sum C u C.n hu, yval_eq_sum C v C.n hv'] at h
    simp only [map_sub, Finset.sum_sub_distrib, Algebra.smul_def,
      ← IsScalarTower.algebraMap_apply, sub_mul]
    rw [h, sub_self]
  have hz := powers_indep C hv _ e
  simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    decide_eq_true_eq]
  refine ⟨⟨fun i hi => ?_, hu⟩, hv'⟩
  have := hz i hi
  rw [map_sub, sub_eq_zero] at this
  exact CPolynomial.toPoly_injective (IsFractionRing.injective _ _ this)

end C01

/-! ### The entry points' soundness (M1-S16, M1-S17) through `SuppFacts`, `LSpec`, `checkPrinRest` -/

section EntrySound

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {c : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

end EntrySound

/-! ### The curve facts the realization lemmas read (ADR 0060 S6a)

`SupBase C`: the Eisenstein witness passes, `powBK` is certified maximal (`checkC01`), and `T` is squarefree of
degree `≥ 2`. `superM1` gives it (`supBase_of_superM1`), and so does K1's `kumSqf` (`supBase_of_kumSqf`, in M3), so the
run lemmas stated with it serve both milestones. -/

end Risch.GK.M1
