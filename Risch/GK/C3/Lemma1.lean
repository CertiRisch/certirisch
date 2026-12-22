import Risch.GC.C3.Lemma1
import Risch.GK.C3.DerivC

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3-S2: Trager's Lemma [1] (p. 45), `E` is squarefree

Ported from `Risch/GC/C3/Lemma1.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
run `integrateMCc` and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `rad_mul_deriv_mem`: `rad(E)·bᵢ′` is integral. At a prime over `π ∣ E`, `v(rad E) = exp(−e)` and
  `v(bᵢ′) ≤ v(bᵢ)·exp(e)` (S3's inequality); at a prime over `π ∤ E`, `E·bᵢ′ = Σ Mᵢₖ bₖ` is integral and `v(E) = 1`.
* **`squarefree_derivC_E`**: every reduced denominator divides `rad(E)` (coordinates on `B`), so `E ∣ rad(E)`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding val_le_one_of_mem val_ιA_le_one


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly Risch.GK.GCInt Risch.GK.M4.P3 IsDedekindDomain UniqueFactorizationMonoid
open Risch.GC
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3l (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

omit [Fact (∀ c : K, c′ = 0)] in
lemma val_ιA_le_one (P : HeightOneSpectrum (Risch.GC.K.OC C)) (q : K[X]) :
    HeightOneSpectrum.valuation (FF C) P (ιA q) ≤ 1 := by
  rw [ιA_eq]; exact HeightOneSpectrum.valuation_le_one (K := FF C) P _

omit [Fact (∀ c : K, c′ = 0)] in
lemma val_le_one_of_mem (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C} (hz : z ∈ Risch.GC.K.OC C) :
    HeightOneSpectrum.valuation (FF C) P z ≤ 1 :=
  HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨z, hz⟩

end Risch.GK.C3
