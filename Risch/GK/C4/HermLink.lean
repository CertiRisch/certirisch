import Risch.GC.C4.HermLink
import Risch.GK.C4.Root2

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4 meets C3: `hermC`'s remainder satisfies C4's hypotheses

Ported from `Risch/GC/C4/HermLink.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `hermC_V_monic`, `hermC_V_coprime`: `hermC`'s `V = monic(rad(g.d·E))` is monic and squarefree (`g.d ≠ 0`, C1's basis);
* **`readFin_root_hermC`**, **`root_readFin_hermC`**: C4-S1 and C4-S2 for `hermC`'s remainder, with no hypothesis on `V`
  left.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding hermC_V


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt Risch.GC.C2 Risch.GK.C3 Risch.GK.M4.P3
open Risch.GC
open Risch.GC.C3 hiding bE_mem_OC checkDeriv_derivC checkHerm_of_valB coord coord_facts cramer_sum dXL_map den0_ne derivC derivC_E_facts derivC_matId deriv_biv deriv_vvalB detN_ne dvd_of_div_mem eps_deriv eps_deriv_cleared eps_yprime eval₂_eq_aeval_map exists_biv exists_under fold2_facts fold_facts gcd_split hermC hermVw intValuation_eq intValuation_of_mem lcmP lcmP_facts loop_valB mapCoeffs_map_alg mem_iff_dvd mget_derivC mget_nmT monicP nmT order_eps_deriv order_eps_deriv_ge phiB phiB_mem_OC place_facts red_facts shape_of_checkMax tp_monicP trager_identity val_le_one_of_mem val_mul_dB val_ιA_le_one val_ιA_one val_ιA_pi valuation_eq vvalB vvalB_eq vvalB_ladd vvalB_nil vvalB_split wnum yval_wnum ιA_eq
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

/-- `hermC`'s `V` is monic and squarefree. -/
theorem hermC_V (hB : checkMax C B mc = true) (g : BElt K) (hg : g.d ≠ 0) :
    (tp (hermC C B g).r.d).Monic ∧
      IsCoprime (tp (hermC C B g).r.d) (derivative (tp (hermC C B g).r.d)) := by
  have hS1 := checkDeriv_derivC hB
  set w := derivC C B
  have hE0 : tp w.E ≠ 0 := tp_ne (checkDeriv_E hS1)
  have hF0 : tp g.d * tp w.E ≠ 0 := mul_ne_zero (tp_ne hg) hE0
  set R := radP (g.d * w.E)
  have hRt : tp R = Risch.GK.M1.SqfPart.sq (tp g.d * tp w.E) := by rw [toPoly_radP, CPolynomial.toPoly_mul]
  have hRsq : Squarefree (tp R) := hRt ▸ Risch.GK.M1.SqfPart.squarefree_sq hF0
  have hVt : tp (hermC C B g).r.d = Polynomial.C (tp R).leadingCoeff⁻¹ * tp R := by
    change tp (hermVw w.E g.d) = _
    rw [hermVw, tp_monicP]
  have hlc : (tp R).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hRsq.ne_zero
  have hVsq : Squarefree (tp (hermC C B g).r.d) := by
    rw [hVt, (associated_unit_mul_left _ _ (isUnit_C.2 (inv_ne_zero hlc).isUnit)).squarefree_iff]; exact hRsq
  exact ⟨hVt ▸ monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ hlc),
    PerfectField.separable_iff_squarefree.2 hVsq⟩

end Risch.GK.C4
