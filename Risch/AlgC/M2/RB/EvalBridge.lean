import Risch.AlgC.M2.RB.Run2
import Risch.AlgC.M2.RB.ResDivKPt
import Risch.AlgC.M2.RB.NFEmb
import Risch.GC.K.InfLocal

/-!
# ADR 0058 part B, B5 (for M2-S1): the run's log arguments in a realization

The R-B blocks carry `aeltOfK pc.u δ` (`Run2.lean`): `prinOfK`'s certificate `pc` over `Kᵢ = NF P` written
with `ℚ[z]`-coefficients (`nfToPQ`, the power-basis coordinates). At `z = ρ`, a root of `Rᵢ`:

* `cval_nfToPQ`: `nfToPQ a` at `ρ` is `τ_ρ a` (`embAt`, `gen ↦ ρ`);
* `kx_nfRow`: a row is `c(x)` with coefficients through `τ_ρ`;
* `eval_aeltOfK`: `R.eval ρ (aeltOfK u δ)` is `embRK τ_ρ` of `vecL (powBK n) u / δ`, the function
  `Risch.GC.K.aElem` that B3's `prin_sound_mixed` certifies (`u.length = n`, which `prinOfK`'s check
  reads).
-/

namespace Risch.AlgC.M2

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.NumField

variable {inp : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)] (ρ : Ck)
  (hρ : aeval ρ P.poly = 0)

lemma cval_nfToPQ (a : NF P) : cval ρ (nfToPQ a) = embAt P ρ hρ a := by
  rw [embAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_apply, AdjoinRoot.lift_mk]
  rfl

lemma kx_nfRow (R : AlgReal inp Ck L) (c : Poly (NF P)) :
    R.kx ρ (nfRow c) = (CPolynomial.toPoly c).eval₂ ((algebraMap Ck L).comp (embAt P ρ hρ)) R.x := by
  rw [AlgReal.kx, nfRow, List.length_map, List.length_range, Polynomial.eval₂_eq_sum_range,
    CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range,
    cval_nfToPQ P ρ hρ, CPolynomial.coeff_toPoly, RingHom.comp_apply]

variable [Fact (Irreducible (inp.C.baseChange (NF P)).toPolyK)]

/-- **The bridge.** -/
theorem eval_aeltOfK (R : AlgReal inp Ck L) (u : List (Poly (NF P))) (δ : Poly (NF P))
    (hu : u.length = inp.C.n) :
    R.eval ρ (aeltOfK u δ) = embRK (NF P) R (embAt P ρ hρ)
      (Risch.GC.K.vecL (powBK (inp.C.baseChange (NF P)).n) (inp.C.baseChange (NF P)) u /
        algebraMap (Polynomial (NF P)) (FF (inp.C.baseChange (NF P))) (CPolynomial.toPoly δ)) := by
  rw [map_div₀, Risch.GC.K.vecL_powB, map_sum, AlgReal.eval, aeltOfK, kx_nfRow P ρ hρ, embRK_poly]
  congr 1
  rw [List.length_map, hu]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < u.length := by rw [hu]; exact Finset.mem_range.1 hk
  rw [map_mul, map_pow, embRK_y, embRK_poly, List.getD_eq_getElem _ _ (by simpa using hk'),
    List.getElem_map, kx_nfRow P ρ hρ]
  congr 2
  rw [lget, List.getD_eq_getElem _ _ hk']

end Risch.AlgC.M2
