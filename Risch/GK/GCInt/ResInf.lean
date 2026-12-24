import Risch.GK.GCInt.Nil
import Risch.GC.K.InfBand
import Risch.Algebraic.Generic.GCInt.ResInf

/-!
# ADR 0065 GK group 2 (over a field `K`): ADR 0032 stage GI2: the residue at infinity (Decisions 6), the Laurent-series part

Ported from `Risch/GCInt/ResInf.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

Generic over a field `Kc` of characteristic 0. With `τ = c₁ sᵉ` (`e ≥ 1`, `c₁ ≠ 0`) and
`Z · τ^S · Den = Num` (`Den` a unit power series), the residue of `Z · ld(τ⁻¹)` (`r dx` with
`x = τ⁻¹`) is `−e · c₁^{−S−1}` times the coefficient of `s^{e + eS}` in `Num / Den`
(`res_at_inf`). Coefficient maps commute with `ld` and `res` (`ld_lmap`, `res_lmap`).
-/

set_option autoImplicit false

universe u

open Polynomial

set_option linter.unusedSectionVars false

namespace Risch.GK.GCInt

open Risch.GCInt (ld_lmap res_at_inf res_lmap)

open Risch.GC.K
open Risch.AlgC (IrrCertSystem)

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] {S : IrrCertSystem K W}

open Risch.Hyp Risch.Hyp.Laurent

section Generic

variable {Kc : Type*} [Field Kc]

end Generic

/-! ## The quotient-series witness (over `K(θ)`) -/

section Witness

open CompPoly
open Risch.GC hiding IsExpansion Kμ PlaceCheck ev orderTop_t

variable {μ : (Poly K)} [Fact (Irreducible (CPolynomial.toPoly μ))]

end Witness

/-! ## At a witnessed place over `∞` -/

section AtInf

open CompPoly
open Risch.GC hiding IsExpansion Kμ PlaceCheck ev orderTop_t
open scoped Differential

local notation "tp" => CPolynomial.toPoly

variable {inp : Risch.AlgCK.AlgInputK K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [CharZero L] [Algebra K Ck] [IsScalarTower K Ck L]
  (R : GReal inp Ck L)

/-- At a place over `t` (`π = x` at infinity), `ε(t) = c·sᵉ` exactly. -/
lemma eps_t_eq {D : Curve K} [Fact (Irreducible D.toPolyK)] {Bi : OrderBasis K} {w : (PlaceWK K W)}
    [Fact (Irreducible (tp w.μ))] {ε : FF D →+* LaurentSeries (Kμ w.μ)}
    (hε : IsExpansion D w (RingEquiv.refl _) ε) (pc : PlaceCheck S D Bi pXK w) :
    ε (xF D) = HahnSeries.single (w.e : ℤ) (ev w.μ w.c) := by
  have ho := orderTop_t hε pc
  have he := pc.e_pos
  have hx : ε (xF D) = HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (ev w.μ w.α) +
      PowerSeries.C (ev w.μ w.c) * PowerSeries.X ^ w.e) := by
    rw [hε.1]; ext g; rw [HahnSeries.map_coeff]; rfl
  have hα : ev w.μ w.α = 0 := by
    have h0 := HahnSeries.coeff_eq_zero_of_lt_orderTop (x := ε (xF D)) (i := 0)
      (by rw [ho]; exact_mod_cast (show (0 : ℤ) < w.e by omega))
    rw [hx, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff] at h0
    simpa [PowerSeries.coeff_C_mul_X_pow, show w.e ≠ 0 by omega] using h0
  rw [hx, hα, map_zero, zero_add, map_mul, HahnSeries.ofPowerSeries_X_pow, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

end AtInf

end Risch.GK.GCInt
