import Risch.GK.C4.Eigen

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C4-S1, the value step (Trager p. 57)

Ported from `Risch/GC/C4/Value.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's old ℚ run
(`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies and
proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original description
follows.

At a place with `x = α + c·tᵉ` over a simple root `α` of `V`, the residue of `(A/V)·dx` is **`e·A(P)/V′(α)`**: with
`V(α + c·tᵉ) = tᵉ·U`, `U(0) = c·V′(α)` (`binomExpansion`), the coefficient of `t⁻¹` in `ε(A)·(ε(V))⁻¹·e·c·t^{e−1}` is
`e·c·A(P)/U(0)`.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4

open Risch.GC.C4 hiding aeval_xs_split res_value


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch

open Polynomial CompPoly Risch.GC.K
open Risch.GC hiding hk vecL

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

section Series

variable {L : Type} [Field L] [Algebra K L]

/-- `V(α + c·tᵉ) = tᵉ·U`, `U(0) = c·V′(α)`, for a root `α` of `V`. -/
lemma aeval_xs_split (V : K[X]) (α c : L) (e : ℕ) (he : 1 ≤ e) (hV : Polynomial.aeval α V = 0) :
    ∃ U : PowerSeries L, Polynomial.aeval (PowerSeries.C α + PowerSeries.C c * PowerSeries.X ^ e) V =
      PowerSeries.X ^ e * U ∧ PowerSeries.constantCoeff U = c * Polynomial.aeval α (derivative V) := by
  set f := V.map (algebraMap K (PowerSeries L))
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f (PowerSeries.C α) (PowerSeries.C c * PowerSeries.X ^ e)
  have hev : ∀ p : K[X], (p.map (algebraMap K (PowerSeries L))).eval (PowerSeries.C α) =
      PowerSeries.C (Polynomial.aeval α p) := fun p => by
    rw [Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext fun a => by simp [PowerSeries.algebraMap_apply]
  refine ⟨PowerSeries.C c * PowerSeries.C (Polynomial.aeval α (derivative V)) +
    k * (PowerSeries.C c) ^ 2 * PowerSeries.X ^ e, ?_, ?_⟩
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    change f.eval _ = _
    rw [hk, hev, hV, map_zero, zero_add, Polynomial.derivative_map, hev]
    ring
  · simp [map_add, map_mul, PowerSeries.coeff_zero_eq_constantCoeff, show e ≠ 0 by omega]

end Series

section Value

open Risch.Hyp.Laurent Risch.GK.GCInt
open Risch.GCInt (res_at_fin)

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)
local notation "tp" => CPolynomial.toPoly

/-- **The residue's value** (Trager p. 57): `res(ε(A/V)·d(α + c·tᵉ)) = e·A(P)/V′(α)` for a simple root `α` of `V`. -/
theorem res_value {L : Type} [Field L] [Algebra K L] [CharZero L] (ε : FF C →+* LaurentSeries L) (α c : L) (e : ℕ)
    (he : 1 ≤ e) (hc : c ≠ 0)
    (hεx : ε (xF C) = ofPS L (PowerSeries.C α + PowerSeries.C c * PowerSeries.X ^ e))
    (hεK : ∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K L a))
    (V : (Poly K)) (hV : Polynomial.aeval α (tp V) = 0) (hV' : Polynomial.aeval α (derivative (tp V)) ≠ 0)
    (A : List (Poly K)) (sA : PowerSeries L) (hsA : ε (vecL B C A) = ofPS L sA) :
    res (ε (vecL B C A / ιA (tp V)) * ld (algebraMap L (LaurentSeries L) α + HahnSeries.single (e : ℤ) c)) =
      (e : L) * PowerSeries.constantCoeff sA / Polynomial.aeval α (derivative (tp V)) := by
  obtain ⟨U, hU, hU0⟩ := aeval_xs_split (tp V) α c e he hV
  have hU0' : PowerSeries.constantCoeff U ≠ 0 := by rw [hU0]; exact mul_ne_zero hc hV'
  have hεV : ε (ιA (tp V)) = ofPS L (PowerSeries.X ^ e * U) := by
    rw [Risch.GC.C2.eps_poly ε _ hεx (fun a => by simpa only [eq_ratCast] using hεK a), hU]
  have hV0 : ε (ιA (tp V)) ≠ 0 := by
    rw [hεV, map_mul, HahnSeries.ofPowerSeries_X_pow]
    refine mul_ne_zero (by simp) fun h => hU0' ?_
    rw [show U = 0 from HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]), map_zero]
  have hZ : ε (vecL B C A / ιA (tp V)) * HahnSeries.single (e : ℤ) 1 * ofPS L U = ofPS L sA := by
    rw [map_div₀, hsA, mul_assoc, ← HahnSeries.ofPowerSeries_X_pow, ← map_mul, ← hεV, div_mul_cancel₀ _ hV0]
  rw [res_at_fin _ α c e e hU0' hZ, sub_self, if_neg (lt_irrefl 0), Int.toNat_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_inv, hU0]
  field_simp

end Value

end Risch.GK.C4
