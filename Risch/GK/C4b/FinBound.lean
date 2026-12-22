import Risch.GC.C4b.FinBound
import Risch.GK.C3.Trager

/-!
# ADR 0065 GK group 3 (over a field `K`): `v_P(V) ≥ exp(−e_P)` for a squarefree `V`

Ported from `Risch/GC/C4b/FinBound.lean` (ADR 0065 §28.49, route R): `val_V_ge`, with a constant field `K` for `ℚ`;
same proof, C3's generic twins (`Risch.GK.C3.{exists_under,val_ιA_pi,val_ιA_one}`). **Not ported:**
`mem_OC_of_deriv` (its proof takes a checked fibre over every prime from C2's `fibreC2`) and `antideriv_bound`: blocked
on the fibre producer's degree `≥ 2` branch (D-K1). The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Polynomial CompPoly IsDedekindDomain
open Risch.GC (Curve FF)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local instance instFactMonicC4bf (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `v_P(V) ≥ exp(−e_P)` for `V` squarefree. -/
lemma val_V_ge (P : HeightOneSpectrum (Risch.GC.K.OC C)) {V : K[X]} (hV0 : V ≠ 0) (hsq : Squarefree V) :
    WithZero.exp (-((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) ≤ P.valuation (FF C) (ιA V) := by
  obtain ⟨π, -, hπi, hLO⟩ := Risch.GK.C3.exists_under P
  have hπ0 : tp π ≠ 0 := hπi.ne_zero
  by_cases hd : tp π ∣ V
  · obtain ⟨V', rfl⟩ := hd
    have hnd : ¬ tp π ∣ V' := fun ⟨V'', h⟩ => by
      have := hsq (tp π) ⟨V'', by rw [h]; ring⟩
      exact hπi.not_isUnit this
    rw [map_mul, map_mul, Risch.GK.C3.val_ιA_pi P hπ0, Risch.GK.C3.val_ιA_one P hnd, mul_one]
  · rw [Risch.GK.C3.val_ιA_one P hd, ← WithZero.exp_zero, WithZero.exp_le_exp]
    omega

end Risch.GK.C4b
