import Risch.GC.C6.C5c5.Consts

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), L8-C (part 1): `ε_A` commutes with the derivations

`ε_A(z) = P ∈ K⟦s⟧` gives `ε_A(z′) = dP/ds` (C3's `eps_deriv_cleared` with `Xs = x_A + s`, `Xs′ = 1`, `e = 1`), and so
for every iterate.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial Risch.GC
open scoped Differential Risch

-- GI-D6's local instance (ADR 0032), as in C3, and the zero derivation of `K` (`C3FF`).
attribute [local instance] zeroDiffK zeroDiffK_fact factMonicK

local notation "ofPS" => HahnSeries.ofPowerSeries ℤ K
local notation "dS" => PowerSeries.derivative (R := K)

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] (xA : K) (Y : PowerSeries K)
  (hY : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y = 0)

lemma dS_shift : dS (PowerSeries.C xA + PowerSeries.X) = 1 := by
  rw [map_add, PowerSeries.derivative_C, PowerSeries.derivative_X, zero_add]

/-- **`ε_A` commutes with the derivations.** -/
lemma epsA_deriv (z : FF C) (P : PowerSeries K) (hP : epsA xA Y hY z = ofPS P) :
    epsA xA Y hY (z′) = ofPS (dS P) := by
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  by_cases hz : z = 0
  · subst hz
    rw [map_zero] at hP
    have hP0 : P = 0 := hinj (hP.symm.trans (map_zero _).symm)
    rw [hP0, Derivation.map_zero, map_zero, map_zero, map_zero]
  have hK : ∀ a : K, epsA xA Y hY (algebraMap K (FF C) a) = HahnSeries.C (algebraMap K K a) := fun a => by
    rw [Algebra.algebraMap_self, RingHom.id_apply]; exact epsA_rat xA Y hY a
  have hXo : (dS (PowerSeries.C xA + PowerSeries.X)).order = ((1 - 1 : ℕ) : ℕ∞) := by
    rw [dS_shift, PowerSeries.order_one]; rfl
  obtain ⟨N, D, -, hD, h1, h2⟩ := eps_deriv_cleared (L := K) (epsA xA Y hY)
    (PowerSeries.C xA + PowerSeries.X) Y (epsA_x xA Y hY) hK (epsA_y xA Y hY) 1 hXo le_rfl z hz
  rw [hP, ← map_mul] at h1
  have hN : N = D * P := (hinj h1).symm
  rw [dS_shift, map_one, mul_one, hN, Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h2
  have hD0 : ofPS D ≠ 0 := fun h => hD (hinj (h.trans (map_zero _).symm))
  have h3 : ofPS D ^ 2 * epsA xA Y hY (z′) = ofPS D ^ 2 * ofPS (dS P) := by
    rw [h2, ← map_pow, ← map_mul]
    congr 1
    ring
  exact mul_left_cancel₀ (pow_ne_zero 2 hD0) h3

lemma epsA_iterate_deriv (z : FF C) (P : PowerSeries K) (hP : epsA xA Y hY z = ofPS P) (k : ℕ) :
    epsA xA Y hY ((fun w : FF C => w′)^[k] z) = ofPS (dS^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact epsA_deriv xA Y hY _ _ ih

end Risch.GC.C5c.OverK
