import Risch.TowerK.Check

/-!
# ADR 0039 D1: local `ℚ`-coordinates of a constant field (`ConstSpan`)

`ConstCoords` (ADR 0018 Tc2) is a global, finite `ℚ`-coordinate map; it makes the field algebraic
over `ℚ` (`Risch/TowerK/Algebraic.lean`), so `ℚ(c₁, …, cₖ)` has no instance. What the structure
theorems need is weaker: `ℚ`-linear relations among the FINITELY MANY constants a run meets. D1
asks for coordinates per finite family, `ℚ`-linear and injective on that family's `ℚ`-span.
Signed off by the lead (ADR 0039 Part 1, 2026-11-17; Appendix A). S1: every `ConstCoords` field
(`ℚ`, `QF d`, `BQ a b`, `NF P`) is a `ConstSpan` field.
-/

namespace Risch.S2

open Risch Risch.Run

/-- **D1.** Coordinates for each finite family `F`, `ℚ`-linear and injective on `F`'s `ℚ`-span. -/
class ConstSpan (K : Type) [Field K] [CharZero K] where
  width : List K → ℕ
  frame : (F : List K) → K → Fin (width F) → ℚ
  frame_lin : ∀ (F : List K) (c : Fin F.length → ℚ),
    frame F (∑ i, (c i : K) * F.get i) = ∑ i, c i • frame F (F.get i)
  frame_inj : ∀ (F : List K) (c : Fin F.length → ℚ),
    frame F (∑ i, (c i : K) * F.get i) = 0 → ∑ i, (c i : K) * F.get i = 0

/-- **S1 (proved).** Every `ConstCoords` field is a `ConstSpan` field (its global coordinates, for
every family): `ℚ`, `QF d`, `BQ a b`, `NF P` keep their instances. -/
@[reducible] def ConstSpan.ofConstCoords (K : Type) [Field K] [CharZero K]
    [ConstCoords K] : ConstSpan K where
  width _ := ConstCoords.dim K
  frame _ := ConstCoords.coords
  frame_lin F c := by
    have h0 : ConstCoords.coords (0 : K) = 0 := by
      have h := ConstCoords.coords_add (0 : K) 0
      rw [add_zero] at h
      simpa using h
    let f : K →+ (Fin (ConstCoords.dim K) → ℚ) := ⟨⟨ConstCoords.coords, h0⟩, ConstCoords.coords_add⟩
    show f _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => ConstCoords.coords_ratMul (c i) (F.get i)
  frame_inj _ _ h := ConstCoords.coords_eq_zero _ h

attribute [instance low] ConstSpan.ofConstCoords

/-- **S1′ (proved).** Through S1 the frame is `ConstCoords`' global coordinates, for every family
(so a `ConstCoords` field, which is algebraic over `ℚ` by `constCoords_isAlgebraic`, never needs
D2). -/
theorem ofConstCoords_frame (K : Type) [Field K] [CharZero K] [ConstCoords K] (F : List K) (a : K) :
    (ConstSpan.ofConstCoords K).frame F a = ConstCoords.coords a := rfl

end Risch.S2
