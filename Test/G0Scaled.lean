import Risch

/-!
# ADR 0009, stage S1: D7 (`Scaled`) and G2

* **Statement check:** G2 as proved is exactly its signed-off text (ADR 0009, Appendix A as at
  `7038316`).
* **D7 sanity tests** (CLAUDE.md "When proposing a definition"): the scaled derivation on
  `ℚ(t)` with `d/dt`, against the unscaled one; constants; `w = 0` is the zero derivation (why G2
  needs `w ≠ 0`).
* **Misuse is a type error:** a `Scaled` value cannot be read with `L`'s derivation.
-/

namespace Risch.G0.TestScaled

open Risch Risch.G0
open scoped Differential

universe u

/-- G2's signed-off text. -/
example : ∀ {F : Type u} [Field F] [Differential F] {w : F} (_hw : w ≠ 0) (f : F),
    (HasElementaryIntegral F f ↔ HasElementaryIntegral (Scaled F w) (Scaled.of (w * f))) ∧
    (HasElementaryIntegralAnyConstants F f ↔
      HasElementaryIntegralAnyConstants (Scaled F w) (Scaled.of (w * f))) :=
  @hasElementaryIntegral_scale_iff

abbrev t : Lvl 0 := Lvl.x 0

section
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩
-- t′ = 2 under the derivation 2·d/dt (not 1, and not 0)
#guard ((Scaled.of (w := (2 : Lvl 0)) t)′).val == 2
-- (t²)′ = 4t scaled, against 2t unscaled
#guard ((Scaled.of (w := (2 : Lvl 0)) (t ^ 2))′).val == 4 * t
#guard (t ^ 2)′ == 2 * t
-- a constant: 3′ = 0
#guard ((Scaled.of (w := (2 : Lvl 0)) (3 : Lvl 0))′).val == 0
-- w = t: (t)′ = t; w = 0: the zero derivation
#guard ((Scaled.of (w := t) t)′).val == t
#guard ((Scaled.of (w := (0 : Lvl 0)) t)′).val == 0
end

-- Misuse is a type error: a `Scaled` value cannot be read as an `L`.
/--
error: Application type mismatch: The argument
  { val := a }
has type
  Scaled L w
but is expected to have type
  L
in the application
  { val := a }′
-/
#guard_msgs in
example {L : Type} [Field L] [Differential L] (w a : L) : ((Scaled.of (w := w) a)′ : L) = a′ := rfl

end Risch.G0.TestScaled
