import Risch.Const.FracSpan
import Risch.TowerK.Algebraic
import Risch.Run.ToRatSpec

/-!
# ADR 0039 D3: the purely transcendental constant fields `ℚ(c₁, …, cₖ₊₁)`

`QT k := LvlK ℚ k`: `k + 1` indeterminates (the derivation is NOT `LvlK`'s tower derivation: as a
constant field it carries the zero derivation; only the field is used). D3 signed off by the lead
(ADR 0039 Part 1, 2026-11-17; Appendix A). S8, S8b, S8c (proved): no ring map to a dependent value.
S7 (`evalQT_exists`, the map at algebraically independent constants) is M4's.
-/

namespace Risch.S2

open Risch Risch.Run

/-- **D3.** `ℚ(c₁, …, cₖ₊₁)`. A `def`, not an `abbrev` (v2, review L-4): `ConstSpan (QT k)` must
not become an instance on the tower levels `Lvl k` (fields of NON-constants) that share its
carrier. Its field structure is `Lvl k`'s, transported by `inferInstanceAs`. -/
def QT (k : ℕ) : Type := LvlK ℚ k

instance (k : ℕ) : Field (QT k) := inferInstanceAs (Field (LvlK ℚ k))
instance (k : ℕ) : DecidableEq (QT k) := inferInstanceAs (DecidableEq (LvlK ℚ k))
instance (k : ℕ) : CharZero (QT k) := inferInstanceAs (CharZero (LvlK ℚ k))
instance (k : ℕ) : ToRat (QT k) := inferInstanceAs (ToRat (Lvl k))

/-- **D3.** The indeterminates. -/
def cvar : (k : ℕ) → Fin (k + 1) → QT k
  | 0, _ => LvlK.x 0
  | k + 1, i => Fin.lastCases (LvlK.t k) (fun j => LvlK.up (cvar k j)) i

/-- **D3.** `ConstSpan` on `ℚ(c₁, …, cₖ₊₁)`, by `fracSpan` level by level. -/
@[reducible] def qtSpan : (k : ℕ) → ConstSpan (QT k)
  | 0 => (fracSpan (K := ℚ) : ConstSpan (Frac ℚ))
  | k + 1 => letI := qtSpan k; (fracSpan (K := QT k) : ConstSpan (Frac (QT k)))

instance (k : ℕ) : ConstSpan (QT k) := qtSpan k

/-- **S8 (proved; the hypothesis is needed).** At a dependent value (`c ↦ 0`) no such map exists.
v2 (review M-4): with `evalQT_one_none` (`c ↦ 1`, nonzero) and `evalQT_square_none` (an injective
family of transcendentals, `(c₁, c₂) ↦ (t, t²)`), these pin S7's hypothesis to dependence itself,
not to "nonzero", "injective" or "each entry transcendental". -/
theorem evalQT_zero_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 0 := by
  rintro ⟨ρ, hρ⟩
  have hx : (cvar 0 0 : QT 0) ≠ 0 := LvlK.x_ne_zero (K := ℚ) 0
  have h1 : ρ (cvar 0 0 * (cvar 0 0)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, hρ, zero_mul] at h1
  exact zero_ne_one h1

/-- **S8b (proved; v2, M-4).** A nonzero dependent value (`c ↦ 1`) has no such map either (the
reviewer's `evalQT_one_none`). -/
theorem evalQT_one_none : ¬ ∃ ρ : QT 0 →+* ℚ, ρ (cvar 0 0) = 1 := by
  rintro ⟨ρ, hρ⟩
  have hx : (cvar 0 0 - 1 : QT 0) ≠ 0 := by
    rw [sub_ne_zero]
    change (Frac.X : Frac ℚ) ≠ 1
    rw [← map_one (Frac.C (K := ℚ))]
    exact Frac.X_ne_C 1
  have h1 : ρ ((cvar 0 0 - 1) * (cvar 0 0 - 1)⁻¹) = 1 := by rw [mul_inv_cancel₀ hx, map_one]
  rw [map_mul, map_sub, hρ, map_one, sub_self, zero_mul] at h1
  exact zero_ne_one h1

/-- **S8c (proved; v2, M-4).** An injective family of transcendental values that is algebraically
DEPENDENT: `(c₁, c₂) ↦ (t, t²)` in `ℚ(t) = QT 0`. No ring map exists, since `c₂ − c₁² ≠ 0` would go to
`0`. -/
theorem evalQT_square_none :
    ¬ ∃ ρ : QT 1 →+* QT 0, ρ (cvar 1 0) = cvar 0 0 ∧ ρ (cvar 1 1) = cvar 0 0 ^ 2 := by
  rintro ⟨ρ, h0, h1⟩
  have hne : (cvar 1 1 - cvar 1 0 ^ 2 : QT 1) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact LvlK.t_ne_up (K := ℚ) (cvar 0 0 ^ 2 : LvlK ℚ 0)
      (h.trans (map_pow (LvlK.up (K := ℚ) (n := 0)) (cvar 0 0) 2).symm)
  have h2 : ρ ((cvar 1 1 - cvar 1 0 ^ 2) * (cvar 1 1 - cvar 1 0 ^ 2)⁻¹) = 1 := by
    rw [mul_inv_cancel₀ hne, map_one]
  rw [map_mul, map_sub, map_pow, h0, h1, sub_self, zero_mul] at h2
  exact zero_ne_one h2

end Risch.S2
