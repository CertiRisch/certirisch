import Risch

/-!
# Counterexample: `boundPrim_sound` as signed off (Appendix G) is false in characteristic 2

`k = ZMod 2` with the zero derivation, `η₀ = 1` (no `v` has `v′ = 1`), `a = 1`, `b = c = 0`,
`dc = 0`, every answer `no`: `q = t²` solves `a·Dq + b·q = c` (`D t² = 2·t·η₀ = 0`), but
`boundPrim 1 0 0 … = 1 < 2 = deg q`. Found by the agent proving it (P11a item (3), group G1).
The revision adds `[CharZero k]` (every caller works over `Lvl n`, of characteristic 0; ADR 0005
"P11a status 5"); `Risch.Exp.boundPrim_sound` is proved with it.
-/

open Risch Risch.Exp Risch.Run Risch.Rde Polynomial
open scoped Differential

namespace Risch.Test.BoundPrimCex

section CharTwo

local notation "𝒟" η => Differential.implicitDeriv η

local instance : Differential (ZMod 2) := ⟨0⟩

/-- `boundPrim_sound` fails in characteristic 2: `t² ` solves `Dq = 0` (`D t² = 2t·η₀ = 0`). -/
theorem boundPrim_sound_false_char_two :
    ¬ ∀ (η₀ : ZMod 2) (hη₀ : ∀ v : ZMod 2, v′ ≠ η₀) (a b c : (ZMod 2)[X]) (ha : a ≠ 0)
    (dc : ℕ) (hc : c.natDegree ≤ dc)
    (ans1 : IntLimAns (ZMod 2))
    (h1 : b ≠ 0 → (b.natDegree : ℤ) = a.natDegree - 1 →
      ans1.Correct (-b.leadingCoeff / a.leadingCoeff) η₀)
    (ansL : LogDerivAns (ZMod 2))
    (hL : b ≠ 0 → b.natDegree = a.natDegree → ansL.Correct (-b.leadingCoeff / a.leadingCoeff))
    (ans2 : IntLimAns (ZMod 2)) (h2 : b ≠ 0 → b.natDegree = a.natDegree → ∀ z, ansL = .yes z →
      ans2.Correct (-(a * (𝒟 (C η₀)) (C z) + b * C z).leadingCoeff / (z * a.leadingCoeff)) η₀)
    (q : (ZMod 2)[X]) (hq : a * (𝒟 (C η₀)) q + b * q = c),
    q = 0 ∨ (q.natDegree : ℤ) ≤ boundPrim a b dc ans1 ansL ans2 := by
  intro H
  have hD : ∀ v : ZMod 2, v′ = 0 := fun v => rfl
  have hq : (1 : (ZMod 2)[X]) * (𝒟 (C 1)) (X ^ 2) + 0 * X ^ 2 = 0 := by
    rw [Derivation.leibniz_pow, Differential.implicitDeriv_X]
    simp only [one_mul, zero_mul, add_zero, map_one, nsmul_eq_mul, smul_eq_mul]
    have : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
    rw [this, zero_mul]
  have := H 1 (fun v => by rw [hD]; decide) 1 0 0 one_ne_zero 0 le_rfl .no (by simp) .no (by simp)
    .no (by simp) (X ^ 2) hq
  simp [boundPrim] at this
end CharTwo

#print axioms boundPrim_sound_false_char_two

end Risch.Test.BoundPrimCex
