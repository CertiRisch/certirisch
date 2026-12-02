import Risch.S2b.B1K
import Risch.QLog.B1

/-!
# E1b-K: B1 over `K₀`'s spec items moved ahead of the joint induction (the lead's decision (a))

E1b-S4 (`nthRootCK_sound`), E1b-S2 (`b1TargetK_some`) and E1b-S7 (`b1FamK_correct`, conditional on
`hS`), signed off in the E1b draft (2026-12-02).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.S2b.E1b

open Risch Risch.Run Risch.Exp Risch.S2 Risch.S2b Risch.Roots Risch.StructureK Risch.P11b Risch.B1
open scoped Differential

variable {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]

private theorem nthRootCK_sound_aux : ∀ (k N : ℕ) (u z : LvlK K₀ k), nthRootCK k N u = some z →
    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u
  | 0, N, u, z, h => by
    change (rootFrac N (fun _ => some 1) (ofL0K u)).map toL0K = some z at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨c, -, hc, hw'⟩ := Risch.QLog.rootFrac_sound N (fun _ => some 1) (fun _ => True)
      (fun a y ha hy => by
        cases hy
        exact ⟨a⁻¹, trivial, inv_ne_zero ha, by simp [inv_mul_cancel₀ ha]⟩) (ofL0K u) w hw
    exact ⟨c, hc, hw'⟩
  | k + 1, N, u, z, h => by
    change (rootFrac N (nthRootCK k N) (ofLK u)).map toLK = some z at h
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨_, ⟨q, hq, rfl⟩, -, hw'⟩ := Risch.QLog.rootFrac_sound N (nthRootCK k N)
      (fun c : LvlK K₀ k => ∃ q : K₀, q ≠ 0 ∧ LvlK.cst k q = c)
      (fun a y ha hy => by
        obtain ⟨q, hq, hy'⟩ := nthRootCK_sound_aux k N a y hy
        exact ⟨LvlK.cst k q, ⟨q, hq, rfl⟩, (map_ne_zero _).mpr hq, hy'⟩) (ofLK u) w hw
    exact ⟨q, hq, hw'⟩

/-- **E1b-S4. `nthRootCK` is sound**: a returned `z` has `z^N = c·u` for a nonzero `c ∈ K₀`
(`nthRootC_sound` over `K₀`, through `rootFrac_sound`). -/
theorem nthRootCK_sound (k N : ℕ) (u z : LvlK K₀ k) (h : nthRootCK k N u = some z) :
    ∃ c : K₀, c ≠ 0 ∧ z ^ N = LvlK.cst k c * u :=
  nthRootCK_sound_aux k N u z h

end Risch.S2b.E1b
