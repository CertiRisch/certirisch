import Risch

/-!
# ADR 0008, S3: sanity tests for the embedding lemma (`Risch/Build/Embed.lean`)

* **Non-vacuity**: `exists_base` on `ℚ(x)` itself (`X = x`), and `extend_step` on the regular tower
  `ℚ(x)(log x)` into its own top level (`φ = Lvl.up`, `y = t`).
* **`StepLaw` is not trivial**: an `exp` step's value must be nonzero.
* **The regularity hypothesis is needed** (negative control): on the irregular tower
  `ℚ(x)(e⁰)`, `y = 1` satisfies `StepLaw` (`1 ≠ 0`, `1′ = 0′·1`), and **no** embedding with
  `t ↦ 1` extending the identity exists (`t − 1 ≠ 0` would map to `0`).
-/

namespace Risch.Test.BuildEmbed

open Risch Risch.Build
open scoped Differential

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

theorem logX_regular : IsRegularTower logX :=
  IsRegularTower.base.snoc_log (Lvl.x_ne_zero 0) fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- `exists_base` on `ℚ(x)` with `X = x`. -/
example : ∃ φ : Lvl 0 →+* Lvl 0, (∀ a, φ ((Tower.base : Tower 0).D a) = Tower.base.D (φ a)) ∧
    φ (Lvl.x 0) = Lvl.x 0 := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  exact exists_base (Lvl.x 0) Tower.D_base_x

/-- `extend_step` on `ℚ(x)(log x)`, into its own top level: `φ = Lvl.up`, `y = t`. -/
example : ∃ ψ : Lvl 1 →+* Lvl 1, (∀ a, ψ (logX.D a) = logX.D (ψ a)) ∧
    (∀ a, ψ (Lvl.up a) = Lvl.up a) ∧ ψ (Lvl.t 0) = Lvl.t 0 := by
  let _ : Differential (Lvl 1) := ⟨logX.D⟩
  refine extend_step Tower.base (.log (Lvl.x 0) (Lvl.x_ne_zero 0)) logX_regular Lvl.up
    (fun a => (Tower.D_up _ _ a).symm) (Lvl.t 0) ?_
  change logX.D (Lvl.t 0) = Lvl.up (Tower.base.D (Lvl.x 0)) / Lvl.up (Lvl.x 0)
  rw [show logX.D (Lvl.t 0) = _ from Tower.D_log_t _ _ _, map_div₀]

/-- `StepLaw` of an `exp` step rejects `y = 0`. -/
example {L : Type} [Field L] [Differential L] {k : ℕ} (T : Tower k) (φ : Lvl k →+* L)
    (b : Lvl k) : ¬ StepLaw T φ (.exp b) (0 : L) :=
  fun h => h.1 rfl

/-- `ℚ(x)(e⁰)`: irregular (`t′ = 0`, `t` is a new constant). -/
def expZero : Tower 1 := .snoc .base (.exp 0)

/-- **Negative control: regularity is needed.** `y = 1` satisfies the exp step's law over the
identity of `ℚ(x)`, ... -/
theorem expZero_law : let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
    StepLaw Tower.base (RingHom.id (Lvl 0)) (.exp 0) (1 : Lvl 0) := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  refine ⟨one_ne_zero, ?_⟩
  change Tower.base.D 1 = Tower.base.D 0 * 1
  rw [map_zero, zero_mul, Derivation.map_one_eq_zero]

/-- ... yet no embedding of `ℚ(x)(e⁰)` extends it with `t ↦ 1`: `extend_step`'s conclusion fails
without `IsRegularTower`. -/
theorem expZero_no_extension :
    ¬ ∃ ψ : Lvl 1 →+* Lvl 0, (∀ a, ψ (Lvl.up a) = a) ∧ ψ (Lvl.t 0) = 1 := by
  rintro ⟨ψ, hup, ht⟩
  apply Lvl.t_ne_up (1 : Lvl 0)
  apply ψ.injective
  rw [ht, hup]

example : ¬ IsRegularTower expZero := by
  intro h
  obtain ⟨q, hq⟩ := h (Lvl.t 0) (by
    rw [show expZero.D (Lvl.t 0) = _ from Tower.D_exp_t _ _, map_zero, map_zero, zero_mul])
  exact Lvl.t_ne_up (q : Lvl 0) (by rw [hq, map_ratCast])

end Risch.Test.BuildEmbed
