import Risch.NLM.Basic
import Risch.Hyp.EvenPart

/-!
# ADR 0011 amendment B (draft): G0X's complete certificate

The definitions (D-G1 `G0XFull`, `G0XFull.val`, `G0XResult.fullCert`; D-G2, X9's amended body,
with the pre-amendment body kept as `G0XResult.HoldsPre`) are in `Risch/NLM/Defs.lean`. Here:
- **S-G0** `deriv_up_x`: a ring hom respecting `Dη` reads `x` with derivative `1` (the
  hypothesis S-E2 needs; the re-review of amendment A's reading, now proved);
- **S-G1** `G0XFull.val_baseInt`: with `C` constant, the complete certificate's value is the
  pre-amendment identity's right side (`(∫w)′ = w`, from amendment A's S-E2);
- **S-G3** `G0XResult.holds_iff_holdsPre`: with `C` constant, the amended X9 is the one signed off
  before the amendment;
- **S-G7b, S-G7c**: the complete certificate's value is the source wherever X9 holds, and it
  exists exactly on `integral` answers;
- **X-S9, X-S10** (ADR 0028, restated over the amended X9; signed-off names kept).
-/

universe u

namespace Risch.NLM

open Risch Risch.Build Risch.Route Risch.Exp Risch.G0 Risch.Hyp.EvenPart
open scoped Differential

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

omit [IsAlgClosed C] [CharZero C] in
/-- **S-G0.** A ring hom `ρ : ℚ(x)(t) → L` respecting `Dη` reads `x` (through `up`) with
derivative `1`: `Dη (up x) = up (x′) = 1`. -/
theorem deriv_up_x (α β : Lvl 0) (n : ℕ) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) : ((ρ.comp Lvl.up) (Lvl.x 0))′ = 1 := by
  rw [RingHom.comp_apply, ← hD]
  have : Dη α β n (Lvl.up (Lvl.x 0)) = Lvl.up (Tower.base.D (Lvl.x 0)) := Frac.derivation_C _ _
  rw [this, Tower.D_base_x, map_one, map_one]

/-- **S-G1.** With `C` constant, the complete certificate's value through a `Dη`-respecting `ρ` is
the pre-amendment identity's right side. -/
theorem G0XFull.val_baseInt (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (α β : Lvl 0) (n : ℕ)
    (ρ : Lvl 1 →+* L) (hD : ∀ g, ρ (Dη α β n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    G0XFull.val C ρ ⟨v, c₀, w, baseInt w⟩ =
      (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) := by
  unfold G0XFull.val
  rw [certVal_baseInt (ρ.comp Lvl.up) (deriv_up_x α β n ρ hD) hconst w, RingHom.comp_apply]

/-- **S-G3.** With `C` constant, the amended X9 is X9 as signed off before amendment B. -/
theorem G0XResult.holds_iff_holdsPre (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
    (S : ExpLog L) (X : L) (r : G0XResult e) : r.Holds C S X ↔ r.HoldsPre S X := by
  cases r with
  | integral P h v c₀ w =>
    simp only [G0XResult.Holds, G0XResult.HoldsPre]
    refine and_congr_right fun _ => exists_congr fun ρ => ?_
    constructor
    · rintro ⟨hx, hD, hr, hF, hid⟩
      exact ⟨hx, hD, hr, hF, by rwa [G0XFull.val_baseInt hconst _ _ _ ρ hD] at hid⟩
    · rintro ⟨hx, hD, hr, hF, hid⟩
      exact ⟨hx, hD, hr, hF, by rwa [G0XFull.val_baseInt hconst _ _ _ ρ hD]⟩
  | notElementary P h j m => exact Iff.rfl
  | refused msg => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-G7b.** Wherever X9 holds, a complete certificate's value is the source, through a
realization sending `x ↦ X` and respecting the model's derivation. -/
theorem G0XResult.fullCert_val {e : Expr} (S : ExpLog L) (X : L) (r : G0XResult e)
    (H : r.Holds C S X) {f : G0XFull} (hf : r.fullCert = some f) :
    ∃ ρ : Lvl 1 →+* L, ρ (Lvl.x 1) = X ∧ e.eval S X = G0XFull.val C ρ f := by
  cases r with
  | integral P h v c₀ w =>
    simp only [G0XResult.fullCert, Option.some.injEq] at hf
    subst hf
    obtain ⟨-, ρ, hx, -, -, -, hid⟩ := H
    exact ⟨ρ, hx, hid⟩
  | notElementary P h j m => simp [G0XResult.fullCert] at hf
  | refused msg => simp [G0XResult.fullCert] at hf

/-- **S-G7c.** `fullCert` is `some` exactly on the `integral` answers. -/
theorem G0XResult.fullCert_isSome_iff {e : Expr} (r : G0XResult e) :
    r.fullCert.isSome ↔ ∃ P h v c₀ w, r = .integral P h v c₀ w := by
  cases r with
  | integral P h v c₀ w => exact ⟨fun _ => ⟨P, h, v, c₀, w, rfl⟩, fun _ => rfl⟩
  | notElementary P h j m => simp [G0XResult.fullCert]
  | refused msg => simp [G0XResult.fullCert]

/-- **X-S9** (ADR 0028; restated over the amended X9 by amendment B, with `hconst`). If X9 holds,
the certificate's identity is exactly `F` in `ℚ(x)(t)`. -/
theorem integral_holds_reads (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=
  integral_holdsPre_reads S X P h v c₀ w ((G0XResult.holds_iff_holdsPre hconst S X _).1 H)

/-- **X-S10** (ADR 0028; restated over the amended X9 by amendment B, with `hconst`). If X9 holds,
the complete certificate's identity holds in **every** realization that respects `Dη` and reads
`e` as `F`. -/
theorem integral_holds_forall (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, baseInt w⟩ := by
  rw [G0XFull.val_baseInt hconst _ _ _ ρ' hD']
  exact integral_holdsPre_forall S X P h v c₀ w
    ((G0XResult.holds_iff_holdsPre hconst S X _).1 H) ρ' hD' hF'

end G0X

end Risch.NLM
