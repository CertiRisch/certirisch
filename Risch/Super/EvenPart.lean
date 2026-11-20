import Risch.Super.Defs
import Risch.Hyp.EvenPart

/-!
# ADR 0019 amendment F (draft): Super's complete certificate

The definitions (D-S1 `SupFull`, `SupFull.val`, `SupFull.ofCert`, `SupResult.fullCert`; D-S2,
E7′'s amended body, with the pre-amendment body kept as `SupResult.HoldsPre`) are in
`Risch/Super/Defs.lean`. Here:
- **S-S1** `SupFull.val_ofCert`: in every realization, the complete certificate's value is the
  pre-amendment right side (`(∫a₀)′ = a₀`, amendment A's S-E2 with the realization's `x′ = 1`);
- **S-S3** `SupResult.holds_iff_holdsPre`: in every realization, the amended E7′ is the one signed
  off before the amendment;
- **S-S7b, S-S7c**: the complete certificate's value is the source wherever the meaning holds, and
  it exists exactly on `integral` answers.
-/

universe u

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp.EvenPart
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-S1.** The complete certificate's value is `a₀` plus the certificate's antiderivative of the
non-rational part, differentiated. -/
theorem SupFull.val_ofCert {inp : SupInput} (R : SupRealization inp C L) (c : SupCert) :
    SupFull.val R (SupFull.ofCert inp c) = R.ev (inp.a.getD 0 0) + (R.antideriv c)′ := by
  simp only [SupFull.val, SupFull.ofCert, certVal_baseInt R.ev R.x_deriv R.const,
    SupRealization.antideriv, List.map_map, Function.comp_def, map_add]

/-- **S-S3.** In every realization, the amended E7′ is E7′ as signed off before amendment F. -/
theorem SupResult.holds_iff_holdsPre {inp : SupInput} (R : SupRealization inp C L)
    (r : SupResult inp) : r.Holds R ↔ r.HoldsPre R := by
  cases r with
  | integral c h => simp only [SupResult.Holds, SupResult.HoldsPre, SupFull.val_ofCert]
  | notElementary c k h => exact Iff.rfl
  | refused why => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-S7b.** Wherever the meaning holds, a complete certificate's value is the source. -/
theorem SupResult.fullCert_val {inp : SupInput} (R : SupRealization inp C L) (r : SupResult inp)
    (h : r.Holds R) {f : SupFull inp} (hf : r.fullCert = some f) : R.srcVal = SupFull.val R f := by
  cases r with
  | integral c hc =>
    simp only [SupResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementary c k hc => simp [SupResult.fullCert] at hf
  | refused why => simp [SupResult.fullCert] at hf

/-- **S-S7c.** `fullCert` is `some` exactly on the `integral` answers. -/
theorem SupResult.fullCert_isSome_iff {inp : SupInput} (r : SupResult inp) :
    r.fullCert.isSome ↔ ∃ c hc, r = .integral c hc := by
  cases r with
  | integral c hc => exact ⟨fun _ => ⟨c, hc, rfl⟩, fun _ => rfl⟩
  | notElementary c k hc => simp [SupResult.fullCert]
  | refused why => simp [SupResult.fullCert]

end Risch.Super
