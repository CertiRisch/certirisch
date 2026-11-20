import Risch.Hyp.Defs
import Risch.NLM.PsiX

/-!
# ADR 0011 amendment A (signed off 2026-11-20): the even part's certificate (Hyp)

The definitions (D-E1 `baseInt`, D-E2 `HypFull`, `HypResult.fullCert`, `HypFull.val`, and E7's
amended body, D-E3) are in `Risch/Hyp/Defs.lean`. Here:
- **S-E1** `baseInt_check`: the even part's certificate always passes v1's check;
- **S-E2** `certVal_baseInt`: its value in any realization of `ℚ(x)` is `ev A`;
- **S-E3 (Hyp)** `HypResult.holds_iff_holdsOdd`: in every realization, the amended meaning is the
  one signed off before the amendment (`HoldsOdd`);
- **S-E7b, S-E7c (Hyp)**: the complete certificate's value is the source wherever the meaning
  holds, and it exists exactly on `integral` answers.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp
open scoped Differential

/-- **S-E1.** `baseInt A` passes v1's check, for every `A`. -/
theorem baseInt_check (A : Lvl 0) : checkTowerIntegral Tower.base A (baseInt A) = true := by
  obtain ⟨ic, h, hr⟩ := Risch.G0F.risch_base_integral A
  unfold baseInt
  rw [hr]
  exact h

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E2.** For any ring hom `ev : ℚ(x) → L` with `(ev x)′ = 1` into a differential field whose
`C` is constant, the even part's certificate value is `ev A`: `(∫A)′ = A`. -/
theorem certVal_baseInt (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hψ : ∀ a, ev (Tower.base.D a) = (ev a)′ := fun a => by
    rw [chain_rule0 ev a, hx, mul_one]
  rw [checkTowerIntegral_sound_gen (C := C) Tower.base (baseInt A) (baseInt_check A) ev hψ hconst]
  unfold certVal
  congr

/-- **S-E3 (Hyp).** In every realization, the amended meaning (E7 as amended) is the one signed
off before the amendment. -/
theorem HypResult.holds_iff_holdsOdd {inp : HypInput} (R : HypRealization inp C L)
    (r : HypResult inp) : r.Holds R ↔ r.HoldsOdd R := by
  cases r with
  | integral c h hb =>
    simp only [HypResult.HoldsOdd, HypResult.Holds, HypFull.val, map_add,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementary c h hl => exact Iff.rfl
  | refused why => exact Iff.rfl

omit [IsAlgClosed C] in
/-- **S-E7b (Hyp).** Wherever the meaning holds, a complete certificate's value is the source:
`fullCert r = some f → srcVal = (∫A + (h + b)·y)′`. -/
theorem HypResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp)
    (h : r.Holds R) {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by
  cases r with
  | integral c hc hb =>
    simp only [HypResult.fullCert, Option.some.injEq] at hf
    subst hf; exact h.2
  | notElementary c hc hl => simp [HypResult.fullCert] at hf
  | refused why => simp [HypResult.fullCert] at hf

/-- **S-E7c (Hyp).** `fullCert` is `some` exactly on the `integral` answers. -/
theorem HypResult.fullCert_isSome_iff {inp : HypInput} (r : HypResult inp) :
    r.fullCert.isSome ↔ ∃ c hc hb, r = .integral c hc hb := by
  cases r with
  | integral c hc hb => exact ⟨fun _ => ⟨c, hc, hb, rfl⟩, fun _ => rfl⟩
  | notElementary c hc hl => simp [HypResult.fullCert]
  | refused why => simp [HypResult.fullCert]

end Risch.Hyp.EvenPart
