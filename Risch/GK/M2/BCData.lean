import Risch.AlgC.M2.RB.ResDivK
import Risch.GC.CheckMap
import Risch.GK.BC.Data
import Risch.GK.Defs

/-!
# ADR 0065 GK group 4 (over a constant field `K`): base change along a ring hom (decision 7)

Decision (7) (lead, 2026-12-22, §28.53): the base change `K → Kᵢ = NF (presField w)` is a computable coefficient map
through `ιOf w`, with S-K6's `ι` in proofs (`ι x = ιOf w x`). Here:

* **`presHom ρ w h`**: `ιOf w` as a ring hom `K →+* NF (presField w)` behind `checkPres ρ w = true` (S-K6); its
  `toFun` is `ιOf w` (computable), `presHom_apply`;
* `avgInfK` (Kᵢ-averaged readings, `Tr/deg` at each factor of the mapped `μ`, along any `φ : K →+* L`).

The base-changed witness data along `φ` (`PlaceWK.bcAt`, `b2_piOf`, `b2_H`, `b2_G`, `plK`, `sepFK`, `bcSupp`) are
`Risch.GK.BC`'s (`Risch/GK/BC/Data.lean`, merged there; the ℚ data are their instances at `Rat.castHom K`).

Untrusted helpers (no signed statement uses them). The ℚ files are unchanged.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.M2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

/-! ## `ιOf` as a ring hom (S-K6) -/

section Pres

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]

/-- **`ιOf w` as a ring hom** `K →+* NF (presField w)`, behind `checkPres ρ w` (S-K6). Computable: its function is
`ιOf w`. -/
def presHom (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) : K →+* NF (presField w) where
  toFun := ιOf w
  map_one' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_one]
  map_mul' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_mul]
  map_zero' := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, map_zero]
  map_add' x y := by
    obtain ⟨-, ι, hι, -⟩ := checkPres_sound ρ w h
    rw [← hι, ← hι, ← hι, map_add]

@[simp] lemma presHom_apply (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) (x : K) :
    presHom ρ w h x = ιOf w x := rfl

/-- S-K6's `ι` is `presHom`. -/
lemma presHom_eq (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) (ι : K →+* NF (presField w))
    (hι : ∀ x, ι x = ιOf w x) : ι = presHom ρ w h :=
  RingHom.ext fun x => hι x

/-- `NF M` is a field when the witness passes. -/
lemma fact_presField (ρ : Poly K) (w : PresW) (h : checkPres ρ w = true) :
    Fact (Irreducible (presField w).poly) :=
  (checkPres_sound ρ w h).1

end Pres

/-! ## Witness data along `φ` -/

section Data

variable {K L : Type} [Field K] [DecidableEq K] [CharZero K] [Field L] [DecidableEq L] [CharZero L]
variable (φ : K →+* L)

variable (Fs : FactorSystem L) {W₀ : Type} [Inhabited W₀]

/-- The averaged readings at the `L`-places over the `K`-fibre `z` over `πj`, in `b2_H`'s order: at `(w, μₖ)`,
`Tr(r_w mod μₖ)/deg μₖ`, with `r_w` given per `K`-place (`rs`, aligned with the places). -/
def avgInfK [Inhabited L] (z : Risch.GC.K.FibreWK K W₀) (rs : List (Poly K)) (πj : Poly L) : List L :=
  (z.places.zip rs).flatMap fun p =>
    ((Risch.GK.BC.b2_facs Fs (CM.pm φ p.1.μ)).filter fun μk => decide (Risch.GK.BC.b2_piOf φ Fs z.π p.1.α μk = πj)).map
      fun μk => Risch.AlgC.M2.trK μk (nred μk (CM.pm φ p.2)) / (μk.natDegree : L)

end Data

end Risch.GK.M2
