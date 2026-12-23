import Risch.AlgC.M2.RB.Run2
import Risch.GK.M4.P6.SupportNFP

/-!
# ADR 0065 GK group 4 (over a field `K`): the R-B path's outcome type and `NF M → K[z]` readings

Ported from `Risch/AlgC/M2/RB/Run2.lean` (ADR 0065 §28.49, route R): `RBOut` and its accessors (`mOf`, `NOf`, `gsOf`,
`usOf`, `isNoOrder`, `isNotPrin`) with log arguments `AEltK K`; and `nfToPQ`, `nfRow`, `aeltOfK`, read over `K`
through a residue-field presentation `w` of `K[z]/(π)` (`m = deg π`): an element of `NF (presField w)` is read back
as `Σᵢ cᵢ zⁱ ∈ K[z]`, `c = backOf m w y` (group 3's `backPoly`, which replaces `nfToPQ`'s ℚ-coordinates). Reused
generic twins: `Risch.AlgC.M2.{gcdMults, scaleOf, divMults}` (on `Mults`, not specific to `ℚ`),
`Risch.GK.M4.P6.backPoly`. The ℚ file is unchanged.
-/

set_option autoImplicit false

namespace Risch.GK.M2

open CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- One nonlinear factor's outcome. -/
inductive RBOut (K : Type) [Field K] where
  | ok (m N : ℕ) (gs : List ℕ) (us : List (AEltK K))
  | noOrder
  | notPrin
deriving Inhabited

def RBOut.mOf : RBOut K → ℕ | .ok m _ _ _ => m | _ => 1
def RBOut.NOf : RBOut K → ℕ | .ok _ N _ _ => N | _ => 1
def RBOut.gsOf : RBOut K → List ℕ | .ok _ _ gs _ => gs | _ => []
def RBOut.usOf : RBOut K → List (AEltK K) | .ok _ _ _ us => us | _ => []
def RBOut.isNoOrder : RBOut K → Bool | .noOrder => true | _ => false
def RBOut.isNotPrin : RBOut K → Bool | .notPrin => true | _ => false

variable [ClassCBase K]

/-- An element of `NF M` (`w` presents `K[z]/(π)`, `m = deg π`) as a polynomial in `z` over `K`. -/
def nfToPQ (m : ℕ) (w : PresW) (a : NF (presField w)) : Poly K := Risch.GK.M4.P6.backPoly m w a

/-- A polynomial in `x` over `NF M` as an `AEltK` row. -/
def nfRow (m : ℕ) (w : PresW) (c : Poly (NF (presField w))) : List (Poly K) :=
  (List.range (c.natDegree + 1)).map fun j => nfToPQ m w (c.coeff j)

/-- `δ⁻¹ Σ uₖ yᵏ` over `NF M` as an `AEltK`. -/
def aeltOfK (m : ℕ) (w : PresW) (u : List (Poly (NF (presField w)))) (δ : Poly (NF (presField w))) : AEltK K :=
  ⟨u.map (nfRow m w), nfRow m w δ⟩

end Risch.GK.M2
