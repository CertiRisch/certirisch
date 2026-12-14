import Risch.GC.R2Accept
import Risch.GC.R2Decide

/-! ADR 0065 C1 (§11.5, row "accept"): the acceptance check `checkAccept` on the producer's accept outputs, and its
soundness `accept_sound : checkAccept … = true → AbsIrr C`. -/

open Risch.GC Risch.GC.R2 Risch.GC.AC CompPoly

def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def Ce1 : Curve := ⟨3, [ofList [(-1 : ℚ), 0, 0, 0, 0, 0, 0, -1], ofList [(0 : ℚ), 1], 0]⟩
def Ctri : Curve := ⟨3, [ofList [(0 : ℚ), 0, 0, 0, -6, 1, 10, 0, -4, -1], 0, 0]⟩

def acc (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => checkAccept C B mc Bi mci δ
  | _ => false

/-- The same with `δ` tampered (control): `δ₁ := 0`. -/
def accBadδ (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => checkAccept C B mc Bi mci (δ.set 1 0)
  | _ => true

/-- The same with the basis at infinity replaced by the finite one (control). -/
def accBadBi (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc _ mci δ => checkAccept C B mc B mci δ
  | _ => true

#guard acc Ccusp
#guard acc Ce1
#guard acc Ctri
#guard !accBadδ Ce1
#guard !accBadBi Ce1
#guard !accBadδ Ctri

#print axioms accept_sound
#print axioms irreducible_of_checkAccept
