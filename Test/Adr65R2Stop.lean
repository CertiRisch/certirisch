import Risch.GC.R2Stop

/-! ADR 0065 C1, P6a: the bridge and the stop-case soundness (`Risch/GC/R2Bridge.lean`, `Risch/GC/R2Stop.lean`).
Sanity: on the cusp `y² = x³`, one round from the power basis enlarges, and the round on the result stops with a
certificate that passes the real `checkMaxAt` (the instance `stop_sound` speaks about); control: the power basis's
round does not stop. -/

open Risch.GC Risch.GC.R2 CompPoly

def Ccusp' : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def pCusp : Risch.Poly ℚ := ofList [(0 : ℚ), 1]

def stopsOk (C : Curve) (B : OrderBasis ℚ) (p : Risch.Poly ℚ) : Bool :=
  match R2.round C B p with
  | .stop c => checkMaxAt C B c
  | _ => false

def enlarged (C : Curve) (B : OrderBasis ℚ) (p : Risch.Poly ℚ) : Option (OrderBasis ℚ) :=
  match R2.round C B p with
  | .enlarge B' => some B'
  | _ => none

#guard !stopsOk Ccusp' (powBasis 2) pCusp
#guard match enlarged Ccusp' (powBasis 2) pCusp with
  | some B' => stopsOk Ccusp' B' pCusp
  | none => false

#print axioms Risch.GC.R2.bridge
#print axioms Risch.GC.R2.stop_sound
#print axioms Risch.GC.R2.c0_one_of
#print axioms Risch.GC.R2.c1_of
#print axioms Risch.GC.R2.round_stop
