import Risch.GC.R2Total

/-! ADR 0065 C1: Round-2 totality (`Risch/GC/R2Total.lean`). `round2_total`: the finite run's certificate passes
`checkMax`; `round2_total_at`: the run at infinity's passes `checkMaxAt` on `C.atInf`. -/

open Risch.GC Risch.GC.R2 CompPoly

def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def Ce1 : Curve := ⟨3, [ofList [(-1 : ℚ), 0, 0, 0, 0, 0, 0, -1], ofList [(0 : ℚ), 1], 0]⟩

def atInfOk (C : Curve) : Bool := match atInfinity C with
  | some (B, c) => checkMaxAt C.atInf B c | none => false

#guard atInfOk Ccusp
#guard atInfOk Ce1
-- control: the finite run's certificate is not a certificate at infinity
#guard match finite Ce1 with | some (B, c) => !checkMaxAt Ce1.atInf B c | none => false

#print axioms Risch.GC.R2.round2_total
#print axioms Risch.GC.R2.round2_total_at
#print axioms Risch.GC.R2.stop_sound'
#print axioms Risch.GC.R2.enlarge_spec'
