import Risch.GC.R2Prod

/-! ADR 0065 C1: the Round-2 producer (`Risch/GC/R2Prod.lean`, untrusted) on test curves; its certificates are
checked by the real `checkMax` / `checkMaxAt`. Slow curves (the cuspidal and `n = 5` quartics/quintics of
§10.9a.1: ~29 s and > 15 min interpreted) are timed in the ADR, not here. -/

open Risch.GC Risch.GC.R2 CompPoly

def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def Ctri : Curve := ⟨3, [ofList [(0 : ℚ), 0, 0, 0, -6, 1, 10, 0, -4, -1], 0, 0]⟩
def Ce1 : Curve := ⟨3, [ofList [(-1 : ℚ), 0, 0, 0, 0, 0, 0, -1], ofList [(0 : ℚ), 1], 0]⟩
def Chigh : Curve := ⟨4, [ofList [(0 : ℚ), 0, 0, 0, 0, 0, 1, -1], 0, ofList [(0 : ℚ), 0, 0, -2], 0]⟩

def finOk (C : Curve) : Bool := match finite C with
  | some (B, c) => checkMax C B c | none => false
def infOk (C : Curve) : Bool := match round2 C.atInf (ofList [(0 : ℚ), 1]) 40 (powBasis C.n) with
  | some (B, c) => checkMaxAt C.atInf B c | none => false

#guard finOk Ccusp
#guard finOk Ctri
#guard finOk Ce1
#guard finOk Chigh
#guard infOk Ccusp
#guard infOk Ce1
#guard infOk Chigh
-- the power basis of the cusp is not maximal: the producer enlarged it (control)
#guard match finite Ccusp with | some (B, _) => B.den != (powBasis 2 : OrderBasis ℚ).den | none => false
