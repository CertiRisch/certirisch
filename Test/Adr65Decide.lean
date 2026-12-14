import Risch.GC.R2Decide
import Risch.GC.R2Refuse

/-! ADR 0065 C1, Steps 3–4 (§11.3, §11.5): `absIrrDecide` (untrusted) on accepts and refusals; its certificates
are checked by `checkMax`, `checkMaxAt` (at infinity) and `checkConstants`. Negative controls for
`checkConstants`. Slow curves are avoided (known-debt 44). -/

open Risch.GC Risch.GC.R2 CompPoly

def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩
def Ce1 : Curve := ⟨3, [ofList [(-1 : ℚ), 0, 0, 0, 0, 0, 0, -1], ofList [(0 : ℚ), 1], 0]⟩
def Ctri : Curve := ⟨3, [ofList [(0 : ℚ), 0, 0, 0, -6, 1, 10, 0, -4, -1], 0, 0]⟩
-- (y − x)²(y + 1)
def Cdbl : Curve := ⟨3, [ofList [(0 : ℚ), 0, 1], ofList [(0 : ℚ), -2, 1], ofList [(1 : ℚ), -2]]⟩
-- y² − 2x², y³ − 2, (y² − x)(y − 1)
def C2x2 : Curve := ⟨2, [ofList [(0 : ℚ), 0, -2], 0]⟩
def Cy32 : Curve := ⟨3, [ofList [(-2 : ℚ)], 0, 0]⟩
def Cred : Curve := ⟨3, [ofList [(0 : ℚ), 1], ofList [(0 : ℚ), -1], ofList [(-1 : ℚ)]]⟩

/-- An accept whose certificates check, with `w₀ = 1`, `δ₀ = 0`, `δᵢ ≥ 1`, and the expected `δ`. -/
def acceptOk (C : Curve) (δ : List ℤ) : Bool :=
  match absIrrDecide C with
  | .accept B mc Bi mci δ' => checkMax C B mc && checkMaxAt C.atInf Bi mci && δ' == δ &&
      B.num.getD 0 [] == [1, 0, 0].take C.n && lget B.den 0 == 1
  | _ => false

def refuseOk (C : Curve) : Bool :=
  match absIrrDecide C with
  | .constants c m => checkConstants C c m
  | _ => false

#guard acceptOk Ccusp [0, 1]
#guard acceptOk Ce1 [0, 3, 5]
#guard acceptOk Ctri [0, 3, 2]
#guard match absIrrDecide Cdbl with | .notSquarefree => true | _ => false
#guard refuseOk C2x2
#guard refuseOk Cy32
#guard refuseOk Cred
-- an accepted curve is not refused (honest control), and `hdim` agrees
#guard !refuseOk Ccusp
#guard (hdim Ce1).map (·.1) == some 1
#guard (hdim C2x2).map (·.1) == some 2

/-! `checkConstants`: honest certificates and negative controls (`c = (u₀, …, u_{n−1}, d)`). -/
def X : PQ := ofList [(0 : ℚ), 1]
def T : PQ := ofList [(0 : ℚ), 1]
-- y² − 2x²: c = y/x, m = T² − 2
#guard checkConstants C2x2 [0, 1, X] (T ^ 2 - 2)
#guard !checkConstants C2x2 [3, 0, 1] (T - 3)            -- c = 3 ∈ ℚ
#guard !checkConstants C2x2 [0, 1, X] 0                   -- m = 0
#guard !checkConstants C2x2 [0, 1, X] (T ^ 2 - 3)         -- m(c) ≠ 0
#guard !checkConstants C2x2 [0, 1, 0] (T ^ 2 - 2)         -- d = 0
#guard !checkConstants C2x2 [0, 1] (T ^ 2 - 2)            -- wrong length
#guard !checkConstants C2x2 [X, 0, X] (T - 1)             -- c = x/x = 1 ∈ ℚ (non-reduced encoding)
-- y³ − 2: c = y, m = T³ − 2; on y² − x (absolutely irreducible) no constant certificate: c = y, m = T² − x is not in ℚ[T]
#guard checkConstants Cy32 [0, 1, 0, 1] (T ^ 3 - 2)
#guard !checkConstants Cy32 [0, 1, 0, 1] (T ^ 2 - 2)
