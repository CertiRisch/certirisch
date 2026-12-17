import Risch.GC.R2Accept
import Risch.GC.R2Decide
import Risch.GC.C5c.Genus0


/-! ADR 0065 CG tests (§20.1, §20.6): the genus of §13.4's test curves from C1's producer, checked by `checkAccept`;
a forged genus-0 `δ` is rejected (the trivial-witness probe); CG-3 on a concrete `δ`. -/
open Risch.GC Risch.GC.R2 Risch.GC.AC CompPoly

-- F = yⁿ + Σ lowᵢ yⁱ
def Cconic1 : Curve := ⟨2, [ofList [(-1 : ℚ), 0, -1], 0]⟩   -- y² = x² + 1 (ℚ-points)
def Cconic0 : Curve := ⟨2, [ofList [(1 : ℚ), 0, 1], 0]⟩     -- y² = −x² − 1 (no real points)
def Cnode : Curve := ⟨2, [ofList [(0 : ℚ), 0, -1, -1], 0]⟩   -- y² = x³ + x² (nodal cubic)
def Ccusp : Curve := ⟨2, [ofList [(0 : ℚ), 0, 0, -1], 0]⟩    -- y² = x³ (cuspidal cubic)
def Cell : Curve := ⟨2, [ofList [(-1 : ℚ), 0, 0, -1], 0]⟩    -- y² = x³ + 1 (genus 1, control)

def genusOf (C : Curve) : Option ℕ := match absIrrDecide C with
  | .accept B mc Bi mci δ => if checkAccept C B mc Bi mci δ then some (Risch.GC.C5c.genusC δ) else none
  | _ => none

/-- A forged `δ` claiming genus 0 (every `δᵢ := 1`, `i ≥ 1`). -/
def forged0 (C : Curve) : Bool := match absIrrDecide C with
  | .accept B mc Bi mci δ => checkAccept C B mc Bi mci (δ.mapIdx fun i d => if i = 0 then d else 1)
  | _ => true

#guard genusOf Cconic1 == some 0
#guard genusOf Cconic0 == some 0
#guard genusOf Cnode == some 0
#guard genusOf Ccusp == some 0
#guard genusOf Cell == some 1
#guard !forged0 Cell

-- CG-3 at `δ = [0, 1]` (a conic's `δ`): the Taylor matrix at `g = 0` is empty, and the empty left inverse passes.
example (mc : MaxCert ℚ) (xA : ℚ) (a : List ℚ) : Risch.GC.C5b.taylorC 2 mc xA a [0, 1] (Risch.GC.C5c.genusC [0, 1]) = [] :=
  Risch.GC.C5c.taylorC_genus0 2 mc xA a [0, 1] rfl rfl
example (R : Risch.GC.K.DegOnePrime ℚ) : Risch.GC.K.leftInvPK R [] [] 0 = true := Risch.GC.C5c.leftInvPK_nil R
