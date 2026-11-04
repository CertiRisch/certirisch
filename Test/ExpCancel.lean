import Risch

/-!
# P11a: PolyRischDECancelExp, executable (`Risch/Exp/Cancel.lean`)

On `k = ℚ` with `D = 0` and `η₀ = 1` (`Dθ = θ`), where the honest level-below RDE is `βs = γ`
(`rdeQ`). The model versions of these cases are machine-checked in the P11 draft's `StageTests`
(ADR P11.10); `cancelExpStageX_agree` ties the two.
* **Honest controls:** the "no" branch finds `q = 2θ` for `Dq + q/2 = 3θ`; the yes branch accepts
  `q = (3/2)θ` for `Dq + q = 3θ`.
* **Bound:** `n = 0` gives **no**; on `undecided` the "no" branch is used (H-2): its solution is
  returned, its "no" becomes `undecided [ask b]`.
* **Forgeries (rule 9b):** a lying level-below RDE, a wrong `m`, `z = 0` and a wrong integration
  answer are all **rejected**.
-/

namespace Risch.Test.ExpCancel

open Risch Risch.Exp CompPoly

local instance : Differential ℚ := ⟨0⟩

/-- The honest level-below RDE over `(ℚ, 0)`: `βs = γ`. -/
def rdeQ (β γ : ℚ) : Ans3 ℚ Unit :=
  if β = 0 then (if γ = 0 then .some 0 else .none) else .some (γ / β)

def P (l : List ℚ) : Poly ℚ := (l.zipIdx.map fun (c, i) => CPolynomial.C c * CPolynomial.X ^ i).sum

def isSol (o : SolOutU (Poly ℚ) Unit) (q : Poly ℚ) : Bool :=
  match o with | .sol q' => decide (q' = q) | _ => false

-- honest "no" branch: `Dq + q/2 = 3θ` ⇒ `q = 2θ`
#guard isSol (cancelExpStageX (fun _ => ()) 1 (1 / 2) .no .none rdeQ (P [0, 3]) 1) (P [0, 2])
-- bound `0`: no
#guard match cancelExpStageX (fun _ => ()) 1 (1 / 2) .no .none rdeQ (P [0, 3]) 0 with
  | .no => true | _ => false
-- H-2: `undecided` runs the "no" branch
#guard isSol (cancelExpStageX (fun _ => ()) 1 (1 / 2) .undecided .none rdeQ (P [0, 3]) 1) (P [0, 2])
#guard match cancelExpStageX (fun _ => ()) 1 (1 / 2) .undecided .none rdeQ (P [0, 3]) 0 with
  | .undecided [()] => true | _ => false
-- forged level-below RDE (always `5`): reject
#guard match cancelExpStageX (fun _ => ()) 1 (1 / 2) .no .none (fun _ _ => .some 5) (P [0, 3]) 1 with
  | .reject => true | _ => false
-- honest yes branch (`b = 1 = 1·η₀`, `z = 1`): `q = (3/2)θ` accepted
#guard isSol (cancelExpStageX (fun _ => ()) 1 1 (.yes 1 1) (.some (P [0, 3 / 2])) rdeQ (P [0, 3]) 1)
  (P [0, 3 / 2])
-- forgeries in the yes branch: wrong `m`, `z = 0`, wrong `q`
#guard match cancelExpStageX (fun _ => ()) 1 1 (.yes 5 1) (.some 0) rdeQ (P [0, 3]) 1 with
  | .reject => true | _ => false
#guard match cancelExpStageX (fun _ => ()) 1 1 (.yes 1 0) (.some 0) rdeQ (P [0, 3]) 1 with
  | .reject => true | _ => false
#guard match cancelExpStageX (fun _ => ()) 1 1 (.yes 1 1) (.some (P [0, 7])) rdeQ (P [0, 3]) 1 with
  | .reject => true | _ => false

end Risch.Test.ExpCancel

namespace Risch.Test.ExpCancel2
open Risch Risch.Exp CompPoly
local instance : Differential ℚ := ⟨0⟩
def rdeQ (β γ : ℚ) : Ans3 ℚ Unit :=
  if β = 0 then (if γ = 0 then .some 0 else .none) else .some (γ / β)
def derivQ (γ : ℚ) : Ans3 ℚ Unit := if γ = 0 then .some 0 else .none
def P (l : List ℚ) : Poly ℚ := (l.zipIdx.map fun (c, i) => CPolynomial.C c * CPolynomial.X ^ i).sum
def isSome' (o : Ans3 (Poly ℚ) Unit) (q : Poly ℚ) : Bool :=
  match o with | .some q' => decide (q' = q) | _ => false
-- `intExpX`, `m = 1`: `q = (3/2)θ`; `m = −1`, `c = 3θ`: no (`3 = Dv` fails); `c = 3`: `q = −3`
#guard isSome' (intExpX 1 1 1 1 rdeQ derivQ (P [0, 3]) 1) (P [0, 3 / 2])
#guard match intExpX 1 (-1) (-1) 1 rdeQ derivQ (P [0, 3]) 1 with | .none => true | _ => false
#guard isSome' (intExpX 1 (-1) (-1) 1 rdeQ derivQ (P [3]) 0) (P [-3])
-- `cancelExpZeroX`: `Dq = 3θ` ⇒ `3θ`; `Dq = 3θ + 2` ⇒ no; bound `0` ⇒ no; lying `deriv` ⇒ reject
#guard match cancelExpZeroX 1 rdeQ derivQ (P [0, 3]) 1 with
  | .sol q => decide (q = P [0, 3]) | _ => false
#guard match cancelExpZeroX 1 rdeQ derivQ (P [2, 3]) 1 with | .no => true | _ => false
#guard match cancelExpZeroX 1 rdeQ derivQ (P [0, 3]) 0 with | .no => true | _ => false
#guard match cancelExpZeroX 1 rdeQ (fun _ => .some 5) (P [2, 3]) 1 with | .reject => true | _ => false
end Risch.Test.ExpCancel2
