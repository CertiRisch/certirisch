import Risch
import Risch.P11b.Exec

/-!
# P11b checklist item 2: degenerate settings and forged witnesses (statements v3)

Each case is machine-checked (`#guard`). Every answer that comes back passes its run-time check
(`ansCheckX`, the sound direction).
- **Degenerate data:** `M = 0` (no right sides), zero right sides, `f = 0`, constant `f`, a special
  pole in `f` (`1/θ`), repeated normal factors (`(θ+1)²`, `(x+1)²`).
- **Outside the call-site shape:** `coreG` with `a = 0` or `H = 0` fails (`none`).
- **Forged oracle witnesses (rule 9b):** at the p.221 question `−1 = s·η + Dz/z` (from
  `Dy + y = 1/θ`), an oracle answering `yes 0 0` (zero witness) or `yes 5 1` (wrong `s`) is caught
  by `yesOkX`, and the stage fails (`none`). The honest oracle passes.
- **Not applicable:** characteristic `p` and the zero derivation. Towers are over `ℚ(x)`, `Dx = 1`,
  by construction (`Tower`, `Lvl`); the base field's zero derivation is the base case of
  `baseParamW` (constants `ℚ`).
-/

open Risch Risch.Exp Risch.Run Risch.P11b

def T0 : Tower 0 := Tower.base
def x : Lvl 0 := Lvl.x 0
def x0 : Frac ℚ := ofL0 x
def Texp : Tower 1 := T0.snoc (.exp x)
def θ : Lvl 1 := Lvl.t 0
def X : Lvl 1 := Lvl.up x

def okB {m : ℕ} (r : Option (Risch.Rde.ParamRdeAns (Frac ℚ) m)) : Bool := r.isSome
def okE {m : ℕ} (r : Option (Risch.Rde.ParamRdeAns (Frac (Lvl 0)) m × List (PLDQ Texp))) : Bool :=
  r.isSome

-- the base level
#guard okB (baseParamW (m := 0) x0 ![])                     -- M = 0
#guard okB (baseParamW (m := 2) x0 ![0, 0])                 -- zero right sides
#guard okB (baseParamW (m := 1) 0 ![1])                     -- f = 0
#guard okB (baseParamW (m := 1) 3 ![x0])                    -- constant f
#guard okB (baseParamW (m := 1) (1 / (x0 + 1) ^ 2) ![1 / (x0 + 1) ^ 3])   -- repeated factor
-- an exp level
def pe (orc : ElemOracleFam) {m : ℕ} (f : Lvl 1) (g : Fin m → Lvl 1) :=
  paramExpX orc T0 x belowBase f g
#guard okE (pe expFam (m := 0) 1 ![])                       -- M = 0
#guard okE (pe expFam (m := 2) 0 ![0, 0])                   -- f = 0, zero right sides
#guard okE (pe expFam (m := 1) 2 ![θ])                      -- constant f
#guard okE (pe expFam (m := 1) (1 / θ) ![1])                -- special pole in f
#guard okE (pe expFam (m := 1) 0 ![1 / (θ + 1) ^ 2])        -- repeated normal factor
#guard okE (pe expFam (m := 1) (1 / (θ + 1)) ![θ])          -- normal pole in f
-- forged witnesses at the p.221 question (`Dy + y = 1/θ`)
def zeroWit : ElemOracleFam := fun _ _ _ => .yes 0 0
def wrongYes : ElemOracleFam := fun _ _ _ => .yes 5 1
#guard okE (pe expFam (m := 1) 1 ![1 / θ])                  -- honest oracle: passes
#guard !okE (pe zeroWit (m := 1) 1 ![1 / θ])                -- zero witness: rejected
#guard !okE (pe wrongYes (m := 1) 1 ![1 / θ])               -- wrong `s`: rejected
-- outside the call-site shape: the core's guards
#guard
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  ((coreG (Q := Unit) .exp (1 : Lvl 0) (fun f _ g => (belowBase f _ g).map fun r => (r.1, []))
    (m := 1) 0 ![1] ⟨0, 0, fun _ => ⟨1, 1, one_ne_zero⟩, 1, 0⟩).isNone)          -- a = 0
#guard
  letI : Differential (Lvl 0) := ⟨T0.D⟩
  ((coreG (Q := Unit) .exp (1 : Lvl 0) (fun f _ g => (belowBase f _ g).map fun r => (r.1, []))
    (m := 1) 0 ![1] ⟨1, 0, fun _ => ⟨1, 1, one_ne_zero⟩, 0, 0⟩).isNone)          -- H = 0
-- P9b at an exp level: `α = 0` is `D1/1`
#guard (match logDeriv3 expFam Texp 0 with | some (.yes z, _) => decide (z ≠ 0) | _ => false)
-- LimitedIntegrate with `f = 0`, and the RDE with `g = 0`, at the exp level
#guard (match (drvs expFam Texp).li 0 θ with | some (.sol _ _, _) => true | _ => false)
#guard (match rdeFromParam (drvs expFam Texp).param 1 0 with | .sol y => decide (y = 0) | _ => false)
