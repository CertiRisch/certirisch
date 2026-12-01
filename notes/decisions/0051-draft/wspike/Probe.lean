import Risch.TB.Interface

/-! ADR 0051 W spike (scratch): which exit does ADR 0055's run take on `sfIn` inputs whose
symbols survive into the top? -/

namespace WSpike
open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

abbrev K0 := FQ 0
abbrev E := ExprK K0
def X : E := .x
def q (r : ℚ) : E := .cst (r : K0)
def c0 : E := .cst (FQ.fvar 0 0)

def kindC {e₀ : E} {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
    {R : RunC K0 K} : ResultC e₀ R → String
  | .viaP r => match r with
    | .ran _ _ _ _ r => match r with
      | .integral .. => "viaP integral" | .notElementary => "viaP notElementary"
      | .unknown => "viaP unknown" | .invalidTower _ => "viaP invalidTower"
    | .refused m => s!"viaP refused ({m})"
  | .ranAbs _ _ _ _ _ _ r => match r with
    | .integral .. => "abs integral" | .notElementary => "abs notElementary" | _ => "abs other"
  | .ranGen _ _ _ _ r => match r with
    | .integral .. => "gen integral" | .notElementary => "gen notElementary" | _ => "gen other"
  | .withW .. => "withW"
  | .notFree .. => "notFree"
  | .toS2b .. => "toS2b"
  | .refused _ => "refused"
  | .unchecked m => s!"unchecked {m}"

def run (e : E) : String :=
  let cf := cfFQ repT 0 (nEL e)
  let R : RunC K0 (FQ (0 + nEL e)) := ⟨cf⟩
  let k := kindC (integrateC R e)
  let info := match buildFQ repT 0 e with
    | .error _ => "build refused"
    | .ok c => match repOfC cf.ι cf.J cf.σ (e.mapC cf.ι) c with
      | .error m => s!"rejected {m}"
      | .ok o =>
        let ents := toString o.ledger.length
        s!"descent={o.descent.isSome} hasW={c.hasW} free={ledgerFreeB cf o.ledger} ledger entries={ents}"
  s!"{k} | sfIn={sfIn e} | {info}"

def s2 : E := .exp (.mul (q (1/2)) (.log (q 2)))      -- e^{½ log 2} = √2
def l2 : E := .log (q 2)
def l3 : E := .log (q 3)
def l4 : E := .log (q 4)
def ex2 : E := .exp (.mul X X)

#eval run (.add X s2)                                   -- V6: x + √2
#eval run (.mul (.add (.mul s2 s2) (q (-2))) ex2)       -- (√2² − 2)·e^{x²} = 0
#eval run (.mul s2 ex2)                                 -- √2·e^{x²}
#eval run (.mul X l2)                                   -- x·log 2
#eval run (.mul l2 ex2)                                 -- log 2·e^{x²}
#eval run (.mul (.add l4 (.neg (.mul (q 2) l2))) ex2)   -- (log 4 − 2 log 2)·e^{x²} = 0
#eval run (.mul (.add (.mul l2 l3) X) X)                -- (log 2 log 3 + x)·x
#eval run (.mul (.exp (.mul (q 2) l2)) ex2)              -- e^{2 log 2}·e^{x²} = 4 e^{x²}
#eval run (.mul (.exp c0) ex2)                           -- e^{c₀}·e^{x²}
#eval run (.add (.exp (.add X c0)) (.exp X))            -- e^{x + c₀} + eˣ
end WSpike
