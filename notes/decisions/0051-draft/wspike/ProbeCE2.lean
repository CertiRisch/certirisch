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

def CE2 : E := .exp (.mul (q (1/2)) (.log (.zpow X 2)))
def entInfo (e : E) : List String :=
  let cf := cfFQ repT 0 (nEL e)
  match buildFQ repT 0 e with
  | .error _ => ["refused"]
  | .ok c => match repOfC cf.ι cf.J cf.σ (e.mapC cf.ι) c with
    | .error m => [m]
    | .ok o => o.ledger.map fun ent => match ent with
      | LedgerE.logK i cc b ab =>
        s!"logK σ{i} c={(cf.ops.back cc).isSome} b∈K0={(cf.ops.back b).isSome} ab={ab} b=1?{decide (b = 1)} b=-1?{decide (b = -1)} b=2?{decide (b = 2)} c=1?{decide (cc = 1)} c=2?{decide (cc = 2)} c=-1?{decide (cc = -1)}"
      | LedgerE.expK i a => s!"expK σ{i} a∈K0={(cf.ops.back a).isSome} a=0?{decide (a = 0)}"
#eval entInfo CE2
end WSpike
