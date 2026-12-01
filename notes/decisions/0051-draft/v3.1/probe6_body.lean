
/-! # v3 scope probe: which inputs give a witness certificate or a non-free ledger without a descent -/
namespace Risch.S2b.ScopeProbe
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b.TestsD

def isLog : E → Bool | .log _ => true | _ => false
def isExp : E → Bool | .exp _ => true | _ => false
def xFree (e : E) : Bool := !(e.subterms.contains .x)
/-- candidate A: no exp's argument contains a log -/
def pA (e : E) : Bool := e.subterms.all fun s => match s with
  | .exp a => !(a.subterms.any isLog) | _ => true
/-- candidate B: A, and no x-free log -/
def pB (e : E) : Bool := pA e && e.subterms.all fun s => !(isLog s && xFree s)

def rk : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog" | .outOfScope m => s!"outOfScope {m}"
  | .internal m => s!"internal {m}"
def ledS (cf : BCfg K0 (FQ (0 + J))) {J : ℕ} (L : List (LedgerE (FQ (0 + J)))) : String :=
  toString (L.map fun e => match e with
    | .logK i _ b ab => s!"log{i}(b={spanToRat b},abs={ab})"
    | .expK i a => s!"exp{i}")
def info (e : E) : String :=
  let vp := match buildS e with
    | some c => match repOfS e c with | .ok _ => true | .error _ => false
    | none => false
  let cf := cfFQ repT 0 (nEL e)
  let b := match (towerBuilderFQ 0).build repT e with
    | .error w => s!"refused:{rk w}"
    | .ok c => match repOfC cf.ι (nEL e) cf.σ (e.mapC cf.ι) c with
      | .error m => s!"unchecked:{m}"
      | .ok o => s!"W={c.hasW} desc={o.descent.isSome} free={ledgerFreeB cf o.ledger} L={ledS cf o.ledger}"
  s!"sfIn={sfIn e} pA={pA e} pB={pB e} viaP={vp} {b}"

def c0 : E := .cst (FQ.fvar 0 0)
def lg (r : ℚ) : E := .log (q r)
def L2 := lg 2
def L4 := lg 4
def L1 := lg 1
def Lm1 := lg (-1)
def Lc : E := .log c0
def L2c : E := .log (.mul (q 2) c0)
def Lc1 : E := .log (.add c0 (q 1))
def E1 : E := .exp (q 1)
def Eh : E := .exp (q (1/2))
def E0 : E := .exp (q 0)
def Ec : E := .exp c0
def Ech : E := .exp (.mul (q (1/2)) c0)
def x2 : E := .mul X X
def gpk (e : E) : String := s!"{info e} || runNone={TestsD.runP ptNone e} runFuel={TestsD.runP (ptFuel 64) e}"
def lc (a b : ℚ) : E := .log (.add (.mul (q a) c0) (q b))   -- log(a·c₀ + b)
def c0p1sq : E := .log (.mul (.add c0 (q 1)) (.add c0 (q 1)))
def l6 : List (String × E) := [
  ("log2*log(c0+1)*log(2c0+2)*e^(x^2)", .mul (.mul (.mul L2 Lc1) (lc 2 2)) (.exp x2)),
  ("log(c0+1)*log((c0+1)^2)*e^(x^2)", .mul (.mul Lc1 c0p1sq) (.exp x2)),
  ("logc0*log(c0+1)*log(c0^2+c0)*e^(x^2)", .mul (.mul (.mul Lc Lc1) (.log (.add (.mul c0 c0) c0))) (.exp x2)),
  ("log2*log(c0+1)*log(2c0+2)*x", .mul (.mul (.mul L2 Lc1) (lc 2 2)) X),
  ("log(2c0+2)+log2*x+log(c0+1)*x^2", .add (.add (lc 2 2) (.mul L2 X)) (.mul Lc1 x2)),
  ("log3*log(c0+1)*log(3c0+3)/x", .mul (.mul (.mul (lg 3) Lc1) (lc 3 3)) (.inv X)),
  ("log2*log(c0+1)*e^(x^2)", .mul (.mul L2 Lc1) (.exp x2))]
#eval l6.map fun (n, e) => s!"{n} :: {gpk e}"
end Risch.S2b.ScopeProbe
