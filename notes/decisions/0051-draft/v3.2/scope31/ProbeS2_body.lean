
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
def Es2 : E := .exp (.mul (q (1/2)) L2)
def consts : List (String × E) := [("log2", L2), ("log4", L4), ("log1", L1), ("log(-1)", Lm1),
  ("logc0", Lc), ("log(2c0)", L2c), ("log(c0+1)", Lc1), ("e^1", E1), ("e^(1/2)", Eh), ("e^0", E0),
  ("e^c0", Ec), ("e^(c0/2)", Ech), ("e^(log2/2)", Es2)]
def x2 : E := .mul X X
def xts : List (String × E) := [("x", X), ("1/x", .inv X), ("logx", .log X), ("log(x^2)", .log x2),
  ("log(x^2+x)", .log (.add x2 X)), ("e^x", .exp X), ("e^(x^2)", .exp x2),
  ("e^(x/2)", .exp (.mul (q (1/2)) X)), ("e^(x+c0)", .exp (.add X c0)),
  ("e^(x+log2)", .exp (.add X L2)), ("e^(log(x^2)/2)", .exp (.mul (q (1/2)) (.log x2))),
  ("e^(log(x^3)/3)", .exp (.mul (q (1/3)) (.log (.mul x2 X)))), ("e^(x)log(x)", .mul (.exp X) (.log X)),
  ("e^(x+c0/2)", .exp (.add X (.mul (q (1/2)) c0)))]
def fam1 : List (String × E) := consts.flatMap fun (n, a) => xts.flatMap fun (m, t) =>
  [(s!"{n}*{m}", .mul a t), (s!"{n}+{m}", .add a t)]
def fam2 : List (String × E) := (consts.zipIdx.flatMap fun ((n, a), i) => consts.zipIdx.filterMap
  fun ((m, b), j) => if i < j then some (s!"{n}*{m}*e^(x^2)", .mul (.mul a b) (.exp x2)) else none)
def fam3 : List (String × E) := (xts.zipIdx.flatMap fun ((n, a), i) => xts.zipIdx.filterMap
  fun ((m, b), j) => if i < j then some (s!"{n}+{m}", .add a b) else none)
def s3 : E := .exp (.mul (q (1/2)) (lg 3))
def sp : List (String × E) := [
  ("e14", .mul (.exp (.mul (q (1/4)) L2)) (.exp x2)), ("e16", .mul (.exp (.mul (q (1/6)) L2)) (.exp x2)),
  ("e6", .mul (.add (.mul (.mul Es2 Es2) (.mul s3 s3)) (.neg (q 6))) (.exp x2)),
  ("e23", .mul (.mul Es2 s3) (.exp x2)),
  ("eD", .mul (.mul (.exp (.add L2 c0)) Ech) (.exp x2)),
  ("eC", .mul (.exp (.mul (.add (.mul Es2 Es2) (.neg (q 2))) X)) (.inv X)),
  ("eZ", eZ), ("eS", eS), ("e4", e4),
  ("CE2", .add X (.exp (.mul (q (1/2)) (.log x2)))),
  ("kd27-analog", .add (.add (.exp (.add (.log (.mul E1 x2)) c0)) Ech) (.exp (.mul (q (1/2)) (.log (.mul E1 x2))))),
  ("x*log2", .mul X L2), ("(log2*log3+x)*x", .mul (.add (.mul L2 (lg 3)) X) X), ("log2/x", .mul L2 (.inv X)),
  ("1/(log2*logx)", .inv (.mul L2 (.log X))),
  ("log2*log4*x", .mul (.mul L2 L4) X), ("log2+log4/x", .add L2 (.mul L4 (.inv X))),
  ("logc0*log(c0^2)/x", .mul (.mul Lc (.log (.mul c0 c0))) (.inv X)),
  ("e^c0*e^(2c0)*e^(x^2)", .mul (.mul Ec (.exp (.mul (q 2) c0))) (.exp x2)),
  ("e^(x+1)+e^(x+1/2)", .add (.exp (.add X (q 1))) (.exp (.add X (q (1/2))))),
  ("e^(x+c0)*e^(c0/2)", .mul (.exp (.add X c0)) Ech),
  ("log(e^1*x)", .log (.mul E1 X)), ("log(e^c0*x)+e^(c0/2)", .add (.log (.mul Ec X)) Ech),
  ("log(e^(c0/2)*x)*e^c0", .mul (.log (.mul Ech X)) Ec),
  ("e^(log4/2)*e^(x^2)", .mul (.exp (.mul (q (1/2)) L4)) (.exp x2)),
  ("(e^(log4/2)-2)*e^(x^2)", .mul (.add (.exp (.mul (q (1/2)) L4)) (.neg (q 2))) (.exp x2)),
  ("log(-2)*x", .mul (lg (-2)) X), ("e^(log(-2)/2)*e^(x^2)", .mul (.exp (.mul (q (1/2)) (lg (-2)))) (.exp x2)),
  ("e^(logc0/2)*e^(x^2)", .mul (.exp (.mul (q (1/2)) Lc)) (.exp x2)),
  ("e^(log(c0-1)/2)*e^(x^2)", .mul (.exp (.mul (q (1/2)) (.log (.add c0 (q (-1)))))) (.exp x2)),
  ("log(1+e^(log2/2))*x", .mul (.log (.add (q 1) Es2)) X),
  ("log(x^2)*e^c0", .mul (.log x2) Ec), ("log(x^2)+e^(x+c0/2)+e^c0", .add (.add (.log x2) (.exp (.add X (.mul (q (1/2)) c0)))) Ec)]

def outF : System.FilePath := "/home/claude/scratch/adr51/v3/t/scope31/probe2.txt"
def runL (l : List (String × E)) : IO Unit := do
  for (n, e) in l do
    let h ← IO.FS.Handle.mk outF .append
    h.putStrLn s!"START {n}"; h.flush
    h.putStrLn s!"{n} :: {info e}"; h.flush

def sp2 : List (String × E) := [
  ("log2*log3*log6*x", .mul (.mul (.mul L2 (lg 3)) (lg 6)) X),
  ("log2+log3+log6/x", .add (.add L2 (lg 3)) (.mul (lg 6) (.inv X))),
  ("logc0*log(c0+1)*log(c0^2+c0)*x", .mul (.mul (.mul Lc Lc1) (.log (.add (.mul c0 c0) c0))) X),
  ("log1*x", .mul L1 X), ("log(-1)*x", .mul Lm1 X), ("e^0*x", .mul E0 X),
  ("log(e^(c0/2)*x^2)+e^(c0/3)*e^x", .add (.log (.mul Ech x2)) (.mul (.exp (.mul (q (1/3)) c0)) (.exp X))),
  ("log(e^(1/2)*x^2)*e^(x+1/3)", .mul (.log (.mul Eh x2)) (.exp (.add X (q (1/3))))),
  ("log(e^c0*x^2)+e^(c0/2)+e^(x+c0/3)", .add (.add (.log (.mul Ec x2)) Ech) (.exp (.add X (.mul (q (1/3)) c0)))),
  ("e^(x+c0)+e^(c0/2)+log(e^(c0/3)*x)", .add (.add (.exp (.add X c0)) Ech) (.log (.mul (.exp (.mul (q (1/3)) c0)) X))),
  ("log(x^2*e^1)+e^(1/2)", .add (.log (.mul x2 E1)) Eh),
  ("e^(x^2+1/2)*e^(1/3)*log(x)", .mul (.mul (.exp (.add x2 (q (1/2)))) (.exp (q (1/3)))) (.log X)),
  ("e^(c0)*e^(c0/2)*e^(c0/3)*e^x", .mul (.mul (.mul Ec Ech) (.exp (.mul (q (1/3)) c0))) (.exp X)),
  ("log(2x)*e^(1/2)", .mul (.log (.mul (q 2) X)) Eh),
  ("log(c0*x)+log(2*c0)/x", .add (.log (.mul c0 X)) (.mul L2c (.inv X))),
  ("log(x)*log(2)*e^(c0)*e^(x)", .mul (.mul (.mul (.log X) L2) Ec) (.exp X))]
#eval runL sp2
end Risch.S2b.ScopeProbe
