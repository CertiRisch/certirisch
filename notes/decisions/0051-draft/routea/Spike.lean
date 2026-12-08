import Risch.S2b.CompleteOn
import Risch.S2b.RelFree
import Risch.Roots.FQ.Roots

/-!
# Route A spike (scratch; no proofs): `canon` = gcd + checked division + sign + coprimality certificate

Measures, on the values the runs actually read through `rep`:
* how many `rep` calls each run makes, and the sizes of the pairs read;
* the run's time with `repT` (`Quot.unquot`), with `canon` without the certificate, and with it;
* certificate failures (the fast producer not producing a certificate that passes).
-/

set_option autoImplicit false

namespace SpikeA

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b
open Risch.FF.SP

/-! ## The certificate: coprimality of a list, recursive in the variables -/

/-- `unit i`: `L[i] = ±1`. `ints`: all constants, integer gcd 1. `lvl v s sub`: `Σ sᵢ·Lᵢ = r ≠ 0`
with `r` free of `v` and every `Lᵢ` in variables `≤ v`; then any common divisor is free of `v`, so
divides every coefficient in `v`, whose list `sub` certifies. -/
inductive Cert where
  | unit (i : ℕ)
  | ints
  | lvl (v : ℕ) (s : List SP) (sub : Cert)
  deriving Inhabited

def coeffsV (v : ℕ) (L : List SP) : List SP :=
  L.flatMap fun x => if x.lvl == (v : ℤ) then (terms v x).map (·.2) else [x]

def isUnitSP : SP → Bool
  | .c 1 => true
  | .c (-1) => true
  | _ => false

def check : Cert → List SP → Bool
  | .unit i, L => match L[i]? with | some x => isUnitSP x | none => false
  | .ints, L =>
    L.all (fun x => x.lvl < 0) &&
      (L.foldl (fun g x => match x with | .c a => Int.gcd g a | _ => g) 0) == 1
  | .lvl v s sub, L =>
    s.length == L.length && L.all (fun x => x.lvl ≤ (v : ℤ)) &&
      (let r := (List.zipWith mul s L).foldl add (.c 0); !r.isZero && r.lvl < (v : ℤ)) &&
      check sub (coeffsV v L)

/-! ## The untrusted producer: an extended pseudo-remainder sequence with cofactors -/

/-- Pseudo-division in `v`: `(m, q, r)` with `m·a = q·b + r`. -/
def pdiv (v : ℕ) (a b : SP) : SP × SP × SP :=
  let db := deg v b
  let lb := lc v b
  let rec go : ℕ → SP → SP → SP → SP × SP × SP
    | 0, m, q, r => (m, q, r)
    | g + 1, m, q, r =>
      if r.isZero || r.lvl < (v : ℤ) then (m, q, r)
      else
        let dr := deg v r
        if dr < db then (m, q, r)
        else
          let t := monoMul v (dr - db) (lc v r)
          go g (mul lb m) (add (mul lb q) t) (sub (mul lb r) (mul t b))
  go (deg v a + 2) one (.c 0) a

def degPos (v : ℕ) (x : SP) : Bool := !x.isZero && x.lvl == (v : ℤ) && 0 < deg v x

/-- The integer content of a polynomial (gcd of its integer coefficients). -/
partial def icont : SP → ℕ
  | .c a => a.natAbs
  | .p _ ts => ts.foldl (fun g t => Nat.gcd g (icont t.2)) 0

/-- Divide a combination and its cofactors by their common integer content (exact). -/
def shrink (x : SP × List SP) : SP × List SP :=
  let g := x.2.foldl (fun g y => Nat.gcd g (icont y)) (icont x.1)
  if g ≤ 1 then x
  else
    let dv := fun (y : SP) => (divExact fuel y (.c g)).getD y
    (dv x.1, x.2.map dv)

/-- Extended PRS on two combinations: a combination free of `v` (nonzero) if one is reached. -/
def extPair (v : ℕ) : ℕ → (SP × List SP) → (SP × List SP) → (SP × List SP)
  | 0, a, _ => a
  | f + 1, a, b =>
    if b.1.isZero then a
    else if a.1.isZero then b
    else if !degPos v b.1 then b
    else if !degPos v a.1 then a
    else
      let (a, b) := if deg v a.1 < deg v b.1 then (b, a) else (a, b)
      let (m, q, r) := pdiv v a.1 b.1
      let rc := List.zipWith (fun x y => sub (mul m x) (mul q y)) a.2 b.2
      extPair v f b (shrink (r, rc))

def unitVec (n i : ℕ) : List SP := (List.range n).map fun j => if j = i then one else .c 0

def produce : ℕ → List SP → Option Cert
  | 0, _ => none
  | f + 1, L =>
    match L.findIdx? isUnitSP with
    | some i => some (.unit i)
    | none =>
      if L.all (fun x => x.lvl < 0) then some .ints
      else
        let v := (L.foldl (fun (m : ℤ) (x : SP) => max m x.lvl) (-1)).toNat
        let n := L.length
        let acc := (List.range n).foldl (fun acc i =>
            if !acc.1.isZero && acc.1.lvl < (v : ℤ) then acc
            else extPair v 64 acc (L.getD i (.c 0), unitVec n i))
          ((SP.c 0 : SP), unitVec n 0)
        if !acc.1.isZero && acc.1.lvl < (v : ℤ) then do
          let sub ← produce f (coeffsV v L)
          some (.lvl v acc.2 sub)
        else none

/-! ## `canon`'s fast path -/

/-- `(n', d', certificate passed)`: divide by the untrusted gcd (checked), normalize the sign of `d'`,
then produce and check a coprimality certificate for `[n', d']`. -/
def canonFast (n d : SP) (withCert : Bool) : Option (SP × SP × Bool) := do
  let g := gcd fuel n d
  let n' ← divExact fuel n g
  let d' ← divExact fuel d g
  let (n', d') := if lint d' < 0 then (neg n', neg d') else (n', d')
  if !(sub (mul n' d) (mul n d')).isZero then none  -- same class (checked)
  if !withCert then return (n', d', true)
  match produce 32 [n', d'] with
  | some cert => return (n', d', check cert [n', d'])
  | none => return (n', d', false)

partial def size : SP → ℕ
  | .c _ => 1
  | .p _ ts => ts.foldl (fun s t => s + 1 + size t.2) 0

/-! ## Representatives (spike: from `Quot.unquot`, then `canon`) -/

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩

def toPair {k : ℕ} (n d : SP) : Option (FQpair k) := do
  let n ← FQpair.accept (k := k) n
  let d ← FQpair.accept (k := k) d
  FQpair.mkPair n d

unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => repTO x

/-- `repT`, tracing each call with the pair's sizes. -/
unsafe def repCountU {n : ℕ} (x : FQ n) : FQpair n :=
  let p : FQpair n := Quot.unquot x
  dbgTrace s!"REP {n} {size p.n.val} {size p.d.val}" fun _ => p
@[implemented_by repCountU] opaque repCountO {n : ℕ} (x : FQ n) : FQpair n
def repCount : FQRep := fun x => repCountO x

unsafe def repCU (withCert : Bool) {n : ℕ} (x : FQ n) : FQpair n :=
  let p : FQpair n := Quot.unquot x
  match canonFast p.n.val p.d.val withCert with
  | some (n', d', ok) =>
    match toPair (k := n) n' d' with
    | some q => if ok then q else dbgTrace "CERTFAIL" fun _ => q
    | none => dbgTrace "PAIRFAIL" fun _ => p
  | none => dbgTrace "CANONFAIL" fun _ => p
@[implemented_by repCU] opaque repCO (withCert : Bool) {n : ℕ} (x : FQ n) : FQpair n
def repG : FQRep := fun x => repCO false x
def repC : FQRep := fun x => repCO true x

/-- A representative that ignores its argument (the zero pair): answers unchanged under it mean the
run never reads `rep`. -/
def repZ : FQRep := fun _ => FQpair.zero

/-- Every value `canon` would see in a run, for the per-call cost: the pairs read. -/
unsafe def repCollectU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x

/-! ## The runs -/

def kind {K₀ : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] {n : ℕ} {T : TowerK K₀ n}
    {f : LvlK K₀ n} : RischResultK T f → String
  | .integral .. => "integral" | .notElementary => "notElementary" | .unknown => "unknown"
  | .invalidTower _ => "invalidTower"

abbrev E := ExprK (FQ 0)

def runKind (rep : FQRep) (e : E) : String :=
  match runE (towerBuilderFQ 0) rep true e with
  | .viaP _ _ _ r => "viaP " ++ kind r
  | .ranAbs _ _ _ _ _ _ r => "abs " ++ kind r
  | .ranGen _ _ _ _ r => "gen " ++ kind r
  | .ranAbsW .. => "absW" | .ranGenW .. => "genW" | .ranRel .. => "rel"
  | .refused (.builder _) => "refused builder" | .refused (.unchecked _) => "refused unchecked"
  | .refused .notFree => "refused notFree" | .refused .undecided => "refused undecided"

def q (a : ℤ) (b : ℕ := 1) : E := .cst (((a : ℚ) / b : ℚ) : FQ 0)
def X : E := .x
def e0 : E := .exp (q 1)
def ex : E → E := .exp
def lg : E → E := .log
def ee : E := .mul e0 e0

def inputs : List (String × E) :=
  [("i1 e*e^x", .mul e0 (ex X)),
   ("i2 e^(x^2)", ex (.mul X X)),
   ("i3 log(x*e*e)", lg (.mul (.mul X e0) e0)),
   ("i4 e^x/(e^x+e)", .mul (ex X) (.inv (.add (ex X) e0))),
   ("i5 e*e^x/x", .mul (.mul e0 (ex X)) (.inv X)),
   ("C' (S2bP eC)", .mul (.mul (.mul (.mul (ex (.mul (q 2) e0)) (ex (.add X e0)))
      (ex (.add (.add X e0) ee))) (ex (.mul ee (q 1 2)))) (ex e0)),
   ("eC1", .mul (.mul (.mul (.mul (ex (.mul (q 2) e0)) (ex e0)) (ex (.add X e0)))
      (ex (.add (.add X e0) ee))) (ex (.mul ee (q 1 2)))),
   ("eC2", .mul (.mul (.mul (ex (.mul (q 2) e0)) (ex (.add X e0)))
      (ex (.add (.add X e0) ee))) (ex (.mul ee (q 1 2)))),
   ("eC3", .mul (.mul (.mul (ex (.mul (q 2) e0)) (ex (.add X e0)))
      (ex (.add (.add X e0) ee))) (ex e0))]

def timeRun (label : String) (rep : FQRep) (e : E) (reps : ℕ := 3) : IO (String × ℕ) := do
  let mut best := 0
  let mut out := ""
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let s ← IO.lazyPure (fun _ => runKind rep e)
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0) / 1000
    if i == 0 || dt < best then best := dt
    out := s
  IO.println s!"  {label}: {out} ({best} µs, best of {reps})"
  return (out, best)

end SpikeA

/-! ## Driver -/

namespace SpikeA

def countCalls : IO Unit := do
  for (l, e) in inputs do
    IO.eprintln s!"BEGIN {l}"
    let s ← IO.lazyPure (fun _ => runKind repCount e)
    IO.eprintln s!"END {l} {s}"
    IO.eprintln s!"ZERO {l} {runKind repZ e}"

def timings : IO Unit := do
  for (l, e) in inputs do
    IO.println l
    let (a, _) ← timeRun "repT        " repT e
    let (b, _) ← timeRun "canon (gcd) " repG e
    IO.eprintln s!"BEGINC {l}"
    let (c, _) ← timeRun "canon + cert" repC e
    IO.eprintln s!"ENDC {l}"
    IO.println s!"  same answers: {a == b && b == c}"

end SpikeA



/-! ## Direct reads: the tests that call `rep` (Test/S2bR.lean, Test/Adr59FQ.lean) -/

namespace SpikeA
open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b
open CompPoly Risch.Roots

def c0 : FQ 1 := FQ.fvar 1 0
def c1 : FQ 1 := FQ.fvar 1 1
def xL : LvlK (FQ 1) 0 := LvlK.x 0
def cst0 (c : FQ 1) : LvlK (FQ 1) 0 := LvlK.cst 0 c
def Tok : TowerK (FQ 1) 1 := TowerK.base.snoc (.exp (cst0 c1 * xL))
def TbadE2 : TowerK (FQ 1) 2 := Tok.snoc (.exp (LvlK.up (cst0 c0) * LvlK.t 0))
def s0 : FQ 2 := FQ.fvar 2 1
def s1 : FQ 2 := FQ.fvar 2 2
def σ2 : List (FQ 2) := [s0, s1]
def Lg2 : List (LedgerE (FQ 2)) := [.expK 0 (s1 / 2), .logK 1 1 4 false]
def honest : RelCert := ⟨0, 2, [0, 1]⟩
abbrev F0 := FQ 0
def d0 : F0 := FQ.fvar 0 0
def Z0 : Poly F0 := CPolynomial.X
def C0 (a : F0) : Poly F0 := CPolynomial.C a
def direct : List (String × (FQRep → String)) :=
  [("freeOfVar c1", fun r => toString (freeOfVar r 0 c1)),
   ("freeOfVar c1^2+1/c1", fun r => toString (freeOfVar r 0 (c1 ^ 2 + 1 / c1))),
   ("freeOfVar c0", fun r => toString (freeOfVar r 0 c0)),
   ("freeOfVar c0*c1", fun r => toString (freeOfVar r 0 (c0 * c1))),
   ("freeOfVar c0-c0+c1", fun r => toString (freeOfVar r 0 (c0 - c0 + c1))),
   ("towerFreeOfVar Tok", fun r => toString (towerFreeOfVar r 0 Tok)),
   ("towerFreeOfVar TbadE2", fun r => toString (towerFreeOfVar r 0 TbadE2)),
   ("RelCert honest", fun r => toString (RelCert.check r (symVar 0 honest.j) σ2 Lg2 honest)),
   ("RelCert [0,0]", fun r => toString (RelCert.check r (symVar 0 0) σ2 Lg2 ⟨0, 2, [0, 0]⟩)),
   ("roots two", fun r => toString ((rootFinderFQ r).roots ((Z0 - C0 d0) * (Z0 - C0 (1 / (d0 + 1))))).length),
   ("roots distractor", fun r => toString ((rootFinderFQ r).roots ((Z0 * Z0 - C0 (d0 + 2)) * (Z0 - C0 (d0 * d0)))).length),
   ("roots gO", fun r => toString ((rootFinderFQ r).roots
      ((Z0 - C0 (d0 + 1)) * (Z0 + C0 (3 * d0)) * (Z0 + 2))).length),
   ("roots reparam 1/d0", fun r => toString ((rootFinderFQ r).roots
      ((Z0 - C0 (1 / d0)) * (Z0 - C0 (1 / (1 / d0 + 1))))).length)]

def timeD (label : String) (rep : FQRep) (f : FQRep → String) (reps : ℕ := 20) : IO String := do
  let mut best := 0
  let mut out := ""
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let s ← IO.lazyPure (fun _ => f rep)
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0) / 1000
    if i == 0 || dt < best then best := dt
    out := s
  IO.println s!"  {label}: {out} ({best} µs, best of {reps})"
  return out

def directRun : IO Unit := do
  for (l, f) in direct do
    IO.println l
    IO.eprintln s!"BEGIN {l}"
    let s ← IO.lazyPure (fun _ => f repCount)
    IO.eprintln s!"END {l} {s}"
    IO.eprintln s!"ZERO {l} {f repZ}"
    let a ← timeD "repT        " repT f
    let b ← timeD "canon (gcd) " repG f
    IO.eprintln s!"BEGINC {l}"
    let c ← timeD "canon + cert" repC f
    IO.eprintln s!"ENDC {l}"
    IO.println s!"  same answers: {a == b && b == c}"

end SpikeA


namespace SpikeA
def inputs2 : List (String × E) :=
  [("r1 x/(x^2-e^2)... 1/(x^2-e^2)", .inv (.add (.mul X X) (.mul (q (-1)) ee))),
   ("r2 1/(x^2-e)", .inv (.add (.mul X X) (.mul (q (-1)) e0))),
   ("r3 1/(x-e)", .inv (.add X (.mul (q (-1)) e0))),
   ("r4 log2*e^x", .mul (lg (q 2)) (ex X)),
   ("r5 e^(x*log2)", ex (.mul X (lg (q 2)))),
   ("r6 e^(x*log2)*e^(x*log3)", .mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 3))))),
   ("r7 e^(x*log(1+e))", ex (.mul X (lg (.add (q 1) e0)))),
   ("r8 e^x/(e^(2x)-e^2)", .mul (ex X) (.inv (.add (ex (.mul (q 2) X)) (.mul (q (-1)) ee)))),
   ("r9 log(x+e)", lg (.add X e0)),
   ("r10 e^(x*log2)*e^(x*log4)", .mul (ex (.mul X (lg (q 2)))) (ex (.mul X (lg (q 4)))))]

def countCalls2 : IO Unit := do
  for (l, e) in inputs2 do
    IO.eprintln s!"BEGIN {l}"
    let s ← IO.lazyPure (fun _ => runKind repCount e)
    IO.eprintln s!"END {l} {s}"
    IO.eprintln s!"ZERO {l} {runKind repZ e}"
    IO.eprintln s!"CANON {l} {runKind repC e}"
end SpikeA

#eval SpikeA.countCalls2
