import Risch

/-!
# ADR 0032 amendment B's tests (Appendix B v2, adapted to the library at the build)

Appendix B of `notes/decisions/0032-amendment-B-eisenstein-base.md` (v2, signed off by the lead
2026-11-21), with the draft's stand-ins replaced by the library: `GCertB` by `GCert` (whose field
`eis` the build added), `checkCurveGB` by `checkCurveG`, and `rischGCB` (the draft's copy of
`rischGC` with the amended check) by `rischGC` itself. The draft's spike copies (`checkCurveNoA`,
`rischGCNoA`, `runNoA`) are dropped. Every guard is otherwise as in Appendix B, the review's
additions (M-1, L-1) included.
-/


/-! Untrusted Lean producers first (stage P's `PHelpers.lean`: `finishP`, `mkRW`, …), then the data
of three curves without a rational place (Rubi 1.1.2.2:1190, 1182, 1.1.3.2:1236) and of 3077's curve
(`spike-baseplace/amendB/prodP.py`, `--no-rational`, with the Eisenstein witness), and the guards. -/

/-! # Stage P: untrusted Lean-side producers (ADR 0045), copied into every generated file.

`qProd5`, `invMod`, `qFin`, `solveLin5`, `mkRW`, `finishG`, `tag5`, `tag5b`, `only5`, `kind6`, `pr0`,
`pr20`, `prF0` are copied from `~/scratch/adr45/Tests.lean` (ADR 0035/0043/0045's test producers).
New here: `invQ` (Gauss–Jordan inverse of a band matrix), `fillL` (the left inverses of an `L(D)`
certificate, from the checker's own band matrices), `mkNil` (`Gᵏ = D₁·Q`), `finishP`, `run6`. -/

namespace StageP

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.GC Risch.GCInt Risch.GCRoute CompPoly

def qProd5 (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let K : ℤ := w.e + w.e * S
  let d0inv : ℚ := ((lget den 0).coeff 0)⁻¹
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget den (k - i)).sum
    q ++ [nred w.μ (pC d0inv * (lget num k - acc))]) []

/-- `a⁻¹ mod μ` by the extended Euclidean algorithm (untrusted; `0` if `a ≡ 0`). -/
def invMod (μ a : PQ) : PQ :=
  let rec go : ℕ → PQ → PQ → PQ → PQ → PQ
    | 0, _, _, _, _ => 0
    | k + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0.natDegree = 0 then nred μ (pC ((r0.coeff 0)⁻¹) * s0) else 0)
      else let q := r0 / r1; go k r1 (r0 - q * r1) s1 (s0 - q * s1)
  go (μ.natDegree + 3) μ (nred μ a) 0 1

def qFin (C : Curve) (B : OrderBasis) (R : BElt) (w : PlaceW) : List PQ :=
  let N := w.ys.length
  let Qd := R.d * denExcept B C.n C.n
  let T := w.e * Qd.natDegree + N + 1
  let num := (w.elemSeries C B T R.c).1
  let den := sevalQ w.μ T Qd (w.xs T)
  let o := sord w.μ T den
  let K : ℤ := (o : ℤ) - w.e
  let dsh := den.drop o
  let d0 := nred w.μ (lget dsh 0)
  let inv : PQ := if d0.natDegree = 0 then pC ((d0.coeff 0)⁻¹) else invMod w.μ d0
  if K < 0 then [] else
  (List.range (K.toNat + 1)).foldl (fun q k =>
    let acc := ((List.range k).map fun i => lget q i * lget dsh (k - i)).sum
    q ++ [nred w.μ (inv * (lget num k - acc))]) []

def solveLin5 (n : ℕ) (c : GCert) : LinW :=
  let cols := linCols n c
  let rhs := linRhs n c
  let deg := (rhs ++ cols.flatten).foldl (fun a p => max a (p.natDegree + 1)) 1
  let rowsIdx := (List.range n).flatMap fun k => (List.range deg).map fun m => (k, m)
  let nr := rowsIdx.length
  let nc := cols.length
  let rows : List (List ℚ) := (List.range nr).map fun r =>
    let (k, m) := rowsIdx.getD r (0, 0)
    (cols.map fun col => (lget col k).coeff m) ++ [(lget rhs k).coeff m] ++
      (List.range nr).map fun r' => if r = r' then 1 else 0
  let step := fun (st : List (List ℚ) × List (ℕ × ℕ) × ℕ) (col : ℕ) =>
    let (rs, piv, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, piv, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, piv ++ [(r0, col)], r0 + 1)
  let (rs, piv, rk) := (List.range nc).foldl step (rows, [], 0)
  match (List.range rs.length).find? (fun i => rk ≤ i ∧ (rs.getD i []).getD nc 0 ≠ 0) with
  | some i =>
    let lamFlat := ((rs.getD i []).drop (nc + 1))
    .incons ((List.range n).map fun k => (List.range deg).map fun m => lamFlat.getD (k * deg + m) 0)
  | none =>
    .sol ((List.range nc).map fun col =>
      match piv.find? (fun pc => pc.2 = col) with
      | some (r, _) => (rs.getD r []).getD nc 0
      | none => 0)

/-- The residue witnesses for a certificate's remainder `c.hw.r`. -/
def mkRW (C : Curve) (c : GCert) : ResW :=
  ⟨c.s.fins.map (fun fw => fw.places.map (qFin C c.B c.hw.r)),
   c.s.inf.places.map (qProd5 C c.B c.hw.r)⟩

/-- Fill in a certificate's `qs` and linear witness (ADR 0032's `finish2`). -/
def finishG (C : Curve) (c : GCert) : GCert :=
  let c := { c with qs := c.s.inf.places.map fun w => qProd5 C c.B c.hw.r w }
  { c with lin := solveLin5 C.n c }

/-- The remainder's witnesses, finished against the remainder the run computes. -/
def finishRem (C : Curve) (c : GCert) (ts : List LogTerm) (w : RemW) : RemW :=
  let c1 := finishG C (c.withRem (remG C.n c ts) w)
  { w with qs := c1.qs, lin := c1.lin }

/-- A GI5a certificate whose base Hermite remainder is `g` itself (`h = 0`, Bézout pair `s, t`),
with computed residue witnesses and a finished remainder. -/
def mk5 (C : Curve) (base : GCert) (g : BElt) (s t : PQ) (ts : List LogTerm) (w : RemW) : GCert5 :=
  let c := finishG C { base with g := g, hw := ⟨⟨[], 1⟩, g, s, t⟩, k := 1, Q := [] }
  ⟨c, mkRW C c, ts, finishRem C c ts w⟩
def tag5 {inp : GInput} : GResult5 inp → String
  | .integral _ ts => s!"integral/{ts.length}"
  | .notElementary _ ts => s!"notElementary/{ts.length}"
  | .refused (.base r) => s!"base {repr r}"
  | .refused .residueCheckFailed => "residueCheckFailed"
  | .refused (.residuesIrrational A) => s!"irrational {A}"
  | .refused (.logPartUnproved D) => s!"unproved {D.fin} {D.inf}"
  | .refused (.remainder r) => s!"remainder {repr r}"

/-- A GI5b result's tag (for the guards). -/
def tag5b {inp : GInput} : GResult5b inp → String
  | .gi5a r => s!"gi5a {tag5 r}"
  | .integral _ ts rts => s!"integral/{ts.length}/{rts.length}"
  | .notElementary _ ts rts => s!"notElementary/{ts.length}/{rts.length}"
  | .refused (.logPartUnproved A _) => s!"unproved {A}"
  | .refused (.remainder r) => s!"remainder {repr r}"
/-- GI5a's certificate alone (no root terms). -/
def only5 (c5 : GCert5) : GCert5b := ⟨c5, [], default, default⟩

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none

def kind6 {e : Expr} : Routed6 e → String
  | .base r => if gcTrigger r then "base rootOverLog" else
      match r.verdict with | some b => s!"base verdict {b}" | none => "base other"
  | .gc _ _ _ r => s!"gc {tag5b r}"

/-- `M⁻¹` for a square matrix given by its columns, by Gauss–Jordan; its rows are `L` with
`L·M = I` (`[]` rows if singular: the checker then refuses). -/
def invQ (cols : List (List ℚ)) : List (List ℚ) :=
  let c := cols.length
  let r := (cols.getD 0 []).length
  let rows : List (List ℚ) := (List.range r).map fun i =>
    (cols.map fun col => col.getD i 0) ++ (List.range r).map fun j => if i = j then 1 else 0
  let step := fun (st : List (List ℚ) × ℕ) (col : ℕ) =>
    let (rs, r0) := st
    match (List.range rs.length).find? (fun i => r0 ≤ i ∧ (rs.getD i []).getD col 0 ≠ 0) with
    | none => (rs, r0)
    | some i =>
      let ri := rs.getD i []
      let rs := (rs.set i (rs.getD r0 [])).set r0 ri
      let p := ri.getD col 0
      let rp := ri.map (· / p)
      let rs := (List.range rs.length).map fun j =>
        if j = r0 then rp else
          let rj := rs.getD j []
          let fct := rj.getD col 0
          if fct = 0 then rj else (List.range rj.length).map fun t => rj.getD t 0 - fct * rp.getD t 0
      (rs, r0 + 1)
  let (rs, _) := (List.range c).foldl step (rows, 0)
  (List.range c).map fun a => (rs.getD a []).drop c

/-- The left inverses of an `L(D)` certificate, from the checker's band matrices. -/
def fillL (C : Curve) (B : OrderBasis) (s : WSupp) (m : Mults) (lc : LCert) : LCert :=
  let δ := piPow (s.fins.map (·.π)) lc.dexp
  let Ls := (s.fins.zip m.fin).map fun fm => invQ (psiFin C B lc.N δ fm.1 fm.2)
  let (S, As) := infCoords C B lc.N δ lc.d
  { lc with L := Ls, Linf := invQ (psiInf C S As s.inf m.inf) }

/-- The nilpotency witness `Gᵏ = D₁·Q` (`k ≤ n + 1`), or `(1, [])`. -/
def mkNil (C : Curve) (mc : MaxCert) (R : BElt) : ℕ × List PQ :=
  match (List.range (C.n + 1)).find? (fun k => (cpow mc C.n R.c (k + 1)).all (fun p => p % R.d == 0)) with
  | some k => (k + 1, (cpow mc C.n R.c (k + 1)).map (· / R.d))
  | none => (1, [])

/-- Fill in the Lean-side witnesses: `k, Q`; `L` for the `D∞` the run computes; `qs`; `lin`. -/
def finishP (C : Curve) (c : GCert) : GCert :=
  let kq := mkNil C c.mc c.hw.r
  let c := { c with k := kq.1, Q := kq.2 }
  let c := match dInf C c with
    | some mD => { c with lc := fillL C c.B c.s mD c.lc }
    | none => c
  finishG C c

def mkPow (a : Sugar) (cs : String) (c : Sugar) : Sugar :=
  match parseNum cs with
  | some q => .pow a q
  | none => .powE a c

/-- The routed answer with the producer's stored part and certificate (the run's own `toXY`). -/
def run6 (id : String) (s : Sugar) (st : GCStored) (c : GCert) (diag : Bool := true) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    let e := q.expr
    match toXY e with
    | none => id ++ "\t" ++ kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => none) e) ++ "\ttoXY none"
    | some p =>
      let C := curveOf p
      let cf := finishP C c
      let cb := only5 ⟨cf, mkRW C cf, [], default⟩
      let r := routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cb)) e
      let k := kind6 r
      let d := if diag && k == "base rootOverLog" then
          s!"\tsrc {checkSrcGC p st} deg {checkDegGC p st} curve {checkCurveG (inpOf p st) cf} " ++
          s!"run {tag5b (rischGC5b (fun _ => cb) (inpOf p st))}"
        else ""
      id ++ "\t" ++ k ++ d

def plq (p : PQ) : List ℚ := (List.range (p.natDegree + 1)).map p.coeff

/-- Pass 1: `toXY`'s problem (route, n, radicand) of the desugared expression. -/
def probe (id : String) (s : Sugar) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q => match toXY q.expr with
    | none => id ++ "\tnone"
    | some p => id ++ s!"\t{if p.kind = .g0 then "g0" else "sub"}\t{p.n}\t{plq p.a.1.num}\t{plq p.a.1.den}"

/-- As `run6`, with a transformation of the finished certificate (negative controls). -/
def run6f (id : String) (s : Sugar) (st : GCStored) (c : GCert) (post : GCert → GCert) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    let e := q.expr
    match toXY e with
    | none => id ++ "\ttoXY none"
    | some p =>
      let C := curveOf p
      let cf := post (finishP C c)
      let cb := only5 ⟨cf, mkRW C cf, [], default⟩
      let k := kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cb)) e)
      id ++ "\t" ++ k ++ s!"\tsrc {checkSrcGC p st} deg {checkDegGC p st} curve {checkCurveG (inpOf p st) cf} " ++
        s!"run {tag5b (rischGC5b (fun _ => cb) (inpOf p st))}"

/-- `routeExpr5`'s answer (empty producers), through `routeExpr6` with no GC producer. -/
def run5 (id : String) (s : Sugar) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q => id ++ "\t" ++ kind6 (routeExpr6 pr0 pr20 prF0 (fun _ => none) q.expr) ++ "\tno GC producer"


/-! # Answer tags -/

def tagNoA {inp : GInput} : GResult inp → String
  | .integral _ => "integral"
  | .notElementary _ => "notElementary"
  | .refused r => s!"refused {repr r}"

def exprOf (s : Sugar) : Expr := match desugar s with | .ok q => q.expr | .error _ => .x
/-- The run's own problem (`toXY`) with a stored part. -/
def inpOfS (s : Sugar) (st : GCStored) : GInput :=
  match toXY (exprOf s) with | some p => inpOf p st | none => default

/-- Rubi 1.1.2.2:1190: `x^0/(2 - 3*x^2)^(1/4)` (n = 4, T = 2 - 3*x**2). -/
def Eis_u1190 : EisW := ⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], [0, 0, 0, 0], ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def St_u1190 : GCStored := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def Ce_u1190 : GCert := { a := (0 : ℚ), irr := ⟨5, [([0, 0, 0, 1], [2])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ)]]], p := ofList [(-2 : ℚ), (0 : ℚ), (3 : ℚ)], e := 3, a := ofList [(-2048 : ℚ), (0 : ℚ), (9216 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (6912 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1/2 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/12 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/12 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/12 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-2 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (-3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩, mci := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(6912 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (9216 : ℚ), (0 : ℚ), (-2048 : ℚ)], al' := ofList [(1/6912 : ℚ)], be' := ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-4/3 : ℚ), (0 : ℚ), (8/27 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)], ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)], ofList [(2 : ℚ)]], al := [(0 : PQ), ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], ofList [(1/2 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4/3 : ℚ)], ofList [(-1/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4, s := ⟨[⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨7, [([0, 1], [2])]⟩, μ := ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 1], [2])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-81/4 : ℚ)], cinv := ofList [(0 : ℚ), (-2/27 : ℚ)], ys := [(0 : PQ), ofList [(-3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(243/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(59049/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(11160261/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(9943792551/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(2416341589893/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(-1/108 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 1], [2])]⟩, α := (0 : PQ), e := 2, c := ofList [(0 : ℚ), (1 : ℚ)], cinv := ofList [(0 : ℚ), (-1/3 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (7/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (231/256 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1463/1024 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4807/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-129789/32768 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (447051/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3129357/262144 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (11094993/524288 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-159028233/4194304 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (574948227/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4188908511/33554432 : ℚ)], (0 : PQ)], M := 62, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/36 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((1/3 : ℚ))], [0, pC ((-1/12 : ℚ))]⟩, dw := ⟨ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3/2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/3 : ℚ)]], ofList [(-2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ofList [(-3/2 : ℚ)], ofList [(0 : ℚ), (3/4 : ℚ)]⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1190 : Sugar := (mkPow (Sugar.add (Sugar.num "2") (Sugar.mul (Sugar.num "-1") (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "2" (Sugar.num "2"))))) "-1/4" (Sugar.num "-1/4"))
def IN_u1190 : GInput := inpOfS S_u1190 St_u1190
def CF_u1190 : GCert := finishP IN_u1190.C Ce_u1190
def CB_u1190 : GCert := { CF_u1190 with eis := Eis_u1190 }

/-- Rubi 1.1.2.2:1182: `x^0/(2 + 3*x^2)^(1/4)` (n = 4, T = 3*x**2 + 2). -/
def Eis_u1182 : EisW := ⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], [0, 0, 0, 0], ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def St_u1182 : GCStored := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def Ce_u1182 : GCert := { a := (0 : ℚ), irr := ⟨5, [([0, 0, 0, 1], [2])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], p := ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], e := 3, a := ofList [(-2048 : ℚ), (0 : ℚ), (-9216 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (-6912 : ℚ)], a₂ := ofList [(-1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/2 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/12 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/12 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/12 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩, mci := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-6912 : ℚ), (0 : ℚ), (-13824 : ℚ), (0 : ℚ), (-9216 : ℚ), (0 : ℚ), (-2048 : ℚ)], al' := ofList [(-1/6912 : ℚ)], be' := ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (-4/3 : ℚ), (0 : ℚ), (-8/27 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3/2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)], ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (1/2 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)], ofList [(0 : ℚ), (2 : ℚ)], ofList [(2 : ℚ)]], al := [(0 : PQ), ofList [(1/2 : ℚ)], ofList [(0 : ℚ), (-1/3 : ℚ)], ofList [(1/2 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(6 : ℚ), (0 : ℚ), (4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(3 : ℚ), (0 : ℚ), (2 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4/3 : ℚ)], ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] } 4, s := ⟨[⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨13, [([0, 4], [8])]⟩, μ := ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 4], [8])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 4, c := ofList [(0 : ℚ), (-81/4 : ℚ)], cinv := ofList [(0 : ℚ), (2/27 : ℚ)], ys := [(0 : PQ), ofList [(3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-243/32 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-59049/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-11160261/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-9943792551/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2416341589893/268435456 : ℚ)], (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/108 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(-3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 4], [3])]⟩, α := (0 : PQ), e := 2, c := ofList [(0 : ℚ), (1 : ℚ)], cinv := ofList [(0 : ℚ), (1/3 : ℚ)], ys := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (7/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-77/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (231/256 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1463/1024 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (4807/2048 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-129789/32768 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (447051/65536 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3129357/262144 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (11094993/524288 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-159028233/4194304 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (574948227/8388608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-4188908511/33554432 : ℚ)], (0 : PQ)], M := 62, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/36 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((-1/3 : ℚ))], [0, pC ((1/12 : ℚ))]⟩, dw := ⟨ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1/2 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (3/2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], ofList [(2/3 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ofList [(3/2 : ℚ)], ofList [(0 : ℚ), (-3/4 : ℚ)]⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1182 : Sugar := (mkPow (Sugar.add (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "2" (Sugar.num "2"))) (Sugar.num "2")) "-1/4" (Sugar.num "-1/4"))
def IN_u1182 : GInput := inpOfS S_u1182 St_u1182
def CF_u1182 : GCert := finishP IN_u1182.C Ce_u1182
def CB_u1182 : GCert := { CF_u1182 with eis := Eis_u1182 }

/-- Rubi 1.1.3.2:1236: `x^7*Sqrt[5 + 3*x^4]` (n = 2, T = 3*x**4 + 5). -/
def Eis_u1236 : EisW := ⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-3 : ℚ)], [0, 0], ofList [(3/5 : ℚ)], ofList [(0 : ℚ), (-3/20 : ℚ)], (0 : PQ), ofList [(-1/3 : ℚ)]⟩

def St_u1236 : GCStored := ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(3 : ℚ)], ofList [(3/5 : ℚ)], ofList [(0 : ℚ), (-3/20 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]⟩

def Ce_u1236 : GCert := { a := (0 : ℚ), irr := ⟨3, [([0, 2], [1])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mc := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], (0 : PQ)]]], p := ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], e := 1, a := ofList [(20 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (12 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1/5 : ℚ)], t := ofList [(0 : ℚ), (-1/20 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/6 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (3 : ℚ)], ofList [(3 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mci := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (5 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(12 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (20 : ℚ)], al' := ofList [(1/12 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-5/3 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/10 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(3/5 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1/5 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (5 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1/3 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1/3 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/5 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(15 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (25 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(5 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] } 2, s := ⟨[⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨13, [([0, 0, 0, 12], [11])]⟩, μ := ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 0, 12], [11])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 2, c := ofList [(0 : ℚ), (-9/20 : ℚ)], cinv := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4/3 : ℚ)], ys := [(0 : PQ), ofList [(3 : ℚ)], (0 : PQ), ofList [(-81/80 : ℚ)], (0 : PQ), ofList [(1701/12800 : ℚ)], (0 : PQ), ofList [(2187/204800 : ℚ)], (0 : PQ), ofList [(216513/327680000 : ℚ)], (0 : PQ), ofList [(-6554439/26214400000 : ℚ)], (0 : PQ), ofList [(-556418727/4194304000000 : ℚ)], (0 : PQ), ofList [(-12096128601/335544320000000 : ℚ)], (0 : PQ), ofList [(-1175304623463/214748364800000000 : ℚ)], (0 : PQ), ofList [(951892141473/3435973836800000000 : ℚ)], (0 : PQ), ofList [(1327805854529211/2748779069440000000000 : ℚ)], (0 : PQ), ofList [(36750766861874817/219902325555200000000000 : ℚ)]], M := 25, z0 := (0 : PQ), dinv := ofList [(1/6 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(-3 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/6 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-25/72 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (125/432 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-3125/10368 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (21875/62208 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-109375/248832 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (859375/1492992 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-55859375/71663616 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1396484375/1289945088 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-23740234375/15479341056 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (205029296875/92876046336 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-7176025390625/2229025112064 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (63480224609375/13374150672384 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1133575439453125/160489808068608 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1133575439453125/106993205379072 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-164368438720703125/10271347716390912 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1498653411865234375/61628086298345472 : ℚ)], (0 : PQ)], M := 70, z0 := (0 : PQ), dinv := ofList [(0 : ℚ), (1/6 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]], πZ := none, μZ := none }], []⟩⟩, A := (true, 0, 0), cov := ⟨[1], [pC ((-1/3 : ℚ))], [0, pC ((1/6 : ℚ))]⟩, dw := ⟨ofList [(5/3 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ⟨[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], ofList [(1 : ℚ)]⟩, ofList [(1 : ℚ)], (0 : PQ)⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(10 : ℤ), (8 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [], Linf := [] }, lin := .sol [] }

def S_u1236 : Sugar := (Sugar.mul (mkPow Sugar.x "7" (Sugar.num "7")) (mkPow (Sugar.add (Sugar.mul (Sugar.num "3") (mkPow Sugar.x "4" (Sugar.num "4"))) (Sugar.num "5")) "1/2" (Sugar.num "1/2")))
def IN_u1236 : GInput := inpOfS S_u1236 St_u1236
def CF_u1236 : GCert := finishP IN_u1236.C Ce_u1236
def CB_u1236 : GCert := { CF_u1236 with eis := Eis_u1236 }

/-- Rubi 1.1.3.2:3077: `(1 + 1/x^2)^(1/3)/x^3` (n = 3, T = x**6 + x**4). -/
def Eis_r3077 : EisW := ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], [0, 0, 0], ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1/2 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]⟩

def St_r3077 : GCStored := ⟨[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1/2 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)]⟩

def Ce_r3077 : GCert := { a := (1 : ℚ), irr := ⟨7, [([0, 0, 6], [3])]⟩, B := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]⟩, mc := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3, Bi := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩, mci := MaxCert.withChain { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] } 3, s := ⟨[⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ)], M := 32, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩, ⟨ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(0 : ℚ), (1 : ℚ)], e := 3, c := ofList [(0 : ℚ), (-1/2 : ℚ)], cinv := ofList [(0 : ℚ), (2 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-3/4 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/48 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/192 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/1152 : ℚ)], (0 : PQ), (0 : PQ), ofList [(1/4608 : ℚ)], (0 : PQ), (0 : PQ), ofList [(11/165888 : ℚ)], (0 : PQ), (0 : PQ), ofList [(5/221184 : ℚ)], (0 : PQ)], M := 26, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], πZ := none, μZ := none }], []⟩], ⟨ofList [(0 : ℚ), (1 : ℚ)], [{ πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), ofList [(-154/6561 : ℚ)], (0 : PQ), ofList [(374/19683 : ℚ)], (0 : PQ), ofList [(-935/59049 : ℚ)], (0 : PQ), ofList [(21505/1594323 : ℚ)], (0 : PQ), ofList [(-55913/4782969 : ℚ)], (0 : PQ), ofList [(147407/14348907 : ℚ)], (0 : PQ), ofList [(-1179256/129140163 : ℚ)], (0 : PQ), ofList [(3174920/387420489 : ℚ)], (0 : PQ), ofList [(-8617640/1162261467 : ℚ)], (0 : PQ), ofList [(70664648/10460353203 : ℚ)], (0 : PQ), ofList [(-194327782/31381059609 : ℚ)], (0 : PQ), ofList [(537259162/94143178827 : ℚ)], (0 : PQ), ofList [(-13431479050/2541865828329 : ℚ)], (0 : PQ), ofList [(37466757350/7625597484987 : ℚ)], (0 : PQ), ofList [(-104906920580/22876792454961 : ℚ)], (0 : PQ), ofList [(884215473460/205891132094649 : ℚ)], (0 : PQ), ofList [(-2491879970660/617673396283947 : ℚ)], (0 : PQ), ofList [(7042269482300/1853020188851841 : ℚ)], (0 : PQ)], M := 48, z0 := ofList [(-59859290599550/16677181699666569 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)], πZ := none, μZ := none }, { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-154/6561 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (374/19683 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-935/59049 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (21505/1594323 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-55913/4782969 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (147407/14348907 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1179256/129140163 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (3174920/387420489 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-8617640/1162261467 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (70664648/10460353203 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-194327782/31381059609 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (537259162/94143178827 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-13431479050/2541865828329 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (37466757350/7625597484987 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-104906920580/22876792454961 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (884215473460/205891132094649 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-2491879970660/617673396283947 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (7042269482300/1853020188851841 : ℚ)], (0 : PQ)], M := 48, z0 := ofList [(0 : ℚ), (-59859290599550/16677181699666569 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], πZ := none, μZ := none }], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩⟩, A := (true, 0, 0), cov := ⟨[4, 1], [pC ((-1 : ℚ))], [0, pC ((1/3 : ℚ))]⟩, dw := ⟨ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1/3 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(2/3 : ℚ), (0 : ℚ), (2 : ℚ)]]]⟩, g := ⟨[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, hw := ⟨⟨[(0 : PQ), ofList [(-3/8 : ℚ), (0 : ℚ), (-3/8 : ℚ)], (0 : PQ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩, ⟨[(0 : PQ), (0 : PQ), (0 : PQ)], ofList [(1 : ℚ)]⟩, ofList [(1 : ℚ)], (0 : PQ)⟩, k := 1, Q := [], qs := [], lc := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [], Linf := [] }, lin := .sol [] }

def S_r3077 : Sugar := (Sugar.mul (mkPow (Sugar.add (Sugar.num "1") (mkPow Sugar.x "-2" (Sugar.num "-2"))) "1/3" (Sugar.num "1/3")) (mkPow (mkPow Sugar.x "3" (Sugar.num "3")) "-1" (Sugar.num "-1")))
def IN_r3077 : GInput := inpOfS S_r3077 St_r3077
def CF_r3077 : GCert := finishP IN_r3077.C Ce_r3077
def CB_r3077 : GCert := { CF_r3077 with eis := Eis_r3077 }

/-! ## Guards: amendment B's answers on curves with no rational place -/

-- each problem is `toXY`'s and its stored part passes the route's checks (Eisenstein included)
#guard (toXY (exprOf S_u1190)).any fun p => checkSrcGC p St_u1190 && checkDegGC p St_u1190
#guard (toXY (exprOf S_u1182)).any fun p => checkSrcGC p St_u1182 && checkDegGC p St_u1182
#guard (toXY (exprOf S_u1236)).any fun p => checkSrcGC p St_u1236 && checkDegGC p St_u1236
#guard (toXY (exprOf S_r3077)).any fun p => checkSrcGC p St_r3077 && checkDegGC p St_r3077
-- honest Eisenstein witnesses
#guard checkEis IN_u1190.C Eis_u1190
#guard checkEis IN_u1182.C Eis_u1182
#guard checkEis IN_u1236.C Eis_u1236
#guard checkEis IN_r3077.C Eis_r3077
-- no listed place of degree 1 (the current conjunct fails), the amended check passes
#guard (CF_u1190.s.placeAt CF_u1190.A).μ.natDegree == 2 && !checkCurveG IN_u1190 CF_u1190 && checkCurveG IN_u1190 CB_u1190
#guard (CF_u1182.s.placeAt CF_u1182.A).μ.natDegree == 2 && !checkCurveG IN_u1182 CF_u1182 && checkCurveG IN_u1182 CB_u1182
#guard (CF_u1236.s.placeAt CF_u1236.A).μ.natDegree == 2 && !checkCurveG IN_u1236 CF_u1236 && checkCurveG IN_u1236 CB_u1236
-- the answers (Rubi: EllipticF, EllipticF, elementary)
#guard tagNoA (rischGC (fun _ => CB_u1190) IN_u1190) = "notElementary"
#guard tagNoA (rischGC (fun _ => CB_u1182) IN_u1182) = "notElementary"
#guard tagNoA (rischGC (fun _ => CB_u1236) IN_u1236) = "integral"
-- without the witness: refused by the amended run and by today's run
#guard tagNoA (rischGC (fun _ => CF_u1190) IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1182) IN_u1182) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1236) IN_u1236) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1190) IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1182) IN_u1182) = "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => CF_u1236) IN_u1236) = "refused Risch.GCInt.GRefuse.notCurve"

/-! ## Forgeries of the witness on 1190's curve (`w⁴ = 2 − 3x²`), each beside the honest one -/

def forgeRun (w : EisW) : String := tagNoA (rischGC (fun _ => { CF_u1190 with eis := w }) IN_u1190)
-- U wrong: `π ∤ a₀` as claimed (π·U ≠ a₀)
def EfU : EisW := { Eis_u1190 with U := Eis_u1190.U + 1 }
#guard !checkEis IN_u1190.C EfU && forgeRun EfU = "refused Risch.GCInt.GRefuse.notCurve"
-- the degenerate witness: π = 1, U = a₀, both pairs trivially valid; only deg π ≥ 1 fails
def Ef1 : EisW := ⟨1, lget IN_u1190.C.low 0, [0, 0, 0, 0], 1, 0, 1, 0⟩
#guard lget IN_u1190.C.low 0 == Ef1.pi * Ef1.U && Ef1.s * Ef1.pi + Ef1.t * CPolynomial.derivative Ef1.pi == 1 &&
  Ef1.u * Ef1.pi + Ef1.v * Ef1.U == 1
#guard !checkEis IN_u1190.C Ef1 && forgeRun Ef1 = "refused Risch.GCInt.GRefuse.notCurve"
-- a forged squarefree pair, a forged coprime pair
def EfS : EisW := { Eis_u1190 with s := Eis_u1190.s + 1 }
def EfC : EisW := { Eis_u1190 with u := Eis_u1190.u + 1 }
#guard !checkEis IN_u1190.C EfS && forgeRun EfS = "refused Risch.GCInt.GRefuse.notCurve"
#guard !checkEis IN_u1190.C EfC && forgeRun EfC = "refused Risch.GCInt.GRefuse.notCurve"
-- the default witness (π = 0)
#guard !checkEis IN_u1190.C default
-- the honest twin
#guard forgeRun Eis_u1190 = "notElementary"

/-! ## Forgeries isolated on small constructed curves -/

/-- `Y³ + x·Y + x` (nonzero middle coefficient), Eisenstein at `π = x`: `a₀ = x·1`, `a₁ = x·1`. -/
def Cmid : Curve := ⟨3, [pX, pX, 0]⟩
def Emid : EisW := ⟨pX, 1, [0, 1, 0], 0, 1, 0, 1⟩
#guard checkEis Cmid Emid
-- `π ∤ a₁`: `Y³ + (x + 1)·Y + x` with the same witness (only the a₁ conjunct fails)
def CmidF : Curve := ⟨3, [pX, pX + 1, 0]⟩
#guard !checkEis CmidF Emid
#guard lget CmidF.low 0 == Emid.pi * Emid.U && lget CmidF.low 1 != Emid.pi * lget Emid.qs 1
-- `qs` short: `a₁ = x` is read against `lget [0] 1 = 0`
#guard !checkEis Cmid { Emid with qs := [0] }
/-- `w² = x²(x + 1)` (`a₀ = −x²(x + 1)`): honest `π = x + 1`, `U = −x²`. -/
def Csq : Curve := ⟨2, [-(pX ^ 2 * (pX + 1)), 0]⟩
def Esq : EisW := ⟨pX + 1, -(pX ^ 2), [0, 0], 0, 1, 1 - pX, -1⟩
#guard checkEis Csq Esq
-- `π = x²(x + 1)` not squarefree (`U = −1`, the coprime pair valid, no `s, t` exist)
def EsqN : EisW := ⟨pX ^ 2 * (pX + 1), -1, [0, 0], 0, 0, 0, -1⟩
#guard lget Csq.low 0 == EsqN.pi * EsqN.U && EsqN.u * EsqN.pi + EsqN.v * EsqN.U == 1
#guard !checkEis Csq EsqN
-- `π = x(x + 1)`, `U = −x`: squarefree (pair valid), `gcd(π, U) = x` (no `u, v` exist)
def EsqG : EisW := ⟨pX * (pX + 1), -pX, [0, 0], pC (-4), pC 2 * pX + 1, 0, 0⟩
#guard lget Csq.low 0 == EsqG.pi * EsqG.U && EsqG.s * EsqG.pi + EsqG.t * CPolynomial.derivative EsqG.pi == 1
#guard !checkEis Csq EsqG

/-! ## Conservativity on a rational-place curve (3077) -/

#guard checkCurveG IN_r3077 CF_r3077
#guard tagNoA (rischGC (fun _ => CF_r3077) IN_r3077) = "integral"
#guard tagNoA (rischGC (fun _ => CF_r3077) IN_r3077) = "integral"
#guard tagNoA (rischGC (fun _ => CB_r3077) IN_r3077) = "integral"
#guard tagNoA (rischGC (fun _ => { CF_r3077 with eis := { Eis_r3077 with U := Eis_r3077.U + 1 } }) IN_r3077) = "integral"
-- the forged witness is rejected by checkEis, but the rational place stands
#guard !checkEis IN_r3077.C { Eis_r3077 with U := Eis_r3077.U + 1 }

end StageP

/-! ## Guards from the draft's first mutation run (survivors M2, M7, M11) -/

namespace StageP

open Risch.GCInt Risch.GC CompPoly

-- M2 (soundness-relevant): `U := 1` with a valid coprime pair (`0·π + 1·1 = 1`); every conjunct but
-- `a₀ = π·U` holds, so only it refuses (beside the honest `Eis_u1190`)
#guard checkEis IN_u1190.C Eis_u1190
#guard !checkEis IN_u1190.C { Eis_u1190 with U := 1, u := 0, v := 1 }
#guard ({ Eis_u1190 with U := 1, u := 0, v := 1 } : EisW).u * Eis_u1190.pi +
  ({ Eis_u1190 with U := 1, u := 0, v := 1 } : EisW).v * 1 == 1
#guard tagNoA (rischGC (fun _ => { CF_u1190 with eis := { Eis_u1190 with U := 1, u := 0, v := 1 } })
  IN_u1190) = "refused Risch.GCInt.GRefuse.notCurve"
-- M11: the A index out of range, with the honest witness: refused
#guard tagNoA (rischGC (fun _ => { CB_u1190 with A := (true, 0, 99) }) IN_u1190) =
  "refused Risch.GCInt.GRefuse.notCurve"
#guard tagNoA (rischGC (fun _ => { CB_u1190 with A := (false, 99, 0) }) IN_u1190) =
  "refused Risch.GCInt.GRefuse.notCurve"
-- M7 (a definitional choice: `checkEis` asks a valid curve, which the run's `checkIrr` asks too): a
-- `low` list one too long, every other conjunct as for the honest curve
#guard !checkEis ⟨IN_u1190.C.n, IN_u1190.C.low ++ [0]⟩ Eis_u1190

end StageP


/-! # Review additions (ADR 0032 amendment B review, 2026-11-21; v2: M-1, L-1, copied verbatim from
the review's `a/RevTail.lean`): forgeries on curves that are
irreducible over `ℚ(x)` but reducible over `ℚ̄(x)` (the constant field is bigger than `ℚ`) -/

namespace Risch.GCInt
open Risch.GC CompPoly

/-- `checkEis`'s six conjuncts, in order. -/
def eisParts (C : Curve) (w : EisW) : List Bool :=
  [decide (1 ≤ w.pi.natDegree), C.Valid, lget C.low 0 == w.pi * w.U,
   (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i),
   w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1, w.u * w.pi + w.v * w.U == 1]

/-- `Y² − 2x² = (Y − √2·x)(Y + √2·x)`: irreducible over `ℚ(x)` (`checkIrr` passes at `a = 1`:
`y² − 2` is irreducible mod 3), reducible over `ℚ̄(x)`; constant field `ℚ(√2)`, no rational place. -/
def Crr : Curve := ⟨2, [ofList [0, 0, -2], 0]⟩
#guard checkIrr Crr 1 ⟨3, [([0, 2], [1])]⟩
-- each forgery fails exactly one conjunct, and only that conjunct stands between it and a false GI-S1
def RFa : EisW := ⟨pX, 1, [0, 0], 0, 1, 0, 1⟩                  -- a₀ ≠ π·U only (U := 1)
def RFc : EisW := ⟨pX, ofList [0, -2], [0, 0], 0, 1, 0, 0⟩      -- coprime pair only
def RFs : EisW := ⟨pX ^ 2, pC (-2), [0, 0], 0, 0, 0, pC (-1/2)⟩ -- squarefree pair only
def RF1 : EisW := ⟨1, ofList [0, 0, -2], [0, 0], 1, 0, 1, 0⟩    -- deg π ≥ 1 only
#guard eisParts Crr RFa == [true, true, false, true, true, true]
#guard eisParts Crr RFc == [true, true, true, true, true, false]
#guard eisParts Crr RFs == [true, true, true, true, false, true]
#guard eisParts Crr RF1 == [false, true, true, true, true, true]
#guard !checkEis Crr RFa && !checkEis Crr RFc && !checkEis Crr RFs && !checkEis Crr RF1

/-- `(Y + x)² − 2(x + 1)² = Y² + 2x·Y − (x² + 4x + 2)`: irreducible over `ℚ(x)` (at `a = 0`:
`y² − 2`), reducible over `ℚ̄(x)`. `π = x² + 4x + 2` is squarefree, coprime to `U = −1` and equals
`−a₀`, but does not divide `a₁ = 2x`: only the middle-coefficient conjunct refuses it. -/
def Crm : Curve := ⟨2, [ofList [-2, -4, -1], ofList [0, 2]]⟩
#guard checkIrr Crm 0 ⟨3, [([0, 2], [1])]⟩
def RFm : EisW := ⟨ofList [2, 4, 1], -1, [0, pC 7], pC (-1/2), ofList [1/2, 1/4], 0, -1⟩
#guard eisParts Crm RFm == [true, true, true, false, true, true]
#guard !checkEis Crm RFm

-- the default witness fails on every curve (`π = 0`)
#guard (default : EisW).pi.natDegree == 0

end Risch.GCInt
