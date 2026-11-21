import Risch.GCRoute.Defs
import Risch.Build.Parse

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

end StageP
