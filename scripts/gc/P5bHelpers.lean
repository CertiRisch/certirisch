/-! # GI5b root terms on top of stage P: untrusted Lean-side producer (ADR 0043, `prod5b.py`)

Appended (from the line after `BEGIN`) to `PHelpers.lean` in every file `prod5b.py` generates; not
a module of its own. `run6b` builds the `GCert5b` as ADR 0043's `mk5b` does: GI5a's certificate as
stage P builds it (`finishP`, `mkRW`), the producer's log terms (rational residues) and root terms,
the remainder's witnesses finished against the remainder the run computes (`remGB`) from the
producer's certificate for that remainder (`c1`: its Hermite witness and `L(D∞)` certificate; the
support is the base's), and the remainder's residue witness (`mkRW`). The answer is `routeExpr6`'s
with that certificate; on the report, a diagnosis line (`checkRoot`/`checkInv` per term, the
remainder's Hermite check, `rischGC5b`'s tag). `post` transforms the certificate (negative controls).
-/
-- BEGIN
def run6b (id : String) (s : Sugar) (st : GCStored) (c c1 : GCert) (ts : List LogTerm)
    (rts : List RootTerm) (post : GCert5b → GCert5b := fun cb => cb) : String :=
  match desugar s with
  | .error m => id ++ "\tparse error: " ++ m
  | .ok q =>
    let e := q.expr
    match toXY e with
    | none => id ++ "\ttoXY none"
    | some p =>
      let C := curveOf p
      let cf := finishP C c
      let g₁ := remGB C.n cf ts rts
      let c1f := finishP C { c1 with g := g₁, s := cf.s }
      let rem : RemW := ⟨c1f.hw, c1f.k, c1f.Q, c1f.qs, c1f.lc, c1f.lin⟩
      let cb := post ⟨⟨cf, mkRW C cf, ts, rem⟩, rts, rem, mkRW C (cf.withRem g₁ rem)⟩
      let r := routeExpr6 pr0 pr20 prF0 (fun _ => some (st, cb)) e
      let k := kind6 r
      let cbf := cb.c5.base
      let d := if k == "base rootOverLog" then
          s!"\troots {cb.rts.map (checkRoot C cbf ·)} logs {cb.c5.logs.map (checkInv C cbf ·.pc)} " ++
          s!"herm {checkHerm C cbf.B cbf.dw (remGB C.n cbf cb.c5.logs cb.rts) cb.rem.hw} " ++
          s!"curve {checkCurveG (inpOf p st) cbf} run {tag5b (rischGC5b (fun _ => cb) (inpOf p st))}"
        else ""
      id ++ "\t" ++ k ++ d
