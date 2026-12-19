import Risch.Loc.Excl
import Risch.Loc.Print
import Risch.S2b.CompleteOn
import Risch.TB.Instance
import Risch.FF.Canon

/-!
# ADR 0073: the exclusion witness producer (untrusted), for the tool

`produce T f c` builds the `DWit` (the factors `D` and the table) for an `integral` answer of `runE` (`T`, `f`, the
certificate `c`), mirroring the requests of `chkT` (`colT`, `colTower`, `colAll`). It is untrusted: the tool takes its
output only when `checkDAll` accepts it (`Risch.Loc.checkDAll_sound`, LOC-T4); otherwise the answer keeps its former
wording. Moved here from `Test/LocReal.lean` (the lead, 2026-12-19; ADR 0073's wiring), which now imports it, so there
is one copy.
-/

namespace Risch.Loc.Prod
open Lean Risch Risch.FF Risch.S2 Risch.Loc Risch.Run Risch.PF Risch.TB Risch.M2I Risch.S2b

variable {k : ℕ}

def coeffsOf {K : Type} [Field K] [DecidableEq K] (p : CompPoly.CPolynomial K) : List K :=
  (List.range (p.natDegree + 1)).map p.coeff

/-- The requests `(x, needsNonzero)` of `chkT` (mirrored). -/
def colT : {n : ℕ} → TowerK (FQ k) n →
    (LvlK (FQ k) n → List (FQ k × Bool)) × (LvlK (FQ k) n → List (FQ k × Bool))
  | 0, .base =>
    let r := fun z : LvlK (FQ k) 0 =>
      (coeffsOf (asFrac0 z).1.num ++ coeffsOf (asFrac0 z).1.den).map (·, false)
    (r, fun z => r z ++ [((asFrac0 z).1.num.leadingCoeff, true)])
  | n + 1, .snoc T s =>
    let P := colT T
    let P0 := colT (TowerK.base (K := FQ k))
    let D0 : LvlK (FQ k) 0 → LvlK (FQ k) 0 := (TowerK.base (K := FQ k)).D
    let isMono : CompPoly.CPolynomial (LvlK (FQ k) n) → Bool := fun q =>
      (List.range q.natDegree).all (fun i => decide (q.coeff i = 0))
    let mono := fun q : CompPoly.CPolynomial (LvlK (FQ k) n) =>
      P.2 q.leadingCoeff ++ (if q.natDegree = 0 then [] else match s with
        | .exp _ => []
        | .log u _ => P.2 (T.D u))
    let one := fun q : CompPoly.CPolynomial (LvlK (FQ k) n) =>
      ((coeffsOf q).flatMap fun c => match downZ n c with | some c₀ => P0.1 c₀ | none => []) ++
      (match downZ n q.leadingCoeff with | some c₀ => P0.2 c₀ | none => []) ++
      match s with
      | .exp b => (match downZ n b with | some b₀ => P0.1 b₀ ++ P0.2 (D0 b₀) | none => [])
      | .log u _ => (match downZ n u with | some u₀ => P0.2 u₀ ++ P0.2 (D0 u₀) | none => [])
    let CQ := fun q => if isMono q then mono q else one q
    let base := fun z : LvlK (FQ k) (n + 1) =>
      ((coeffsOf (asFrac z).1.num ++ coeffsOf (asFrac z).1.den).flatMap P.1) ++ CQ (asFrac z).1.den
    (base, fun z => base z ++ CQ (asFrac z).1.num)

def colTower : {n : ℕ} → TowerK (FQ k) n → List (FQ k × Bool)
  | 0, .base => []
  | _ + 1, .snoc T (.exp b) => colTower T ++ (colT T).1 b
  | _ + 1, .snoc T (.log u _) => colTower T ++ (colT T).2 u

def colAll {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n) (c : TowerIntegralCertK T f) :
    List (FQ k × Bool) :=
  let P := colT T
  let rq := fun (p : CompPoly.CPolynomial (FQ k)) => (coeffsOf p).map (·, false)
  colTower T ++ P.1 f ++ P.1 c.v ++
  c.logs.flatMap (fun cu => [(cu.1, false)] ++ P.2 cu.2) ++
  c.roots.flatMap fun rs =>
    rq rs.R ++ rq rs.u ++ rq rs.v ++ [(rs.R.leadingCoeff, true), (rs.e, true)] ++ P.2 rs.B ++
    ([rs.S, rs.A, rs.Q, rs.g, rs.H].flatMap fun p => (coeffsOf p).flatMap P.1)

def constOf : SP → Option ℤ
  | .c z => some z
  | _ => none

/-- Index of `p` in `D` (appending it if new). -/
def idx (D : Array (PolyK k)) (p : PolyK k) : Array (PolyK k) × ℕ :=
  match D.findIdx? (fun q => decide (polyFQ q = polyFQ p)) with
  | some i => (D, i)
  | none => (D.push p, D.size)

/-- **The producer** (untrusted). -/
def produce {n : ℕ} (T : TowerK (FQ k) n) (f : LvlK (FQ k) n) (c : TowerIntegralCertK T f) : DWit k := Id.run do
  let reqs := colAll T f c
  -- merge duplicates: needs-nonzero wins
  let mut xs : Array (FQ k × Bool) := #[]
  for (x, b) in reqs do
    match xs.findIdx? (fun e => decide (e.1 = x)) with
    | some i => xs := xs.modify i (fun e => (e.1, e.2 || b))
    | none => xs := xs.push (x, b)
  let mut D : Array (PolyK k) := #[]
  let mut tbl : List (FQ k × PolyK k × List ℕ × List ℕ × ℤ × ℤ) := []
  for (x, nz) in xs do
    if decide (x = 0) then continue
    let pr := repCanon x
    let (zd, ds) ← match constOf pr.d.val with
      | some z => pure (z, [])
      | none => do let (D', i) := idx D pr.d; D := D'; pure (1, [i])
    let (zn, ns) ← if nz then match constOf pr.n.val with
      | some z => pure (z, [])
      | none => do let (D', i) := idx D pr.n; D := D'; pure (1, [i])
      else pure (1, [])
    tbl := tbl ++ [(x, pr.n, ns, ds, zd, zn)]
  return ⟨D.toList, tbl⟩

def vname (v : ℕ) : String := s!"c{v}"

partial def spStr : SP → String
  | .c z => toString z
  | .p v ts => "(" ++ " + ".intercalate (ts.map fun (e, a) =>
      let m := if e = 0 then "" else if e = 1 then vname v else s!"{vname v}^{e}"
      match a with
      | .c 1 => if m = "" then "1" else m
      | a => if m = "" then spStr a else spStr a ++ "*" ++ m) ++ ")"

end Risch.Loc.Prod
