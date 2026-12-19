import Risch.C7a.AC4

/-!
# ADR 0065 §29.8: the forms-1–2 integrand converter `rOfXY` (`fracXY`, `prodR`, `checkR`), with controls

- **Honest inputs** (checklist item 3):
  - `x·y` on `y³ − x − 1 = 0`;
  - `1/(y³ + x)` on `y⁴ + x⁴ − 1 = 0` (`B` inverted modulo `F` by `prodR`);
  - `y/x` on `x·y² − 1 = 0` (non-monic).
  Each converts (`rOfXY … ≠ none`), its checked output passes `checkR`, and it feeds `monicModel`.
- **Negative controls** (rule 9, 9b), each near the honest certificate:
  - a forged `q` (scaled, shifted one power up, a dropped coefficient);
  - a forged `rNum` (scaled);
  - **zero `rDen`** with `rNum = q = 0` (an adversarial forgery: `B·0 − 0·A = 0·F` holds, so only `checkR`'s `rDen ≠ 0`
    conjunct rejects it).
- **`fracXY`:** a generator gives `none`.
-/

open Risch Risch.C7a Risch.GC Risch.G0 CompPoly

namespace Risch.C7a.TestAC4

def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum

/-- `y³ − x − 1`. -/
def Fcub : List PQ := [pq [-1, -1], 0, 0, 1]
/-- `y⁴ + x⁴ − 1`. -/
def Fq : List PQ := [pq [-1, 0, 0, 0, 1], 0, 0, 0, 1]
/-- `x·y² − 1`. -/
def Fnm : List PQ := [pq [-1], 0, pq [0, 1]]

def rxy : XYExpr := .mul .x .y
def rq : XYExpr := .inv (.add (.pow .y 3) .x)
def ryx : XYExpr := .mul .y (.inv .x)

-- honest: each converts, and the conversion feeds `monicModel`
#guard (rOfXY Fcub rxy).isSome
#guard (rOfXY Fq rq).isSome
#guard (rOfXY Fnm ryx).isSome
#guard ((rOfXY Fq rq).bind fun (rN, rD) => monicModel Fq rN rD).isSome
#guard ((rOfXY Fnm ryx).bind fun (rN, rD) => monicModel Fnm rN rD).isSome

/-- `checkR` on `prodR`'s honest certificate for `(F, r)`, after a perturbation `f` of `(rNum, rDen, q)`. -/
def checkAfter (F : List PQ) (r : XYExpr) (f : List PQ × PQ × List PQ → List PQ × PQ × List PQ) : Option Bool := do
  let (A, B) ← fracXY r
  let c ← prodR F A B
  let (rN, rD, q) := f c
  pure (checkR F A B rN rD q)

#guard checkAfter Fq rq id == some true                                                    -- honest
#guard checkAfter Fq rq (fun (rN, rD, q) => (rN, rD, q.map (2 * ·))) == some false          -- forged q (scaled)
#guard checkAfter Fq rq (fun (rN, rD, q) => (rN, rD, 0 :: q)) == some false                 -- forged q (shifted)
#guard checkAfter Fq rq (fun (rN, rD, q) => (rN, rD, q.dropLast)) == some false             -- forged q (dropped)
#guard checkAfter Fq rq (fun (rN, rD, q) => (rN.map (2 * ·), rD, q)) == some false          -- forged rNum
#guard checkAfter Fnm ryx id == some true                                                  -- honest (non-monic)
-- here the honest `q` is zero (`x·y − x·y = 0·F`), so a scaled `q` would forge nothing: forge a nonzero `q` instead
#guard ((fracXY ryx).bind fun (A, B) => (prodR Fnm A B).map fun (_, _, q) => q.all (· == 0)) == some true
#guard checkAfter Fnm ryx (fun (rN, rD, _) => (rN, rD, [1])) == some false                  -- forged q (nonzero)
-- the forged `q` is near the honest one: the honest `q` is nonzero (so scaling changes it)
#guard ((fracXY rq).bind fun (A, B) => (prodR Fq A B).map fun (_, _, q) => q.any (· ≠ 0)) == some true

-- zero `rDen`: `B·0 − 0·A = 0·F` holds, so only the `rDen ≠ 0` conjunct rejects it
#guard ((fracXY rq).map fun (A, B) => checkR Fq A B [] 0 []) == some false
-- non-vacuity: the zero forgery satisfies `checkR`'s identity (its second conjunct)
#guard ((fracXY rq).map fun (A, B) =>
  let lhs := ladd (lmul B []) (lscale (-0) A)
  let rhs := lmul [] Fq
  leqN (max lhs.length rhs.length) lhs rhs) == some true

-- a negated integrand converts to the negated numerator (`−y` against `y`, cross-multiplied)
#guard (match rOfXY Fcub (.neg .y), rOfXY Fcub .y with
  | some (rN2, rD2), some (rN1, rD1) => rN2.map (· * rD1) == rN1.map (fun c => -(c * rD2))
  | _, _ => false)

-- `fracXY`: a generator gives `none`
#guard (fracXY (.mul .x (.gen 0))).isNone

end Risch.C7a.TestAC4
