import Risch.C7a.Run
import Risch.C7a.Monic

/-!
# ADR 0065 C7a (§29): the runs on the three forms, with controls

- **Form 3** (one radical, `toXY`, `inpOf3`, `checkSrc3`, `runC7a`):
  - `e13 = x⁶·(1 − x³)^(1/3)/((1 − x³)(1 + x³))` integral;
  - `1/√(x³ − x)` not elementary;
  - `(x²)^(1/2)` refused (a reducible curve, the permanent control).
- **Forms 1–2** (an explicit curve or `RootOf`, `monicModel`, `runC7a`):
  - a monic curve, `x·y` on `y³ = x + 1`;
  - a non-monic one, `y` on `x·y² = 1` (`Y = x·y`, `Y² = x`);
  - the reducible control `y³ + y² − x³ − x²`, refused by the run.
- **Rule 9d:** every run entry point on an unreduced input (the curve's polynomial added at `yⁿ`) answers as the reduced
  one.
- **Negative controls (rule 9, 9b):**
  - `checkSrc3` rejects a forged curve, a forged numerator (scaled, and moved to another power) and a trailing zero;
  - `monicModel` rejects a zero leading coefficient and a zero denominator;
  - `roundTrip` rejects a forged numerator and a forged denominator.
  Each forgery is near the honest one (checklist item 12).
- **Honest controls (checklist item 3):** the honest inputs pass every check above.
-/

open Risch Risch.Build Risch.Route Risch.C7a Risch.AlgC Risch.AlgC.M2 Risch.GC CompPoly

namespace Risch.C7a.TestRun

/-- A polynomial in `x` from its coefficients. -/
def pq (l : List ℚ) : PQ := ((List.range l.length).map fun i => CPolynomial.C (l.getD i 0) * CPolynomial.X ^ i).sum

def tag {inp : AlgInput} : AlgResult2 inp → String
  | .integral _ => "integral"
  | .notElementary => "notElementary"
  | .refused _ => "refused"

/-! ## Form 3 -/

def e13 : Expr :=
  .mul (.mul (.zpow .x 6) (.exp (.mul (.rat (1 / 3)) (.log (.add (.rat 1) (.neg (.zpow .x 3)))))))
    (.inv (.mul (.add (.rat 1) (.neg (.zpow .x 3))) (.add (.rat 1) (.zpow .x 3))))
/-- `(x²)^(1/2)`. -/
def eAbs : Expr := .exp (.mul (.rat (1 / 2)) (.log (.zpow .x 2)))
/-- `1/√(x³ − x)`. -/
def eE1 : Expr := .exp (.mul (.rat (-1 / 2)) (.log (.add (.zpow .x 3) (.neg .x))))

/-- The form-3 pipeline: `toXY`, `inpOf3`, `checkSrc3`, then the run. -/
def run3 (e : Expr) : String := match toXY e with
  | none => "toXY none"
  | some p => match inpOf3 p with
    | none => "inpOf3 none"
    | some inp => if checkSrc3 p inp then tag (runC7a inp) else "checkSrc3 false"

#guard run3 e13 == "integral"
#guard run3 eE1 == "notElementary"
#guard run3 eAbs == "refused"

/-- The curve's polynomial `yⁿ + Σ lowᵢ yⁱ` added to the numerator (the same function; `num.length = n + 1`). -/
def unreduce (inp : AlgInput) : AlgInput :=
  { inp with num := ladd (lscale inp.den (inp.C.low ++ [1])) inp.num }

def run3U (e : Expr) : String := match toXY e with
  | none => "toXY none"
  | some p => match inpOf3 p with
    | none => "inpOf3 none"
    | some inp => tag (runC7a (unreduce inp))

-- rule 9d: unreduced inputs answer as the reduced ones (and are unreduced: `num.length > C.n`)
#guard ((toXY e13).bind inpOf3).map (fun inp => decide ((unreduce inp).num.length > inp.C.n)) == some true
#guard run3U e13 == "integral"
#guard run3U eE1 == "notElementary"
#guard run3U eAbs == "refused"

-- negative controls: forged inputs near the honest one
def check3 (e : Expr) (f : AlgInput → AlgInput) : Option Bool :=
  (toXY e).bind fun p => (inpOf3 p).map fun inp => checkSrc3 p (f inp)

#guard check3 e13 id == some true                                                     -- honest
#guard check3 e13 (fun inp => { inp with C := ⟨inp.C.n, inp.C.low.map (2 * ·)⟩ }) == some false   -- forged curve
#guard check3 e13 (fun inp => { inp with num := inp.num.map (2 * ·) }) == some false   -- forged numerator
#guard check3 e13 (fun inp => { inp with num := 0 :: inp.num.dropLast }) == some false -- moved up one power
#guard check3 e13 (fun inp => { inp with num := inp.num ++ [0] }) == some false        -- a trailing zero (shape)
#guard check3 e13 (fun inp => { inp with den := 2 * inp.den }) == some false           -- forged denominator
#guard check3 e13 (fun inp => { inp with C := ⟨inp.C.n + 1, inp.C.low⟩ }) == some false  -- forged degree, same low

/-! ## Forms 1–2 -/

/-- `x·y` on `y³ − x − 1 = 0`. -/
def Fcub : List PQ := [pq [-1, -1], 0, 0, 1]
/-- `y` on `x·y² − 1 = 0` (non-monic: `a = x`). -/
def Fnm : List PQ := [pq [-1], 0, pq [0, 1]]
/-- The reducible control `y³ + y² − x³ − x² = (y − x)(y² + (x + 1)y + x² + x)`. -/
def Fred : List PQ := [pq [0, 0, -1, -1], 0, 1, 1]

def run12 (F rNum : List PQ) (rDen : PQ) : String := match monicModel F rNum rDen with
  | none => "monicModel none"
  | some (inp, _) => tag (runC7a inp)

#guard run12 Fcub [0, pq [0, 1]] 1 == "integral"
#guard run12 Fnm [0, 1] 1 == "integral"
#guard run12 Fred [0, 1] (pq [0, 1]) == "refused"

/-- `y⁴ + x³·y + 1 = 0`: not a Kummer curve, so milestone 3 refuses and milestone 4 answers (the run's middle step). -/
def Fq2 : List PQ := [pq [1], pq [0, 0, 0, 1], 0, 0, 1]
#guard run12 Fq2 [1] 1 == "integral"

-- the model's exact numerator and denominator: `y` on `x·y² = 1` is `Y/x` (`num = [0, 1]`, `den = x`)
#guard (monicModel Fnm [0, 1] 1).map (fun (inp, _) => (inp.num, inp.den)) == some ([0, 1], pq [0, 1])

-- the model's curve: `x·y² = 1` becomes `Y² − x = 0` with `a = x`
#guard (monicModel Fnm [0, 1] 1).map (fun (inp, a) => (inp.C.n, inp.C.low, a)) == some (2, [pq [0, -1], 0], pq [0, 1])

-- rule 9d: an unreduced integrand (`F` added at `yⁿ`, `n = deg_y F`) answers as the reduced one, and so does the
-- unreduced model input
#guard run12 Fcub (ladd [0, pq [0, 1]] Fcub) 1 == "integral"
#guard run12 Fnm (ladd [0, 1] Fnm) 1 == "integral"
#guard (match monicModel Fcub [0, pq [0, 1]] 1 with
  | some (inp, _) => tag (runC7a (unreduce inp)) | none => "none") == "integral"

-- negative controls: a zero leading coefficient, a zero denominator
#guard (monicModel [pq [-1], 0, 0] [0, 1] 1).isNone
#guard (monicModel Fnm [0, 1] 0).isNone
-- a zero leading coefficient with `m = 0` (so `den = rDen ≠ 0`): only `a ≠ 0` rejects it
#guard (monicModel [pq [-1], 0, 0] [1] 1).isNone
-- a curve linear in `y` (`y − x = 0`, `n = 1`): only `3 ≤ F.length` rejects it
#guard (monicModel [pq [0, -1], 1] [1] 1).isNone
-- `roundTrip` rejects a forged numerator and a forged denominator, near the honest model; honest passes
#guard (monicModel Fnm [0, 1] 1).map (fun (inp, a) => roundTrip Fnm [0, 1] 1 inp a) == some true
#guard (monicModel Fnm [0, 1] 1).map (fun (inp, a) =>
  roundTrip Fnm [0, 1] 1 { inp with num := inp.num.map (2 * ·) } a) == some false
#guard (monicModel Fnm [0, 1] 1).map (fun (inp, a) =>
  roundTrip Fnm [0, 1] 1 { inp with den := 2 * inp.den } a) == some false
#guard (monicModel Fcub [0, pq [0, 1]] 1).map (fun (inp, a) =>
  roundTrip Fcub [0, pq [0, 1]] 1 { inp with num := 0 :: inp.num.dropLast } a) == some false

end Risch.C7a.TestRun
