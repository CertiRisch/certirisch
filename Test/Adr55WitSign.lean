import Risch.TB.Interface
import Risch.Analytic.Complex
import Risch.FF.Canon

/-!
# ADR 0055, stage 2b-ii-b: witness pieces negative at the real point (the review's H-1 guards)

The review of 2b-ii-b's paper argument (2026-11-29, H-1) found that a witness generator's piece
can be negative at every admissible real point `r`, and then it has no logarithm in `(cS r).A`. So
the after-witness walk can't keep `cS r`'s domain `A`; it uses `cexpAn r`, the exponential on all
germs analytic at `r` (the revised paper argument, ADR 0055).

* **Guards** (builder, through the interface `buildFQ`): `eH = exp(⅓·log(−(x−2)³))` and
  `eA = exp(½·log((x−2)²))` are `sfIn` and build, each with exactly one witness generator, whose
  piece is `x − 2`. In class, `eH`'s log argument is in `P` only where it is positive (`r < 2`),
  and `eA`'s for `r ≠ 2`; at `r < 2` the piece `x − 2` is negative.
* **`eJ = log(x²) + log(x³) + eH`** (the v2 confirmation's M-1′) is `sfIn` and builds; its pass has
  a real-type log rewrite (no new entry) before the witness, and the witness's rewrite takes the
  fresh entry.
* **The piece is outside `P`** at `r = 1` (`neg_not_mem_Pc`), and the after-witness values the
  paper's first version claimed in `A` are not: `2πi`, `πi ∉ (cS 1).A`.
* **Controls.** The positive piece `2 − x` at `1` does not meet `neg_not_mem_Pc`'s hypothesis; the
  honest invalid input `inv(x − x)` still refuses `undefined`; `exp(½·log(x²))`, whose piece `x` is
  positive at the admissible `r > 0`, builds with the witness `x`.
-/

namespace Risch.TB.WitSignTests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

instance {n : ℕ} : Inhabited (FQpair n) := ⟨FQpair.zero⟩
unsafe def repTU {n : ℕ} (x : FQ n) : FQpair n := Quot.unquot x
@[implemented_by repTU] opaque repTO {n : ℕ} (x : FQ n) : FQpair n
def repT : FQRep := fun x => Risch.FF.repCanon x

abbrev E := ExprK (FQ 0)
def q (r : ℚ) : E := .cst (r : FQ 0)
/-- `x − a`. -/
def lin (a : ℚ) : E := .add .x (q (-a))

def res (e : E) : String := match buildFQ repT 0 e with
  | .ok _ => "ok" | .error .undefined => "undefined" | .error .rootOverLog => "rootOverLog"
  | .error (.outOfScope m) => s!"outOfScope {m}" | .error (.internal m) => s!"internal {m}"

def showC {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] (c : K) : String :=
  match ratOfK c with | some r => s!"{r}" | none => "c?"
def showLW {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] : LW K → String
  | .x => "x" | .t i => s!"t{i}" | .cst c => showC c
  | .add a b => s!"({showLW a} + {showLW b})" | .mul a b => s!"({showLW a} * {showLW b})"
  | .inv a => s!"1/({showLW a})"

/-- The pass-1 trace's witness generators' pieces. -/
def witnesses (e : E) : List String :=
  (traceC (cfFQ repT 0 (nEL e)) e).anns.filterMap fun pa => match pa.2 with
    | .genW u _ => some (showLW u)
    | _ => none

/-- `eH = exp(⅓·log(−(x−2)³))`: the piece `x − 2` is negative at every admissible `r`. -/
def eH : E := .exp (.mul (q (1/3)) (.log (.mul (q (-1)) (.zpow (lin 2) 3))))
/-- `eA = exp(½·log((x−2)²))`: the piece `x − 2` is negative at every admissible `r < 2`. -/
def eA : E := .exp (.mul (q (1/2)) (.log (.zpow (lin 2) 2)))
/-- Control: `exp(½·log(x²))`, piece `x`. -/
def eP : E := .exp (.mul (q (1/2)) (.log (.zpow .x 2)))
/-- Control: `inv(x − x)`, not valid. -/
def eU : E := .inv (.add .x (.neg .x))

/-- `eJ = log(x²) + log(x³) + eH` (the v2 confirmation's M-1′): a real-type log rewrite (no new
entry) before the witness generator in the same pass, so the after-witness walk has to start at
`cS r`'s invariant and switch at the first witness. -/
def eJ : E := .add (.add (.log (.zpow .x 2)) (.log (.zpow .x 3))) eH

/-- The annotations of a trace, by kind. -/
def kindsOf (b : BSt (FQ 0) (FQ (0 + nEL eJ))) : List String :=
  b.anns.map fun pa => match pa.2 with
    | .genW .. => s!"{pa.1}:genW" | .genL .. => s!"{pa.1}:genL" | .genE .. => s!"{pa.1}:genE"
    | .rwL N k m => s!"{pa.1}:rwL N={N} k={k} m={m}" | .rwE .. => s!"{pa.1}:rwE" | .plain => s!"{pa.1}:plain"

/-- The piece `x − 2` as the builder prints it. -/
def pieceXm2 : String := "(((-2 * 1) + ((1 * (x * 1)) + 0)) * 1/(((1 * 1) + 0)))"

-- H-1's inputs: in sfIn, built, one witness generator each, with piece x − 2
#guard sfIn eH && sfIn eA
#guard res eH == "ok"
#guard res eA == "ok"
#guard witnesses eH == [pieceXm2]
#guard witnesses eA == [pieceXm2]
-- M-1′'s input: sfIn, built; a real-type rewrite at 4 (`m = []`) before the witness at 12, whose
-- rewrite takes the fresh entry (`m` the new unit vector)
-- (one builder run: `buildCT` gives the result and pass 1's trace together)
#guard sfIn eJ && (let r := buildCT (cfFQ repT 0 (nEL eJ)) eJ
  r.1.toBool && kindsOf r.2.1 == ["0:plain", "1:plain", "2:genL", "3:plain", "4:rwL N=2 k=[3] m=[]", "5:plain",
  "6:plain", "7:plain", "8:plain", "9:plain", "10:plain", "11:plain", "12:genW",
  "12:rwL N=1 k=[0, 3] m=[1]", "13:plain", "14:rwE", "15:plain"] &&
  (r.2.1.anns.filterMap fun pa => match pa.2 with
    | .genW u _ => some (showLW u) | _ => none) == [pieceXm2])
-- controls
#guard res eP == "ok" && witnesses eP == ["(((0 * 1) + ((1 * (x * 1)) + 0)) * 1/(((1 * 1) + 0)))"]
#guard res eU == "undefined"
#guard witnesses eH != ["(((0 * 1) + ((1 * (x * 1)) + 0)) * 1/(((1 * 1) + 0)))"]

end Risch.TB.WitSignTests

namespace Risch.Analytic

open Complex

/-- The witness piece `x − 2` is not in `(cS 1).P`: the first paper's Step 1 (`û ∈ (cS r).P`) fails. -/
example : mk ((1 : ℝ) : ℂ) (fun z => z - 2)
    ((analyticAt_id.sub analyticAt_const).meromorphicAt) ∉ (cS (1 : ℝ)).P := by
  apply neg_not_mem_Pc (analyticAt_id.sub analyticAt_const)
  · exact Filter.Eventually.of_forall fun t => by simp
  · norm_num

/-- `2πi ∉ (cS 1).A` (the review's check that the after-witness values leave `A`). -/
example : algebraMap ℂ (M ((1 : ℝ) : ℂ)) (2 * Real.pi * Complex.I) ∉ (cS (1 : ℝ)).A :=
  twoPiI_not_mem (r := 1)

/-- `πi ∉ (cS 1).A`. -/
example : algebraMap ℂ (M ((1 : ℝ) : ℂ)) (Real.pi * Complex.I) ∉ (cS (1 : ℝ)).A :=
  piI_not_mem (r := 1)

/-- Control: the positive germ `2 − x` at `1` does not meet `neg_not_mem_Pc`'s hypothesis. -/
example : ¬ (((fun z : ℂ => 2 - z) ((1 : ℝ) : ℂ)).re < 0) := by norm_num

end Risch.Analytic
