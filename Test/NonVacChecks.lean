import Risch

/-!
# ADR 0030: the tests (Appendix B of the signed-off draft v2, verbatim)

The model checker `modelCheck` and its producer `modelBuild` (`Risch/NonVac/Defs.lean`): honest
inputs, degenerate inputs and witnesses, out-of-class refusals, forgeries (rule 9b), the value-ring
tests, and the review's additions (`u1`, `u2`, `root 1`, `√(−x²)`, the bounded search's undefined
inputs, duplicated roots, and `e4` with the router's verdict).
-/

namespace Risch.NonVac.Tests

open Risch Risch.Build Risch.NonVac

def sq (a : Expr) : Expr := .exp (.mul (.rat (1/2)) (.log a))
def rt (c : ℚ) (a : Expr) : Expr := .exp (.mul (.rat c) (.log a))
def sub' (a b : Expr) : Expr := .add a (.neg b)

/-- A certificate visiting every position in post-order, the witness chosen per node. -/
def certOf (e : Expr) (f : Expr → MAnn) : MCert :=
  ⟨(List.range e.subterms.length).map fun p => (p, f (e.subterms.getD p .x))⟩

/-- Every `log` a generator, every `exp` the given witness. -/
def logGen (w : MAnn) : Expr → MAnn
  | .log _ => .gen
  | .exp _ => w
  | _ => .plain

def ok (e : Expr) (c : MCert) : Bool := modelCheck e c

/-! ## Honest inputs (checklist 3): accepted, by hand certificates and by the producer -/

-- √x: `log x` a generator, `exp(½·log x)` the root `r² = x`
#guard ok (sq .x) (certOf (sq .x) (logGen (.root 2 [1])))
#guard modelReach (sq .x)
-- x^{3/2} (`N = 2`, `k = 3`)
#guard ok (rt (3/2) .x) (certOf (rt (3/2) .x) (logGen (.root 2 [3])))
-- route hypB's eHB, `1/(x·√(x³+1))` (`Test/Route2Run.lean`)
def eHB : Expr := .mul (.rat 1) (.zpow (.mul .x (sq (.add (.zpow .x 3) (.rat 1)))) (-1))
#guard modelReach eHB
-- G0X's shape (ADR 0028): `√(eˣ + 1)`: a log over an exp, a root on top
#guard modelReach (sq (.add (.exp .x) (.rat 1)))
-- two radicals (route Sq's shape): `√x·√(x+1)`
#guard modelReach (.mul (sq .x) (sq (.add .x (.rat 1))))
-- an inverse of a sum (the checked candidate): `1/(1 + √x)`
#guard modelReach (.inv (.add (.rat 1) (sq .x)))
-- a negative power of a sum: `(1 + √x)⁻³`
#guard modelReach (.zpow (.add (.rat 1) (sq .x)) (-3))
-- a reduction `r² = x` makes a log argument root-free: `log(√x·√x)`
#guard modelReach (.log (.mul (sq .x) (sq .x)))
-- radical-free inputs (ADR 0008's class): `eˣ·log x`, `exp(x/2)·eˣ` (a rewrite, no root)
#guard modelReach (.mul (.exp .x) (.log .x))
#guard modelReach (.mul (.exp .x) (.exp (.mul (.rat (1/2)) .x)))
-- constants and `x`
#guard modelReach (.rat 5)
#guard modelReach .x

/-! ## Degenerate inputs and witnesses (checklist 2) -/

-- a repeated factor: `√(x²)`, `√(x³)` (the model is consistent: `r² = x²`)
#guard modelReach (sq (.zpow .x 2))
#guard modelReach (sq (.zpow .x 3))
-- the zero radicand `√0`: `log 0` is refused, by every witness
#guard !modelReach (sq (.rat 0))
#guard !ok (sq (.rat 0)) (certOf (sq (.rat 0)) (logGen (.root 2 [1])))
#guard !ok (sq (.rat 0)) (certOf (sq (.rat 0)) (logGen .gen))
-- `log 0` forged as a rewrite over the empty tower (`0 = ∏ ρᵏ` is false), then `exp(0)` a root
#guard !ok (sq (.rat 0)) (certOf (sq (.rat 0)) (fun s => match s with
  | .log _ => .rw []
  | .exp _ => .root 2 []
  | _ => .plain))
-- a constant radicand `√2`: `log 2` is an irregular step: refused (a reach loss, recorded)
#guard !modelReach (sq (.rat 2))
#guard !ok (sq (.rat 2)) (certOf (sq (.rat 2)) (logGen (.root 2 [1])))
-- the zero root vector: `exp(0·log x)` as a root `r² = 1` (sound: `E 0 = 1` is a square root of 1)
#guard ok (rt 0 .x) (certOf (rt 0 .x) (logGen (.root 2 [0])))
-- a non-reduced witness `root 4 [2]` for `√x` (sound: `r⁴ = x²`, `r = E(θ/2)`)
#guard ok (sq .x) (certOf (sq .x) (logGen (.root 4 [2])))
-- an empty certificate
#guard !ok (sq .x) ⟨[]⟩
#guard !ok .x ⟨[]⟩

/-! ## Refusals that must stay refusals (out of class) -/

-- the algebraic case: a log of a radical, `√(1 + √x)`: refused by every witness
#guard !modelReach (sq (.add (.rat 1) (sq .x)))
#guard !ok (sq (.add (.rat 1) (sq .x))) (certOf (sq (.add (.rat 1) (sq .x))) (logGen (.root 2 [1])))
#guard !ok (sq (.add (.rat 1) (sq .x))) (certOf (sq (.add (.rat 1) (sq .x))) (logGen .gen))
-- a zero divisor of the value ring: `1/(√(x²) − x)` (zero for one choice of the root)
def eZD : Expr := .inv (sub' (sq (.zpow .x 2)) .x)
#guard !modelReach eZD
#guard !ok eZD (certOf eZD (logGen (.root 2 [1])))
-- undefined everywhere: `1/(x − x)`, `√(−1)`
#guard !modelReach (.inv (sub' .x .x))
#guard !ok (.inv (sub' .x .x)) (certOf (.inv (sub' .x .x)) (logGen .gen))
#guard !modelReach (sq (.rat (-1)))
#guard !ok (sq (.rat (-1))) (certOf (sq (.rat (-1))) (logGen (.root 2 [1])))

/-! ## Forgeries (rule 9b) on `√x`'s certificate -/

def eS : Expr := sq .x
-- positions: 0 `½`, 1 `x`, 2 `log x`, 3 `½·log x`, 4 `exp(…)`
#guard eS.subterms.length == 5
#guard ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [1])]⟩
-- N < 2
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 1 [1])]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 0 [0])]⟩
-- the identity `N·a = Σ kθ` fails
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [2])]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 3 [1])]⟩
-- a trailing entry
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [1, 0])]⟩
-- too short
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [])]⟩
-- a root witness at a `log` node
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .root 2 [0]), (3, .plain), (4, .root 2 [1])]⟩
-- `exp(½·log x)` as a generator: the tower `log x, exp(½ log x)` is irregular
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .gen)]⟩
-- `exp` rewritten with the wrong identity, or plain
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .rw [1])]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .plain)]⟩
-- a position missing, visited twice, a child before its parent, out of range
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (3, .plain)]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (2, .gen), (3, .plain), (4, .root 2 [1])]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (3, .plain), (2, .gen), (4, .root 2 [1])]⟩
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [1]), (5, .plain)]⟩
-- `log x` rewritten (`x = ∏ ρᵏ` over the empty tower: false)
#guard !ok eS ⟨[(0, .plain), (1, .plain), (2, .rw []), (3, .plain), (4, .root 2 [1])]⟩
-- an exp offset: `exp(½·log x + 1)` has no root witness (`2a = θ + 2`)
def eOff : Expr := .exp (.add (.mul (.rat (1/2)) (.log .x)) (.rat 1))
#guard !modelReach eOff
#guard !ok eOff (certOf eOff (logGen (.root 2 [1])))
#guard !ok eOff (certOf eOff (logGen .gen))
-- a log rewrite that holds only with the duplicate `log(x²) = 2·log x` (honest), and a forged one
def eLL : Expr := .add (.log .x) (.log (.zpow .x 2))
#guard modelReach eLL
#guard !ok eLL (certOf eLL (fun s => match s with
  | .log .x => .gen
  | .log _ => .rw [1]
  | _ => .plain))

/-! ## Value-ring tests (the canonical form; v1 additions for the mutation table) -/

-- an impure `exp` argument rewritten as `0`: `exp(√x)` with `rw [0]` (`√x` is not `0`)
#guard !ok (.exp (sq .x)) (certOf (.exp (sq .x)) (fun s => match s with
  | .log _ => .gen
  | .exp (.mul _ _) => .root 2 [1]
  | .exp _ => .rw [0]
  | _ => .plain))
-- a zero coefficient must not make a value impure: `log(x + 0·√x)`
#guard modelReach (.log (.add .x (.mul (.rat 0) (sq .x))))
-- powers reduce: `log((√x)²)`; two roots: `log(√x·√x·√(x+1)·√(x+1))`
#guard modelReach (.log (.zpow (sq .x) 2))
def e4 : Expr := .log (.mul (.mul (sq .x) (sq .x)) (.mul (sq (.add .x (.rat 1))) (sq (.add .x (.rat 1)))))
-- (a hand certificate: the producer's base-first order reads this log's signature at `Lvl 4`)
#guard ok e4 (certOf e4 (fun s => match s with
  | .log .x => .gen
  | .log (.add _ _) => .gen
  | .log _ => .rw [1, 1]
  | .exp (.mul _ (.log .x)) => .root 2 [1]
  | .exp _ => .root 2 [0, 1]
  | _ => .plain))
-- a single-monomial log argument with a root is not root-free: `log(x·√(x+1))` (v1 addition,
-- the mutation table's M19)
#guard !modelReach (.log (.mul .x (sq (.add .x (.rat 1)))))
#guard !ok (.log (.mul .x (sq (.add .x (.rat 1))))) (certOf (.log (.mul .x (sq (.add .x (.rat 1)))))
  (fun s => match s with
  | .log (.add _ _) => .gen
  | .log _ => .gen
  | .exp _ => .root 2 [1]
  | _ => .plain))
-- a negative power inverts: `1/(x·(√x)⁻² − 1)` is `1/0`
#guard !modelReach (.inv (.add (.mul .x (.zpow (sq .x) (-2))) (.rat (-1))))

/-! ## v2 additions (the review, `notes/reviews/2026-11-14-adr30.md`) -/

/-- A certificate visiting the subterms of `pre` first (in order, post-order each), then the rest
in post-order; the witness chosen per node. -/
def certFirst (e : Expr) (pre : List Expr) (f : Expr → MAnn) : MCert :=
  let sub := e.subterms
  let ps := (pre.flatMap (·.subterms)).map (sub.idxOf ·) ++ List.range sub.length
  let ord := ps.foldl (fun acc p => if p ∈ acc then acc else acc ++ [p]) []
  ⟨ord.map fun p => (p, f (sub.getD p .x))⟩

/-! ### M-2: the value of a rewrite is read (`1/0` in every structure) -/

-- `u1 = 1/(exp(log x) − x)`: `exp(log x)` rewritten `rw [1]` has value `x`
def u1 : Expr := .inv (sub' (.exp (.log .x)) .x)
#guard !modelReach u1
#guard !ok u1 (certOf u1 (fun s => match s with
  | .log _ => .gen
  | .exp _ => .rw [1]
  | _ => .plain))
-- `u2 = 1/(log(x²) − 2·log x)`: `log(x²)` rewritten `rw [2]` has value `2·log x`
def u2 : Expr := .inv (sub' (.log (.zpow .x 2)) (.mul (.rat 2) (.log .x)))
#guard !modelReach u2
#guard !ok u2 (certFirst u2 [.log .x] (fun s => match s with
  | .log .x => .gen
  | .log _ => .rw [2]
  | _ => .plain))

/-! ### L-3: `N ≥ 2` is pinned (`root 1 k` is `rw k`'s job) -/

#guard ok (.exp (.log .x)) (certOf (.exp (.log .x)) (fun s => match s with
  | .log _ => .gen
  | .exp _ => .rw [1]
  | _ => .plain))
#guard !ok (.exp (.log .x)) (certOf (.exp (.log .x)) (fun s => match s with
  | .log _ => .gen
  | .exp _ => .root 1 [1]
  | _ => .plain))

/-! ### L-2: the formal model sees no signs; the review's undefined inputs refused -/

-- `√(−x²)` is accepted: defined in the formal model, on no real interval (S1 is formal
-- non-vacuity)
#guard modelReach (sq (.neg (.zpow .x 2)))
def sq'' (a : Expr) : Expr := .exp (.mul (.log a) (.rat (1/2)))
def rx : Expr := sq .x
-- the review's bounded search: 16 inputs undefined in every structure; the producer's
-- certificate is refused for each (the hand-certificate forms are M-2's and the earlier sections')
#guard !modelReach (.log (.rat 0))
#guard !modelReach (.inv (sub' (.mul rx rx) .x))
#guard !modelReach (.inv (sub' (.zpow rx 2) .x))
#guard !modelReach (.log (sub' (.mul rx rx) .x))
#guard !modelReach (.inv (sub' (.exp (.mul (.rat 0) (.log .x))) (.rat 1)))
#guard !modelReach (.exp (.inv (sub' .x .x)))
#guard !modelReach (.log (sub' (.mul (.exp .x) (.exp (.neg .x))) (.rat 1)))
#guard !modelReach (.inv (sub' (.mul rx (.exp (.mul (.rat (-1/2)) (.log .x)))) (.rat 1)))
#guard !modelReach (.inv (sub' (.mul (sq (.zpow .x 2)) (sq (.zpow .x 2))) (.zpow .x 2)))
#guard !modelReach (.inv (sub' (.exp (.mul (.rat (3/2)) (.log .x))) (.mul .x rx)))

/-! ### N-2: duplicated roots cost refusals, never wrong acceptances -/

-- `1/(√x − √′x)` (two spellings of `√x`): undefined everywhere, refused
#guard !modelReach (.inv (sub' rx (sq'' .x)))
-- `1/(√x + √′x)` (`= 1/(2√x)`): defined, refused (a recorded reach loss)
#guard !modelReach (.inv (.add rx (sq'' .x)))

end Risch.NonVac.Tests

/-! ### M-1: a routed input with a verdict and no model certificate (the review's `d/Dup3.lean`)

`e4 = 1/(x·(a·√a + a^{3/2})/(2a))`, `a = x³ + 1` (its value is `eHB`'s integrand). Route `g0`'s
`toXY` reads it; with `Test/Route2Run.lean`'s HypB producer, `routeExpr2` answers
`hypB integralLog` and `routeExpr3`'s verdict is `some true`. The checker refuses it: two root
symbols for two powers of one radical make `a·r₁ + r₂` a zero divisor. A permanent record of the
per-input form of the discharge (M-1); the next amendment's `rootOf` witness closes it. -/

namespace Risch.NonVac.TestsE4

open Risch Risch.Build Risch.Route Risch.Hyp Risch.NonVac Risch.NonVac.Tests

local notation "X" => Lvl.x 0

def tagE {e : Expr} : Routed2 e → String
  | .hypB _ _ _ _ _ (.integralLog ..) => "hypB integralLog"
  | _ => "other"
def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
/-- `Test/Route2Run.lean`'s `sHB`, `lHB` (the HypB producer's output for `eHB`), verbatim. -/
def sHB : HypStored := ⟨((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 4 + (1 : Lvl 0) * X ^ 1))⟩
def lHB : HypLogCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), [⟨(1/3 : ℚ), ((-1 : Lvl 0)), ((1 : Lvl 0))⟩]⟩
def prB : Producers2 := ⟨fun _ => none, fun _ => some (sHB, none, lHB), fun _ => none, fun _ => none⟩

def a3 : Expr := .add (.zpow .x 3) (.rat 1)
def rA : Expr := .exp (.mul (.rat (1/2)) (.log a3))
def rA3 : Expr := .exp (.mul (.rat (3/2)) (.log a3))
def e4 : Expr := .mul (.rat 1) (.zpow (.mul .x (.mul (.add (.mul a3 rA) rA3) (.zpow (.mul (.rat 2) a3) (-1)))) (-1))

-- the router answers it
#guard (toXY e4).map (fun p => p.n) == some 2
#guard tagE (routeExpr2 none₃ prB e4) == "hypB integralLog"
#guard (routeExpr3 none₃ prB e4).verdict == some true
-- the checker refuses it: the producer's certificate, and a hand certificate
#guard (modelBuild e4).isNone
#guard !modelReach e4
#guard !Tests.ok e4 (Tests.certOf e4 (fun s => match s with
  | .log _ => .gen
  | .exp (.mul (.rat q) _) => if q = 1/2 then .root 2 [1] else .root 2 [3]
  | _ => .plain))

end Risch.NonVac.TestsE4
