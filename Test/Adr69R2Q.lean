import Risch.Analytic.RiobooTrigQ
import Risch.Analytic.RiobooProduceQ

/-!
# ADR 0069 stage R2-Q: tests (controls and adversarial forgeries, CLAUDE.md rules 9, 9b)

Honest inputs accepted:
* `eˣ/(e²ˣ + 1)` (R-exp-81) through `checkRiobooQ` with `d = 1` (R2's case) and with `d = 4` (a perfect square: the
  same roots `±i/2` written `(0, ±1/4)`, `√4 = 2`);
* the flagship `e_t = 2/(t² + 3)` through the whole-line checker `checkRiobooQL` (`certCos`; roots outside `ℚ(i)`).

R-log-511, -513, -514 (roots outside `ℚ(i)`) are accepted by `checkRiobooQ` in the corpus measurement
(`notes/research/analytic-model/adr69/r2q/`).

Forgeries refused (each near an honest certificate): `d ≤ 0`; a root listed twice; a non-root; the flagship's roots
read with `d = 1` (not in `ℚ(i)`); a chain correct over `ℚ` but placed in the wrong `√d` component; a divisor with
nonzero pair but zero image (`d = 4`, `2 − √4`); a positivity witness with `c = 0` for `x²` (which vanishes at `0`);
a negative weight for `1 − x²`; an identity off in one coefficient; a condition witness for the wrong polynomial;
`polyOf` on an inverse; a whole-line certificate for a tower answer (generator `x` does not match).
-/

open Risch Risch.Build Risch.Analytic Risch.Analytic.A6r Risch.Interval

namespace Risch.Analytic.A6r.TestsR2Q

abbrev Q := Poly ℚ
def X' : Q := CompPoly.CPolynomial.X
def c' (q : ℚ) : Q := CompPoly.CPolynomial.C q

def ptsN (l u : ℚ) (N : ℕ) : List ℚ := (List.range (N + 1)).map fun i => l + (u - l) * i / N

def chkQ (e : Expr) (cert : RiobooCertQ) (a b : ℚ) : Bool :=
  match integrateExpr e with
  | .ran _ o _ (.integral c _) => checkRiobooQ e o.vals c cert a b
  | _ => false

def chkQL (e : Expr) (cert : RiobooCertQL) : Bool :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkRiobooQL e c cert
  | _ => false

/-! ## `eˣ/(e²ˣ + 1)`: `S = θ + 2Z`, roots `±i/2` -/

def e81 : Expr := .mul (.exp .x) (.inv (.add (.exp (.mul (.rat 2) .x)) (.rat 1)))

/-- `d = 1`: roots `(0, ±1/2)`, `A = θ`, `B′ = ±1`, `P = (0, ±θ)`. -/
def rw81 : RootWQ := ⟨[X', c' 2], [(0, 1/2), (0, -1/2)], [.div (0, X'), .div (0, -X')]⟩
def cert81 : RiobooCertQ := ⟨1, some 1, (0, 1), [], [rw81], -3/2, 3/2, ptsN (-3/2) (3/2) 16, 30⟩

/-- `d = 4` (a perfect square): roots `(0, ±1/4)`, `B′ = ±1/2`, `P = (0, ±θ/2)`. -/
def rw81d4 : RootWQ := ⟨[X', c' 2], [(0, 1/4), (0, -1/4)], [.div (0, c' (1/2) * X'), .div (0, c' (-1/2) * X')]⟩
def cert81d4 : RiobooCertQ := { cert81 with d := 4, rootW := [rw81d4] }

#guard chkQ e81 cert81 (-1) 1
#guard chkQ e81 cert81d4 (-1) 1
-- `d ≤ 0`
#guard !chkQ e81 { cert81 with d := 0 } (-1) 1
#guard !chkQ e81 { cert81 with d := -1 } (-1) 1
-- a root listed twice
#guard !chkQ e81 { cert81 with rootW := [{ rw81 with roots := [(0, 1/2), (0, 1/2)] }] } (-1) 1
-- a non-root
#guard !chkQ e81 { cert81 with rootW := [{ rw81 with roots := [(0, 1/2), (0, -1)] }] } (-1) 1
-- the `d = 4` roots read with `d = 1` (then `±i/4`, not roots)
#guard !chkQ e81 { cert81 with rootW := [rw81d4] } (-1) 1
-- the chain over `ℚ` placed in the rational component (`P = (θ, 0)`: `P·(√d·B′)` has the wrong component)
#guard !chkQ e81 { cert81 with rootW := [{ rw81 with chains := [.div (X', 0), .div (-X', 0)] }] } (-1) 1

/-! ## The flagship on the whole line -/

/-- `toTrig`'s `e_t = 2/(t² + 3)`, as the run spells it. -/
def etCos : Expr := .add (.rat 0) (.mul (.add (.mul (.rat 0) .x) (.rat 2))
  (.inv (.add (.mul (.add (.mul (.add (.mul (.rat 0) .x) (.rat 1)) .x) (.rat 0)) .x) (.rat 3))))

def certCos : RiobooCertQL where
  d := 3
  v := (0, 1)
  logs := []
  rootW := [⟨[X', c' 3], [(0, 1/3), (0, -1/3)], [.div (0, c' (1/3) * X'), .div (0, c' (-1/3) * X')]⟩]
  nzW := [⟨false, ⟨1, []⟩⟩, ⟨false, ⟨3, [(1, X')]⟩⟩, ⟨false, ⟨3, [(1, X')]⟩⟩]
  condW := [⟨false, ⟨3, [(1, X')]⟩⟩]

#guard chkQL etCos certCos
-- the flagship's roots read with `d = 1` (not in `ℚ(i)`)
#guard !chkQL etCos { certCos with d := 1 }
-- a positivity witness off in one coefficient (`2 + x² ≠ x² + 3`)
#guard !chkQL etCos { certCos with nzW := [⟨false, ⟨1, []⟩⟩, ⟨false, ⟨2, [(1, X')]⟩⟩, ⟨false, ⟨3, [(1, X')]⟩⟩] }
-- a condition witness for the wrong polynomial (`x² + 4`)
#guard !chkQL etCos { certCos with condW := [⟨false, ⟨4, [(1, X')]⟩⟩] }
-- a missing condition witness
#guard !chkQL etCos { certCos with condW := [] }
-- a whole-line certificate for a tower answer: the generator is `x`, the witnesses (in `eˣ`) do not match
#guard !chkQL e81 { certCos with d := 1, rootW := [rw81], nzW := [], condW := [] }

/-! ## Unit forgeries of the checkers' trust points -/

-- a divisor whose pair is nonzero but whose image is `0` (`d = 4`: `2 − √4`); the identity `A = P·B` holds with
-- `A = P = 0`; only the norm check refuses it (R2Q-C's `B ≠ 0`)
#guard (checkChainQ 4 (0, 0) (c' 2, c' (-1)) (.div (0, 0))).isNone
#guard (checkChainQ 3 (0, 0) (c' 2, c' (-1)) (.div (0, 0))).isSome
-- `x²` with `c = 0` (it vanishes at `0`)
#guard !checkPos (X' * X') ⟨0, [(1, X')]⟩
-- `1 − x²` with a negative weight (it is negative at `2`)
#guard !checkPos (c' 1 - X' * X') ⟨1, [(-1, X')]⟩
-- honest: `x² + 1`
#guard checkPos (X' * X' + c' 1) ⟨1, [(1, X')]⟩
-- `polyOf` refuses an inverse, and a condition on it
#guard (polyOf (.inv .x)).isNone
#guard !checkCondL (.nonzero (.inv .x)) ⟨false, ⟨1, []⟩⟩
-- a `logArg` condition needs a positive witness, not a negated one
#guard !checkCondL (.logArg (.add (.mul .x .x) (.rat 1))) ⟨true, ⟨1, [(1, X')]⟩⟩
#guard checkCondL (.logArg (.add (.mul .x .x) (.rat 1))) ⟨false, ⟨1, [(1, X')]⟩⟩

/-! ## The untrusted producer -/

def prodQL (e : Expr) : Option RiobooCertQL :=
  match integrateExpr e with
  | .ran _ _ _ (.integral c _) => checkedQL e c
  | _ => none

-- the producer's certificate for the flagship is accepted by the checker
#guard (prodQL etCos).isSome
-- and refuses a tower answer (no claim)
#guard (prodQL e81).isNone

end Risch.Analytic.A6r.TestsR2Q
