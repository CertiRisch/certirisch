import Risch

/-!
# ADR 0008, S2: forged certificates and reports (rule 9b)

From ADR 0008's Appendix B (the draft's `DraftTests.lean`, v3), split in three (re-review N-3):
`Test/BuildShapes.lean`, `Test/BuildForgeries.lean`, `Test/BuildTotality.lean`; the path test
(Appendix C) is `Test/BuildPath.lean`. Guards unchanged; they now run on the library's
definitions (`Risch/Build/`).

Forged representation certificates and forged reports: each is rejected with the expected message, and each honest certificate beside it is accepted.

`shape e` runs the builder and then the checker on its output (no `risch`): `ok n=…` (a checked
representation over a regular tower of `n` steps), `report …` (a checked report and its computed
kind), or `failed …` / `rejected …`. `chk e c` and `chkR e w` run the checkers on hand-written
(forged) certificates.
-/

open Risch Risch.Build Expr

namespace Risch.Test.BuildForgeries

namespace T

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : OfNat Expr n := ⟨Expr.rat n⟩
def q (r : ℚ) : Expr := .rat r
def X : Expr := .x
def E (a : Expr) : Expr := .exp a
def Lg (a : Expr) : Expr := .log a
def sub (a b : Expr) : Expr := a + -b
def dv (a b : Expr) : Expr := a * .inv b
def pw (a : Expr) (k : ℤ) : Expr := .zpow a k

def kindS : ReportKind → String
  | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
  | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"

def chk (e : Expr) (c : RepCert) : String :=
  match repOf e c with
  | .ok o => s!"ok n={o.n}"
  | .error m => s!"rejected: {m}"

def chkR (e : Expr) (w : ReportCert) : String :=
  match checkReport e w with
  | .ok o => s!"report {kindS o.kind} at {o.pos}"
  | .error m => s!"rejected: {m}"

def shape (e : Expr) (baseFirst : Bool := true) : String :=
  match build e baseFirst with
  | .rep c => chk e c
  | .report w => chkR e w
  | .failed m => s!"failed: {m}"

/-! ## Forged representation certificates (rule 9b), on `e₁ = log x + log(2x)` and others.
Positions of `e₁`: 0 `x`, 1 `log x`, 2 `2`, 3 `2x`, 4 `log(2x)`, 5 the sum. -/

def e₁ : Expr := Lg X + Lg (2 * X)
#guard e₁.subterms.length == 6

-- κ = 2 hidden as κ = 1: `log(2x) = t₁` (the realization-blind rewrite) is rejected
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: log identity fails"
-- the honest certificate with log(2x) as a second generator: the tower is irregular
#guard chk e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₂ : Expr := Lg X + Lg (X * X)   -- 0 x, 1 log x, 2 x², 3 log x², 4 sum
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩ == "ok n=1"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 0 [2]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 2 [4]), (4, .plain)]⟩
  == "rejected: position 3: log rewrite needs N = 1"                          -- N = 2
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2, 0]), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- trailing 0
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 []), (4, .plain)]⟩
  == "rejected: position 3: exponent length"                                  -- too short
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [3]), (4, .plain)]⟩
  == "rejected: position 3: log identity fails"                               -- wrong k
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .gen), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 2: the witness does not fit the node"               -- gen at `x²`
#guard chk e₂ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 1: the witness does not fit the node"               -- log without witness
#guard chk e₂ ⟨[(0, .plain), (2, .plain), (3, .gen), (1, .rw 1 [1]), (4, .plain)]⟩
  == "rejected: position 1: log identity fails"   -- log x over log x² needs N = 2: not a rewrite
#guard chk e₂ ⟨[(1, .gen), (0, .plain), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 used before it is visited"                         -- parent first
#guard chk e₂ ⟨[]⟩ == "rejected: not every subterm is visited"                -- empty witness
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2])]⟩
  == "rejected: not every subterm is visited"                                 -- missing root
#guard chk e₂ ⟨[(0, .plain), (0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain)]⟩
  == "rejected: position 0 visited twice"
#guard chk e₂ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .rw 1 [2]), (4, .plain), (9, .plain)]⟩
  == "rejected: position 9 out of range"

def e₃ : Expr := E X + E (X + 1)     -- 0 x, 1 eˣ, 2 1, 3 x+1, 4 e^{x+1}, 5 sum
-- e^{x+1} = t₁ (dropping the constant `e`, as SymPy's TODO does) is rejected
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 4: exp identity fails"
#guard chk e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen), (5, .plain)]⟩
  == "rejected: the tower is not regular"

def e₄ : Expr := E X + E (2 * X)     -- 0 x, 1 eˣ, 2 2, 3 2x, 4 e^{2x}, 5 sum
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 1 [2]), (5, .plain)]⟩
  == "ok n=1"
#guard chk e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .rw 2 [2]), (5, .plain)]⟩
  == "rejected: position 4: exp rewrite needs N = 1"                          -- N = 2 (rescale)
#guard chk e₄ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen), (1, .rw 1 [1]), (5, .plain)]⟩
  == "rejected: position 1: exp identity fails"         -- eˣ = t₁ over e^{2x}: needs a rescale

def e₅ : Expr := Lg (sub X X)        -- 0 x, 1 −x, 2 x − x, 3 log(x − x)
#guard chk e₅ ⟨[(0, .plain), (1, .plain), (2, .plain), (3, .gen)]⟩
  == "rejected: position 3: log 0"

/-! ## Forged reports (rule 9b) -/

-- the honest report on e₁: log(2x) = t₁ + log 2
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 2⟩
  == "report logConst at 4"
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 1⟩
  == "rejected: logConst: shape"                                              -- κ = 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 3⟩
  == "rejected: logConst: identity fails"                                     -- wrong κ
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 2 [2] 4⟩
  == "rejected: logConst: shape"                                              -- gcd(N, k) ≠ 1
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 1 [1] 0⟩
  == "rejected: logConst: shape"                                              -- κ = 0
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .logConst 0 [0] 2⟩
  == "rejected: logConst: shape"                                              -- N = 0
-- the cited position is a witness, checked to be citable (v2, M-4):
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain)], 4, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- child `2x` (3) not visited
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain)], 3, .logConst 1 [1] 2⟩
  == "rejected: the report does not fit the cited node"             -- 3 is `2x`, not a log
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 1, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- 1 is visited (the generator)
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 9, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- out of range
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 5, .logConst 1 [1] 2⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"
  -- the sum: child `log 2x` not visited
#guard chkR e₁ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .undefined⟩
  == "rejected: undefined: the argument is not 0"
-- the reverse order is also honest: log x over log(2x) needs log(1/2). Which of the two is cited
-- depends on the visits (review M-4); the relation is true either way
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], 1, .logConst 1 [1] (1/2)⟩
  == "report logConst at 1"
#guard chkR e₁ ⟨[(0, .plain), (2, .plain), (3, .plain), (4, .gen)], 1, .logConst 1 [1] 2⟩
  == "rejected: logConst: identity fails"

-- e^{x+1} over eˣ: the constant e
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expConst 1 [1] 1⟩
  == "report expConst at 4"
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expConst 1 [1] 0⟩
  == "rejected: expConst: shape"                                              -- q = 0
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expRoot 1 [1]⟩
  == "rejected: expRoot: shape"                                               -- N = 1

-- e^{2x} over eˣ is a rewrite, not a root: a non-canonical root report is rejected
#guard chkR e₄ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain)], 4, .expRoot 2 [4]⟩
  == "rejected: expRoot: shape"                                               -- gcd(2, 4) = 2

-- √x = exp(log(x)/2): 0 1/2, 1 x, 2 log x, 3 (1/2)·log x, 4 exp
def e₆ : Expr := E (q (1/2) * Lg X)
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expRoot 2 [1]⟩
  == "report rootOverLog at 4"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expRoot 2 [2]⟩
  == "rejected: expRoot: shape"
#guard chkR e₆ ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain)], 4, .expConst 2 [1] 0⟩
  == "rejected: expConst: shape"

-- an undefined report needs the cited argument to be 0
#guard chkR e₅ ⟨[(0, .plain), (1, .plain), (2, .plain)], 3, .undefined⟩ == "report undefined at 3"
#guard chkR e₅ ⟨[(0, .plain), (1, .plain)], 2, .undefined⟩
  == "rejected: the report does not fit the cited node"      -- cites `x − x` (an add node)
#guard chkR e₅ ⟨[(0, .plain), (1, .plain)], 3, .undefined⟩
  == "rejected: the cited position is visited, out of range, or has a child not visited"

-- an irregular prefix tower is rejected before any report is read
#guard chkR e₃ ⟨[(0, .plain), (1, .gen), (2, .plain), (3, .plain), (4, .gen)], 5, .undefined⟩
  == "rejected: the tower is not regular"

end T

end Risch.Test.BuildForgeries
