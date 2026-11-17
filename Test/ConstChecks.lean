import Risch.Const.Model

/-!
# ADR 0026's part C tests (stage S3; Appendix B's parts S, C, R and the v2 run guards)

`#guard`s only, copied from the signed-off draft v2.1's tests (`~/scratch/adr26/lean/Tests.lean`):
structural conditions (S), classes (C), the run (R), v2's sample-point guards and the review's
forgeries (permanent, rule 9b) with their honest controls, review N-2's guards, and the
re-review's run-level guards on `K26` and its honest neighbour `K26p` (the interval-only guards are
`Test/IntervalChecks.lean`). Sanity tests of the definitions (CLAUDE.md): constant steps have
derivative 0 and are not `x` (`log 2` with `G = x·log 2` answers, with `G = x` refuses); `structOK`
and `checkReal` are not vacuous. Their statements are proved (`Risch/Const/`), so these guards test
which answer the run gives (completeness) and are the negative controls of the mutation table.
-/


namespace Risch.Const.Tests
open Risch Risch.Build Risch.Const Risch.Interval

def kind {e G : Expr} {x₀ : ℚ} : IntResultC e G x₀ → String
  | .integral .. => "integral"
  | .refused w => "refused: " ++ w

def q (r : ℚ) : Expr := .rat r
def lg (r : ℚ) : Expr := .log (.rat r)
def ex (r : ℚ) : Expr := .exp (.rat r)
def sub (a b : Expr) : Expr := .add a (.neg b)
/-- `2ˣ` as the parser writes it. -/
def two_x : Expr := .exp (.mul .x (lg 2))
/-- Lower and upper endpoints as rationals (`none` when unbounded). -/
def lo (I : DI) : Option ℚ := (lo? I).map (·.toRat)
def hi (I : DI) : Option ℚ := (hi? I).map (·.toRat)
def le? (a : Option ℚ) (b : ℚ) : Bool := match a with | some a => decide (a ≤ b) | none => true
def ge? (a : Option ℚ) (b : ℚ) : Bool := match a with | some a => decide (b ≤ a) | none => true


/-! ## S: structural conditions -/

#guard structOK (.nonzero (lg 3)) && !structOK (.nonzero (lg 1))
#guard !structOK (.nonzero (sub (lg 2) (lg 2)))
#guard !structOK (.nonzero (sub (.mul (q (1 / 2)) (lg 4)) (lg 2)))          -- ½·log 4 − log 2
#guard !structOK (.nonzero (sub (.mul (q 2) (lg 2)) (lg 4)))
#guard structOK (.nonzero (.add (lg 2) (lg 3))) && structOK (.nonzero (sub (lg 2) (lg 3)))
#guard structOK (.nonzero (.add (q 1) (ex 1))) && structOK (.nonzero (.add (ex 1) (q 1)))
#guard !structOK (.nonzero (.add (q (-1)) (ex 0)))                         -- e⁰ − 1 = 0
#guard structOK (.nonzero (.add (q (-1)) (ex 1)))
#guard !structOK (.nonzero (.add (q (-1)) (.exp .x)))
#guard !structOK (.nonzero (.add (q 1) (lg 2)))                            -- real-only
#guard !structOK (.nonzero (q 0)) && structOK (.nonzero (q 5))
#guard structOK (.nonzero (.inv (lg 2))) && structOK (.nonzero (.zpow (lg 2) (-3)))
#guard structOK (.logArg (.exp .x)) && !structOK (.logArg (q 3))
#guard structOK (.expArg (lg 2)) && !structOK (.expArg (.mul (q (1 / 2)) (lg 2)))
#guard !structOK (.expArg (q 1)) && structOK (.expArg (q 0))
#guard structOK (.expArg (sub (.mul (q 2) (lg 2)) (lg 3)))

/-! ## C: classes -/

#guard closedB (.add (q 1) (lg 2)) && !closedB (.add .x (lg 2))
-- `∫ 2^{log x}`'s shape: the one real-only condition is `1 + log 2 ≠ 0`
def e475 : Expr := .exp (.mul (.log .x) (lg 2))
def G475 : Expr := .mul (.exp (.mul (.add (lg 2) (q 1)) (.log .x))) (.zpow (.add (lg 2) (q 1)) (-1))
#guard sideConds e475 G475 .realOnly = [.nonzero (.add (lg 2) (q 1))]
#guard (sideConds e475 G475 .fromE).length = 2 && (sideConds e475 G475 .openC).length = 1
#guard sideConds e475 G475 .structural = []
#guard sideConds e475 G475 .openC = [.expArg (.mul (.add (lg 2) (q 1)) (.log .x))]
-- conditions shared with `e` are `fromE`, whatever their shape
#guard classify (.inv (.add (q 1) (lg 2))) (.nonzero (.add (q 1) (lg 2))) = .fromE

/-! ## R: the run -/

/-- The run at the sample point `x₀ = 2` (every `x`-dependent condition below holds near `2`). -/
def run (e G : Expr) : IntResultC e G 2 := integrateC e G 2

#guard kind (run (q 0) (q 0)) == "integral"
#guard kind (run (lg 2) (.mul .x (lg 2))) == "integral"
#guard kind (run (lg 2) .x) == "refused: the identity G′ = e fails"
-- a relation among constants is used: `e^{log 2} − 2 = 0`
#guard kind (run (sub (.exp (lg 2)) (q 2)) (q 0)) == "integral"
-- 2ˣ
#guard kind (run two_x (.mul two_x (.inv (lg 2)))) == "integral"
#guard kind (run two_x two_x) == "refused: the identity G′ = e fails"
-- `log(2x) = log 2 + log x`, `e^{x+1} = e·eˣ` (the constant remainder)
#guard kind (run (.inv .x) (sub (.log (.mul (q 2) .x)) (lg 2))) == "integral"
-- the log remainder proper: `log x` and `log 2` visited first (in `e`, times 0), then `log(2x)`
-- has a `κ = 2` relation over `log x`, re-expressed over the constant step `log 2`
def eLogs : Expr := .add (.inv .x) (.mul (q 0) (.add (.log .x) (lg 2)))
#guard kind (run eLogs (sub (.log (.mul (q 2) .x)) (lg 2))) == "integral"
#guard kind (run (.mul (ex 1) (.exp .x)) (.exp (.add .x (q 1)))) == "integral"
-- a degenerate witness: `G` divides by a formal zero (`log 2` visited first: `log 4 = 2·log 2`;
-- the builder reports `undefined`, the run refuses)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (.mul (q 2) (lg 2)) (lg 4))))))
  == "refused: the certificate does not build: a report on e + G"
-- the same zero with `log 4` written first: `visitOrderC` still visits `log 2` first (height 3 < 5)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (lg 4) (.mul (q 2) (lg 2)))))))
  == "refused: the certificate does not build: a report on e + G"
-- `log 4` and `log 8` with no `log 2`: `log 8 = (log 4)·3/2` has no integer rewrite, so two
-- rationally dependent constant steps: refused by `famOK` (famOK v0 tested integer relations only
-- and accepted such a pair; the guard above, before `visitOrderC`, found it)
#guard kind (run (q 1) (.add .x (.mul (q 0) (.add (lg 4) (lg 8)))))
  == "refused: the formal model's precondition (famOK) fails"
#guard (visitOrderC (Expr.add (lg 4) (lg 2))).take 2 = [2, 3]   -- `2`, `log 2` first
-- `4ˣ` written before `2ˣ`: `visitOrderC` visits `2ˣ` first, so `4ˣ = (2ˣ)²` is a rewrite
def four_x : Expr := .exp (.mul .x (lg 4))
#guard kind (run (.add four_x (.mul (q 0) two_x)) (.mul four_x (.inv (.mul (q 2) (lg 2)))))
  == "integral"
-- a real-only condition, certified
#guard kind (run (q 1) (.mul (.mul .x (.add (q 1) (lg 2))) (.inv (.add (q 1) (lg 2)))))
  == "integral"
-- a real-only condition that no precision of the schedule certifies (|e − q| < 10⁻⁶⁰)
def q60 : ℚ := 2.718281828459045235360287471352662497757247093699959574966967
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (ex 1) (q q60))))))
  == "refused: a side condition is not certified at the sample point at any precision"
#guard kind (run (q 1) (.add .x (.mul (q 0) (.inv (sub (ex 1) (q 2.718281828459045))))))
  == "integral"
-- `e¹` and `e^{1/2}` in either order: `visitOrder` visits the base `e^{1/2}` first, so
-- `e¹ = (e^{1/2})²` is a rewrite (no θ dependence)
#guard kind (run (.add (ex 1) (ex (1 / 2))) (.mul .x (.add (ex 1) (ex (1 / 2)))))
  == "integral"
#guard kind (run (.add (ex (1 / 2)) (ex 1)) (.mul .x (.add (ex (1 / 2)) (ex 1))))
  == "integral"
-- two constant `exp` steps (`e^{1/3}`, then `e^{1/2} = (e^{1/3})^{3/2}`: no integer rewrite): the θ are
-- rationals, so ℚ-dependent (famOK)
#guard kind (run (.add (ex (1 / 2)) (ex (1 / 3))) (.mul .x (.add (ex (1 / 2)) (ex (1 / 3)))))
  == "refused: the formal model's precondition (famOK) fails"
-- the log of a non-rational constant is a constant step famOK does not cover (refused; a
-- completeness loss: `1 + log 2` is multiplicatively independent of everything here)
#guard kind (run (.log (.add (q 1) (lg 2))) (.mul .x (.log (.add (q 1) (lg 2)))))
  == "refused: the formal model's precondition (famOK) fails"
-- `log(−1)`: a constant step with a dependent argument (famOK)
#guard kind (run (lg (-1)) (.mul .x (lg (-1))))
  == "refused: the formal model's precondition (famOK) fails"

/-! ## v2: the sample-point check (reviews M-1, M-2), its controls, and the review's probes -/

-- M-1's forgery (rule 9b, permanent): `0·x` hides `log(−2)`'s false real-only condition as an open
-- one. v1 answered `integral`; the sample-point check refuses it at every sample point.
def forgeM1 : Expr := .add .x (.mul (q 0) (.log (.add (q (-2)) (.mul (q 0) .x))))
#guard kind (integrateC (q 1) forgeM1 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) forgeM1 (1 / 2)) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) forgeM1 (-3)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- the forgery is near an honest certificate (rule 12): `G = x` is answered
#guard kind (integrateC (q 1) .x 2) == "integral"
-- and its condition is classed `openC` (the meaning's class is syntactic; the check is not)
#guard sideConds (q 1) forgeM1 .openC = [.logArg (.add (q (-2)) (.mul (q 0) .x))]
-- M-2's witness (rule 9b, permanent): `log(−1 − x²)`, false at every real `x`
def negSq : Expr := .log (.neg (.add (q 1) (.zpow .x 2)))
#guard kind (integrateC (.inv .x) (.add (.log .x) (.mul (q 0) negSq)) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) negSq)) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) negSq)) (-5)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- honest controls (rule 3): `∫ 1/x = log x` at `x₀ = 2` and `x₀ = 1/3`
#guard kind (integrateC (.inv .x) (.log .x) 2) == "integral"
#guard kind (integrateC (.inv .x) (.log .x) (1 / 3)) == "integral"
-- degenerate sample points (item 2): on `log`'s boundary, at a pole, outside the domain
#guard kind (integrateC (.inv .x) (.log .x) 0) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC (.inv .x) (.log .x) (-1)) ==
  "refused: a side condition is not certified at the sample point at any precision"
-- `e`'s own conditions are checked too (`1/(x − 2)` at its pole `x₀ = 2`; honest at `3`)
def eP : Expr := .inv (.add .x (q (-2)))
#guard kind (integrateC eP (.log (.add .x (q (-2)))) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC eP (.log (.add .x (q (-2)))) 3) == "integral"
-- `e`'s conditions alone (none in `G`): `log(−x)` is checked at `x₀ = 2` (refused) and `−3` (honest)
def eNeg : Expr := .add (q 1) (.mul (q 0) (.log (.neg .x)))
#guard kind (integrateC eNeg .x 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
#guard kind (integrateC eNeg .x (-3)) == "integral"
-- a condition that holds at `x₀` but is tight: `log(x − 2)` near `x₀ = 2 + 2⁻³⁰` needs a
-- neighbourhood narrower than 2⁻²⁴ (so a later precision of the schedule)
#guard kind (integrateC eP (.log (.add .x (q (-2)))) (2 + 1 / 2 ^ 30)) == "integral"
#guard kind (integrateC eP (.log (.add .x (q (-2)))) (2 + 1 / 2 ^ 200)) ==
  "refused: a side condition is not certified at the sample point at any precision"

-- review N-2: `nonzero (a⁻¹)` and `nonzero (a^k)`, `k < 0`, are structural (definedness gives
-- `a ≠ 0`); a nonnegative power of a non-structural argument is not
#guard structOK (.nonzero (.inv (.add (q 1) (lg 2)))) && structOK (.nonzero (.zpow (.add (q 1) (lg 2)) (-2)))
#guard !structOK (.nonzero (.zpow (.add (q 1) (lg 2)) 2)) && !structOK (.nonzero (.zpow (q 0) 3))

-- re-review (v2.1) M-1: the run-level guards on `K26` (R2 reaches the run) and its honest neighbour
def K26 : Expr := sub (.mul (q 1024) (ex (67 / 16))) (q (1131430796287 / 16777216))
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) (.log (.mul .x K26)))) 2) ==
  "refused: a side condition is not certified at the sample point at any precision"
def K26p : Expr := sub (.mul (q 1024) (ex (67 / 16))) (q (1131430796287 / 16777216 - 1 / 16))
#guard kind (integrateC (q 1) (.add .x (.mul (q 0) (.log (.mul .x K26p)))) 2) == "integral"

end Risch.Const.Tests
