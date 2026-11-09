import Risch
/-!
# ADR 0009: the checkers and the run (D1–D6)

The signed-off draft's tests (ADR 0009, Appendix B as at `7038316`), except D7's, which are in
`Test/G0Scaled.lean`: honest certificates, forgeries and load-bearing clauses for `checkParam`;
the source check `checkSrc`; refusals; end-to-end path tests through `risch` with hand-supplied
certificates (stand-ins for the S3 front end); the documented limits of the SymPy → source step;
and `unknown`'s pass-through with a constructed solver. Guards marked "KEEP in Test/" are the only
ones that kill a draft mutant (ADR 0009, Appendix C).
-/
namespace Risch.G0.Test
open Risch Risch.Run Risch.G0
open scoped Differential

local notation "x" => Lvl.x 0
abbrev t : Lvl 0 := Lvl.x 0   -- level 0's variable, read as `t` in certificates

/-- A radical-only input (no tower; the source integrand is `1`, stored as `1`). -/
def inp (n : ℕ) (a : Lvl 0) (coord : List (Lvl 0)) : G0Input :=
  ⟨n, a, coord, ⟨[], .rat 1⟩, 0, .base, 1⟩

/-! ## D3: honest certificates (non-vacuity; honest-input controls for the reject exit) -/
-- y² = x, t = y: x = t², y = t
#guard checkParam (inp 2 x [0, 1]) ⟨t ^ 2, t⟩
-- y² = x² + 1, t = x + y: x = (t² − 1)/(2t), y = (t² + 1)/(2t)
#guard checkParam (inp 2 (x ^ 2 + 1) [x, 1]) ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩
-- y³ = x/(x − 1), t = y: x = t³/(t³ − 1)
#guard checkParam (inp 3 (x / (x - 1)) [0, 1]) ⟨t ^ 3 / (t ^ 3 - 1), t⟩
-- y² = 3x + 5 (R-exp-345), t = y: x = (t² − 5)/3
#guard checkParam (inp 2 (3 * x + 5) [0, 1]) ⟨(t ^ 2 - 5) / 3, t⟩
-- n = 1 (a vacuous radical y = x² + 1), t = x
#guard checkParam (inp 1 (x ^ 2 + 1) [x]) ⟨t, t ^ 2 + 1⟩
-- the coordinate t = 2y is a different problem with its own honest certificate
#guard checkParam (inp 2 x [0, 2]) ⟨t ^ 2 / 4, t / 2⟩
-- degenerate but honest: n = 1, a = 0 (y = 0), t = x
#guard checkParam (inp 1 0 [x]) ⟨t, 0⟩
-- a trailing zero in the coordinate: the same problem, accepted
#guard checkParam (inp 2 x [0, 1, 0]) ⟨t ^ 2, t⟩

/-! ## D3: forgeries (rule 9b); each must be rejected -/
-- zero witnesses
#guard !checkParam (inp 1 0 [x]) ⟨0, 0⟩
#guard !checkParam (inp 2 x [0, 1]) ⟨0, 0⟩
-- wrong coordinate value: Y = −t
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 2, -t⟩
-- degree 4 with Y = t² (Yⁿ = a(X) holds, coord fails)
#guard !checkParam (inp 2 x [0, 1]) ⟨t ^ 4, t ^ 2⟩
-- the problem's coordinate t = 2y with the t = y certificate
#guard !checkParam (inp 2 x [0, 2]) ⟨t ^ 2, t⟩
-- empty coordinate
#guard !checkParam (inp 2 x []) ⟨t ^ 2, t⟩
-- a = 0, n = 2: Y = 0, and no X of degree 2 makes c₀(X) = t
#guard !checkParam (inp 2 0 [x]) ⟨t, 0⟩
-- a reparametrization (t ↦ 1/t) of an honest certificate
#guard !checkParam (inp 2 x [0, 1]) ⟨1 / t ^ 2, 1 / t⟩
-- a coordinate that does not generate (t = x + y, y² = x): nearest candidates
#guard !checkParam (inp 2 x [x, 1]) ⟨t ^ 2, t⟩
#guard !checkParam (inp 2 x [x, 1]) ⟨t, t⟩
-- a coordinate with a y-power ≥ n
#guard !checkParam (inp 2 x [0, 0, 1]) ⟨t, t⟩
-- a constant radicand (y³ = 2)
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noRad` (review R4)
#guard !checkParam (inp 3 2 [0, 1]) ⟨t ^ 3, t⟩

/-! ## D3: load-bearing clauses (forgeries that pass every check but one) -/
-- degree: y² = x² is geometrically reducible (y = ±x). X = Y = t passes the other checks.
#guard !checkParam (inp 2 (x ^ 2) [0, 1]) ⟨t, t⟩
#guard decide (t ^ 2 = subst t (x ^ 2)) && decide (evalCoord [0, 1] t t = x) && decide (degX t ≠ 2)
-- 1 ≤ n: n = 0, a = 1, constant X: Y⁰ = 1 = a(X), coord(X, Y) = t, deg X = 0 = n.
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noN` (review R4)
#guard !checkParam (inp 0 1 [0, 1]) ⟨5, t⟩
#guard decide (t ^ 0 = subst 5 (1 : Lvl 0)) && decide (evalCoord [0, 1] 5 t = x) && decide (degX 5 = 0)
-- the hazard the degree clause blocks: substituting a constant into a pole gives 0
#guard decide (subst 1 (1 / (x - 1)) = 0)

/-! ## The run: tags -/
def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"

#guard tag (rischG0With (fun _ => none) (inp 2 x [0, 1])) == "refused:noCertificate"
#guard tag (rischG0With (fun _ => some ⟨t ^ 4, t ^ 2⟩) (inp 2 x [0, 1])) == "refused:certificateRejected"

/-! ## Source expressions -/
open XYExpr in
/-- `x/y` etc. as source expressions. -/
abbrev X' := XYExpr.x
abbrev Y' := XYExpr.y
abbrev G (i : ℕ) := XYExpr.gen i
instance : Add XYExpr := ⟨.add⟩
instance : Mul XYExpr := ⟨.mul⟩
instance : Neg XYExpr := ⟨.neg⟩
instance : Sub XYExpr := ⟨fun a b => .add a (.neg b)⟩
instance : OfNat XYExpr n := ⟨.rat n⟩
def inv' (e : XYExpr) : XYExpr := .inv e

/-! ## Path tests (end to end, through v1's `risch`). The certificate is hand-supplied: a
stand-in for S3's producer (checklist item 6). -/
-- R-exp-345: ∫ exp(√(3x+5)) dx. Source: θ₀ = exp(y), f = θ₀. Stored: ℚ(t)(e^t), f = e^t.
def P345 : G0Input := ⟨2, 3 * x + 5, [0, 1], ⟨[⟨.exp, Y'⟩], G 0⟩,
  1, Tower.base.snoc (.exp (Lvl.x 0)), Lvl.t 0⟩
#guard checkSrc P345 ⟨(t ^ 2 - 5) / 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345) == "integral"
-- ∫ eˣ/√x dx. Source: θ₀ = exp(x), f = θ₀/y. Stored: ℚ(t)(e^{t²}), f = e^{t²}/t.
def PGauss : G0Input := ⟨2, x, [0, 1], ⟨[⟨.exp, X'⟩], G 0 * inv' Y'⟩,
  1, Tower.base.snoc (.exp (Lvl.x 0 ^ 2)), Lvl.t 0 / Lvl.up (Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGauss) == "notElementary"
-- ∫ √(x²+1) dx, t = x + y: source f = y; stored f = Y(t) = (t²+1)/(2t)
def PSqrt : G0Input := ⟨2, x ^ 2 + 1, [x, 1], ⟨[], Y'⟩, 0, .base,
  (Lvl.x 0 ^ 2 + 1) / (2 * Lvl.x 0)⟩
#guard tag (rischG0With (fun _ => some ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩) PSqrt) == "integral"
-- R-log-468: ∫ x^{1/3} log x dx. y³ = x, t = y. Source: θ₀ = log(x), f = y·θ₀.
-- Stored literally (no rewriting): ℚ(t)(log(t³)), f = t·θ₀. (Draft v1 stored log t, f = 3tθ.)
def P468 : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, X'⟩], Y' * G 0⟩,
  1, Tower.base.snoc (.log (Lvl.x 0 ^ 3) (by simp [Lvl.x_ne_zero])), Lvl.up (Lvl.x 0) * Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468) == "integral"
-- an irregular stored tower (ℚ(t)(log 1)): v1's `invalidTower`, passed through
def PInv : G0Input := ⟨2, x, [0, 1], ⟨[⟨.log, 1⟩], G 0⟩,
  1, Tower.base.snoc (.log 1 one_ne_zero), Lvl.t 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PInv) == "invalidTower"
-- the zero integrand
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) ⟨2, x, [0, 1], ⟨[], 0⟩, 0, .base, 0⟩) == "integral"
-- R-log-524 and R-log-225 (rubi_expected: notElementary; review F2)
def P524 : G0Input := ⟨2, x, [0, 1], ⟨[⟨.log, 1 + Y' - X'⟩], G 0 * inv' X'⟩,
  1, Tower.base.snoc (.log (1 + t - t ^ 2) (by decide +kernel)), Lvl.t 0 / Lvl.up (t ^ 2)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) P524) == "notElementary"
def X225 : Lvl 0 := t ^ 2 / (2 * t - 1)
def P225 : G0Input := ⟨2, x ^ 2 - x, [x, 1], ⟨[⟨.log, 4 * X' + 4 * Y' - 1⟩], G 0 * inv' X'⟩,
  1, Tower.base.snoc (.log (4 * t - 1) (by decide +kernel)), Lvl.t 0 / Lvl.up X225⟩
#guard tag (rischG0With (fun _ => some ⟨X225, (t ^ 2 - t) / (2 * t - 1)⟩) P225) == "notElementary"

/-! ## D3a: the source check (review F1) -/
-- honest controls: every path input passes
#guard checkSrc PGauss ⟨t ^ 2, t⟩ && checkSrc PSqrt ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩
#guard checkSrc P468 ⟨t ^ 3, t⟩ && checkSrc P524 ⟨t ^ 2, t⟩
-- a dropped factor in the STORED form: PGauss's source with stored f = e^{t²} (v1 answered
-- `integral`). The check catches disagreement between source and stored form only; the same bug
-- made in the source passes (documented limits, below).
def PGaussBug : G0Input := { PGauss with f := Lvl.t 0 }
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGaussBug) == "refused:sourceMismatch"
-- a rewritten step argument: R-log-468 with log x stored as 3·log t (draft v1's P468)
def P468v1 : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, X'⟩], Y' * G 0⟩,
  1, Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0)), Lvl.up (Lvl.x 0) * (3 * Lvl.t 0)⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468v1) == "refused:sourceMismatch"
-- the log constant (review F1; the review's eˣ/x − eˣ/(x + log x − 3·log y) needs a depth-3
-- tower with division, about 4 min per guard, so the test uses its core): f = log x − 3·log y,
-- y³ = x, t = y. Analytically 0 for x > 0; formally a constant fixed by no step.
def LogSrc : Source := ⟨[⟨.log, X'⟩, ⟨.log, Y'⟩], G 0 - 3 * G 1⟩
-- (i) merged (log x ↦ 3·log t, one stored step, f = 0): refused
def PLogMerged : G0Input := ⟨3, x, [0, 1], LogSrc, 1,
  Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0)), 0⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) PLogMerged) == "refused:sourceMismatch"
-- (i′) merged with two steps, the first rewritten to log t: refused at step 0
def PLogMerged2 : G0Input := ⟨3, x, [0, 1], LogSrc, 2,
  (Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))).snoc
    (.log (Lvl.up (Lvl.x 0)) (by simp [Lvl.x_ne_zero])),
  Lvl.up (Lvl.t 0) - 3 * Lvl.t 1⟩
#guard !checkSrc PLogMerged2 ⟨t ^ 3, t⟩
-- (ii) literal: steps log(t³), log(t): passes the check; v1 finds the relation
def PLogLiteral : G0Input := ⟨3, x, [0, 1], LogSrc, 2,
  (Tower.base.snoc (.log (Lvl.x 0 ^ 3) (by simp [Lvl.x_ne_zero]))).snoc
    (.log (Lvl.up (Lvl.x 0)) (by simp [Lvl.x_ne_zero])),
  Lvl.up (Lvl.t 0) - 3 * Lvl.t 1⟩
#guard checkSrc PLogLiteral ⟨t ^ 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) PLogLiteral) == "invalidTower"
-- forgeries against checkSrc
-- a step argument that uses its own generator (θ₀ = exp(θ₀)): rejected by its value
#guard !checkSrc { P345 with src := ⟨[⟨.exp, G 0⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- honest: an argument that names its own generator and cancels it (exp(y + θ₀ − θ₀)) has the
-- stored value and is accepted, with the same meaning (review R3: only values are checked)
#guard checkSrc { P345 with src := ⟨[⟨.exp, Y' + G 0 - G 0⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- the wrong kind (log for exp)
-- KEEP in Test/ (S4): the only guard that kills draft mutant `noKind` (review R4)
#guard !checkSrc { P345 with src := ⟨[⟨.log, Y'⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- too few source steps, and too many
#guard !checkSrc { P345 with src := ⟨[], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
#guard !checkSrc { P345 with src := ⟨[⟨.exp, Y'⟩, ⟨.exp, Y'⟩], G 0⟩ } ⟨(t ^ 2 - 5) / 3, t⟩
-- an inverse of zero in the source, stored f = 0
-- KEEP in Test/ (S4): the only guard that kills draft mutant `invNoZero` (review R4)
#guard !checkSrc ⟨2, x, [0, 1], ⟨[], inv' (X' - X')⟩, 0, .base, 0⟩ ⟨t ^ 2, t⟩
-- a generator index beyond the tower
#guard !checkSrc ⟨2, x, [0, 1], ⟨[], G 0⟩, 0, .base, 0⟩ ⟨t ^ 2, t⟩

/-! ## The documented limit: radical merges stay in the untrusted translation.
`√(x(x+1))` versus `x·√((x+1)/x)`, `y² = (x+1)/x`: the front end must refuse two radicands (S3).
If it merges anyway, both signs are consistent `XYExpr`s and both pass `checkSrc`; the answers
differ. The statements speak about the `XYExpr`, which is why the merge rule is a front-end rule. -/
def Xs : Lvl 0 := 1 / (t ^ 2 - 1)
def SignSrc (s : XYExpr) : Source :=
  ⟨[⟨.exp, X'⟩], G 0 * inv' X' - G 0 * inv' (X' + s * X' * Y' - X' * Y')⟩
def PSign (s : XYExpr) (f : Lvl 1) : G0Input :=
  ⟨2, (x + 1) / x, [0, 1], SignSrc s, 1, Tower.base.snoc (.exp Xs), f⟩
def fMinus : Lvl 1 := Lvl.t 0 / Lvl.up Xs - Lvl.t 0 / (Lvl.up Xs - 2 * Lvl.up Xs * Lvl.up t)
#guard checkSrc (PSign 1 0) ⟨Xs, t⟩ && checkSrc (PSign (-1) fMinus) ⟨Xs, t⟩
#guard tag (rischG0With (fun _ => some ⟨Xs, t⟩) (PSign 1 0)) == "integral"
#guard tag (rischG0With (fun _ => some ⟨Xs, t⟩) (PSign (-1) fMinus)) == "notElementary"

/-! ## Documented limits of the SymPy → source step (review R1). Each passes every check with
two different answers; front-end rule 1 (syntactic) and S3's numerical cross-check must refuse
them, and S3 keeps these inputs as the cross-check's negative controls. -/
-- (a) one radicand up to square factors: ∫ eˣ·(√(x³) − x·√x)/x² dx, y² = x. √(x³) = x·√x on
-- x > 0 and −x·√x on x < 0. Rule 1 refuses: `x³` and `x` are different base expressions.
def BrSrc (s : XYExpr) : Source := ⟨[⟨.exp, X'⟩], G 0 * (s * X' * Y' - X' * Y') * inv' (X' * X')⟩
def PBr (s : XYExpr) (f : Lvl 1) : G0Input := ⟨2, x, [0, 1], BrSrc s, 1, Tower.base.snoc (.exp (t ^ 2)), f⟩
#guard checkSrc (PBr 1 0) ⟨t ^ 2, t⟩ && checkSrc (PBr (-1) (-2 * Lvl.t 0 / Lvl.up t)) ⟨t ^ 2, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) (PBr 1 0)) == "integral"
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) (PBr (-1) (-2 * Lvl.t 0 / Lvl.up t))) == "notElementary"
-- (b) a dropped factor made in the SOURCE (∫ eˣ/√x written as ∫ eˣ): consistent, passes
def PGaussSrcBug : G0Input := ⟨2, x, [0, 1], ⟨[⟨.exp, X'⟩], G 0⟩,
  1, Tower.base.snoc (.exp (t ^ 2)), Lvl.t 0⟩
#guard checkSrc PGaussSrcBug ⟨t ^ 2, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 2, t⟩) PGaussSrcBug) == "integral"
-- (b′) a step rewrite made in the SOURCE (log x written as 3·log y): passes
def P468SrcRw : G0Input := ⟨3, x, [0, 1], ⟨[⟨.log, Y'⟩], 3 * Y' * G 0⟩,
  1, Tower.base.snoc (.log t (by decide +kernel)), 3 * Lvl.up t * Lvl.t 0⟩
#guard checkSrc P468SrcRw ⟨t ^ 3, t⟩
#guard tag (rischG0With (fun _ => some ⟨t ^ 3, t⟩) P468SrcRw) == "integral"

/-! ## `unknown`: pass-through with a constructed solver (review F4; no end-to-end input exists:
after ADR 0007, no recorded input makes `risch` answer `unknown`). -/
def fakeSolve : ∀ {k : ℕ} (T : Tower k) (g : Lvl k), RischResult T g
  | _, .snoc T (.exp b), _ => .unknown (.parametricLogDeriv [askAt T b 0 .degreeBound 0] (by simp))
  | _, _, _ => .unknown .notYetImplemented
#guard tag (rischG0Core fakeSolve (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345) == "unknown 1"
#guard tag (rischG0Core fakeSolve
  (fun _ => some ⟨(t ^ 2 - 1) / (2 * t), (t ^ 2 + 1) / (2 * t)⟩) PSqrt) == "unknown other"
-- refusals come before the solver: the constructed solver is not reached
#guard tag (rischG0Core fakeSolve (fun _ => some ⟨t ^ 2, t⟩) PGaussBug) == "refused:sourceMismatch"
#guard tag (rischG0Core fakeSolve (fun _ => none) P345) == "refused:noCertificate"
-- the cited question is about the stored tower's exp step (j = 0)
#guard match rischG0Core fakeSolve (fun _ => some ⟨(t ^ 2 - 5) / 3, t⟩) P345 with
  | .answer _ _ _ (.unknown (.parametricLogDeriv [q] _)) => q.j == 0
  | _ => false

end Risch.G0.Test
