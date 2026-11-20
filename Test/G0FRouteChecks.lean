import Risch.G0F.Route

/-! # ADR 0031 amendment R: `routeExpr5`'s tests

Appendix B of `notes/decisions/0031-amendment-R-routing.md` (signed off by the lead, 2026-11-16, as
draft v3), verbatim below this header. -/


namespace Risch.G0F.Route.Tests

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.Hyp CompPoly

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def prF0 : ProducerF := fun _ => none

/-- `A^c` as the corpus's sugar writes it. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))

/-- The route an answer took. -/
def kind5 {e : Expr} : Routed5 e → String
  | .base (.base (.base (.base (.direct (.report ..))))) => "base report"
  | .base (.base (.base (.base (.g0 ..)))) => "base g0"
  | .base (.base (.hyp _ _ _ _ _ (.integral ..))) => "base norm hyp integral"
  | .base (.base (.hyp _ _ _ _ _ (.notElementary ..))) => "base norm hyp notElementary"
  | .base _ => "base other"
  | .g0f _ (.integral ..) => "g0f integral"
  | .g0f _ (.refused _) => "g0f refused"

/-- The kind of ADR 0008's report under `routeExpr5`'s `base` (v2, review H-1), `-` otherwise. -/
def repKind {e : Expr} : Routed5 e → String
  | .base (.base (.base (.base (.direct (.report _ o _))))) =>
    match o.kind with
    | .undefined => "undefined" | .logConst => "logConst" | .expConst => "expConst"
    | .rootOverLog => "rootOverLog" | .expPair => "expPair" | .logPair => "logPair"
  | _ => "-"

/-! ### The translation (RF1) -/

/-- `x·√(x+1)` (the spike's control `ctl:g0-a`). -/
def eA : Expr := .mul .x (rpow (.add .x (.rat 1)) (1/2))
#guard reprStr (toG0F eA) ==
  reprStr (some (⟨[⟨.add .x (.rat 1), 2⟩], .mul .x (.root 0)⟩ : G0FInput))
-- one node per (radicand as written, q): the same radical twice, and another index on the same radicand
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (3/2)))).map (·.nodes.length)) = some 1
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (1/3)))).map (·.nodes.length)) = some 2
-- a radicand written differently is another node (syntactic identity, the lead's answer 1)
#guard ((toG0F (.add (rpow (.add .x (.rat 1)) (1/2)) (rpow (.add (.rat 1) .x) (1/2)))).map
  (·.nodes.length)) = some 2
-- nested: the inner node comes first, and the outer base names it
#guard reprStr (toG0F (rpow (.add .x (rpow .x (1/2))) (1/3))) ==
  reprStr (some (⟨[⟨.x, 2⟩, ⟨.add .x (.root 0), 3⟩], .root 1⟩ : G0FInput))
-- v2 (review L-3): the same radicand under index 2, then 4: two nodes, the second with q = 4
#guard ((toG0F (.add (rpow .x (1/2)) (rpow .x (1/4)))).map fun i => i.nodes.map (·.q)) = some [2, 4]
-- negative exponent: an inverse
#guard reprStr (toG0F (rpow .x (-3/2))) ==
  reprStr (some (⟨[⟨.x, 2⟩], .inv (.pow (.root 0) 3)⟩ : G0FInput))
-- exponent −1/q: the inverse of the root
#guard reprStr (toG0F (rpow .x (-1/2))) ==
  reprStr (some (⟨[⟨.x, 2⟩], .inv (.root 0)⟩ : G0FInput))
-- degenerate: an integer power `exp(2·log x)` is no node; with no node at all, no input
#guard (toG0F (rpow .x 2)).isNone
#guard (toG0F (rpow .x 0)).isNone
#guard (toG0F (.inv (.add .x (.rat 1)))).isNone
-- outside the class: exp, log, exp(c·u) with u not a log, a non-rational coefficient
#guard (toG0F (.mul (.exp .x) (rpow .x (1/2)))).isNone
#guard (toG0F (.mul (.log .x) (rpow .x (1/2)))).isNone
#guard (toG0F (.exp (.mul (.rat (1/2)) .x))).isNone
#guard (toG0F (.exp (.mul .x (.log .x)))).isNone

/-! ### The run: the end-to-end path, the fall-backs, and conservativity (checklist item 11) -/

/-- G0-F's certificate for `toG0F eA` (from scripts/g0f_producer.py; untrusted, checked). -/
def cA : G0FCert := ⟨[], [⟨[(qq 0 (-1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0) ^ 2), (qq 0 (0)), (qq 0 (1))],
  [(qq 0 (0)), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], (qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)),
  (qq 0 (1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0))⟩]⟩
def prFA : ProducerF := fun _ => some cA
def inpA : G0FInput := (toG0F eA).getD default
#guard checkG0F inpA cA
#guard (runG0F prFA inpA).tag == "integral"

-- the end-to-end path: routeExpr4 has no verdict (ADR 0008's report), so routeExpr5 answers through g0f
#guard (routeExpr4 pr0 pr20 eA).verdict = none
#guard kind5 (routeExpr5 pr0 pr20 prFA eA) = "g0f integral"
#guard (routeExpr5 pr0 pr20 prFA eA).verdict = some true
-- the fall-backs: no certificate, or a forgery near the honest one, gives routeExpr4's answer back
#guard kind5 (routeExpr5 pr0 pr20 prF0 eA) = "base report"
def cAbadX : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with X := fa.X + 1 }⟩
def cAbadW : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with W := fa.W + 1 }⟩
def cAbadF : G0FCert := ⟨cA.invs, cA.factors.map fun fa => { fa with F := (fa.F.headD 0 + 1) :: fa.F.tail }⟩
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadX) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadW) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some cAbadF) eA) = "base report"
-- no translation: routeExpr4's answer (honest input `x`, answered by integrateExpr)
#guard (toG0F .x).isNone
#guard (routeExpr5 pr0 pr20 prFA .x).verdict = some true
#guard kind5 (routeExpr5 pr0 pr20 prFA .x) = "base other"

-- the end-to-end example's report is the one the allowlist admits (RF2b)
#guard repKind (routeExpr5 pr0 pr20 prF0 eA) = "rootOverLog"

/-! ### v2, review H-1: the allowlist keeps an `undefined` report (RF8a)

`√(x − x)` and `√0`: ADR 0008 reports `undefined` (proved: `e` is defined in no structure), and a
certificate passing `checkG0F` exists (`F = w` twice: `w²` annihilates the root of `0`). v1 answered
`g0f integral` here. -/
def eU1 : Expr := rpow (.add .x (.neg .x)) (1/2)
def eU3 : Expr := rpow (.rat 0) (1/2)
def fW : Factor := ⟨[0, 1], [Lvl.x 0], Lvl.x 0, 0⟩
def cU1 : G0FCert := ⟨[], [fW, fW]⟩
#guard checkG0F ((toG0F eU1).getD default) cU1
#guard checkG0F ((toG0F eU3).getD default) cU1
#guard repKind (routeExpr5 pr0 pr20 (fun _ => some cU1) eU1) = "undefined"
#guard (routeExpr5 pr0 pr20 (fun _ => some cU1) eU1).verdict = none
#guard repKind (routeExpr5 pr0 pr20 (fun _ => some cU1) eU3) = "undefined"
#guard (routeExpr5 pr0 pr20 (fun _ => some cU1) eU3).verdict = none

/-! ### v2, review N-1: permanent forgeries and degenerate certificates (rule 9b) -/
-- cross-input: `cA` (for `x·√(x+1)`) offered for `x·√(x+2)` and for `√(x+1)`
def eA2 : Expr := .mul .x (rpow (.add .x (.rat 2)) (1/2))
def eA3 : Expr := rpow (.add .x (.rat 1)) (1/2)
#guard kind5 (routeExpr5 pr0 pr20 prFA eA2) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 prFA eA3) = "base report"
-- degenerate: the empty certificate, a zero factor, `X` scaled by 0
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨[], []⟩) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨[], [⟨[0], [0], 0, 0⟩]⟩) eA) = "base report"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors.map fun fa => { fa with X := 0 * fa.X }⟩) eA) = "base report"
-- accepted, correctly (the same curve and map): trailing zeros in `F` and the coordinate, a duplicated factor
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors.map fun fa =>
  { fa with F := fa.F ++ [0], coord := fa.coord ++ [0] }⟩) eA) = "g0f integral"
#guard kind5 (routeExpr5 pr0 pr20 (fun _ => some ⟨cA.invs, cA.factors ++ cA.factors⟩) eA) = "g0f integral"

/-- **Checklist item 11.** ADR 0014's G0 producer for `eA` (the spike's control, generated by
scripts/run_route_corpus.py): `routeExpr4` answers `eA` through it, and G0-F would answer too
(`prFA`, above); `routeExpr5` keeps routeExpr4's answer and route. -/
def prA : Producers :=
  ⟨fun _ => some (⟨[(qq 0 (0)), (qq 0 (1))], 1, (Tower.base.snoc (logS ((qq 0 (1) * (tl 0) ^ 2)))),
    (qq 1 (1) * (tl 1) ^ 3) + (qq 1 (-1) * (tl 1))⟩, ⟨(qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)),
    (qq 0 (1) * (tl 0))⟩), fun _ => none, fun _ => none⟩
#guard (routeExpr4 prA pr20 eA).verdict = some true
#guard kind5 (routeExpr5 prA pr20 prFA eA) = "base g0"
#guard (routeExpr5 prA pr20 prFA eA).verdict = some true

/-- Checklist item 11, ADR 0024's normalized Hyp route (amendment R's review M-1 inputs). Both are
in G0-F's translation class and `routeExpr5` keeps the producer-backed answers. These two cannot
catch an override (v3, re-review M-1′): their integrands have a nonzero radical coefficient, so they
lie outside `ℚ(x)` on a genus-1 curve and no certificate passes `checkG0F` on them. The override
guard for this route is `eZn2` below (a zero radical coefficient: the integrand lies in `ℚ(x)`, and
G0-F certifies it). -/
def aN : Expr := .mul (.add (.zpow .x 3) (.rat 1)) (.zpow .x (-2))
def eHn : Expr := .mul .x (rpow aN (1/2))
def sHn : HypStored := ⟨((0 : Lvl 0)), ((1 : Lvl 0))⟩
def cHn : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * (Lvl.x 0) ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .incons [(-5/2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]⟩
def prHn : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHn, cHn)⟩
def eHi : Expr := .mul (.mul (.rat (3/2)) .x) (rpow aN (-1/2))
def sHi : HypStored := ⟨((0 : Lvl 0)), (((3 : Lvl 0) * (Lvl.x 0) ^ 2) / ((2 : Lvl 0) * (Lvl.x 0) ^ 3 + (2 : Lvl 0)))⟩
def cHi : HypCert := ⟨((1 : Lvl 0)), (((-1 : Lvl 0) * (Lvl.x 0) ^ 1) / ((3 : Lvl 0))), ((0 : Lvl 0)), .sol ((1 : Lvl 0))⟩
def prHi : Producers := ⟨fun _ => none, fun _ => none, fun _ => some (sHi, cHi)⟩
#guard (toG0F eHn).isSome
#guard (toG0F eHi).isSome
#guard (routeExpr5 prHn pr20 prFA eHn).verdict = some false
#guard kind5 (routeExpr5 prHn pr20 prFA eHn) = "base norm hyp notElementary"
#guard (routeExpr5 prHi pr20 prFA eHi).verdict = some true
#guard kind5 (routeExpr5 prHi pr20 prFA eHi) = "base norm hyp integral"

end Risch.G0F.Route.Tests

/-! ### v3, re-review M-1′: item 11 on the Hyp, HypB, HypK and G0K routes

A route answers through its producer on an input whose integrand lies in `ℚ(x)` (the radical's
coefficient is zero: `√P − √P`), so G0-F has a passing certificate too (`F = w`, `W = 0`). Each
guard shows the certificate passes, that G0-F answers when the route's producer is absent (so the
guard can see an override), and that `routeExpr5` keeps the route. The re-review's `eZn2` (ADR
0024's normalized Hyp route; its `lean/ExtraGuard.lean`, verbatim apart from names) and the same
pattern for ADR 0017's HypB, HypK (over `ℚ(√2)`) and G0K (over `ℚ(i)`, the parametrization of
`Test/Route2G0k01.lean`'s entry 620, with the zero integrand's integral `0`). -/

namespace Risch.G0F.Route.TestsZ

open Risch Risch.Run Risch.Build Risch.NLM Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route
open Risch.G0F.Route.Tests Risch.Hyp Risch.G0K Risch.HypK CompPoly

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare ((2) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

/-- The route under `routeExpr5`. -/
def via {e : Expr} : Routed5 e → String
  | .base (.base (.hyp ..)) => "base norm hyp"
  | .base (.base (.base (.g0k ..))) => "base g0k"
  | .base (.base (.base (.hypB ..))) => "base hypB"
  | .base (.base (.base (.hypK ..))) => "base hypK"
  | .base _ => "base other"
  | .g0f _ _ => "g0f"

/-- G0-F's certificate for an integrand in `ℚ(x)` equal to `0`: `F = w`, `X = s`, `W = 0`. -/
def cFz : G0FCert := ⟨[], [⟨[0, 1], [Lvl.x 0], Lvl.x 0, 0⟩]⟩
def prFz : ProducerF := fun _ => some cFz

-- ADR 0024's normalized Hyp route (the re-review's guard)
def eZn2 : Expr := .add (rpow aN (1/2)) (.neg (rpow aN (1/2)))
def prZn : Producers := ⟨fun _ => none, fun _ => none,
  fun _ => some (⟨0, 0⟩, ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, .sol 0⟩)⟩
#guard checkG0F ((toG0F eZn2).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eZn2) = "g0f"
#guard (routeExpr5 prZn pr20 prFz eZn2).verdict = some true
#guard kind5 (routeExpr5 prZn pr20 prFz eZn2) = "base norm hyp integral"

-- ADR 0017's HypB and HypK on `√P − √P`, `P = x³ + 1` (Bézout `1`, `−x/3`)
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
def eP : Expr := .add (rpow P3 (1/2)) (.neg (rpow P3 (1/2)))
def pr2B : Producers2 := ⟨fun _ => none,
  fun _ => some (⟨0, 0⟩, some ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, .sol 0⟩,
    ⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, []⟩),
  fun _ => none, fun _ => none⟩
def pr2K : Producers2 := ⟨fun _ => none, fun _ => none,
  fun _ => some (⟨0, 0⟩, { d := 2, c := (⟨1, (-1 : Lvl 0) * (Lvl.x 0) / 3, 0, []⟩ : HypLogCertK (QF 2)) }),
  fun _ => none⟩
#guard checkG0F ((toG0F eP).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eP) = "g0f"
#guard via (routeExpr5 pr0 pr2B prFz eP) = "base hypB"
#guard (routeExpr5 pr0 pr2B prFz eP).verdict = some true
#guard via (routeExpr5 pr0 pr2K prFz eP) = "base hypK"
#guard (routeExpr5 pr0 pr2K prFz eP).verdict = some true

-- ADR 0012/0017's G0K on `√a − √a`, `a = −4x² − 9` (no rational point; over `ℚ(i)`)
def aG : Expr := .add (.mul (.rat (-4)) (.zpow .x 2)) (.mul (.rat (-1)) (.rat 9))
def eG : Expr := .add (rpow aG (1/2)) (.neg (rpow aG (1/2)))
def gkW : G0KWitness (QF (-1)) := ⟨((cc (⟨(0 : ℚ), (1/4 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(0 : ℚ), (9/4 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)), ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-9/2 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)), some { v := (show Frac (QF (-1)) from ((cc (⟨(-1/57344 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 14 + cc (⟨(-27/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 12 + cc (⟨(-27/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 10 + cc (⟨(3645/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 8 + cc (⟨(-32805/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 6 + cc (⟨(19683/8192 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(1594323/40960 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(4782969/57344 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 7))).1, logs := [] }⟩
def gkS0 : G0KStored (-1) := ⟨[(cc (⟨(0 : ℚ), (-2 : ℚ)⟩ : QF (-1)) * tt), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)))], 0⟩
def pr2G : Producers2 :=
  ⟨fun _ => some { d := (-1), s := gkS0, w := ⟨gkW.X, gkW.Y, some ⟨0, []⟩⟩ }, fun _ => none,
    fun _ => none, fun _ => none⟩
#guard checkG0F ((toG0F eG).getD default) cFz
#guard via (routeExpr5 pr0 pr20 prFz eG) = "g0f"
#guard via (routeExpr5 pr0 pr2G prFz eG) = "base g0k"
#guard (routeExpr5 pr0 pr2G prFz eG).verdict = some true

end Risch.G0F.Route.TestsZ


/-! ### v2, review M-1: checklist item 11 on ADR 0017's Sq route, with an honest G0-F certificate

`√(1 − x)·√(x + 1)` (Rubi `1.1.1.2 (a+b x)^m (c+d x)^n.m:1661`; `Test/Route2Sq01.lean`'s entry, its
producers verbatim): `routeExpr2` answers `sq integral` through ADR 0016's producer; G0-F's producer
certifies `toG0F e` too (`cF`, from `scripts/g0f_producer.py` on the printed input), so G0-F **could**
answer, and `routeExpr5` keeps the Sq route. Routes with no such input: ADR 0012's G0K (conics
without a rational point: no ℚ-parametrization; G0K's producer refuses a conic where it finds a
point), the Hyp routes HypB, HypK and ADR 0024's normalized ones (genus `≥ 1`), and ADR 0010's
`sub` (its problems live over an `exp`/`log` atom, which `toG0F` refuses). Measured on every
recorded `integral` answer in `Test/`: Sq 40 of 40 tried certified; G0K 0 of 122, HypB 0 of 74,
HypK 0 of 45; `sub`, `g0` in `Test/RouteCorpus*` 0 of 50 translated. -/

namespace Risch.G0F.Route.TestsSq

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt
open Risch.Route CompPoly Risch.G0F Risch.G0F.Route

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
local notation "X" => Lvl.x 0

def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

def via5 {e : Expr} : Routed5 e → String
  | .base (.base (.base (.sq ..))) => "base sq"
  | .base _ => "base other"
  | .g0f _ _ => "g0f"

-- sq:1.1.1.2 (a+b x)^m (c+d x)^n.m:1661: `sqrt(1 - x)*sqrt(x + 1)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x))))) (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add Risch.Build.Expr.x (Risch.Build.Expr.rat ((1 : ℚ) / 1)))))))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def sqIn : SqInput := ⟨[((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0)), ((1 : Lvl 0) * X ^ 1 + (1 : Lvl 0))], (.mul (.y 0) (.y 1)), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), ((1 : Lvl 0))]⟩

def sqC : SqCert := ⟨⟨[(((0 : Lvl 0)), ((-1 : Lvl 0))), (((0 : Lvl 0)), ((1 : Lvl 0)))], [((((1 : Lvl 0)) / ((2 : Lvl 0))), (((1 : Lvl 0)) / ((2 : Lvl 0))))]⟩, [.zero, .zero, .zero, (g0c sqIn 3 (((-2 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) (((-1 : Lvl 0) * X ^ 2 + (1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) [(((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1))])], none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), ((1 : Lvl 0))]⟩, sqC)⟩

def cF : G0FCert := ⟨[], [⟨[(qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)), (qq 0 (0)), (qq 0 (1))], [((qq 0 (-1))) / ((qq 0 (1) * (tl 0))), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], ((qq 0 (-2) * (tl 0))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))), ((qq 0 (-1) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1)))⟩]⟩

#guard (routeExpr4 pr pr2 e).verdict = some true
#guard checkG0F ((toG0F e).getD default) cF
#guard (runG0F (fun _ => some cF) ((toG0F e).getD default)).tag == "integral"
#guard via5 (routeExpr5 pr pr2 (fun _ => some cF) e) = "base sq"
#guard (routeExpr5 pr pr2 (fun _ => some cF) e).verdict = some true

end Risch.G0F.Route.TestsSq
