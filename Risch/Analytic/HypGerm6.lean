import Risch.Analytic.TrigGerm2
import Risch.GCRoute.Sound

/-!
# ADR 0070 U6 (§14.10): the Hyp family's germ readings, lifted to `routeExpr6`

The tool calls `routeExpr6` (ADR 0070 §14.5, item 1) and cites, for a routed `integral` answer, its route's germ
reading (§14.5, item 5). The library states the Hyp family's readings for `routeExpr3` (the A7 headlines
`hyp_germ3`, `hypB_germ3`, `hypK_germ3` on the normalized problem; `…_germ3_base` on `routeExpr2`'s problem) and lifts
the normalized ones to `routeExpr5` (A5b-L, `hyp_germ5` …). Here each is lifted to `routeExpr6`'s `.base` answers
(`GCRoute.routeExpr6_base_eq`, then `routeExpr5_base_base_eq`): **no new mathematics**, the conclusions are the A7
headlines' (`HypGermReads`, `HypBGermReads`, `HypKGermReads`) verbatim.
-/

namespace Risch.Analytic.A5b

open Risch Risch.Analytic Risch.Analytic.Alg Risch.Build Risch.G0 Risch.Hyp Risch.HypK
open Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I Risch.GCRoute
open scoped Differential

section Lifts6

/-- `routeExpr6`'s `.base (.base (.base r))` answer is `routeExpr3`'s. -/
theorem routeExpr6_base3_eq (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC)
    (e : Expr) (r : Routed3 e) (h : routeExpr6 pr pr2 prF prG e = .base (.base (.base r))) :
    routeExpr3 pr pr2 e = r :=
  routeExpr5_base_base_eq pr pr2 prF e r (routeExpr6_base_eq pr pr2 prF prG e h).symm

/-- **A7-H lifted to `routeExpr6`** (the normalized problem). -/
theorem hyp_germ6 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D :=
  hyp_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

/-- **A7-H0 lifted to `routeExpr6`** (`routeExpr`'s Hyp answer on `toXY`'s problem). -/
theorem hyp_germ6_base (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (p.toHyp s) f L D :=
  hyp_germ3_base z₀ pr pr2 e p hp hk' hn s r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

/-- **A7-B lifted to `routeExpr6`** (the normalized problem). -/
theorem hypB_germ6 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypB_germ3 z₀ pr pr2 e p hp nq hq s r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

/-- **A7-B0 lifted to `routeExpr6`** (`routeExpr2`'s HypB answer). -/
theorem hypB_germ6_base (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (p.toHyp s) f L D :=
  hypB_germ3_base z₀ pr pr2 e p hp hk' hn s r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

/-- **A7-K lifted to `routeExpr6`** (the normalized problem). -/
theorem hypK_germ6 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D :=
  hypK_germ3 z₀ pr pr2 e p hp nq hq s o r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

/-- **A7-K0 lifted to `routeExpr6`** (`routeExpr2`'s HypK answer). -/
theorem hypK_germ6_base (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (p.toHyp s) f L D :=
  hypK_germ3_base z₀ pr pr2 e p hp hk' hn s o r (routeExpr6_base3_eq pr pr2 prF prG e _ hr) hf L D hk

end Lifts6

end Risch.Analytic.A5b
