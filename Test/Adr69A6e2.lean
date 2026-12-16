import Risch.Analytic.G0Cross

/-! # ADR 0069 §24 (A6e-2): tests

* **Non-vacuity of A6e-2-R** (§24.6 item 10): `R-log-434`, `log(x)/√x` (the smallest of the 22), on `J = (0, ∞)` with
  the principal branches: `KHypsK` holds at every point (from ADR 0026's real conditions, decided in the kernel), so
  `g0_cross_of_hyps` applies. `toXY` gives the `.g0` kind (kernel). **Stand-in (checklist 6):** the route's answer
  (`hr`) is a hypothesis, as A7's `path_g0` (A7-Q3); the corpus producers' compiled run gives `g0 integral`
  (`#guard` below, as `Test/RouteCorpus05.lean`).
* `g0Gen`'s values: the generator functions of this entry (the radical `exp(½ Log z)`, the step node `Log z`).
-/

namespace Risch.Analytic.A6e2.Test

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I
  Risch.Run Risch.G0.Sub Risch.Hyp G0F.Route GCRoute
open Filter Topology

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
def th (k j : ℕ) : Lvl k := (G0.genAt k j).getD 0
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

def tagR {e : Expr} : Routed e → String
  | .direct (.ran ..) => "direct ran"
  | .direct (.report ..) => "direct report"
  | .direct (.failed _) => "direct failed"
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => "g0 integral"
  | .g0 _ _ _ _ (.answer _ _ _ .notElementary) => "g0 notElementary"
  | .g0 _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "g0 invalidTower"
  | .g0 _ _ _ _ (.answer _ _ _ (.unknown _)) => "g0 unknown"
  | .g0 _ _ _ _ (.refused _) => "g0 refused"
  | .sub _ _ _ _ _ (.answer _ _ _ (.integral ..)) => "sub integral"
  | .sub _ _ _ _ _ (.answer _ _ _ .notElementary) => "sub notElementary"
  | .sub _ _ _ _ _ (.answer _ _ _ (.invalidTower _)) => "sub invalidTower"
  | .sub _ _ _ _ _ (.answer _ _ _ (.unknown _)) => "sub unknown"
  | .sub _ _ _ _ _ (.refused _) => "sub refused"
  | .hyp _ _ _ _ _ (.integral ..) => "hyp integral"
  | .hyp _ _ _ _ _ (.notElementary ..) => "hyp notElementary"
  | .hyp _ _ _ _ _ (.refused _) => "hyp refused"

/-- `R-log-434`: `log(x)/√x`, as the corpus spells it. -/
def e : Expr := (Expr.mul (Expr.log Expr.x) (Expr.zpow (Expr.exp (Expr.mul (Expr.rat ((1 : ℚ) / 2))
  (Expr.log Expr.x))) (-1 : ℤ)))

def pr : Producers :=
  ⟨fun _ => some (⟨[(qq 0 (0)), (qq 0 (1))], 1, (Tower.base.snoc (logS ((qq 0 (1) * (tl 0) ^ 2)))),
    ((qq 1 (1) * (th 1 0))) / ((qq 1 (1) * (tl 1)))⟩, ⟨(qq 0 (1) * (tl 0) ^ 2), (qq 0 (1) * (tl 0))⟩), fun _ => none,
    fun _ => none⟩

-- The route's answer (compiled): `g0 integral` (the stand-in `hr` below).
#guard tagR (routeExpr pr e) == "g0 integral"

/-- `toXY` gives the `.g0` kind, in the kernel. -/
theorem toXY_g0 : ((toXY e).map fun p => decide (p.kind = .g0)) = some true := by decide +kernel

theorem conds_e : e.conditions = [.logArg .x, .expArg (.mul (.rat ((1 : ℚ) / 2)) (.log .x)),
    .nonzero (.exp (.mul (.rat ((1 : ℚ) / 2)) (.log .x)))] := by decide +kernel

theorem hcond_e {t : ℝ} (ht : 0 < t) : ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  rw [conds_e]
  intro cd hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl | rfl
  · exact ht
  · trivial
  · exact (Real.exp_pos _).ne'

theorem hkh_e {x : ℝ} (hx : 0 < x) : KHypsK (toK e) x Lprin (cSDom x) := by
  obtain ⟨h1, h2, h3, h4⟩ := real_principal_hyps x e (realLocal_of_conditions x (hcond_e hx))
  exact ⟨h1, h2, h3, h4⟩

/-- **Path test (A6e-2-R, non-vacuity).** For `routeExpr6`'s `.g0` `integral` answer on `log(x)/√x` (the dispatch
`hr` a recorded stand-in), on `(0, ∞)` with the principal branches: every hypothesis of `g0_cross_of_hyps` holds, and
its conclusion follows. -/
theorem path_g0_cross (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (hJ : J = Set.Ioi 0) (L : ExprK QI → ℂ → ℂ) (hL : L = Lprin) :
    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
      (∀ a, CohF J fun x hx => φ x hx a) ∧
      (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl (p.toG0 s).m → ℝ → ℂ) (S : RootSumX (p.toG0 s).m → ℂ → ℝ → ℂ)
        (θ : RootSumX (p.toG0 s).m → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧
        (∀ cu ∈ ic.logs, RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ ic)
          (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ exclSet J φ ic) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L (toK e) t).re t) ∧
          ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t  := by
  subst hJ hL
  exact g0_cross_of_hyps pr pr2 prF prG e p hp hk s c hc hs ic hic hr _ isOpen_Ioi (convex_Ioi 0).isPreconnected
    Lprin (fun x => cSDom x) fun x hx => hkh_e hx

end Risch.Analytic.A6e2.Test
