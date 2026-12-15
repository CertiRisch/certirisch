import Risch.Analytic.Coverage2b

/-!
# ADR 0068, stage AC-2b: path inputs for the sq, g0k and g0f routes

Each entry is a corpus input with its producers, copied verbatim (data only) from the corpus test named in its
comment, and one `#guard` that `routeExpr6` answers it through the route's `integral` constructor. The path test
reads the integrand at a real point (`cbridge`: the germ of the analytic function whose real values are the real
integrand, the real branch of every root and logarithm) and applies the route's AC-2b statement: the route's
realization sends the integrand to that germ, and the certificate's antiderivative germ differentiates to it. The
route's answer enters as `hr` (pinned by the `#guard`; a stand-in, as in `Test/Adr68.lean`).
-/

noncomputable section

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt Risch.G0F
  Risch.Route Risch.G0F.Route Risch.GCRoute Risch.Interval Risch.Analytic Risch.Analytic.AC2 CompPoly Filter Topology
open scoped Differential

namespace Risch.Analytic.AC2.RouteTests

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
local notation "X" => Lvl.x 0
abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

/-- ADR 0016's component helpers (as in its corpus files; untrusted producer data). -/
def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (Risch.G0.subst Xp (mqGet inp.comps n) * Yp * Risch.Hyp.D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

def prF0 : ProducerF := fun _ => none
def prG0 : ProducerGC := fun _ => none

/-- The route an answer took (the three routes tested here). -/
def tag6 {e : Expr} : Routed6 e → String
  | .base (.base (.base (.base (.sq _ _ _ (.integral ..))))) => "sq integral"
  | .base (.base (.base (.base (.g0k _ _ _ _ (.integral ..))))) => "g0k integral"
  | .base (.g0f _ (.integral ..)) => "g0f integral"
  | _ => "other"

/-! ## sq -/

namespace SqPath

/-- From `Test/Route2Sq01.lean`. -/
-- sq:1.1.1.2 (a+b x)^m (c+d x)^n.m:953: `sqrt(x)/sqrt(1 - x)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.zpow (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x))))) (-1 : ℤ)))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def sqIn : SqInput := ⟨[((1 : Lvl 0) * X ^ 1), ((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0))], (.mul (.y 0) (.inv (.y 1))), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩

def sqC : SqCert := ⟨⟨[(((0 : Lvl 0)), ((1 : Lvl 0))), (((0 : Lvl 0)), ((-1 : Lvl 0)))], [(((1 : Lvl 0)), ((1 : Lvl 0)))]⟩, [.zero, .zero, .zero, (g0c sqIn 3 (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) [((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1))])], none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩, sqC)⟩


#guard tag6 (routeExpr6 pr pr2 prF0 prG0 e) == "sq integral"

/-- **Path test (AC-2b-sq).** At `1/2`, the route's realization sends `√x/√(1 − x)` to the germ of its real reading,
and the certificate's antiderivative germ differentiates to it. -/
theorem path_sq (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF0 prG0 e = .base (.base (.base (.base (.sq p hp s (.integral c hc)))))) :
    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((1 / 2 : ℝ) : ℂ)),
      (∀ᶠ t : ℝ in 𝓝 (1 / 2), F₀ t = (realValAt t e : ℂ)) ∧
      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((1 / 2 : ℝ) : ℂ)),
        (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : SqRealization (p.toSq s) ℂ K,
          ι R.srcVal = mk _ F₀ hF₀.meromorphicAt ∧
          ∀ ℓ, LogBranchesK (sqTerms ι R c) ℓ →
            (logFormGerm (sqValue ι R c) (sqTerms ι R c) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by
  have hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt (1 / 2) := by
    rw [← List.forall_iff_forall_mem]
    norm_num [e, Expr.conditions, Expr.subterms, Expr.post, Expr.ins]
    simp only [List.filterMap_cons, List.filterMap_nil, List.forall_cons, List.Forall]
    norm_num [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ := cbridge (1 / 2) e (fun s hs => realLocal_of_conditions (1 / 2) hcond s hs)
  refine ⟨F₀, hF₀, hre, ?_⟩
  rw [← hev]
  exact sq_germ6 pr pr2 prF0 prG0 e p hp s c hc hr _ (cS (1 / 2)) hdef

end SqPath

/-! ## g0k -/

namespace G0kPath

/-- From `Test/Route2G0k03.lean`. -/
-- g0k:1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:408: `x**3/sqrt(-4*x**4 + 3*x**2)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.zpow Risch.Build.Expr.x (3 : ℤ)) (Risch.Build.Expr.zpow (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-4 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (4 : ℤ))) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((3 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ))))))) (-1 : ℤ)))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def gkS : G0KStored (-1) := ⟨[(cc (⟨(0 : ℚ), (-2 : ℚ)⟩ : QF (-1)) * tt), ((cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt))], ((cc (⟨(-1/8 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(3/4 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(-9/8 : ℚ), (0 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 3 + cc (⟨(3 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt))⟩

def gkW : G0KWitness (QF (-1)) := ⟨((cc (⟨(0 : ℚ), (1/4 : ℚ)⟩ : QF (-1)) * tt ^ 2 + cc (⟨(0 : ℚ), (-3/4 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt)), ((cc (⟨(0 : ℚ), (1/8 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(0 : ℚ), (-9/8 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2)), some { v := (show Frac (QF (-1)) from ((cc (⟨(0 : ℚ), (-1/64 : ℚ)⟩ : QF (-1)) * tt ^ 4 + cc (⟨(0 : ℚ), (9/64 : ℚ)⟩ : QF (-1))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * tt ^ 2))).1, logs := [((⟨(0 : ℚ), (3/16 : ℚ)⟩ : QF (-1)), CPolynomial.C (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-1)) * CPolynomial.X)] }⟩

def pr2 : Producers2 :=
  ⟨fun _ => some { d := (-1), s := gkS, w := gkW }, fun _ => none, fun _ => none, fun _ => none⟩


#guard tag6 (routeExpr6 pr pr2 prF0 prG0 e) == "g0k integral"

/-- **Path test (AC-2b-g0k).** At `1/2`, the route's realization (over `ℚ(i)`) sends `x³/√(3x² − 4x⁴)` to the germ of
its real reading, and the certificate's antiderivative germ differentiates to it. -/
theorem path_g0k (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF0 prG0 e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi)))))) :
    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((1 / 2 : ℝ) : ℂ)),
      (∀ᶠ t : ℝ in 𝓝 (1 / 2), F₀ t = (realValAt t e : ℂ)) ∧
      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (_ : CharZero K)
        (ι : K →ₐ[ℂ] M ((1 / 2 : ℝ) : ℂ)), (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealizationK (p.toG0K o.s) ℂ K,
          ι (R.srcVal (p.toG0K o.s).src.f) = mk _ F₀ hF₀.meromorphicAt ∧
          ∀ ℓ, LogBranchesK (g0kTerms ι R ic) ℓ →
            (logFormGerm (ι (R.ρ (ofRatFnK ic.v))) (g0kTerms ι R ic) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by
  have hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt (1 / 2) := by
    rw [← List.forall_iff_forall_mem]
    norm_num [e, Expr.conditions, Expr.subterms, Expr.post, Expr.ins]
    simp only [List.filterMap_cons, List.filterMap_nil, List.forall_cons, List.Forall]
    norm_num [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ := cbridge (1 / 2) e (fun s hs => realLocal_of_conditions (1 / 2) hcond s hs)
  refine ⟨F₀, hF₀, hre, ?_⟩
  rw [← hev]
  exact g0k_germ6 pr pr2 prF0 prG0 e p hp hk o w hc hs ic hi hr _ (cS (1 / 2)) hdef

end G0kPath

/-! ## g0f -/

namespace G0fPath

/-- From `Test/G0FRouteChecks.lean`: `x·√(x + 1)` and G0-F's certificate. -/
def rpow (a : Expr) (c : ℚ) : Expr := .exp (.mul (.rat c) (.log a))
def eA : Expr := .mul .x (rpow (.add .x (.rat 1)) (1/2))
def cA : G0FCert := ⟨[], [⟨[(qq 0 (-1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0) ^ 2), (qq 0 (0)), (qq 0 (1))],
  [(qq 0 (0)), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], (qq 0 (1) * (tl 0) ^ 2) + (qq 0 (-1)),
  (qq 0 (1) * (tl 0) ^ 3) + (qq 0 (-1) * (tl 0))⟩]⟩
def prFA : ProducerF := fun _ => some cA
def pr0 : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr20 : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩

#guard tag6 (routeExpr6 pr0 pr20 prFA prG0 eA) == "g0f integral"

/-- **Path test (AC-2b-g0f).** At `0`, G0-F's realization (from `exists_reads`) sends `x·√(x + 1)` to the germ of its
real reading and `x` to `z`; for the answered factor's clause, the antiderivative germ differentiates to it. -/
theorem path_g0f (inp : G0FInput) (c : G0FCert) (hc : checkG0F inp c = true)
    (ics : List (Σ fa : Factor, CheckedIC fa))
    (hr : routeExpr6 pr0 pr20 prFA prG0 eA = .base (.g0f inp (.integral c hc ics))) :
    ∃ (F₀ : ℂ → ℂ) (hF₀ : AnalyticAt ℂ F₀ ((0 : ℝ) : ℂ)),
      (∀ᶠ t : ℝ in 𝓝 0, F₀ t = (realValAt t eA : ℂ)) ∧
      ∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M ((0 : ℝ) : ℂ)),
        (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : G0FRealization inp ℂ K,
          ι R.srcVal = mk _ F₀ hF₀.meromorphicAt ∧ ι (R.ev (Lvl.x 0)) = Risch.Analytic.X ((0 : ℝ) : ℂ) ∧
          ∃ q ∈ ics, ∃ ρ : Lvl 0 →+* K, ρ q.1.W = R.srcVal ∧
            ∀ ℓ, LogBranchesK (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ →
              (logFormGerm (ι (ρ q.2.1.v)) (certTerms (ι.toRingHom.comp ρ) q.2.1) ℓ)′ = mk _ F₀ hF₀.meromorphicAt := by
  have hcond : ∀ cd ∈ eA.conditions, cd.RealHoldsAt 0 := by
    rw [← List.forall_iff_forall_mem]
    norm_num [eA, rpow, Expr.conditions, Expr.subterms, Expr.post, Expr.ins]
    simp only [List.filterMap_cons, List.filterMap_nil, List.forall_cons, List.Forall]
    norm_num [Expr.Cond.RealHoldsAt, realValAt]
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ := cbridge 0 eA (fun s hs => realLocal_of_conditions 0 hcond s hs)
  refine ⟨F₀, hF₀, hre, ?_⟩
  rw [← hev]
  exact g0f_germ6 pr0 pr20 prFA prG0 eA inp c hc ics hr _ (cS 0) hdef

end G0fPath

end Risch.Analytic.AC2.RouteTests

#print axioms Risch.Analytic.AC2.RouteTests.SqPath.path_sq
#print axioms Risch.Analytic.AC2.RouteTests.G0kPath.path_g0k
#print axioms Risch.Analytic.AC2.RouteTests.G0fPath.path_g0f
