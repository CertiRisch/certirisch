import Risch.Analytic.SqAlong

/-! # ADR 0069 §29: the Sq path test (kernel)

`√x/√(1−x)` on `J = (0, 1)` (Rubi 1.1.1.2 m:953, `Test/Route2Sq01.lean`'s entry: the same integrand, producers and
certificate). Its certificate has one `g0` component (`n = 3`, `coord = [0, 1/x]`, so `τ = y₀y₁/x`): the τ step is
exercised. Both ends of `J` are radicand zeros.

**Kernel evidence:**
- `kernel_P`: `toXYk e`'s radicands are `[x, 1 − x]` (so the nonzero-radicand hypothesis is discharged with no
  stand-in);
- `kernel_IS` and `kernel_A`: the literal certificate's checks (`checkIndep && checkSrcQ`, then `checkAllComps`), in
  two declarations: in one they reached 12.7 GB, over the 12,000 MB budget; apart, 7.3 GB and 10.7 GB
  (2026-12-17, `/usr/bin/time`, outside the lock).

**Recorded stand-in (not kernel evidence):** the router's dispatch `hr` (`routeExpr6`'s answer is `.sq` with the
literal stored part and certificate), pinned by the `#guard` on `routeExpr2` below, as in A7's and A6e-2's path tests.
The checks `hc` that `hr`'s answer carries are its own; `kernel_checks` shows they hold for the literal certificate.
-/

namespace Adr69SqKernel

open Polynomial Filter Topology
open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt
open Risch.Route CompPoly

local notation "X" => Lvl.x 0

def v1c (g : Lvl 0) : CompCert :=
  match risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

def ratc (inp : SqInput) : CompCert := v1c (mqGet inp.comps 0)

def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (subst Xp (mqGet inp.comps n) * Yp * D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero


-- sq:1.1.1.2 (a+b x)^m (c+d x)^n.m:953: `sqrt(x)/sqrt(1 - x)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.zpow (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) Risch.Build.Expr.x))))) (-1 : ℤ)))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def sqIn : SqInput := ⟨[((1 : Lvl 0) * X ^ 1), ((-1 : Lvl 0) * X ^ 1 + (1 : Lvl 0))], (.mul (.y 0) (.inv (.y 1))), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩

def sqC : SqCert := ⟨⟨[(((0 : Lvl 0)), ((1 : Lvl 0))), (((0 : Lvl 0)), ((-1 : Lvl 0)))], [(((1 : Lvl 0)), ((1 : Lvl 0)))]⟩, [.zero, .zero, .zero, (g0c sqIn 3 (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 2 + (1 : Lvl 0))) [((0 : Lvl 0)), (((1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1))])], none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((-1 : Lvl 0)) / ((1 : Lvl 0) * X ^ 1 + (-1 : Lvl 0)))]⟩, sqC)⟩



/-- The certificate with its `g0` component written out (`g0c`'s output, printed once from the producer's run; untrusted
data either way, checked by the kernel below). Computing it with `g0c` inside the kernel runs `risch`, which alone
peaked at 9.5 GB; the literal keeps the kernel checks under the memory budget's headroom (lead, §29.13).
Regenerated after ADR 0039 amendment F (§19, rule 14; the lead, 2026-12-22): the root sum's `A`, `B` (exact division)
and `Q`, `g`, `H` (fixed by the checker's equations from them) changed; `R`, `S`, `u`, `v`, `e` and the rest of the
component did not. The old literal is recorded in ADR 0039 §19. -/
def sqCLit : SqCert := ⟨sqC.indep, [.zero, .zero, .zero,
  .g0 ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2))) ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2))) [((0 : Lvl 0) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))), ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)))] ((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2))) [] [{ R := (CompPoly.CPolynomial.C ((1 : ℚ) / 4) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C (1 : ℚ) * CompPoly.CPolynomial.X ^ 2), S := (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((-2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), u := (CompPoly.CPolynomial.C (4 : ℚ) * CompPoly.CPolynomial.X ^ 0), v := (CompPoly.CPolynomial.C (-2 : ℚ) * CompPoly.CPolynomial.X ^ 1), A := (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), B := ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))), Q := (CompPoly.CPolynomial.C ((((((-4 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0), e := (1 : ℚ), g := (CompPoly.CPolynomial.C (((((((-1 : ℚ) / 2)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), H := (CompPoly.CPolynomial.C ((((((2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0) }]], none⟩

/-- Field-by-field equality of root sums and component certificates (`Lvl 0` and `Poly` are canonical, so no
normalization is needed). For the `#guard` that the producer's current output is the literal. -/
def rsEq (a b : RootSumX 0) : Bool :=
  decide (a.R = b.R) && decide (a.S = b.S) && decide (a.u = b.u) && decide (a.v = b.v) && decide (a.A = b.A) &&
    decide (a.B = b.B) && decide (a.Q = b.Q) && decide (a.e = b.e) && decide (a.g = b.g) && decide (a.H = b.H)

def compEq : CompCert → CompCert → Bool
  | .zero, .zero => true
  | .g0 Xa Ya ca va la ra, .g0 Xb Yb cb vb lb rb =>
      decide (Xa = Xb) && decide (Ya = Yb) && decide (ca = cb) && decide (va = vb) && decide (la = lb) &&
        ra.length == rb.length && (ra.zip rb).all fun p => rsEq p.1 p.2
  | _, _ => false

-- The producer's current output (`sqC`, through `g0c`) is the literal, so a producer change is noticed (lead, §29.13).
#guard sqC.comps.length == sqCLit.comps.length && (sqC.comps.zip sqCLit.comps).all fun p => compEq p.1 p.2

/-- A literal perturbed in its antiderivative part, and one with its root sums dropped: `compEq` tells them apart
from the producer's output (the guard above is not vacuous). -/
def bumpV : CompCert → CompCert
  | .g0 a b c v l _ => .g0 a b c (v + 1) l []
  | x => x

def dropRoots : CompCert → CompCert
  | .g0 a b c v l _ => .g0 a b c v l []
  | x => x

#guard !compEq (sqC.comps.getD 3 .zero) (bumpV (sqCLit.comps.getD 3 .zero))
#guard !compEq (sqC.comps.getD 3 .zero) (dropRoots (sqCLit.comps.getD 3 .zero))

-- The literal is a certificate the run accepts, as the producer's is.
#guard match rischSq (fun _ => some sqCLit) sqIn with | .integral .. => true | _ => false

def isSqIntegral {e : Expr} : Routed2 e → Bool
  | .sq _ _ _ (.integral ..) => true
  | _ => false

-- The dispatch (the stand-in's pin): `routeExpr2` answers through Sq with `integral`.
#guard isSqIntegral (routeExpr2 pr pr2 e)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** `toXYk e`'s radicands. -/
theorem kernel_P : (toXYk e).map XYkProblem.P = some sqIn.P := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** Independence and the source check, on the literal stored input and certificate. -/
theorem kernel_IS : (checkIndep sqIn.P sqCLit.indep && checkSrcQ sqIn) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** The component checks (the `g0` component: `checkParam` and v1's check in `t`). -/
theorem kernel_A : checkAllComps sqIn sqCLit = true := by decide +kernel

/-- The literal certificate passes every check of an `integral` answer. -/
theorem kernel_checks : (checkIndep sqIn.P sqCLit.indep && checkSrcQ sqIn && checkAllComps sqIn sqCLit) = true := by
  rw [kernel_IS, kernel_A]; rfl

open Risch.Analytic Risch.Analytic.A6e Risch.Analytic.Tau Risch.Interval Risch.G0F.Route Risch.GCRoute

theorem lvlFn_P0 (z : ℂ) : lvlFn ((1 : Lvl 0) * Lvl.x 0 ^ 1) z = z := by
  have h : Tau.eRF ((1 : Lvl 0) * Lvl.x 0 ^ 1) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
    rw [map_mul, map_one, one_mul, map_pow, pow_one, Tau.eRF_x, RatFunc.algebraMap_X]
  rw [lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

theorem lvlFn_P1 (z : ℂ) : lvlFn ((-1 : Lvl 0) * Lvl.x 0 ^ 1 + (1 : Lvl 0)) z = 1 - z := by
  have h : Tau.eRF ((-1 : Lvl 0) * Lvl.x 0 ^ 1 + (1 : Lvl 0)) = algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X) := by
    rw [map_add, map_mul, map_neg, map_one, map_pow, pow_one, Tau.eRF_x, map_sub, map_one, RatFunc.algebraMap_X]
    ring
  rw [lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- `e`'s real conditions hold on `(0, 1)`. -/
theorem cond_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  intro t ht cd hcd
  have hL : e.conditions = [.logArg .x, .expArg (.mul (.rat (1 / 2)) (.log .x)),
      .logArg (.add (.rat 1) (.mul (.rat (-1)) .x)),
      .expArg (.mul (.rat (1 / 2)) (.log (.add (.rat 1) (.mul (.rat (-1)) .x)))),
      .nonzero (.exp (.mul (.rat (1 / 2)) (.log (.add (.rat 1) (.mul (.rat (-1)) .x)))))] := by decide +kernel
  rw [hL] at hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl | rfl | rfl | rfl
  · simpa [Expr.Cond.RealHoldsAt, realValAt] using ht.1
  · trivial
  · simp only [Expr.Cond.RealHoldsAt, realValAt]; push_cast; linarith [ht.2]
  · trivial
  · simp only [Expr.Cond.RealHoldsAt, realValAt]; exact Real.exp_ne_zero _

/-- The radicands `x` and `1 − x` are analytic and nonzero on `(0, 1)`. -/
theorem hP_Ioo {p : XYkProblem} (hp : toXYk e = some p) :
    ∀ i < p.P.length, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0 := by
  have hPP : p.P = sqIn.P := by
    have := kernel_P; rw [hp] at this; simpa using this
  intro i hi t ht
  rw [hPP] at hi ⊢
  have hi2 : i = 0 ∨ i = 1 := by simp [sqIn] at hi; omega
  rcases hi2 with rfl | rfl
  · have : lvlFn (sqIn.P.getD 0 1) = fun z => z := funext lvlFn_P0
    rw [this]
    exact ⟨analyticAt_id, show (t : ℂ) ≠ 0 by exact_mod_cast ht.1.ne'⟩
  · have : lvlFn (sqIn.P.getD 1 1) = fun z => 1 - z := funext lvlFn_P1
    rw [this]
    refine ⟨analyticAt_const.sub analyticAt_id, ?_⟩
    show (1 : ℂ) - t ≠ 0
    have : (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_ne_zero]; linarith [ht.2]

/-- **Path test (Sq-E′, Sq-RE, Sq-Re; non-vacuity).** At `routeExpr6`'s Sq `integral` answer on `e` (the dispatch `hr`
the recorded stand-in), on `(0, 1)`: every other hypothesis is discharged (the radicands by `kernel_P`, the
conditions by hand), and the three headlines hold. -/
theorem path_sq (prF : ProducerF) (prG : ProducerGC) (p : XYkProblem)
    (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc)))))) :
    SqEAlong (p.toSq s) e (Set.Ioo 0 1) ∧ SqRAlong (p.toSq s) e (Set.Ioo 0 1) c ∧
      ∃ Y : ℕ → ℂ → ℂ, SqAlong (p.toSq s).P (Set.Ioo 0 1) Y ∧
        FormRe (Set.Ioo 0 1) (fun t => realValAt t e) (sqV (p.toSq s) c Y) (sqTerms (p.toSq s) c Y) :=
  ⟨sq_e_along pr pr2 prF prG e p hp s _ hr (convex_Ioo 0 1).isPreconnected cond_Ioo (hP_Ioo hp),
    sq_e_formB pr pr2 prF prG e p hp s c hc hr isOpen_Ioo (convex_Ioo 0 1).isPreconnected cond_Ioo (hP_Ioo hp),
    sq_e_formRe pr pr2 prF prG e p hp s c hc hr isOpen_Ioo (convex_Ioo 0 1).isPreconnected cond_Ioo (hP_Ioo hp)⟩

end Adr69SqKernel
