import Risch.Analytic.SqAlong
import Risch.Analytic.G0Cross

/-!
# ADR 0069 §29.5: the `k = 1` probe (Sq and `.g0` agree)

The router never sends one integrand to both Sq and `.g0` (Sq only when `toXY e = none`; `toXYk` needs `k ≥ 2`), so
the probe runs the two entry points on `1/√(1−x²)` over `J = (−1, 1)`:
- **Sq at `k = 1`** (`P = [1 − x²]`, source `y₀⁻¹`; its `g0` certificate the corpus tests' `g0c` output, written out, with the
  route producer's parametrization `x = −2t/(t²+1)`, `y = (1−t²)/(1+t²)`, `τ = (y − 1)/x`): Sq-H with the principal
  branch `Y = exp(Log(1 − z²)/2)` gives `FormB` (`probe_k1_sq`);
- **`.g0`** (A6e-2-R, `g0_cross_of_hyps`): a real antiderivative of the real integrand (`probe_k1_g0`); the route's
  answer `hr` is a **recorded stand-in**, as in A6e-2's path test, pinned by the `#guard` below;
- **agreement** (`probe_k1_agree`): `Re F_Sq − F_G0` is constant on `J`, for any antiderivatives the two give
  (`antideriv_unique_on`).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e.SqK1Test

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I
  Risch.Run Risch.G0.Sub Risch.Hyp Risch.Sqrt Risch.Interval G0F.Route GCRoute Risch.Analytic.A6e2

abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)
def logS {n : ℕ} (u : Lvl n) : Step n := if h : u = 0 then .log 1 one_ne_zero else .log u h

/-! ## The `.g0` side -/

/-- `1/√(1−x²)`, as `expcorpus xy` spells it. -/
def e1 : Expr := (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 2))
  (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.rat ((1 : ℚ) / 1))
    (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ)))))))

/-- The route's G0 producer for `e1` (`scripts/route_producers.py`'s `produce_g0`, untrusted, as constants). -/
def pr : Producers :=
  ⟨fun _ => some (⟨[((qq 0 (-1))) / ((qq 0 (1) * (tl 0))), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))], 1,
    (Tower.base.snoc (logS (((qq 0 (1) * (tl 0) ^ 4) + (qq 0 (-2) * (tl 0) ^ 2) + (qq 0 (1))) /
      ((qq 0 (1) * (tl 0) ^ 4) + (qq 0 (2) * (tl 0) ^ 2) + (qq 0 (1)))))),
    ((qq 1 (-1) * (tl 1) ^ 2) + (qq 1 (-1))) / ((qq 1 (1) * (tl 1) ^ 2) + (qq 1 (-1)))⟩,
    ⟨((qq 0 (-2) * (tl 0))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))),
      ((qq 0 (-1) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1)))⟩), fun _ => none,
    fun _ => none⟩

def isG0Integral {e : Expr} : Routed e → Bool
  | .g0 _ _ _ _ (.answer _ _ _ (.integral ..)) => true
  | _ => false

-- The route's answer (compiled): `g0 integral` (the stand-in `hr` below).
#guard isG0Integral (routeExpr pr e1)

theorem conds_e1 : e1.conditions = [.logArg (.add (.rat ((1 : ℚ) / 1))
    (.mul (.rat ((-1 : ℚ) / 1)) (.zpow .x 2))), .expArg (.mul (.rat ((-1 : ℚ) / 2)) (.log (.add (.rat ((1 : ℚ) / 1))
    (.mul (.rat ((-1 : ℚ) / 1)) (.zpow .x 2)))))] := by decide +kernel

theorem hcond_e1 {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : ∀ cd ∈ e1.conditions, cd.RealHoldsAt t := by
  rw [conds_e1]
  intro cd hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl
  · simp only [Expr.Cond.RealHoldsAt, realValAt]
    push_cast
    norm_num
    exact abs_lt.2 ⟨ht.1, ht.2⟩
  · trivial

theorem hkh_e1 {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : KHypsK (toK e1) x Lprin (cSDom x) := by
  obtain ⟨h1, h2, h3, h4⟩ := real_principal_hyps x e1 (realLocal_of_conditions x (hcond_e1 hx))
  exact ⟨h1, h2, h3, h4⟩

/-- **The `.g0` side** (A6e-2-R on `(−1, 1)`; `hr` the recorded stand-in): a real antiderivative of the real part of
the integrand. -/
theorem probe_k1_g0 (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (p : XYProblem) (hp : toXY e1 = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e1 =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))))) :
    ∃ F : ℝ → ℝ, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (cval (toK e1) t).re t := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, F, hF, -⟩ := g0_cross_of_hyps pr pr2 prF prG e1 p hp hk s c hc hs ic hic hr
    _ isOpen_Ioo (convex_Ioo _ _).isPreconnected Lprin (fun x => cSDom x) fun x hx => hkh_e1 hx
  exact ⟨F, fun t ht => by simpa [cvalL_Lprin] using hF t ht⟩

/-! ## The Sq side (`k = 1`) -/

/-- `1 − x²` at level 0. -/
def P1 : Lvl 0 := (-1 : Lvl 0) * Lvl.x 0 ^ 2 + 1

def comps1 : List (Lvl 0) := (toMQ [P1] (.inv (.y 0))).getD []

def inp1 : SqInput := ⟨[P1], .inv (.y 0), comps1⟩

/-- Sq's certificate at `k = 1`: the Bézout pair `1·P + (−x/2)·P′ = 1`, and the `g0` component with the route
producer's parametrization, written out. It is the corpus tests' `g0c` output (v1's certificate for `g` in `t`), printed
once; untrusted data either way, checked by the kernel below. Computing it with `g0c` inside the kernel runs `risch`,
which alone took most of the memory (§29.13). -/
def c1 : SqCert :=
  ⟨⟨[(1, qq 0 (-1 / 2) * tl 0)], []⟩,
    [.zero, .g0 ((((((-2 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2))) ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2))) [((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1))), ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)))] ((0 : Lvl 0) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) [] [{ R := (CompPoly.CPolynomial.C (1 : ℚ) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C (1 : ℚ) * CompPoly.CPolynomial.X ^ 2), S := (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), u := (CompPoly.CPolynomial.C (1 : ℚ) * CompPoly.CPolynomial.X ^ 0), v := (CompPoly.CPolynomial.C ((-1 : ℚ) / 2) * CompPoly.CPolynomial.X ^ 1), A := (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), B := ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0) + ((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 2)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))), Q := (CompPoly.CPolynomial.C ((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0), e := (1 : ℚ), g := (CompPoly.CPolynomial.C ((((((-1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0 + CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 1)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 1), H := (CompPoly.CPolynomial.C ((((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0)) / (((((1 : ℚ)) : Lvl 0) * Lvl.x 0 ^ 0))) * CompPoly.CPolynomial.X ^ 0) }]], none⟩

/-- v1's certificate for a level-0 integrand (the corpus tests' helper; compiled only). -/
def v1c (g : Lvl 0) : CompCert :=
  match Risch.risch Tower.base g with
  | .integral ic _ => .rat ic.v ic.logs ic.roots
  | _ => .zero

/-- The genus-0 component's certificate (the corpus tests' helper; compiled only). -/
def g0c (inp : SqInput) (n : ℕ) (Xp Yp : Lvl 0) (coord : List (Lvl 0)) : CompCert :=
  match v1c (Risch.G0.subst Xp (mqGet inp.comps n) * Yp * Risch.Hyp.D0 Xp) with
  | .rat v logs roots => .g0 Xp Yp coord v logs roots
  | _ => .zero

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

-- The producer's current output (`g0c` with the route producer's parametrization) is the literal (lead, §29.13).
#guard compEq (g0c inp1 1 ((qq 0 (-2) * (tl 0)) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))))
    (((qq 0 (-1) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 2) + (qq 0 (1))))
    [((qq 0 (-1))) / ((qq 0 (1) * (tl 0))), ((qq 0 (1))) / ((qq 0 (1) * (tl 0)))]) (c1.comps.getD 1 .zero)

/-- A literal perturbed in its antiderivative part, and one with its root sums dropped: `compEq` tells them apart
from the producer's output (the guard above is not vacuous). -/
def bumpV : CompCert → CompCert
  | .g0 a b c v l _ => .g0 a b c (v + 1) l []
  | x => x

def dropRoots : CompCert → CompCert
  | .g0 a b c v l _ => .g0 a b c v l []
  | x => x

#guard !compEq (c1.comps.getD 1 .zero) (bumpV (c1.comps.getD 1 .zero))
#guard !compEq (c1.comps.getD 1 .zero) (dropRoots (c1.comps.getD 1 .zero))

def isIntegralR {inp : SqInput} : SqResult inp → Bool
  | .integral .. => true
  | _ => false

-- Sq's run at `k = 1` answers `integral` (compiled).
#guard isIntegralR (rischSq (fun _ => some c1) inp1)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** Independence and the source check. -/
theorem checks_c1_IS : (checkIndep inp1.P c1.indep && checkSrcQ inp1) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** The component checks. -/
theorem checks_c1_A : checkAllComps inp1 c1 = true := by decide +kernel

/-- The certificate's checks (kernel, in two declarations for memory). -/
theorem checks_c1 : (checkIndep inp1.P c1.indep && checkSrcQ inp1 && checkAllComps inp1 c1) = true := by
  rw [checks_c1_IS, checks_c1_A]; rfl

theorem lvlFn_P1 (z : ℂ) : lvlFn P1 z = 1 - z ^ 2 := by
  have h : Tau.eRF P1 = algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X ^ 2) := by
    simp only [P1, map_add, map_mul, map_neg, map_one, map_pow, Tau.eRF_x, map_sub, RatFunc.algebraMap_X]
    ring
  rw [Tau.lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- The principal branch of `√(1 − z²)`. -/
def Y1 : ℕ → ℂ → ℂ := fun _ z => Complex.exp (Complex.log (1 - z ^ 2) / 2)

theorem one_sub_sq_slit {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : (1 - (t : ℂ) ^ 2) ∈ Complex.slitPlane := by
  have : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this]
  exact Complex.ofReal_mem_slitPlane.2 (by nlinarith [ht.1, ht.2])

theorem sqAlong_Y1 : SqAlong inp1.P (Set.Ioo (-1) 1) Y1 := by
  intro i hi t ht
  have hi0 : i = 0 := by simpa [inp1] using hi
  subst hi0
  have hW : AnalyticAt ℂ (fun z : ℂ => 1 - z ^ 2) t := by fun_prop
  refine ⟨((hW.clog (one_sub_sq_slit ht)).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (one_sub_sq_slit ht))] with z hz
  simp only [Y1, inp1, List.getD_cons_zero, lvlFn_P1]
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (1 - z ^ 2) / 2) = Complex.log (1 - z ^ 2) by
    push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem src_Y1 : sqSrcFn inp1 Y1 = fun z => (Y1 0 z)⁻¹ := funext fun z => by simp [sqSrcFn, inp1, XYkExpr.eval]

theorem hsrc_Y1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, AnalyticAt ℂ (sqSrcFn inp1 Y1) t := fun t ht => by
  rw [src_Y1]
  have h0 : HypAlong (inp1.P.getD 0 1) (Set.Ioo (-1) 1) (Y1 0) := sqAlong_Y1 0 (by simp [inp1])
  exact (h0 t ht).1.inv (Complex.exp_ne_zero _)

/-- **The Sq side** (Sq-H at `k = 1` on `(−1, 1)`, every hypothesis discharged). -/
theorem probe_k1_sq : FormB (Set.Ioo (-1) 1) (sqSrcFn inp1 Y1) (sqV inp1 c1 Y1) (sqTerms inp1 c1 Y1) :=
  sq_along checks_c1 isOpen_Ioo (convex_Ioo _ _).isPreconnected sqAlong_Y1 hsrc_Y1

/-! ## Agreement -/

/-- Two real antiderivatives of the same function on an open preconnected set differ by a constant. -/
theorem antideriv_unique_on {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {F G g : ℝ → ℝ}
    (hF : ∀ t ∈ J, HasDerivAt F (g t) t) (hG : ∀ t ∈ J, HasDerivAt G (g t) t) : ∃ C, ∀ t ∈ J, F t - G t = C :=
  hJo.exists_is_const_of_deriv_eq_zero hJc
    (fun t ht => ((hF t ht).sub (hG t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (((hF t ht).sub (hG t ht)).deriv).trans (sub_self _))

/-- On `(−1, 1)` the two integrands have the same real part (both are `1/√(1 − t²)`). -/
theorem src_eq_cval {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) : (sqSrcFn inp1 Y1 t).re = (cval (toK e1) t).re := by
  rw [(real_facts e1 (hcond_e1 ht)).2.1, src_Y1]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have h1 : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  simp only [Y1, h1, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
    ← Complex.ofReal_exp, ← Complex.ofReal_inv, Complex.ofReal_re]
  simp only [e1, realValAt]
  rw [← Real.exp_neg]
  congr 1
  push_cast
  norm_num
  rw [← sub_eq_add_neg]
  ring

/-- **The probe.** For any antiderivative `F` of Sq's integrand and any real antiderivative `G` of `.g0`'s real
integrand on `(−1, 1)`, `Re F − G` is constant there: the two answers agree up to a constant. -/
theorem probe_k1_agree (F : ℝ → ℂ) (hF : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F (sqSrcFn inp1 Y1 t) t)
    (G : ℝ → ℝ) (hG : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt G (cval (toK e1) t).re t) :
    ∃ C, ∀ t ∈ Set.Ioo (-1 : ℝ) 1, (F t).re - G t = C := by
  refine antideriv_unique_on isOpen_Ioo (convex_Ioo _ _).isPreconnected (fun t ht => ?_) hG
  have h := (Complex.reCLM.hasFDerivAt (x := F t)).comp_hasDerivAt t (hF t ht)
  rw [← src_eq_cval ht]
  convert h using 1
  all_goals rfl

end Risch.Analytic.A6e.SqK1Test
