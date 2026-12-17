import Risch.Analytic.G0KAlong

/-! # ADR 0069 §31: the g0k path tests (kernel)

Two corpus entries (Rubi 1.2.1.1, `Test/Route2G0k01.lean`'s: the same integrands, producers and certificates):
- **`d > 0`:** `√(3x² + 4x − 2)` (m:235, `d = 3`) on `(1, ∞)`: G0K-R⁺, the jump-free real log form;
- **`d < 0`:** `√(−3x² + 4x + 2)` (m:232, `d = −3`) on its maximal interval `((2 − √10)/3, (2 + √10)/3)` (both ends
  radicand zeros): G0K-R⁻.

**Kernel evidence:** `toXY e`'s radicand, kind and `n`, and the literal offer's three checks (`kernel_*`), in one
declaration per entry. **Recorded stand-in (not kernel evidence):** the router's dispatch `hr` (pinned by the
corpus file's `#guard`, as in A6e-2's and §29's path tests).
-/

open Risch Risch.Run Risch.Build Risch.G0 Risch.G0.Sub Risch.Hyp Risch.G0K Risch.HypK Risch.Sqrt
open Risch.Route CompPoly

abbrev tt {K : Type} [Field K] [DecidableEq K] [CharZero K] : LvlK K 0 := LvlK.x 0
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q

instance : Fact (¬ IsSquare ((-3) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
instance : Fact (¬ IsSquare ((3) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

namespace G0KPos

-- g0k:1.2.1.1 (a+b x+c x^2)^p.m:235: `sqrt(3*x**2 + 4*x - 2)`
def e : Expr := (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.add (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((3 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ))) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((4 : ℚ) / 1)) Risch.Build.Expr.x)) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-1 : ℚ) / 1)) (Risch.Build.Expr.rat ((2 : ℚ) / 1)))))))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def gkS : G0KStored (3) := ⟨[(cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (3)) * tt), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)))], ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt ^ 2 + cc (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3)) * tt + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt + cc (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3))))⟩

def gkW : G0KWitness (QF (3)) := ⟨((cc (⟨(0 : ℚ), (-1/6 : ℚ)⟩ : QF (3)) * tt ^ 2 + cc (⟨(0 : ℚ), (-1/3 : ℚ)⟩ : QF (3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt + cc (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3)))), ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt ^ 2 + cc (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3)) * tt + cc (⟨(-1 : ℚ), (0 : ℚ)⟩ : QF (3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt + cc (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3)))), some { v := (show Frac (QF (3)) from ((cc (⟨(0 : ℚ), (-1/24 : ℚ)⟩ : QF (3)) * tt ^ 4 + cc (⟨(1/3 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt ^ 3 + cc (⟨(0 : ℚ), (-5/18 : ℚ)⟩ : QF (3)) * tt ^ 2 + cc (⟨(2/9 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt + cc (⟨(0 : ℚ), (25/54 : ℚ)⟩ : QF (3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)) * tt ^ 2 + cc (⟨(0 : ℚ), (-4/3 : ℚ)⟩ : QF (3)) * tt + cc (⟨(4/3 : ℚ), (0 : ℚ)⟩ : QF (3))))).1, logs := [((⟨(0 : ℚ), (5/9 : ℚ)⟩ : QF (3)), CPolynomial.C (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (3)) * CPolynomial.X + CPolynomial.C (⟨(0 : ℚ), (-2/3 : ℚ)⟩ : QF (3)))] }⟩

def pr2 : Producers2 :=
  ⟨fun _ => some { d := (3), s := gkS, w := gkW }, fun _ => none, fun _ => none, fun _ => none⟩


/-- `3x² + 4x − 2`. -/
def aLit : Lvl 0 := 3 * Lvl.x 0 ^ 2 + 4 * Lvl.x 0 - 2

def oLit : G0KOffer := { d := 3, s := gkS, w := gkW }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** `toXY e`'s kind, `n` and radicand, and the literal offer's three checks. -/
theorem kernel_pos : (toXY e).map (fun p => decide (p.kind = .g0) && decide (p.n = 2) && decide (p.a = aLit) &&
    checkParamK (p.toG0K gkS) gkW && checkSrcK (p.toG0K gkS) gkW &&
    (match gkW.integral with
     | some ic => checkIntegral (show Frac (QF 3) from gOfK (p.toG0K gkS) gkW).1 ic
     | none => false)) = some true := by decide +kernel

theorem conds : e.conditions = [.logArg (.add (.add (.mul (.rat ((3 : ℚ) / 1)) (.zpow .x 2)) (.mul (.rat ((4 : ℚ) / 1)) .x))
    (.mul (.rat ((-1 : ℚ) / 1)) (.rat ((2 : ℚ) / 1)))), .expArg (.mul (.rat ((1 : ℚ) / 2)) (.log (.add (.add
    (.mul (.rat ((3 : ℚ) / 1)) (.zpow .x 2)) (.mul (.rat ((4 : ℚ) / 1)) .x)) (.mul (.rat ((-1 : ℚ) / 1)) (.rat ((2 : ℚ) / 1))))))] := by
  decide +kernel

open Risch.Analytic Risch.Analytic.A6e Risch.Analytic.Tau Risch.Interval Risch.G0F.Route Risch.GCRoute Filter Topology

theorem lvlFn_aLit (z : ℂ) : lvlFn aLit z = 3 * z ^ 2 + 4 * z - 2 := by
  have h : Tau.eRF aLit = algebraMap (Polynomial ℚ) (RatFunc ℚ) (3 * Polynomial.X ^ 2 + 4 * Polynomial.X - 2) := by
    simp [aLit, Tau.eRF_x, map_ofNat]
  rw [Tau.lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

theorem hcond_pos : ∀ t ∈ Set.Ioi (1 : ℝ), ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  intro t ht cd hcd
  have ht' : (1 : ℝ) < t := ht
  rw [conds] at hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl
  · simp only [Expr.Cond.RealHoldsAt, realValAt]; push_cast; norm_num; nlinarith
  · trivial

theorem hP_pos {p : XYProblem} (hp : toXY e = some p) :
    ∀ t ∈ Set.Ioi (1 : ℝ), AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0 := by
  have h := kernel_pos
  rw [hp] at h
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : p.a = aLit := h.1.1.1.2
  intro t ht
  have ht' : (1 : ℝ) < t := ht
  rw [ha, show lvlFn aLit = fun z => 3 * z ^ 2 + 4 * z - 2 from funext lvlFn_aLit]
  refine ⟨by fun_prop, ?_⟩
  have : (3 * (t : ℂ) ^ 2 + 4 * t - 2) = ((3 * t ^ 2 + 4 * t - 2 : ℝ) : ℂ) := by push_cast; ring
  show (3 * (t : ℂ) ^ 2 + 4 * t - 2) ≠ 0
  rw [this, Complex.ofReal_ne_zero]; nlinarith

/-- **Path test (`d > 0`, G0K-R⁺; non-vacuity).** At `routeExpr6`'s `.g0k` `integral` answer on `e` (the dispatch `hr`
the recorded stand-in), on `(1, ∞)`, for every embedding `σ`: every other hypothesis is discharged, and the jump-free
real log form holds. -/
theorem path_g0k_pos (prF : ProducerF) (prG : ProducerGC) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (w : G0KWitness (QF oLit.d)) (hc : checkParamK (p.toG0K oLit.s) w = true)
    (hs : checkSrcK (p.toG0K oLit.s) w = true) (ic : IntegralCert (QF oLit.d))
    (hi : checkIntegral (show Frac (QF oLit.d) from gOfK (p.toG0K oLit.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk oLit (.integral w hc hs ic hi))))))
    (σ : QF oLit.d →+* ℂ) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a (Set.Ioi 1) Y ∧ (∀ t ∈ Set.Ioi (1 : ℝ), cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB (Set.Ioi 1) (cval (toK e)) (g0kV σ (p.toG0K oLit.s) ic Y) (g0kTerms σ (p.toG0K oLit.s) ic Y) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ Set.Ioi (1 : ℝ), HasDerivAt F (realValAt t e) t) ∧ ∃ C : ℝ,
        ∀ t ∈ Set.Ioi (1 : ℝ) \ exclLF (g0kV σ (p.toG0K oLit.s) ic Y) (g0kTerms σ (p.toG0K oLit.s) ic Y) (Set.Ioi 1),
          F t = (g0kV σ (p.toG0K oLit.s) ic Y t).re +
            ((g0kTerms σ (p.toG0K oLit.s) ic Y).map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum + C :=
  g0k_e_real_pos pr pr2 prF prG e p hp hk oLit w hc hs ic hi hr (by show (0 : ℚ) < 3; norm_num) σ isOpen_Ioi
    (convex_Ioi 1).isPreconnected hcond_pos (hP_pos hp)

end G0KPos

namespace G0KNeg

-- g0k:1.2.1.1 (a+b x+c x^2)^p.m:232: `sqrt(-3*x**2 + 4*x + 2)`
def e : Expr := (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.add (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((-3 : ℚ) / 1)) (Risch.Build.Expr.zpow Risch.Build.Expr.x (2 : ℤ))) (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((4 : ℚ) / 1)) Risch.Build.Expr.x)) (Risch.Build.Expr.rat ((2 : ℚ) / 1))))))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def gkS : G0KStored (-3) := ⟨[(cc (⟨(0 : ℚ), (-1 : ℚ)⟩ : QF (-3)) * tt), (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)))], ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt ^ 2 + cc (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3))))⟩

def gkW : G0KWitness (QF (-3)) := ⟨((cc (⟨(0 : ℚ), (1/6 : ℚ)⟩ : QF (-3)) * tt ^ 2 + cc (⟨(0 : ℚ), (-1/3 : ℚ)⟩ : QF (-3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3)))), ((cc (⟨(1/2 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt ^ 2 + cc (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3)))), some { v := (show Frac (QF (-3)) from ((cc (⟨(0 : ℚ), (1/24 : ℚ)⟩ : QF (-3)) * tt ^ 4 + cc (⟨(-1/3 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt ^ 3 + cc (⟨(0 : ℚ), (-5/18 : ℚ)⟩ : QF (-3)) * tt ^ 2 + cc (⟨(2/9 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(0 : ℚ), (-25/54 : ℚ)⟩ : QF (-3))) / (cc (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)) * tt ^ 2 + cc (⟨(0 : ℚ), (4/3 : ℚ)⟩ : QF (-3)) * tt + cc (⟨(-4/3 : ℚ), (0 : ℚ)⟩ : QF (-3))))).1, logs := [((⟨(0 : ℚ), (5/9 : ℚ)⟩ : QF (-3)), CPolynomial.C (⟨(1 : ℚ), (0 : ℚ)⟩ : QF (-3)) * CPolynomial.X + CPolynomial.C (⟨(0 : ℚ), (2/3 : ℚ)⟩ : QF (-3)))] }⟩

def pr2 : Producers2 :=
  ⟨fun _ => some { d := (-3), s := gkS, w := gkW }, fun _ => none, fun _ => none, fun _ => none⟩


/-- `−3x² + 4x + 2`. -/
def aLit : Lvl 0 := -3 * Lvl.x 0 ^ 2 + 4 * Lvl.x 0 + 2

def oLit : G0KOffer := { d := -3, s := gkS, w := gkW }

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** `toXY e`'s kind, `n` and radicand, and the literal offer's three checks. -/
theorem kernel_neg : (toXY e).map (fun p => decide (p.kind = .g0) && decide (p.n = 2) && decide (p.a = aLit) &&
    checkParamK (p.toG0K gkS) gkW && checkSrcK (p.toG0K gkS) gkW &&
    (match gkW.integral with
     | some ic => checkIntegral (show Frac (QF (-3)) from gOfK (p.toG0K gkS) gkW).1 ic
     | none => false)) = some true := by decide +kernel

theorem conds : e.conditions = [.logArg (.add (.add (.mul (.rat ((-3 : ℚ) / 1)) (.zpow .x 2)) (.mul (.rat ((4 : ℚ) / 1)) .x))
    (.rat ((2 : ℚ) / 1))), .expArg (.mul (.rat ((1 : ℚ) / 2)) (.log (.add (.add
    (.mul (.rat ((-3 : ℚ) / 1)) (.zpow .x 2)) (.mul (.rat ((4 : ℚ) / 1)) .x)) (.rat ((2 : ℚ) / 1)))))] := by
  decide +kernel

open Risch.Analytic Risch.Analytic.A6e Risch.Analytic.Tau Risch.Interval Risch.G0F.Route Risch.GCRoute Filter Topology

theorem lvlFn_aLit (z : ℂ) : lvlFn aLit z = -3 * z ^ 2 + 4 * z + 2 := by
  have h : Tau.eRF aLit = algebraMap (Polynomial ℚ) (RatFunc ℚ) (-3 * Polynomial.X ^ 2 + 4 * Polynomial.X + 2) := by
    simp [aLit, Tau.eRF_x, map_ofNat]
  rw [Tau.lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- The maximal interval: between the radicand's zeros `(2 ∓ √10)/3`. -/
def J : Set ℝ := Set.Ioo ((2 - Real.sqrt 10) / 3) ((2 + Real.sqrt 10) / 3)

/-- The radicand is positive exactly between its zeros: `(3t − 2 + √10)(2 + √10 − 3t) = 3(−3t² + 4t + 2)`. -/
theorem rad_pos {t : ℝ} (ht : t ∈ J) : 0 < -3 * t ^ 2 + 4 * t + 2 := by
  have hs : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have h1 : 0 < 3 * t - 2 + Real.sqrt 10 := by have := ht.1; linarith
  have h2 : 0 < 2 + Real.sqrt 10 - 3 * t := by have := ht.2; linarith
  nlinarith [mul_pos h1 h2]

theorem hcond_neg : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t := by
  intro t ht cd hcd
  rw [conds] at hcd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl
  · simp only [Expr.Cond.RealHoldsAt, realValAt]; push_cast; norm_num; nlinarith [rad_pos ht]
  · trivial

theorem hP_neg {p : XYProblem} (hp : toXY e = some p) :
    ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0 := by
  have h := kernel_neg
  rw [hp] at h
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
  have ha : p.a = aLit := h.1.1.1.2
  intro t ht
  rw [ha, show lvlFn aLit = fun z => -3 * z ^ 2 + 4 * z + 2 from funext lvlFn_aLit]
  refine ⟨by fun_prop, ?_⟩
  have : (-3 * (t : ℂ) ^ 2 + 4 * t + 2) = ((-3 * t ^ 2 + 4 * t + 2 : ℝ) : ℂ) := by push_cast; ring
  show (-3 * (t : ℂ) ^ 2 + 4 * t + 2) ≠ 0
  rw [this, Complex.ofReal_ne_zero]; exact (rad_pos ht).ne'

/-- **Path test (`d < 0`, G0K-R⁻; non-vacuity; an interval touching the radicand's zeros at both ends).** -/
theorem path_g0k_neg (prF : ProducerF) (prG : ProducerGC) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (w : G0KWitness (QF oLit.d)) (hc : checkParamK (p.toG0K oLit.s) w = true)
    (hs : checkSrcK (p.toG0K oLit.s) w = true) (ic : IntegralCert (QF oLit.d))
    (hi : checkIntegral (show Frac (QF oLit.d) from gOfK (p.toG0K oLit.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk oLit (.integral w hc hs ic hi))))))
    (σ : QF oLit.d →+* ℂ) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K oLit.s) ic Y) (g0kTerms σ (p.toG0K oLit.s) ic Y) ∧
      FormRe J (fun t => realValAt t e) (g0kV σ (p.toG0K oLit.s) ic Y) (g0kTerms σ (p.toG0K oLit.s) ic Y) :=
  g0k_e_formRe_neg pr pr2 prF prG e p hp hk oLit w hc hs ic hi hr (by show (-3 : ℚ) < 0; norm_num) σ isOpen_Ioo
    (convex_Ioo _ _).isPreconnected hcond_neg (hP_neg hp)

end G0KNeg
