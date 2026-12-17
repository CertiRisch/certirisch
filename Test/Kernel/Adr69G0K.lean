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

/-! ## The `d > 0` headline's false control (§31.10): the one-constant real form fails for `d < 0` -/

/-- The certificate (the corpus offer's). -/
def icL : IntegralCert (QF (-3)) := gkW.integral.getD ⟨(show Frac (QF (-3)) from (0 : LvlK (QF (-3)) 0)).1, []⟩

theorem icL_logs : icL.logs = [((⟨0, 5 / 9⟩ : QF (-3)),
    CompPoly.CPolynomial.C (⟨1, 0⟩ : QF (-3)) * CompPoly.CPolynomial.X + CompPoly.CPolynomial.C ⟨0, 2 / 3⟩)] := rfl

theorem coord0 : (cc (⟨0, -1⟩ : QF (-3)) * tt : LvlK (QF (-3)) 0) =
    ofPolyK (CompPoly.CPolynomial.C (⟨0, -1⟩ : QF (-3)) * CompPoly.CPolynomial.X) := by decide +kernel

theorem coord1 : (cc (⟨1, 0⟩ : QF (-3)) : LvlK (QF (-3)) 0) = ofPolyK (CompPoly.CPolynomial.C (⟨1, 0⟩ : QF (-3))) := by
  decide +kernel

theorem lvlKFn_ofPolyK (σ : QF (-3) →+* ℂ) (P : Poly (QF (-3))) (z : ℂ) :
    lvlKFn σ (ofPolyK P) z = (CompPoly.CPolynomial.toPoly P).eval₂ σ z := by
  show (CompPoly.CPolynomial.toPoly P).eval₂ σ z / (CompPoly.CPolynomial.toPoly (1 : Poly (QF (-3)))).eval₂ σ z = _
  simp

theorem mem_J23 : (2 / 3 : ℝ) ∈ J := by
  have h := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 10)
  exact ⟨by linarith, by linarith⟩

/-- **The `d > 0` headline's conclusion without `0 < d` is false** (§31.10's upgrade, exact): on the `d < 0` entry's
maximal interval, for every embedding `σ` and every branch, the real log form with one constant is not an
antiderivative. The log coefficient `σ((5/9)√−3)` is purely imaginary, so the form would make the argument of
`U = Y + σ(√−3)·(2/3 − x)` locally constant off the excluded points; but `Im U / Re U = Im σ(√−3)·(2/3 − x)/Y(x)`
vanishes only at `2/3`, and its continuity from the right of `2/3` forces it to vanish there. -/
theorem ctl_real_pos_neg (p : XYProblem) (hp : toXY e = some p) (σ : QF (-3) →+* ℂ) :
    ¬ ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K gkS) icL Y) (g0kTerms σ (p.toG0K gkS) icL Y) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧ ∃ C : ℝ,
        ∀ t ∈ J \ exclLF (g0kV σ (p.toG0K gkS) icL Y) (g0kTerms σ (p.toG0K gkS) icL Y) J,
          F t = (g0kV σ (p.toG0K gkS) icL Y t).re +
            ((g0kTerms σ (p.toG0K gkS) icL Y).map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum + C := by
  rintro ⟨Y, hY, hreal, hB, F, hF, C, hFC⟩
  set V := g0kV σ (p.toG0K gkS) icL Y with hVdef
  set T := g0kTerms σ (p.toG0K gkS) icL Y with hTdef
  -- the embedding: `s = σ(√−3)` is purely imaginary
  set s := σ QuadraticAlgebra.omega with hsdef
  have hq : ∀ q : ℚ, σ (algebraMap ℚ (QF (-3)) q) = (q : ℂ) := fun q => by
    rw [show σ (algebraMap ℚ (QF (-3)) q) = (σ.comp (algebraMap ℚ (QF (-3)))) q from rfl,
      RingHom.ext_rat (σ.comp (algebraMap ℚ (QF (-3)))) (algebraMap ℚ ℂ)]
    simp
  have hmk : ∀ a b : ℚ, σ (⟨a, b⟩ : QF (-3)) = (a : ℂ) + (b : ℂ) * s := fun a b => by
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, map_add, Algebra.smul_def, map_mul, hq, hq]
  have hss : s * s = -3 := by
    rw [hsdef, ← map_mul, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_add, map_mul, hq, hq]
    push_cast; ring
  have h1 := congrArg Complex.re hss
  have h2 := congrArg Complex.im hss
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im] at h1 h2
  norm_num at h1 h2
  have hsim : s.im ≠ 0 := fun h => by rw [h] at h1; nlinarith [sq_nonneg s.re]
  have hsre : s.re = 0 := by
    rcases mul_eq_zero.1 (show s.re * s.im * 2 = 0 by linarith) with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h
      · exact absurd h hsim
    · norm_num at h
  -- the input's facts (kernel)
  have hk := kernel_neg
  rw [hp] at hk
  simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at hk
  have hn : p.n = 2 := hk.1.1.1.1.2
  have ha : p.a = aLit := hk.1.1.1.2
  -- the branch is real and nonzero on `J`
  have hYr : ∀ t ∈ J, (Y t).im = 0 ∧ (Y t).re ≠ 0 := fun t ht => by
    have hsq := (hY t ht).2.self_of_nhds
    rw [hn, ha, lvlFn_aLit] at hsq
    have hr : (-3 * (t : ℂ) ^ 2 + 4 * t + 2) = ((-3 * t ^ 2 + 4 * t + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hr] at hsq
    have hre := congrArg Complex.re hsq
    have him := congrArg Complex.im hsq
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hpos := rad_pos ht
    have hre0 : (Y t).re ≠ 0 := fun h => by rw [h] at hre; nlinarith [sq_nonneg (Y t).im]
    exact ⟨by rcases mul_eq_zero.1 (show (Y t).re * (Y t).im * 2 = 0 by linarith) with h | h
              · rcases mul_eq_zero.1 h with h | h
                · exact absurd h hre0
                · exact h
              · norm_num at h, hre0⟩
  -- the one log term, explicitly: coefficient `(5/9)·s`, argument `U = Y + s·(2/3 − x)`
  set U : ℂ → ℂ := fun z => Y z + s * (2 / 3 - z) with hUdef
  have hτ : ∀ z, g0kTau σ (p.toG0K gkS) Y z = -s * z + Y z := fun z => by
    simp only [g0kTau, XYProblem.toG0K, gkS, List.zipIdx, List.map, List.sum_cons, List.sum_nil, coord0, coord1,
      lvlKFn_ofPolyK, CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.X_toPoly, CompPoly.CPolynomial.C_toPoly,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, hmk]
    push_cast; ring
  have hT : T = [((5 / 9 : ℚ) * s, U)] := by
    simp only [hTdef, g0kTerms, icL_logs, List.map_cons, List.map_nil, hmk]
    congr 1
    refine Prod.ext (by push_cast; ring) (funext fun z => ?_)
    simp only [lvlKFn_ofPolyK, CompPoly.CPolynomial.toPoly_add, CompPoly.CPolynomial.toPoly_mul,
      CompPoly.CPolynomial.X_toPoly, CompPoly.CPolynomial.C_toPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X, hmk, hτ, hUdef]
    push_cast; ring
  set c : ℂ := (5 / 9 : ℚ) * s
  have hcre : c.re = 0 := by simp [c, Complex.mul_re, hsre]
  have hcim : c.im ≠ 0 := by
    simp only [c, Complex.mul_im, Complex.ratCast_re, Complex.ratCast_im, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) hsim
  -- `F` and `Re Fc` are antiderivatives of the same function on `J`
  obtain ⟨hZ, Fc, hFc, hrest⟩ := hB
  obtain ⟨ℓ, hℓ⟩ := contLogLF_exists isOpen_Ioo V T
  obtain ⟨hloc, -⟩ := hrest ℓ hℓ
  have hReFc : ∀ t ∈ J, HasDerivAt (fun y => (Fc y).re) (realValAt t e) t := fun t ht => by
    have h := (Complex.reCLM.hasFDerivAt (x := Fc t)).comp_hasDerivAt t (hFc t ht)
    convert h using 1
    · rfl
    · simp [hreal t ht]
  obtain ⟨K, hK⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
    (f := fun y => F y - (Fc y).re)
    (fun t ht => ((hF t ht).sub (hReFc t ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      exact ((hF t ht).sub (hReFc t ht)).deriv.trans (sub_self _))
  -- on `J \ Z`, `Im ℓ₀` is locally constant (`F = Re V + C` there, and `Re (c ℓ₀) = −Im c · Im ℓ₀`)
  have hanti : ∀ y, antiLF V T ℓ y = V y + c * ℓ 0 y := fun y => by simp [antiLF, hT]
  have hsum : ∀ y, ((T.map fun cu => cu.1.re * Real.log ‖cu.2 y‖).sum) = 0 := fun y => by simp [hT, hcre]
  set Z := exclLF V T J
  have hJZo : IsOpen (J \ Z) := isOpen_diff_exclLF isOpen_Ioo V T
  have himloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, (ℓ 0 y).im = (ℓ 0 t).im := fun t ht => by
    filter_upwards [hloc t ht, hJZo.mem_nhds ht] with y hy hyJ
    have e1 := hFC y hyJ
    have e2 := hFC t ht
    have k1 := hK y hyJ.1
    have k2 := hK t ht.1
    rw [hsum] at e1 e2
    have hre := congrArg Complex.re hy
    simp only [Complex.sub_re, hanti, Complex.add_re, Complex.mul_re, hcre, zero_mul, zero_sub] at hre
    have : c.im * (ℓ 0 y).im = c.im * (ℓ 0 t).im := by
      linarith
    exact mul_left_cancel₀ hcim this
  -- `q = Im U / Re U = tan (Im ℓ₀)` is locally constant on `J \ Z`
  set q : ℝ → ℝ := fun y => (U y).im / (U y).re
  have hexp : ∀ y ∈ J \ Z, Complex.exp (ℓ 0 y) = U y := fun y hy => by
    have := (hℓ 0 (by simp [hT])).2 y hy
    simpa [hT] using this
  have hqtan : ∀ y ∈ J \ Z, q y = Real.tan (ℓ 0 y).im := fun y hy => by
    simp only [q, ← hexp y hy, Complex.exp_re, Complex.exp_im, Real.tan_eq_sin_div_cos]
    field_simp [Real.exp_ne_zero]
  have hqloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, q y = q t := fun t ht => by
    filter_upwards [himloc t ht, hJZo.mem_nhds ht] with y hy hyJ
    rw [hqtan y hyJ, hqtan t ht, hy]
  -- explicitly, `q y = Im s · (2/3 − y) / Re Y(y)`
  have hqexp : ∀ y ∈ J, q y = s.im * (2 / 3 - y) / (Y y).re := fun y hy => by
    simp only [q, hUdef, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re, (hYr y hy).1, hsre]
    simp
  -- a right neighbourhood of `2/3` inside `J \ Z`
  obtain ⟨δ, hδ, hδZ⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hZ (2 / 3) mem_J23))
  obtain ⟨δ', hδ', hδJ⟩ := Metric.isOpen_iff.1 isOpen_Ioo (2 / 3) mem_J23
  set ε := min δ δ'
  have hε : 0 < ε := lt_min hδ hδ'
  have hI : ∀ y ∈ Set.Ioo (2 / 3 : ℝ) (2 / 3 + ε), y ∈ J \ Z := fun y hy => by
    have hd : dist y (2 / 3) < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]
    refine ⟨hδJ (lt_of_lt_of_le hd (min_le_right _ _)), fun hyZ => ?_⟩
    exact hδZ (lt_of_lt_of_le hd (min_le_left _ _)) (ne_of_gt hy.1) hyZ
  -- `q` is constant on that neighbourhood, and its limit at `2/3` is `q (2/3) = 0`
  have hqconst : ∀ x ∈ Set.Ioo (2 / 3 : ℝ) (2 / 3 + ε), ∀ y ∈ Set.Ioo (2 / 3 : ℝ) (2 / 3 + ε), q x = q y :=
    fun x hx y hy => isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun t ht => ((hasDerivAt_const t (q t)).congr_of_eventuallyEq (hqloc t (hI t ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => ((hasDerivAt_const t (q t)).congr_of_eventuallyEq (hqloc t (hI t ht))).deriv) hx hy
  have hqcont : ContinuousAt q (2 / 3) := by
    have hY23 := (hY (2 / 3) mem_J23).1
    have hYc : ContinuousAt (fun y : ℝ => (Y y).re) (2 / 3) :=
      Complex.continuous_re.continuousAt.comp (hY23.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    have hUim : ContinuousAt (fun y : ℝ => (U y).im) (2 / 3) := by
      have : ContinuousAt (fun y : ℝ => U y) (2 / 3) :=
        (hY23.continuousAt.comp Complex.continuous_ofReal.continuousAt).add
          (continuousAt_const.mul (continuousAt_const.sub Complex.continuous_ofReal.continuousAt))
      exact Complex.continuous_im.continuousAt.comp this
    have hUre : ContinuousAt (fun y : ℝ => (U y).re) (2 / 3) := by
      have : ContinuousAt (fun y : ℝ => U y) (2 / 3) :=
        (hY23.continuousAt.comp Complex.continuous_ofReal.continuousAt).add
          (continuousAt_const.mul (continuousAt_const.sub Complex.continuous_ofReal.continuousAt))
      exact Complex.continuous_re.continuousAt.comp this
    have hre0 : (U ((2 / 3 : ℝ) : ℂ)).re ≠ 0 := by
      simp only [hUdef, Complex.add_re, Complex.mul_re, hsre]; simpa using (hYr _ mem_J23).2
    exact hUim.div hUre hre0
  set y₁ := 2 / 3 + ε / 2
  have hy₁ : y₁ ∈ Set.Ioo (2 / 3 : ℝ) (2 / 3 + ε) := ⟨by simp [y₁]; linarith, by simp [y₁]; linarith⟩
  have hlim : Tendsto q (𝓝[>] (2 / 3)) (𝓝 (q y₁)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (2 / 3 : ℝ) < 2 / 3 + ε)] with x hx
    exact hqconst y₁ hy₁ x hx
  have h23 : q (2 / 3) = 0 := by rw [hqexp _ mem_J23]; simp
  have hq1 : q y₁ = 0 := by
    rw [← h23]; exact tendsto_nhds_unique hlim (hqcont.tendsto.mono_left nhdsWithin_le_nhds)
  rw [hqexp y₁ (hI y₁ hy₁).1] at hq1
  rcases div_eq_zero_iff.1 hq1 with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact hsim h
    · simp [y₁] at h; linarith
  · exact (hYr y₁ (hI y₁ hy₁).1).2 h

end G0KNeg
