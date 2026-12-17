import Risch.Analytic.SqAlong

/-! # ADR 0069 §29.7 item 5: Sq-H on a corpus answer with a `log` component (kernel)

`x^(3/2)/√(x⁵+1)` (Rubi 1.1.3.2 m:1970, `Test/Route2Sq17.lean`'s entry: the same input and certificate), on
`J = (0, ∞)` with the principal branches `√z`, `√(z⁵+1)`. Its certificate's one nonzero component (`n = 3`,
`y_S = y₀y₁`) is a `log` with one log term `(1/10, 2x⁵ + 1, 2x²)` (an `asinh`): Sq-H's pair terms and `nzB` are
exercised on a real answer. The checks are kernel-checked (two declarations, for memory); nothing here is a stand-in
(the entry point is applied directly, not through the router).
-/

namespace Adr69SqLogKernel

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


-- sq:1.1.3.2 (c x)^m (a+b x^n)^p.m:1970: `x**(3/2)/sqrt(x**5 + 1)`
def e : Expr := (Risch.Build.Expr.mul (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((3 : ℚ) / 2)) (Risch.Build.Expr.log Risch.Build.Expr.x))) (Risch.Build.Expr.zpow (Risch.Build.Expr.exp (Risch.Build.Expr.mul (Risch.Build.Expr.rat ((1 : ℚ) / 2)) (Risch.Build.Expr.log (Risch.Build.Expr.add (Risch.Build.Expr.zpow Risch.Build.Expr.x (5 : ℤ)) (Risch.Build.Expr.rat ((1 : ℚ) / 1)))))) (-1 : ℤ)))

def pr : Producers :=
  ⟨fun _ => none, fun _ => none, fun _ => none⟩

def sqIn : SqInput := ⟨[((1 : Lvl 0) * X ^ 1), ((1 : Lvl 0) * X ^ 5 + (1 : Lvl 0))], (.mul (.pow (.y 0) 3) (.inv (.y 1))), [((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 5 + (1 : Lvl 0)))]⟩

def sqC : SqCert := ⟨⟨[(((0 : Lvl 0)), ((1 : Lvl 0))), (((1 : Lvl 0)), (((-1 : Lvl 0) * X ^ 1) / ((5 : Lvl 0))))], [(((-1 : Lvl 0) * X ^ 4), ((1 : Lvl 0)))]⟩, [.zero, .zero, .zero, (.log ((0 : Lvl 0)) [⟨(1/10 : ℚ), ((2 : Lvl 0) * X ^ 5 + (1 : Lvl 0)), ((2 : Lvl 0) * X ^ 2)⟩])], none⟩

def pr2 : Producers2 :=
  ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => some (⟨[((0 : Lvl 0)), ((0 : Lvl 0)), ((0 : Lvl 0)), (((1 : Lvl 0) * X ^ 1) / ((1 : Lvl 0) * X ^ 5 + (1 : Lvl 0)))]⟩, sqC)⟩



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** Independence and the source check. -/
theorem kernel_IS : (checkIndep sqIn.P sqC.indep && checkSrcQ sqIn) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Kernel.** The component checks (`checkLog` on `y_S² = x·(x⁵ + 1)`). -/
theorem kernel_A : checkAllComps sqIn sqC = true := by decide +kernel

theorem kernel_checks : (checkIndep sqIn.P sqC.indep && checkSrcQ sqIn && checkAllComps sqIn sqC) = true := by
  rw [kernel_IS, kernel_A]; rfl

open Risch.Analytic Risch.Analytic.A6e Risch.Analytic.Tau

theorem lvlFn_P0 (z : ℂ) : lvlFn ((1 : Lvl 0) * Lvl.x 0 ^ 1) z = z := by
  have h : Tau.eRF ((1 : Lvl 0) * Lvl.x 0 ^ 1) = algebraMap ℚ[X] (RatFunc ℚ) Polynomial.X := by
    simp [Tau.eRF_x]
  rw [lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

theorem lvlFn_P1 (z : ℂ) : lvlFn ((1 : Lvl 0) * Lvl.x 0 ^ 5 + (1 : Lvl 0)) z = z ^ 5 + 1 := by
  have h : Tau.eRF ((1 : Lvl 0) * Lvl.x 0 ^ 5 + (1 : Lvl 0)) =
      algebraMap ℚ[X] (RatFunc ℚ) (Polynomial.X ^ 5 + 1) := by
    simp [Tau.eRF_x]
  rw [lvlFn_eq, h, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]; simp

/-- The principal branches `√z` and `√(z⁵ + 1)`. -/
noncomputable def Yb : ℕ → ℂ → ℂ := fun i z => if i = 0 then Complex.exp (Complex.log z / 2)
  else Complex.exp (Complex.log (z ^ 5 + 1) / 2)

theorem slit_of_pos {w : ℂ} {r : ℝ} (hw : w = r) (hr : 0 < r) : w ∈ Complex.slitPlane := by
  rw [hw]; exact Complex.ofReal_mem_slitPlane.2 hr

theorem branch_sq {W : ℂ → ℂ} {t : ℝ} (hW : AnalyticAt ℂ W t) (hs : W t ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => Complex.exp (Complex.log (W z) / 2)) t ∧
      ∀ᶠ z in 𝓝 (t : ℂ), Complex.exp (Complex.log (W z) / 2) ^ 2 = W z := by
  refine ⟨((hW.clog hs).div_const).cexp, ?_⟩
  filter_upwards [hW.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hs)] with z hz
  rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log (W z) / 2) = Complex.log (W z) by
    push_cast; ring, Complex.exp_log (Complex.slitPlane_ne_zero hz)]

theorem Yb0 : Yb 0 = fun z => Complex.exp (Complex.log z / 2) := funext fun z => by simp [Yb]

theorem Yb1 : Yb 1 = fun z => Complex.exp (Complex.log (z ^ 5 + 1) / 2) := funext fun z => by simp [Yb]

theorem sqAlong_Yb : SqAlong sqIn.P (Set.Ioi 0) Yb := by
  intro i hi t ht
  have ht' : (0 : ℝ) < t := ht
  have hi2 : i = 0 ∨ i = 1 := by simp [sqIn] at hi; omega
  rcases hi2 with rfl | rfl
  · have h := branch_sq (W := fun z => z) analyticAt_id (slit_of_pos rfl ht')
    rw [Yb0]
    refine ⟨h.1, ?_⟩
    filter_upwards [h.2] with z hz
    simp only [sqIn, List.getD_cons_zero, lvlFn_P0]
    exact hz
  · have h := branch_sq (W := fun z => z ^ 5 + 1) (by fun_prop)
      (slit_of_pos (r := t ^ 5 + 1) (by push_cast; ring) (by positivity))
    rw [Yb1]
    refine ⟨h.1, ?_⟩
    filter_upwards [h.2] with z hz
    simp only [sqIn, List.getD_cons_succ, List.getD_cons_zero, lvlFn_P1]
    exact hz

theorem hsrc_Yb : ∀ t ∈ Set.Ioi (0 : ℝ), AnalyticAt ℂ (sqSrcFn sqIn Yb) t := by
  intro t ht
  have h0 := (sqAlong_Yb 0 (by simp [sqIn]) t ht).1
  have h1 := (sqAlong_Yb 1 (by simp [sqIn]) t ht).1
  have hsrc : sqSrcFn sqIn Yb = fun z => Yb 0 z ^ 3 * (Yb 1 z)⁻¹ := funext fun z => by
    simp [sqSrcFn, sqIn, XYkExpr.eval]
  rw [hsrc]
  exact (h0.pow 3).mul (h1.inv (by simp [Yb, Complex.exp_ne_zero]))

/-- **Sq-H on the corpus answer** (every hypothesis discharged; the checks in the kernel). -/
theorem sq_along_log : FormB (Set.Ioi 0) (sqSrcFn sqIn Yb) (sqV sqIn sqC Yb) (sqTerms sqIn sqC Yb) :=
  sq_along kernel_checks isOpen_Ioi (convex_Ioi 0).isPreconnected sqAlong_Yb hsrc_Yb

end Adr69SqLogKernel
