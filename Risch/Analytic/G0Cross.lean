import Risch.Analytic.TrigRoutedX
import Risch.Analytic.HypAlong
import Risch.Analytic.G0Pin

/-!
# ADR 0069 §24 (A6e-2): the interval meaning of the G0 route's answers

Signed off by the lead (§25.8, 2026-12-16): D1 (`.g0` only), D2 (the real form), D3 (between chart points); the
statements A6e-2-F, A6e-2-R, A6e-2-T.

* **A6e-2-F** `g0_family_exists`: at every point of `J`, the run's tower read in the germ field (A7's realization on
  the values field, pinned by A6e-2-X: `x ↦ X`, `y ↦ E((1/n)·Lg a)`, the generators ↦ the step nodes' values), with
  the certificate's identity; the family is coherent, since every generator is read as the germ of one function on
  `ℂ` (`g0Gen`), whatever the point.
* **A6e-2-R** `g0_cross_of_hyps`: the generic real form (A6d-1a's `_gen` lemmas) on an open preconnected `J`.
* **A6e-2-T** `trig_g0_cross`: the trig route's `.g0` answers on `e_t`, read at `x` through `τ_q`, between chart
  points.

`g0Y`, `g0Nodes`, `g0Gen` are proof-internal (no statement mentions them).
-/

open Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e2

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0
  Risch.Trig Risch.M2I

theorem x_from0 : ∀ m, Lvl.x m = from0 m (Lvl.x 0)
  | 0 => rfl
  | m + 1 => by rw [Lvl.x_succ, x_from0 m]; rfl

/-! ## The generators' functions (proof-internal) -/

/-- The radical's function along `L`: `exp((1/n)·L(a))`, `(a, n)` the radicand of `e`. -/
def g0Y (L : ExprK QI → ℂ → ℂ) (e : Expr) : ℂ → ℂ :=
  match radicand e with
  | some (some (a, n)) => fun z => Complex.exp ((((n : ℚ)⁻¹ : ℚ) : ℂ) * L (toK a) z)
  | _ => fun _ => 0

/-- The step nodes of `e`'s `.g0` problem. -/
def g0Nodes (e : Expr) : List Expr :=
  match radicand e with
  | some (some (a, n)) => stepNodes e (radAtoms e a n) (some (.log a))
  | _ => []

/-- The generators' functions: `t ↦ Σ coordᵢ(z)·Y(z)ⁱ`, `θⱼ ↦` the `j`-th step node's reading. -/
def g0Gen (L : ExprK QI → ℂ → ℂ) (e : Expr) (inp : G0Input) (i : Fin (inp.m + 1)) : ℂ → ℂ :=
  if (i : ℕ) = 0 then fun z => (inp.coord.zipIdx.map fun q => lvlFn q.1 z * g0Y L e z ^ q.2).sum
  else fun z => (((g0Nodes e)[(i : ℕ) - 1]?).map fun t => cvalL L (toK t) z).getD 0

/-! ## A6e-2-F at a point -/

/-- A subterm's value in `D`'s structure is the germ of its reading. -/
theorem sub_germ {e t : Expr} (ht : t ∈ e.subterms) {x : ℂ} {L : ExprK QI → ℂ → ℂ} {D : ExpDomain x}
    (hkh : KHypsK (toK e) x L D) :
    AnalyticAt ℂ (cvalL L (toK t)) x ∧ GermOf x (cvalL L (toK t)) (t.eval D.toExpLog (Analytic.X x)) := by
  have hk := khyps_sub (mem_toK_subterms.2 ⟨t, ht, rfl⟩) hkh
  obtain ⟨-, hF, hev⟩ := kbridge x L D (toK t) hk.hL hk.hnz hk.hexp hk.hlogA
  exact ⟨hF, ⟨hF.meromorphicAt, by rw [← toK_eval (σZ x), hev]⟩⟩

/-- **A6e-2-F at a point.** For a `.g0` `integral` answer on a regular stored tower, at any `x ∈ ℂ` with `KHypsK`:
`e`'s reading is analytic at `x`, and a ring hom of the tower into `M x` satisfies the certificate's identity with
its germ and reads every generator as the germ of `g0Gen`. -/
theorem g0_point {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored)
    {c : ParamCert} (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (hreg : IsRegularTower s.T) (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (x : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain x) (hkh : KHypsK (toK e) x L D) :
    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) x, ∃ φ : Lvl (p.toG0 s).m →+* M x,
      mk x (cvalL L (toK e)) hF.meromorphicAt = certRHS ic φ ∧
      ∀ i, GermOf x (g0Gen L e (p.toG0 s) i) (φ (Lvl.gens _ i)) := by
  obtain ⟨hdef, hF, hev⟩ := kbridge_eval e x L D hkh.hL hkh.hnz hkh.hexp hkh.hlogA
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e x D.toExpLog hdef
  set F := valField ℂ D.toExpLog (Analytic.X x) e with hFdef
  let _ := restrictDifferential F hFs
  obtain ⟨R, hR, hRx, hy0, a, n, hra, -, hlog, hRy, hgen, hnodes⟩ :=
    g0_bridge_pin (C := ℂ) hp hk s hc hs hreg hcF hCF _ _ hXF hgenF hdefF
  set ι : F →ₐ[ℂ] M x := F.val with hιdef
  have hι : ∀ b : F, ι b′ = (ι b)′ := fun _ => rfl
  -- values in `F` read as in `M x`
  have hres : ∀ t ∈ e.subterms, ι (t.eval (restrictExpLog D.toExpLog F hFs) ⟨Analytic.X x, mem_valField_X _ _ e⟩) =
      t.eval D.toExpLog (Analytic.X x) := fun t ht =>
    (restrict_eval D.toExpLog F hFs ⟨Analytic.X x, mem_valField_X _ _ e⟩ t (defined_of_mem_subterms hdef ht)
      fun s' hs' => mem_valField_sub _ _ (subterms_trans hs' ht)).2
  have hιx : ι (R.ev (Lvl.x 0)) = Analytic.X x := by rw [hRx]; rfl
  refine ⟨hF, ι.toRingHom.comp R.ρ, ?_, fun i => ?_⟩
  · have h2 : ι (R.srcVal (p.toG0 s).src.f) = mk x (cvalL L (toK e)) hF.meromorphicAt := by
      rw [← hev, ← hevF]; exact congrArg Subtype.val hR
    rw [← h2, integral_identity hc hs R ic hic, certVal_map ι hι]
    rfl
  · have hφ : ∀ b, (ι.toRingHom.comp R.ρ) b = ι (R.ρ b) := fun _ => rfl
    -- the radical
    have hY : GermOf x (g0Y L e) (ι R.y) := by
      obtain ⟨hLa, hgL⟩ := sub_germ hlog hkh
      change AnalyticAt ℂ (L (toK a)) x at hLa
      have hb : AnalyticAt ℂ (fun z => ((((n : ℚ)⁻¹ : ℚ) : ℂ)) * L (toK a) z) x := analyticAt_const.mul hLa
      set SF := restrictExpLog D.toExpLog F hFs with hSF
      set XF : F := ⟨Analytic.X x, mem_valField_X _ _ e⟩ with hXFdef
      set bF : F := ((((n : ℚ)⁻¹ : ℚ)) : F) * SF.Lg (a.eval SF XF) with hbF
      have hbG : GermOf x (fun z => ((((n : ℚ)⁻¹ : ℚ) : ℂ)) * L (toK a) z) (ι bF) := by
        have h1 : ι (SF.Lg (a.eval SF XF)) = (Expr.log a).eval D.toExpLog (Analytic.X x) := hres _ hlog
        rw [hbF, map_mul, map_ratCast, h1]
        exact (GermOf.ratCast _).mul hgL
      have hmem : D.toExpLog.E (ι bF) ∈ F := by
        by_contra hno
        apply hy0
        rw [hRy]
        simp only [hSF, restrictExpLog]
        exact dite_eq_right_of_eq_false (eq_false hno)
      have hyv : ι R.y = D.toExpLog.E (ι bF) := by
        rw [hRy]; exact restrictExpLog_E D.toExpLog F hFs bF hmem
      obtain ⟨_hm, hbe⟩ := hbG
      rw [hyv, hbe]
      show GermOf x (g0Y L e) (expAn x _)
      rw [expAn_mk hb]
      unfold g0Y
      rw [hra]
      exact ⟨_, rfl⟩
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = 0 := Fin.ext hi
      subst hi0
      have hg : g0Gen L e (p.toG0 s) 0 =
          fun z => ((p.toG0 s).coord.zipIdx.map fun q => lvlFn q.1 z * g0Y L e z ^ q.2).sum := by
        simp [g0Gen]
      rw [hg, Lvl.gens_zero, x_from0, hφ, R.coord, map_list_sum, List.map_map]
      refine GermOf.list_sum _ fun q _ => ?_
      simp only [Function.comp_apply, map_mul, map_pow]
      exact (germ_lvlFn (ι.toRingHom.comp R.ev) hιx q.1).mul (hY.pow q.2)
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (i : ℕ) = j + 1 := ⟨(i : ℕ) - 1, by omega⟩
      have hj1 : j + 1 < (p.toG0 s).m + 1 := hj ▸ i.isLt
      have hie : i = ⟨j + 1, hj1⟩ := Fin.ext hj
      have hgv : R.ρ (Lvl.gens _ i) = genVal R.ρ j := by
        rw [hie]; unfold genVal; simp only [hj1, ↓reduceDIte]
      have hg : g0Gen L e (p.toG0 s) i =
          fun z => (((g0Nodes e)[j]?).map fun t => cvalL L (toK t) z).getD 0 := by
        funext z; simp [g0Gen, hj]
      rw [hg, hφ, hgv, hgen]
      unfold g0Nodes thetaOf
      rw [hra]
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      rcases ht : (stepNodes e (radAtoms e a n) (some a.log))[j]? with _ | t
      · simpa using (GermOf.zero (z := x))
      · simp only [Option.map_some, Option.getD_some]
        rw [hres t (hnodes t (List.mem_of_getElem? ht))]
        exact (sub_germ (hnodes t (List.mem_of_getElem? ht)) hkh).2

/-! ## Provenance: the stored tower is regular -/

theorem g0_reg {pr : Producers} {e : Expr} {p : XYProblem} {hp : toXY e = some p} {hk : p.kind = .g0}
    {s : G0Stored} {c : ParamCert} {hc : checkParam (p.toG0 s) c = true} {hs : checkSrc (p.toG0 s) c = true}
    {ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c)}
    {hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true}
    (hr : routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic))) : IsRegularTower s.T := by
  obtain ⟨-, ⟨c0, -, hrc⟩, -⟩ := routeExpr_g0 pr e p hp hk s _ hr
  have hrr := (rischG0Core_answer _ _ _ c hc hs (.integral ic hic) hrc.symm).2
  exact isRegularTower_of_ne_invalid (f := gOf (p.toG0 s) c) fun w hw => by cases hrr.trans hw

theorem g0_reg3 {pr : Producers} {pr2 : Producers2} {e : Expr} {p : XYProblem} {hp : toXY e = some p}
    {hk : p.kind = .g0} {s : G0Stored} {c : ParamCert} {hc : checkParam (p.toG0 s) c = true}
    {hs : checkSrc (p.toG0 s) c = true} {ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c)}
    {hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true}
    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))) :
    IsRegularTower s.T :=
  g0_reg (routeExpr2_base_eq pr pr2 e _ (routeExpr3_base_eq pr pr2 e _ hr).symm).symm

theorem g0_reg6 {pr : Producers} {pr2 : Producers2} {prF : G0F.Route.ProducerF} {prG : GCRoute.ProducerGC}
    {e : Expr} {p : XYProblem} {hp : toXY e = some p}
    {hk : p.kind = .g0} {s : G0Stored} {c : ParamCert} {hc : checkParam (p.toG0 s) c = true}
    {hs : checkSrc (p.toG0 s) c = true} {ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c)}
    {hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true}
    (hr : GCRoute.routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))))) :
    IsRegularTower s.T :=
  g0_reg3 (A5b.routeExpr5_base_base_eq pr pr2 prF e _ (GCRoute.routeExpr6_base_eq pr pr2 prF prG e hr).symm)

/-! ## A6e-2-F, A6e-2-R -/

open G0F.Route GCRoute in
/-- **A6e-2-F (the G0 family).** For `routeExpr6`'s `.g0` `integral` answer, any `J`, branches `L` and domains `D`
with `KHypsK` at every point of `J`: `e`'s reading is analytic on `J`, and the run's tower has a coherent family of
ring homs into the germ fields along `J` satisfying the certificate's identity with `e`'s germ at every point. -/
theorem g0_family_exists (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)) :
    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
      (∀ a, CohF J fun x hx => φ x hx a) ∧
      ∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx) := by
  have hreg := g0_reg6 hr
  choose hF φ hid hgerm using fun x (hx : x ∈ J) =>
    g0_point hp hk s hc hs hreg ic hic (x : ℂ) L (D x) (hkh x hx)
  exact ⟨hF, φ, fun a => coherent_of_gens_mero J φ (g0Gen L e (p.toG0 s)) (fun i x hx => hgerm x hx i) a, hid⟩

open G0F.Route GCRoute in
/-- **A6e-2-R (the G0 real form on `J`).** On an open preconnected `J`, A6e-2-F's family: the excluded set is closed
and discrete in `J`, real representatives and continuous arguments exist on `J \ exclSet`, and one `F` is an
antiderivative of `Re e` on all of `J`, equal to the certificate's real form off the excluded set. -/
theorem g0_cross_of_hyps (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)) :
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
          ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t := by
  obtain ⟨hF, φ, hcoh, hid⟩ := g0_family_exists pr pr2 prF prG e p hp hk s c hc hs ic hic hr J L D hkh
  have hZd := exclSet_discrete_gen ic hic J hJo φ hcoh
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ := cross_reps_exist_gen ic hic J hJo φ hcoh _ hF hid
  obtain ⟨θ', hθ', F, hF', hFR⟩ := realForm_cross_exists_gen ic hic J hJo hJc φ hcoh _ hF hid _ hZd V U S θ
    hV hU hS hU0 hS0 fun rs hrs α hα _ => hθ rs hrs α hα
  exact ⟨hF, φ, hcoh, hid, hZd, V, U, S, θ', hV, hU, hS, hθ', F, hF', hFR⟩

/-! ## Composition with an analytic map (proof-internal) -/

section Comp

variable {x t : ℂ} (τ : ℂ → ℂ) (hτA : AnalyticAt ℂ τ x) (hτv : τ x = t) (hτt : Tendsto τ (𝓝[≠] x) (𝓝[≠] t))

/-- Composition with `τ`, on punctured germs. -/
def germCompG : G t →+* G x where
  toFun g := g.compTendsto τ hτt
  map_one' := rfl
  map_mul' a b := by
    induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl
  map_zero' := rfl
  map_add' a b := by
    induction a using Germ.inductionOn; induction b using Germ.inductionOn; rfl

include hτA hτv in
theorem comp_mer {f : ℂ → ℂ} (hf : MeromorphicAt f t) : MeromorphicAt (f ∘ τ) x :=
  (hτv ▸ hf : MeromorphicAt f (τ x)).comp_analyticAt hτA

/-- Composition with `τ`, on meromorphic germs: `M t → M x`, `[f] ↦ [f ∘ τ]`. -/
def germComp : M t →+* M x :=
  ((germCompG τ hτt).comp (merSub t).subtype).codRestrict (merSub x) fun a => by
    obtain ⟨g, hg⟩ := a
    induction g using Germ.inductionOn with
    | h f => exact comp_mer τ hτA hτv hg

theorem germComp_mk (f : ℂ → ℂ) (hf : MeromorphicAt f t) :
    germComp τ hτA hτv hτt (mk t f hf) = mk x (f ∘ τ) (comp_mer τ hτA hτv hf) := rfl

theorem germComp_alg (c : ℂ) : germComp τ hτA hτv hτt (algebraMap ℂ (M t) c) = algebraMap ℂ (M x) c := rfl

/-- The chain rule: `(a ∘ τ)′ = (a′ ∘ τ)·τ′`. -/
theorem germComp_deriv (a : M t) :
    (germComp τ hτA hτv hτt a)′ = germComp τ hτA hτv hτt (a′) * mk x (deriv τ) hτA.deriv.meromorphicAt := by
  obtain ⟨g, hg⟩ := a
  induction g using Germ.inductionOn with
  | h f =>
    change (mk x (f ∘ τ) (comp_mer τ hτA hτv hg))′ =
      mk x (deriv f ∘ τ) (comp_mer τ hτA hτv hg.deriv) * mk x (deriv τ) hτA.deriv.meromorphicAt
    rw [deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [hτt.eventually hg.eventually_analyticAt,
      nhdsWithin_le_nhds hτA.eventually_analyticAt] with z h1 h2
    exact deriv_comp z h1.differentiableAt h2.differentiableAt

theorem germComp_logDeriv (a : M t) :
    Differential.logDeriv (germComp τ hτA hτv hτt a) =
      germComp τ hτA hτv hτt (Differential.logDeriv a) * mk x (deriv τ) hτA.deriv.meromorphicAt := by
  simp only [Differential.logDeriv, germComp_deriv, map_div₀]
  ring

/-- The certificate's right side pulls back through `τ` with the factor `τ′`. -/
theorem certRHS_comp {n : ℕ} {T : Tower n} {f₀ : Lvl n} (c : TowerIntegralCert T f₀) (φ : Lvl n →+* M t) :
    certRHS c ((germComp τ hτA hτv hτt).comp φ) =
      germComp τ hτA hτv hτt (certRHS c φ) * mk x (deriv τ) hτA.deriv.meromorphicAt := by
  have hroot : ∀ rs α, rootArg x ((germComp τ hτA hτv hτt).comp φ) rs α =
      germComp τ hτA hτv hτt (rootArg t φ rs α) := fun rs α => by
    simp only [rootArg]
    rw [← Polynomial.map_map, ← germComp_alg τ hτA hτv hτt α, Polynomial.eval_map, Polynomial.eval₂_at_apply]
  simp only [certRHS, map_add, map_list_sum, List.map_map, RingHom.comp_apply, hroot]
  rw [add_mul, add_mul, ← List.sum_map_mul_right, ← List.sum_map_mul_right]
  congr 1
  · congr 1
    · exact germComp_deriv τ hτA hτv hτt _
    · refine congrArg List.sum (List.map_congr_left fun cu _ => ?_)
      simp only [Function.comp_apply, map_mul, map_ratCast, germComp_logDeriv]
      ring
  · refine congrArg List.sum (List.map_congr_left fun rs _ => ?_)
    simp only [Function.comp_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [germComp_logDeriv, map_mul, germComp_alg]
    ring

end Comp

/-! ## A6e-2-T -/

open Risch.Analytic.A6d2 in
/-- **A6e-2-T at a point.** For the trig route's `.g0` answer on `e_t`, at a real non-chart `x` with `KHypsK`, the
conditions of `e_t` at `t = tan(qx/2)` and `hbr`: the run's tower, read at `t` (A6e-2-F's map at `t`, principal
branches) and composed with `τ_q`, satisfies the certificate's identity with `e`'s germ at `x`, and reads every
generator as the germ of `g0Gen ∘ τ_q`. -/
theorem trig_g0_point (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    {x : ℝ} (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ hF : AnalyticAt ℂ (cvalL L e) x, ∃ χ : Lvl (pE.toG0 s).m →+* M (x : ℂ),
      mk (x : ℂ) (cvalL L e) hF.meromorphicAt = certRHS ic χ ∧
      ∀ i, GermOf (x : ℂ) (g0Gen Lprin p.et (pE.toG0 s) i ∘ tauq p.q) (χ (Lvl.gens _ i)) := by
  have hq := toTrig_q_ne_zero hp hk
  obtain ⟨hτA, hτv, -⟩ := tauq_real p.q hcos
  set t : ℝ := Real.tan (p.q * x / 2) with ht
  have hτt : Tendsto (tauq p.q) (𝓝[≠] (x : ℂ)) (𝓝[≠] (t : ℂ)) := hτv ▸ tendsto_tauq hq hcos
  obtain ⟨hL, hnz, hexp, hlogA⟩ := real_principal_hyps t p.et (realLocal_of_conditions t hcond)
  obtain ⟨hFt, φt, hidt, hgt⟩ := g0_point hpE hk' s hc hs (g0_reg3 hr) ic hic (t : ℂ) Lprin (cSDom t)
    ⟨hL, hnz, hexp, hlogA⟩
  obtain ⟨-, hF, -⟩ := kbridge (x : ℂ) L D e hk.hL hk.hnz hk.hexp hk.hlogA
  set Γ := germComp (tauq p.q) hτA hτv hτt
  refine ⟨hF, Γ.comp φt, ?_, fun i => ?_⟩
  · rw [certRHS_comp, ← hidt, germComp_mk, mk_mul, mk_eq_mk]
    have hpb := trig_pullback_gen e p hp L D hk hcos hcond hbr
    filter_upwards [nhdsWithin_le_nhds hpb] with z hz
    rw [hz, cvalL_Lprin]; rfl
  · obtain ⟨hm, hgi⟩ := hgt i
    exact ⟨comp_mer _ hτA hτv hm, by rw [RingHom.comp_apply, hgi, germComp_mk]⟩

open G0F.Route GCRoute Risch.Analytic.A6d2 in
/-- **A6e-2-T (the trig route's G0 answers, between chart points; with `hbr`).** For `routeExpr3`'s `.g0`
`integral` answer on `e_t`, an open preconnected `J` without chart points where `KHypsK`, `e_t`'s conditions at
`tan(qx/2)` and the principal-branch hypothesis `hbr` hold: A6e-2-R's conclusion for `e`'s reading at `x`. -/
theorem trig_g0_cross (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hkh : ∀ x ∈ J, KHypsK e x L (D x))
    (hcos : ∀ x ∈ J, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ J, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ x ∈ J, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0) :
    ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L e) x,
    ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (pE.toG0 s).m →+* M (x : ℂ)),
      (∀ a, CohF J fun x hx => φ x hx a) ∧
      (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L e) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧
      (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧
      ∃ (V : ℝ → ℂ) (U : Lvl (pE.toG0 s).m → ℝ → ℂ) (S : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℂ)
        (θ : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℝ),
        RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧
        (∀ cu ∈ ic.logs, RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ ic)
          (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧
        (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ exclSet J φ ic) (S rs α) (θ rs α)) ∧
        ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
          ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t := by
  choose hF φ hid hgerm using fun x (hx : x ∈ J) =>
    trig_g0_point pr pr2 e p hp pE hpE hk' s c hc hs ic hic hr L (D x) (hkh x hx) (hcos x hx) (hcond x hx)
      (hbr x hx)
  have hcoh : ∀ a, CohF J fun x hx => φ x hx a := fun a =>
    coherent_of_gens_mero J φ (fun i => g0Gen Lprin p.et (pE.toG0 s) i ∘ tauq p.q)
      (fun i x hx => hgerm x hx i) a
  have hZd := exclSet_discrete_gen ic hic J hJo φ hcoh
  obtain ⟨V, U, S, θ, hV, hU, hS, hU0, hS0, hθ⟩ := cross_reps_exist_gen ic hic J hJo φ hcoh _ hF hid
  obtain ⟨θ', hθ', F, hF', hFR⟩ := realForm_cross_exists_gen ic hic J hJo hJc φ hcoh _ hF hid _ hZd V U S θ
    hV hU hS hU0 hS0 fun rs hrs α hα _ => hθ rs hrs α hα
  exact ⟨hF, φ, hcoh, hid, hZd, V, U, S, θ', hV, hU, hS, hθ', F, hF', hFR⟩

end Risch.Analytic.A6e2
