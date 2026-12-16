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

end Risch.Analytic.A6e2
