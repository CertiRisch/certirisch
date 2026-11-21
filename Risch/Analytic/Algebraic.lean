import Risch.Analytic.Antideriv
import Risch.Analytic.TrigTransfer
import Risch.G0.Answer
import Risch.Route.Sound
import Risch.Route.Run3
import Risch.Route.Run2Sound
import Risch.Route.Equations
import Risch.Route.BridgeHypK
import Risch.Route.EvenPart
import Risch.HypK.Sound
import Risch.HypK.Run
import Risch.Trig.Model
import Risch.Const.Quadratic

/-!
# ADR 0046 (stage A7): the pointwise analytic meaning of the algebraic routes' `integral` answers

ADR 0046 (signed off by the lead, 2026-11-20, as draft v1, with the review's Lows folded in at the
build A7-b: `notes/reviews/2026-11-20-adr46.md`). For the G0, Hyp, HypB and HypK routes, an
`integral` answer's complete antiderivative, read through the realization's embedding into the germ
field `M z₀` (any differential field `K` with `ι : K →ₐ[ℂ] M z₀` commuting with `′`; one form for
all four families, the lead's Q1) with chosen local logarithms, is a germ whose derivative is the
integrand's germ, for every branch choice `(L, D)` of the integrand meeting A5a's `kbridge`
hypotheses (`KHyps`).

* G0 (ADR 0009): v1's certificate on the curve's field, A5a's `antiGerm` at `φ = ι ∘ R.ρ`
  (A7-G0-S `g0_germ_struct`; headlines `g0_germ`, `g0_germ3`).
* Hyp, HypB, HypK (ADR 0011 amendment A's complete certificates `fullCert`): `∫A + (h + b)·Y`,
  `∫A + w·Y + Σ c·(λ⁺ − λ⁻)` over the contributing log terms (D-NZ, widened per review L-1), and
  its `ℚ(√d)` form (A7-H-S, A7-B-S, A7-K-S; headlines on `routeExpr3`'s normalized routes and its
  `.base` unnormalized ones).
* The excluded points: A5a's integrand layer (`KHyps`); A5a's branch layer for G0 and for `∫A`;
  the pair layer, none of whose arguments is identically `0` (`hypB_pair_ne_zero`,
  `hypK_pair_ne_zero`). Its excluded set depends on the certificate (cancelling pairs).
-/

noncomputable section

namespace Risch.Analytic.Alg

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology

/-! ## A7-E: realizations in a differential field embedded in the germ field (all four families) -/

section Embed

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι

/-- An embedding commuting with the derivations commutes with `logDeriv`. -/
theorem map_logDeriv (a : K) : ι (Differential.logDeriv a) = Differential.logDeriv (ι a) := by
  simp only [Differential.logDeriv, map_div₀, hι]

/-- **A7-E1.** `certVal` commutes with such an embedding. -/
theorem certVal_map {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = certVal ℂ (ι.toRingHom.comp ψ) ic := by
  classical
  simp only [certVal, map_add, hι, map_list_sum, List.map_map]
  congr 2
  · congr 1
    refine List.map_congr_left fun cu _ => ?_
    simp [map_logDeriv ι hι]
  · congr 1
    funext rs
    simp only [Function.comp_apply, map_sum, map_mul, AlgHom.commutes, map_logDeriv ι hι]
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 2
    rw [Polynomial.eval_map, Polynomial.eval_map, ← AlgHom.commutes ι α]
    exact Polynomial.hom_eval₂ _ ψ ι.toRingHom _

end Embed

/-! ## A7-C: `certVal` is `antiGerm`'s derivative -/


/-- **A7-G0-C.** In the germ field, `certVal` is `antiGerm`'s derivative, for every ring hom `φ`
and every choice of branches (A5a's `antiGerm_deriv`; the root index sets agree). -/
theorem certVal_eq_antiGerm_deriv (z₀ : ℂ) {n : ℕ} {T : Tower n} {g : Lvl n}
    (φ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ φ ic ℓ) (hρ : RootBranches z₀ φ ic ρ) :
    certVal ℂ φ ic = (antiGerm z₀ φ ic ℓ ρ)′ := by
  rw [antiGerm_deriv z₀ φ ic ℓ ρ hℓ hρ, certVal]
  rfl

/-! ## A7-G0-S: the structure form -/

/-- **A7-G0-S (structure form).** For any checked `ParamCert` `c` and any v1 certificate `ic` that
`checkTowerIntegral` accepts on the stored tower and `gOf inp c` (in particular an `integral`
answer's), any differential field `K` with an embedding `ι : K →ₐ[ℂ] M z₀` commuting with `′` (at any
`z₀ ∈ ℂ`), any realization `R` of the problem in `K` (ADR 0009's D4, over the constants `ℂ`), and any
local logarithms `ℓ`, `ρ` of the certificate's log arguments and root-sum terms read through
`φ = ι ∘ R.ρ`: the antiderivative germ has derivative `ι (R.srcVal f)`. -/
theorem g0_germ_struct (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) {z₀ : ℂ}
    {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (hι : ∀ a : K, ι a′ = (ι a)′) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ) :
    (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by
  rw [integral_identity hc hs R ic hic, certVal_map ι hι,
    certVal_eq_antiGerm_deriv z₀ _ ic ℓ ρ hℓ hρ]

/-! ## A7-G0: the route headlines -/

/-- `kbridge`'s conclusions in the form the headlines use: `e` is defined in `D`'s structure, the
integrand's reading is analytic, and `e`'s value is its germ. -/
theorem kbridge_eval (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      e.eval D.toExpLog (X z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  obtain ⟨hdefK, hF, hev⟩ := kbridge z₀ L D (toK e) hL hnz hexp hlogA
  exact ⟨(toK_defined (σZ z₀) _ _ e).1 hdefK, hF, by rw [← toK_eval (σZ z₀), hev]⟩

/-- The values field's model (`valField_model` at `M z₀`, constants `ℂ`). -/
theorem valField_germ (e : Expr) (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ hF : ∀ z ∈ valField ℂ S (X z₀) e, z′ ∈ valField ℂ S (X z₀) e,
      letI := restrictDifferential (valField ℂ S (X z₀) e) hF
      let F := valField ℂ S (X z₀) e
      let SF := restrictExpLog S F hF
      let XF : F := ⟨X z₀, mem_valField_X S (X z₀) e⟩
      (∀ c : ℂ, (algebraMap ℂ F c)′ = 0) ∧ (∀ y : F, y′ = 0 → y ∈ (algebraMap ℂ F).range) ∧
      XF′ = 1 ∧ IntermediateField.adjoin ℂ (insert XF {y | ∃ s ∈ e.subterms, y = s.eval SF XF}) = ⊤ ∧
      e.Defined SF XF ∧ ((e.eval SF XF : F) : M z₀) = e.eval S (X z₀) :=
  ⟨valField_stable (const_deriv z₀) S (X z₀) (X_deriv z₀) e hdef,
    valField_model (const_deriv z₀) (constants_range z₀) S (X z₀) (X_deriv z₀) e hdef⟩

/-- The `kbridge` hypotheses on `(L, D)` at `z₀`, bundled (A5a's four, verbatim). -/
structure KHyps (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop where
  hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
    AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z
  hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0
  hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
    mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A
  hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
    mk z₀ (L a) h.meromorphicAt ∈ D.A

/-- The headlines' conclusion for a G0 `integral` answer `(inp, ic)` on `e`: `e` is defined in
`D`'s structure, its reading is analytic at `z₀`; a realization of the problem in a differential
field embedded in `M z₀` (commuting with `′`) with source value `e`'s germ exists; and through
**every** such realization and every choice of the antiderivative's branches, the antiderivative
germ has derivative `e`'s germ. -/
def G0GermReads (e : Expr) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- The headlines' common proof: the existence half from a route meaning at the values field
(passed as `hex`), the `∀` half from A7-G0-S. -/
theorem g0GermReads_of (e : Expr) (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) (hk : KHyps e z₀ L D)
    (hex : ∀ _hdef : e.Defined D.toExpLog (X z₀),
      ∀ hF : ∀ z ∈ valField ℂ D.toExpLog (X z₀) e, z′ ∈ valField ℂ D.toExpLog (X z₀) e,
      letI := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
      let F := valField ℂ D.toExpLog (X z₀) e
      let SF := restrictExpLog D.toExpLog F hF
      let XF : F := ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩
      ∃ R : OrigRealization inp ℂ F, R.srcVal inp.src.f = e.eval SF XF) :
    G0GermReads e inp ic z₀ L D := by
  obtain ⟨hdef, hF, hev⟩ := kbridge_eval e z₀ L D hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hFs, -, -, -, -, -, hevF⟩ := valField_germ e z₀ D.toExpLog hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ hℓ hρ => ?_⟩
  · obtain ⟨R, hR⟩ := hex hdef hFs
    exact ⟨_, _, _, _, (valField ℂ D.toExpLog (X z₀) e).val, fun _ => rfl, R,
      by rw [← hev, ← hevF, ← hR]; rfl⟩
  · rw [g0_germ_struct inp c hc hs ic hic ι hι R ℓ ρ hℓ hρ, hR]

/-- **A7-G0 (the headline, `routeExpr`).** If `routeExpr` answers through G0 with `integral` and
v1 certificate `ic`, then at any `z₀ ∈ ℂ` and for every choice `(L, D)` of the integrand's branches
meeting `kbridge`'s hypotheses on `toK e`, `G0GermReads` holds. -/
theorem g0_germ (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert) (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic)))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  refine g0GermReads_of e _ c hc hs ic hic z₀ L D hK fun hdef hF => ?_
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, -⟩ :=
    valField_model (C := ℂ) (const_deriv z₀) (constants_range z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
  have h := routeExpr_sound (C := ℂ) pr e hcF hCF _ _ hXF hgenF hdefF
  rw [hr] at h
  exact h.1

/-- **A7-G0-3 (the headline, `routeExpr3`).** The same through `routeExpr3`'s `.base (.base …)`. -/
theorem g0_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  refine g0GermReads_of e _ c hc hs ic hic z₀ L D hK fun hdef hF => ?_
  obtain ⟨hcF, hCF, hXF, hgenF, hdefF, -⟩ :=
    valField_model (C := ℂ) (const_deriv z₀) (constants_range z₀) D.toExpLog (X z₀)
      (X_deriv z₀) e hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hF
  have h := routeExpr3_sound (C := ℂ) pr pr2 e hcF hCF _ _ hXF hgenF hdefF
  rw [hr] at h
  exact h.1

/-! ## A7-G0-X: the excluded points of the branch layer -/

/-- **A7-G0-X.** The branch layer is A5a's at `φ = ι ∘ R.ρ`: `LogBranches`/`RootBranches`
can be met iff no `φ uᵢ` and no `S_rs(α)` has a zero or pole at `z₀` (`branch_exists_iff`), and
none is identically `0` (`logArg_ne_zero`, `rootArg_ne_zero`, from `checkTowerIntegral`). -/
theorem g0_branch_ne_zero (inp : G0Input) (c : ParamCert)
    (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ) (φ : Lvl inp.m →+* M z₀) :
    (∀ cu ∈ ic.logs, φ cu.2 ≠ 0) ∧ ∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 :=
  ⟨logArg_ne_zero ic hic _, rootArg_ne_zero z₀ ic hic _⟩

end Risch.Analytic.Alg

/-! # The Hyp family (Hyp, HypB, HypK): the complete certificates of ADR 0011 amendment A -/

namespace Risch.Analytic.Alg

open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology


/-! ## D-P: the pair branches (HypB, HypK) and the antiderivative germs -/

/-- **D-NZ** (widened at A7-b, review L-1). The log terms that contribute: those with `c ≠ 0`,
`a ≠ 0` and `b ≠ 0`. Every other term passes `checkLog` and contributes `0` to the value:
* `a = b = 0`: both arguments are `0` (`logDeriv 0 = 0`), and `0` has no logarithm, so keeping it
  would make the pair layer unsatisfiable everywhere (the vacuity found in drafting);
* `c = 0`: the coefficient is `0`;
* `a = 0`: the arguments are `±b·y`, and `logDeriv (−u) = logDeriv u`;
* `b = 0`: both arguments are `a`.
Keeping those would let a producer add excluded points (the zeros and poles of their arguments) at
no cost. So the antiderivative and its branches range over the contributing terms only. Cancelling
pairs (`⟨c, a, b⟩`, `⟨−c, a, b⟩`) cannot be dropped term by term, so the pair layer's excluded set
still depends on the certificate (recorded in the ADR's tables). -/
def nzB (logs : List LogTerm) : List LogTerm :=
  logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)

/-- **D-NZ** over `k`. -/
def nzK {k : Type} [Field k] [DecidableEq k] [CharZero k] (logs : List (LogTermK k)) :
    List (LogTermK k) :=
  logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)

/-- `logDeriv (−u) = logDeriv u`. -/
theorem logDeriv_neg_eq {F : Type*} [Field F] [Differential F] (u : F) :
    Differential.logDeriv (-u) = Differential.logDeriv u := by
  simp [Differential.logDeriv, neg_div_neg_eq]

/-- Dropping summands that are `0`. -/
theorem sum_map_filter_of_zero {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool)
    (g : α → β) (h : ∀ x ∈ l, p x = false → g x = 0) :
    (l.map g).sum = ((l.filter p).map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, List.filter_cons,
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    by_cases hp : p a = true
    · simp [hp]
    · simp only [hp, Bool.false_eq_true, ite_false, h a List.mem_cons_self (by simpa using hp),
        zero_add]

section Anti

variable (z₀ : ℂ)

/-- **D-P.** Chosen local logarithms `λ⁺ l`, `λ⁻ l` of a log term's two conjugate arguments
`u⁺ l = a + b·Y`, `u⁻ l = a − b·Y` (read in `M z₀`), keyed by the term. -/
def PairBranches {τ : Type} (logs : List τ) (u v : τ → M z₀) (lp lm : τ → M z₀) : Prop :=
  ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l

/-- **D-AH (Hyp).** `∫A + (h + b)·Y`: the even part's v1 certificate read by A5a's `antiGerm`
through `φ` (with branches `ℓ`, `ρ`), and the odd part's coefficient times `Y`. -/
def antiHyp {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y

/-- **D-AB (HypB).** `∫A + w·Y + Σ c·(λ⁺ − λ⁻)`. -/
def antiHypB {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l - lm l)).sum

/-- **D-AK (HypK).** As `antiHypB` over `k(x)` (`k = ℚ(√d)`), through `φk`. -/
def antiHypK {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀) : M z₀ :=
  antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * (lp l - lm l)).sum

/-- A sum of `c·(λ⁺ − λ⁻)` over pair branches has derivative `Σ c·(logDeriv u⁺ − logDeriv u⁻)`,
when the coefficients are constants. -/
theorem pairSum_deriv {τ : Type} (logs : List τ) (c u v lp lm : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (h : PairBranches z₀ logs u v lp lm) :
    ((logs.map fun l => c l * (lp l - lm l)).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  rw [map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hA, hE, hA', hE'⟩ := h l hl
  simp only [Function.comp_apply, Derivation.leibniz, hc l hl, smul_eq_mul,
    map_sub, ← hE, ← hE', logDeriv_expAn z₀ hA, logDeriv_expAn z₀ hA']
  ring

end Anti

/-! ## A7-H-S, A7-B-S, A7-K-S: the structure forms (S-E7d read in the germ field) -/

section Struct

variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι

/-- **A7-H-S (structure form, Hyp).** For every producer and every input, if `rischHyp`'s
complete certificate is `f` (an `integral` answer, ADR 0011 amendment A's D-E2), then in every
realization `R` of the input in a differential field `K` embedded in `M z₀` (`ι`, commuting with
`′`), with any local logarithms `ℓ`, `ρ` of the even part's certificate read through
`φ = ι ∘ R.ev`: `(∫A + (h + b)·Y)′` is the source's germ, with `Y = ι R.y`. -/
theorem hyp_germ_struct (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  rw [rischHyp_fullCert prod inp R hf, HypFull.val, map_add, certVal_map ι hι, hι, map_mul,
    antiHyp, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ]
  rfl

/-- **A7-B-S (structure form, HypB).** As A7-H-S for `rischHypB`'s complete certificate
`⟨∫A, w, logs⟩`, with pair branches of every log term's `a ± b·Y`. -/
theorem hypB_germ_struct (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  rw [rischHypB_fullCert prodA prodL inp R hf, HypBFull.val, map_add, map_add, certVal_map ι hι,
    hι, map_mul, antiHypB, map_add, map_add, certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ,
    pairSum_deriv z₀ (nzB f.logs) _ _ _ lp lm (fun l _ => ratCast_deriv z₀ l.c) hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq])]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp [map_logDeriv ι hι]

/-- **A7-K-S (structure form, HypK).** As A7-B-S for `rischHypK`'s complete certificate over
`k = ℚ(√d)` (any `k` algebraic over `ℚ`), read through `φk = ι ∘ R.evK`: **every** realization,
so every embedding of `k` into the constants for which a realization exists (A7-D4, review L-6). -/
theorem hypK_germ_struct {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  have hc : ∀ l ∈ nzK f.logs, ((ι.toRingHom.comp R.evK) (LvlK.const l.c))′ = 0 := fun l _ => by
    exact Risch.deriv_eq_zero_of_isAlgebraic (L := M z₀)
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) l.c).algHom
        (((ι.toRingHom.comp R.evK).comp LvlK.const).toRatAlgHom))
  rw [rischHypK_fullCert prodA prodL prodK inp R hf, HypKFull.val, map_add, map_add,
    certVal_map ι hι, hι, map_mul, antiHypK, map_add, map_add,
    certVal_eq_antiGerm_deriv z₀ _ f.base ℓ ρ hℓ hρ, pairSum_deriv z₀ (nzK f.logs) _ _ _ lp lm hc hp,
    map_list_sum, List.map_map, sum_map_filter_of_zero f.logs
      (fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0)) _ (fun l _ hl => by
      have hl' : l.c = 0 ∨ l.a = 0 ∨ l.b = 0 := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hl; tauto
      rcases hl' with h | h | h <;> simp [h, logDeriv_neg_eq])]
  congr 2
  refine List.map_congr_left fun l _ => ?_
  simp [map_logDeriv ι hι]

end Struct

/-! ## A7-H-X, A7-B-X, A7-K-X: no degenerate argument (the excluded points are zeros and poles) -/

section Excluded

variable (z₀ : ℂ)

/-- The even part's certificate is `baseInt A`, which `checkTowerIntegral` accepts
(`baseInt_check`): no log argument and no root-sum term of it is `0` through any `φ`. -/
theorem baseInt_ne_zero (A : Lvl 0) (φ : Lvl 0 →+* M z₀) :
    (∀ cu ∈ (baseInt A).logs, φ cu.2 ≠ 0) ∧
    ∀ rs ∈ (baseInt A).roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 :=
  ⟨logArg_ne_zero _ (baseInt_check A) φ, rootArg_ne_zero z₀ _ (baseInt_check A) φ⟩

/-- A complete certificate's even part is `baseInt A` (Hyp). -/
theorem HypResult.fullCert_base {inp : HypInput} (r : HypResult inp) {f : HypFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  cases r with
  | integral c _ _ => simp only [HypResult.fullCert, Option.some.injEq] at hf; rw [← hf]
  | notElementary _ _ _ => simp [HypResult.fullCert] at hf
  | refused _ => simp [HypResult.fullCert] at hf

/-- (HypB.) -/
theorem HypBResult.fullCert_base {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hf <;> rw [← hf]

/-- (HypK.) -/
theorem HypKResult.fullCert_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {inp : HypInput} (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f) :
    f.base = baseInt inp.A := by
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    exact HypBResult.fullCert_base r hg
  | integralLogK c _ => simp only [HypKResult.fullCert, Option.some.injEq] at hf; rw [← hf]
  | refused _ _ _ => simp [HypKResult.fullCert] at hf

variable {K : Type} [Field K] [Differential K] [Algebra ℂ K]

/-- **A7-B-X.** For a HypB complete certificate, every nondegenerate log term's arguments
`a ± b·y` are nonzero in every realization (`norm_ev_ne_zero`: `y ∉ ℂ(x)`, from the answer's
`checkCurve`): the pair layer never asks for a logarithm of `0`. -/
theorem hypB_pair_ne_zero {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) (R : HypRealization inp ℂ K) :
    ∀ l ∈ nzB f.logs, R.ev l.a + R.ev l.b * R.y ≠ 0 ∧ R.ev l.a - R.ev l.b * R.y ≠ 0 := by
  intro l hl
  have hab : ¬ (l.a = 0 ∧ l.b = 0) := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact fun h => this.1.2 h.1
  rcases r with (⟨⟩ | ⟨⟩ | ⟨⟩) | ⟨c, h⟩ | ⟨⟩ | ⟨⟩ <;>
    simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hf
  · subst hf; simp [nzB] at hl
  · subst hf
    have hc : checkCurve inp c.toCert = true := by
      simp only [Bool.and_eq_true] at h; exact h.1.1
    have hN := R.norm_ev_ne_zero hc hab
    exact ⟨left_ne_zero_of_mul hN, right_ne_zero_of_mul hN⟩

/-- **A7-K-X.** As A7-B-X over `k` (`ofQ_P_not_sq`: `P` is not a square in `k(x)`). -/
theorem hypK_pair_ne_zero {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f)
    (R : HypRealizationK k inp ℂ K) :
    ∀ l ∈ nzK f.logs, R.evK l.a + R.evK l.b * R.y ≠ 0 ∧ R.evK l.a - R.evK l.b * R.y ≠ 0 := by
  intro l hl
  have hab : ¬ (l.a = 0 ∧ l.b = 0) := by
    have := (List.mem_filter.mp hl).2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact fun h => this.1.2 h.1
  have key : ∀ (c : HypCert), checkCurve inp c = true →
      R.evK l.a + R.evK l.b * R.y ≠ 0 ∧ R.evK l.a - R.evK l.b * R.y ≠ 0 := fun c hc => by
    have hn : l.a ^ 2 - l.b ^ 2 * G0K.ofQ inp.P ≠ 0 := by
      intro h0
      by_cases hb : l.b = 0
      · apply hab; refine ⟨?_, hb⟩
        rw [hb] at h0; simpa using h0
      · apply ofQ_P_not_sq hc (l.a / l.b)
        field_simp; linear_combination h0
    have hyy : R.y ^ 2 = R.evK (G0K.ofQ inp.P) := by rw [R.agree]; exact R.rad
    have hN : (R.evK l.a + R.evK l.b * R.y) * (R.evK l.a - R.evK l.b * R.y) ≠ 0 := by
      intro h; apply (map_ne_zero R.evK).mpr hn
      rw [map_sub, map_mul, map_pow, map_pow, ← hyy]; linear_combination h
    exact ⟨left_ne_zero_of_mul hN, right_ne_zero_of_mul hN⟩
  cases r with
  | base r =>
    simp only [HypKResult.fullCert, Option.map_eq_some_iff] at hf
    obtain ⟨g, hg, rfl⟩ := hf
    rcases r with (⟨c, h, _⟩ | ⟨⟩ | ⟨⟩) | ⟨c, h⟩ | ⟨⟩ | ⟨⟩ <;>
      simp only [HypBResult.fullCert, Option.some.injEq, reduceCtorEq] at hg
    · subst hg; simp [nzK, HypBFull.toK] at hl
    · subst hg
      exact key c.toCert (by simp only [Bool.and_eq_true] at h; exact h.1.1)
  | integralLogK c h =>
    simp only [HypKResult.fullCert, Option.some.injEq] at hf
    exact key c.toCert (by simp only [Bool.and_eq_true] at h; exact h.1.1)
  | refused _ _ _ => simp [HypKResult.fullCert] at hf

omit [Differential K] in
/-- Through an embedding, nonzero stays nonzero (a field hom is injective). -/
theorem emb_ne_zero (ι : K →ₐ[ℂ] M z₀) {a : K} (ha : a ≠ 0) : ι a ≠ 0 :=
  (map_ne_zero ι).mpr ha

end Excluded

/-! ## A7-H, A7-B, A7-K: the route headlines (`routeExpr3`'s normalized routes) -/

section Route

variable (z₀ : ℂ)

/-- A realization's field `K' ⊆ F ⊆ M z₀` (a `D`-stable subfield of a `D`-stable subfield, as the
route meanings give it) embedded in `M z₀`: `ι = F.val ∘ K'.val`, which commutes with `′`. -/
def embOf (F : IntermediateField ℂ (M z₀)) (K' : IntermediateField ℂ F) : K' →ₐ[ℂ] M z₀ :=
  F.val.comp K'.val

theorem embOf_deriv (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F)
    (K' : IntermediateField ℂ F) :
    let _ := restrictDifferential F hF
    ∀ hK' : ∀ z ∈ K', z′ ∈ K',
    let _ := restrictDifferential K' hK'
    ∀ a : K', embOf z₀ F K' a′ = (embOf z₀ F K' a)′ := fun _ _ => rfl

/-- **D-HR (Hyp).** The Hyp headline's conclusion for a complete certificate `f` of the input
`inp` on `e`: `e` defined in `D`'s structure, its reading analytic at `z₀`; **a** realization of
`inp` in a differential field embedded in `M z₀` with source value `e`'s germ; and through
**every** such realization and every choice of the even part's branches, `(∫A + (h + b)·Y)′` is
`e`'s germ.

The `∀` half does not pin `ι (R.ev x)` to `X z₀` (review L-6): `(ι (R.ev x))′ = 1` gives
`ι (R.ev x) = X z₀ + c` for a constant `c`, and the statement covers every such realization whose
source value is `e`'s germ; for `c ≠ 0` the antiderivative is read at `z ↦ z + c`. The statement is
the stronger for it. The same holds for D-G0R, D-BR and D-KR. -/
def HypGermReads (e : Expr) (inp : HypInput) (f : HypFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- **D-BR (HypB).** As D-HR, with pair branches of every log term. -/
def HypBGermReads (e : Expr) (inp : HypInput) (f : HypBFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- **D-KR (HypK).** As D-BR over `k`, realizations over `k`: every embedding of `k` into the
constants for which a realization exists (review L-6; the existence half gives one, through the
bridge's choice of `√d`). -/
def HypKGermReads {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : Expr) (inp : HypInput)
    (f : HypKFull k inp) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) : Prop :=
  e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt

/-- The route's model at `z₀`: `e` defined, the values field `F` (`D`-stable), and `routeExpr3`'s
meaning there (`routeExpr3_sound` on `valField_model`), with `e`'s value in `F` its germ. -/
theorem route3_model (pr : Producers) (pr2 : Producers2) (e : Expr) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    ∃ hFs : ∀ z ∈ valField ℂ D.toExpLog (X z₀) e, z′ ∈ valField ℂ D.toExpLog (X z₀) e,
      let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
      let F := valField ℂ D.toExpLog (X z₀) e
      let SF := restrictExpLog D.toExpLog F hFs
      let XF : F := ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩
      (routeExpr3 pr pr2 e).Holds ℂ SF XF ∧
      ((e.eval SF XF : F) : M z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := kbridge_eval e z₀ L D hk.hL hk.hnz hk.hexp hk.hlogA
  obtain ⟨hFs, hcF, hCF, hXF, hgenF, hdefF, hevF⟩ := valField_germ e z₀ D.toExpLog hdef
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  exact ⟨hdef, hF, hFs, routeExpr3_sound (C := ℂ) pr pr2 e hcF hCF _ _ hXF hgenF hdefF,
    by rw [hevF, hev]⟩

/-- **A7-H (the Hyp headline).** If `routeExpr3` answers through Hyp on the normalized problem
with complete certificate `f` (`r.fullCert = some f`, an `integral` answer), then at any `z₀` and
for every `(L, D)` meeting `kbridge`'s hypotheses on `toK e`, `HypGermReads` holds. -/
theorem hyp_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, ⟨c, -, hrc⟩, -⟩ := routeExpr3_hyp pr pr2 e p hp nq hq s r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ hℓ hρ => ?_⟩
  · rw [hr] at hH
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    rw [hyp_germ_struct ι hι _ _ hf R ℓ ρ hℓ hρ, hR]

/-- **A7-B (the HypB headline).** As A7-H for `routeExpr3`'s `.hypB` (stage 2a's `integral` or
`integralLog`; complete certificate `f`). -/
theorem hypB_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hypB p hp nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr3_hypB pr pr2 e p hp nq hq s r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    have hex : hypBReads ℂ (nq.q.toHyp s) r (e.eval (restrictExpLog D.toExpLog _ hFs)
        ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩) := by
      rcases r with (⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hH | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
  · subst hrc
    rw [hypB_germ_struct ι hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-- **A7-K (the HypK headline).** As A7-B for `routeExpr3`'s `.hypK` (`integralLogK`, complete
certificate `f` over `ℚ(√d)`), every realization over `ℚ(√d)`, so every embedding of `ℚ(√d)` for
which a realization exists (A7-D4, review L-6). -/
theorem hypK_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  obtain ⟨-, -, hrc, -⟩ := routeExpr3_hypK pr pr2 e p hp nq hq s o r hr
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    cases r with
    | integralLogK c' hc' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | base r' => exact hH.elim
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  · subst hrc
    rw [hypK_germ_struct ι hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-! ### The unnormalized routes, through `routeExpr3`'s `.base` (ADR 0014's `.hyp`; ADR 0017's
`.hypB`, `.hypK`; the curve `y² = a` itself, `g = 1`) -/

/-- **A7-H0.** As A7-H for `routeExpr3`'s `.base (.base (.hyp …))` (`routeExpr`'s Hyp answer). -/
theorem hyp_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.base (.hyp p hp hk' hn s r)))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  have h1 := (routeExpr2_base_eq pr pr2 e _ h2).symm
  obtain ⟨-, c, -, hrc⟩ := routeExpr_hyp pr e p hp hk' hn s r h1
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ hℓ hρ => ?_⟩
  · rw [hr] at hH
    cases r with
    | integral c' hc' hb' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | notElementary _ _ _ => simp [HypResult.fullCert] at hf
    | refused _ => simp [HypResult.fullCert] at hf
  · subst hrc
    rw [hyp_germ_struct ι hι _ _ hf R ℓ ρ hℓ hρ, hR]

/-- **A7-B0.** As A7-B for `routeExpr3`'s `.base (.hypB …)` (`routeExpr2`'s HypB answer). -/
theorem hypB_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypB p hp hk' hn s r))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  obtain ⟨-, ⟨ca, cl, -, hrc⟩, -⟩ := routeExpr2_hypB pr pr2 e p hp hk' hn s r h2
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    have hex : hypBReads ℂ (p.toHyp s) r (e.eval (restrictExpLog D.toExpLog _ hFs)
        ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩) := by
      rcases r with (⟨⟩ | ⟨⟩) | ⟨⟩ | ⟨⟩ | ⟨⟩ <;>
        first | exact hH | simp [HypBResult.fullCert] at hf
    obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hex
    let _ := restrictDifferential K' hK'
    exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
  · subst hrc
    rw [hypB_germ_struct ι hι _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

/-- **A7-K0.** As A7-K for `routeExpr3`'s `.base (.hypK …)` (`routeExpr2`'s HypK answer). -/
theorem hypK_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypK p hp hk' hn s o r))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (p.toHyp s) f L D := by
  obtain ⟨hdef, hF, hFs, hH, hev⟩ := route3_model z₀ pr pr2 e L D hk
  let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
  have h2 := (routeExpr3_base_eq pr pr2 e _ hr).symm
  obtain ⟨-, -, hrc, -⟩ := routeExpr2_hypK pr pr2 e p hp hk' hn s o r h2
  refine ⟨hdef, hF, ?_, fun K _ _ _ ι hι R hR ℓ ρ lp lm hℓ hρ hpb => ?_⟩
  · rw [hr] at hH
    cases r with
    | integralLogK c' hc' =>
      obtain ⟨⟨K', hK', R, hR⟩, -⟩ := hH
      let _ := restrictDifferential K' hK'
      exact ⟨K', _, _, _, embOf z₀ _ K', embOf_deriv z₀ _ hFs K' hK', R, by rw [← hev, ← hR]; rfl⟩
    | base r' => exact hH.elim
    | refused _ _ _ => simp [HypKResult.fullCert] at hf
  · subst hrc
    rw [hypK_germ_struct ι hι _ _ _ _ hf R ℓ ρ lp lm hℓ hρ hpb, hR]

end Route

end Risch.Analytic.Alg
