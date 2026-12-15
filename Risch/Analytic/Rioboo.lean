import Risch.Analytic.TrigCross
import Risch.Analytic.Coverage2P

/-!
# ADR 0069 stage R1: Rioboo step 1 and the definite-integral statements

**DI (the definite-integral statement framework).** From an interval reading (an antiderivative `F` on `J`, a
closed form `G` with `F − G` locally constant on `J \ Z` and its changes in a lattice `Λ`), the definite integral
between two points of `J \ Z` is `G b − G a + λ` for some `λ ∈ Λ`, and exactly `G b − G a` when no point of `Z` lies
between them. The unknown `λ` is a stepping stone: it is removed across `Z` by the later stages (A6d-1b, the exact
definite integrals). Generic forms (real, complex) and instances for A6c (`integrateExpr`, **any** continuous
arguments, complementing A6c-DIR's re-chosen ones), A6d-1a (the trig `direct` answers), AC-2a and AC-2a-P.

**R (Rioboo step 1; Bronstein §2.8, Lemma 2.8.1 p. 60, Theorem 2.8.1 p. 62, `LogToAtan` p. 63).** D-RC
`RiobooChain A B Ps`: a `LogToAtan` derivation for `(A, B)` over `ℝ[x]` with its Bézout witnesses. Such a chain makes
`c − Σ arctan(P(x))` a continuous argument of `A + iB` on every preconnected set free of common zeros (composed with
any continuous inner map, for the trig chart later); its derivative identity is Theorem 2.8.1's; a chain exists for
every `B ≠ 0`. Plugged into A6c's real form, it gives the definite integral in closed form between points with no
excluded point between them. No checker, no trust-base change: chains are hypotheses (step 2 makes them a
certificate).

Statements signed off by the lead (ADR 0069 §9.2–§9.3, 2026-12-15).
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Build
  Risch.Interval

/-! ## DI: the definite-integral statement framework -/

/-- A function locally constant at every point of a preconnected set is constant on it. -/
theorem locConst_eq {E : Type*} {s : Set ℝ} (hs : IsPreconnected s) {g : ℝ → E}
    (hloc : ∀ t ∈ s, ∀ᶠ y in 𝓝 t, g y = g t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) : g b = g a := by
  set u := {x | ∀ᶠ y in 𝓝 x, g y = g a} with hudef
  have hu : IsOpen u := isOpen_setOfPred_eventually_nhds
  have hsub : s ⊆ u := by
    refine hs.subset_of_closure_inter_subset hu ⟨a, ha, hloc a ha⟩ ?_
    rintro x ⟨hxc, hxs⟩
    have hx := hloc x hxs
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff_nhds.1 hxc _ hx
    have hxa : g x = g a := hz1.symm.trans hz2.self_of_nhds
    show ∀ᶠ y in 𝓝 x, g y = g a
    filter_upwards [hx] with y hy
    rw [hy, hxa]
  exact (hsub hb).self_of_nhds

/-- DI-G and DI-GC for any complete normed space. -/
theorem integral_eq_lattice_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → E}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup E) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) := by
  have hsub : Set.uIcc a b ⊆ J := hJc.ordConnected.uIcc_subset ha.1 hb.1
  have hI : ∫ x in a..b, f x = F b - F a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hF x (hsub hx))
      ((hf.mono hsub).intervalIntegrable)
  refine ⟨⟨(F b - G b) - (F a - G a), hΛ a ha b hb, by rw [hI]; abel⟩, fun hZ => ?_⟩
  have hs : Set.uIcc a b ⊆ J \ Z := fun x hx =>
    ⟨hsub hx, fun hxZ => (Set.eq_empty_iff_forall_notMem.1 hZ) x ⟨hx, hxZ⟩⟩
  have h := locConst_eq (g := fun y => F y - G y) isPreconnected_uIcc (fun t ht => hloc t (hs ht))
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [hI, sub_eq_sub_iff_sub_eq_sub]
  exact h

/-- **DI-G (real).** -/
theorem integral_eq_lattice {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℝ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℝ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) := by
  exact integral_eq_lattice_gen hJc hf hF hloc Λ hΛ ha hb

/-- **DI-GC (complex).** -/
theorem integral_eq_latticeC {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℂ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℂ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) := by
  exact integral_eq_lattice_gen hJc hf hF hloc Λ hΛ ha hb

/-- **DI-A6c (`integrateExpr`, any continuous arguments).** With A6c-R∀'s hypotheses: between two points of
`J \ Z`, `∫ realValAt · e = G_ℝ(θ)(b) − G_ℝ(θ)(a) + λ` with `λ ∈ jumpLattice c`, and `λ = 0` when no point of `Z`
lies between them. -/
theorem realForm_integral_all (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ jumpLattice c, ∫ x in a..b, realValAt x e = realForm c V U S θ b - realForm c V U S θ a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ →
        ∫ x in a..b, realValAt x e = realForm c V U S θ b - realForm c V U S θ a) := by
  obtain ⟨F, hF, hloc, hΛ⟩ := realForm_cross e rc o h c hc hr J hJo hJc hcond φ hφ htop Z hZd V U S θ
    hV hU hS hU0 hS0 hθ
  exact integral_eq_lattice hJc (integrand_continuousOn e hJo hcond) hF hloc _ hΛ ha hb

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
/-- **DI-T (the trig `direct` answers, A6d-1a).** With `trig_cross`'s hypotheses and `Re (cvalL L e)` continuous on
`J` (it is analytic there, `hF`). -/
theorem trig_integral_all (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (hF : ∀ s ∈ J, AnalyticAt ℂ (cvalL L e) s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = mk (s : ℂ) (Risch.Analytic.A6d.tauq p.q)
      (Risch.Analytic.A6d.tauq_mero p.q s))
    (hid : ∀ s (hs : s ∈ J), mk (s : ℂ) (cvalL L e) (hF s hs).meromorphicAt = certRHS c (φ s hs))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (θ : RootSumX o.n → ℂ → ℝ → ℝ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ Z) (S rs α) (θ rs α))
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ jumpLattice c,
      ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ →
        ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a) := by
  obtain ⟨F, hFd, hloc, hΛ⟩ := trig_cross pr pr2 e p hp rc o h c hc hr ho J hJo hJc L hF φ hx hid Z hZd
    V U S θ hV hU hS hU0 hS0 hθ
  have hcont : ContinuousOn (fun x : ℝ => (cvalL L e x).re) J := fun t ht =>
    (Complex.continuous_re.continuousAt.comp
      ((hF t ht).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  exact integral_eq_lattice hJc hcont hFd hloc _ hΛ ha hb

open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
/-- **DI-A (AC-2a-P, along any continued branch).** With `algAnti_along`'s hypotheses and any continuous logarithms:
`∫ gFn inp Y = algAntiFn(b) − algAntiFn(a) + λ`, `λ ∈ algJumpLattice a`, and `λ = 0` with no excluded point between. -/
theorem algAnti_along_integral {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (hℓ : ContLogAlg a Y J (exclAlg a Y J) ℓ) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J \ exclAlg a Y J)
    (h₂ : t₂ ∈ J \ exclAlg a Y J) :
    (∃ l ∈ algJumpLattice a,
      ∫ x in t₁..t₂, gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁ + l) ∧
      (Set.uIcc t₁ t₂ ∩ exclAlg a Y J = ∅ →
        ∫ x in t₁..t₂, gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁) := by
  obtain ⟨-, F, hF, hall⟩ := algAnti_along J hJo hJc hdenJ a h hY
  obtain ⟨hloc, hΛ⟩ := hall ℓ hℓ
  have hcont : ContinuousOn (fun x : ℝ => gFn inp Y x) J := fun t ht =>
    ((gFn_analytic inp (hY t ht).1 (hdenJ t ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact integral_eq_latticeC hJc hcont hF hloc _ hΛ h₁ h₂

open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
/-- **DI-A′ (AC-2a, the superelliptic branch).** -/
theorem algAnti_interval_integral {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀)
    (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (hℓ : ContLogAlg a (branchFn T inp.C.n t₀ c) J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J \ exclAlg a (branchFn T inp.C.n t₀ c) J)
    (h₂ : t₂ ∈ J \ exclAlg a (branchFn T inp.C.n t₀ c) J) :
    (∃ l ∈ algJumpLattice a, ∫ x in t₁..t₂, gFn inp (branchFn T inp.C.n t₀ c) x =
        algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₂ - algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₁ + l) ∧
      (Set.uIcc t₁ t₂ ∩ exclAlg a (branchFn T inp.C.n t₀ c) J = ∅ →
        ∫ x in t₁..t₂, gFn inp (branchFn T inp.C.n t₀ c) x =
          algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₂ - algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₁) := by
  obtain ⟨-, F, hF, hall⟩ := algAnti_interval hT J hJo hJc hTJ hdenJ a h ht₀ c hc
  obtain ⟨hloc, hΛ⟩ := hall ℓ hℓ
  have hcont : ContinuousOn (fun x : ℝ => gFn inp (branchFn T inp.C.n t₀ c) x) J := fun t ht =>
    ((gFn_analytic inp (branchFn_analytic hJc hTJ _ ht₀ c ht) (hdenJ t ht)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  exact integral_eq_latticeC hJc hcont hF hloc _ hΛ h₁ h₂

/-! ## R: Rioboo step 1 -/

/-- **D-RC (for sign-off).** A `LogToAtan` derivation for `(A, B)` (Bronstein p. 63), with its witnesses: `div`
when `B ∣ A` (`P = A/B`); `swap` (Theorem 2.8.1's first identity: `(A, B)` from `(−B, A)`); `step` with
`B·D − A·C = G`, `G ∣ A`, `G ∣ B`, `G ≠ 0`, `A·D + B·C = P·G` (Theorem 2.8.1's second identity; `G` need not be the
gcd), continuing with `(D, C)`. No gcd is computed: every condition is a ring identity or a divisibility with
its quotient (CLAUDE.md, kernel checks). -/
inductive RiobooChain : ℝ[X] → ℝ[X] → List ℝ[X] → Prop
  | div {A B P : ℝ[X]} (hB : B ≠ 0) (h : A = P * B) : RiobooChain A B [P]
  | swap {A B : ℝ[X]} {Ps : List ℝ[X]} (h : RiobooChain (-B) A Ps) : RiobooChain A B Ps
  | step {A B C D G P : ℝ[X]} {Ps : List ℝ[X]} (hG : G ≠ 0) (hGA : G ∣ A) (hGB : G ∣ B)
      (hbez : B * D - A * C = G) (hP : A * D + B * C = P * G) (h : RiobooChain D C Ps) :
      RiobooChain A B (P :: Ps)

/-- `Σ arctan(P(x))` over a chain's polynomials. -/
def atanSum (Ps : List ℝ[X]) (x : ℝ) : ℝ := (Ps.map fun P => Real.arctan (P.eval x)).sum

/-- **R-D (Theorem 2.8.1, the derivative form).** At every `x` where `A + iB ≠ 0`:
`(Σ arctan P)′ = (B·A′ − A·B′)/(A² + B²)`, i.e. `i·(log((A + iB)/(A − iB)))′ = 2·(Σ arctan P)′`. -/
theorem RiobooChain.hasDerivAt {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {x : ℝ}
    (hx : A.eval x ≠ 0 ∨ B.eval x ≠ 0) :
    HasDerivAt (atanSum Ps)
      ((B.eval x * (derivative A).eval x - A.eval x * (derivative B).eval x) / (A.eval x ^ 2 + B.eval x ^ 2)) x := by
  induction hc generalizing x with
  | @div A B P hB h =>
    subst h
    have hBx : B.eval x ≠ 0 := by
      rcases hx with hx | hx
      · intro h0; simp [h0] at hx
      · exact hx
    have hfun : atanSum [P] = fun y => Real.arctan (P.eval y) := by funext y; simp [atanSum]
    have hd : HasDerivAt (atanSum [P]) (1 / (1 + P.eval x ^ 2) * (derivative P).eval x) x := by
      rw [hfun]; exact (P.hasDerivAt x).arctan
    convert hd using 1
    simp only [derivative_mul, eval_mul, eval_add]
    have h1 : 1 + P.eval x ^ 2 ≠ 0 := by positivity
    have h2 : (P.eval x * B.eval x) ^ 2 + B.eval x ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  | @swap A B Ps h ih =>
    have := ih (x := x) (by
      rcases hx with hx | hx
      · exact Or.inr hx
      · exact Or.inl (by simpa using hx))
    convert this using 1
    simp only [derivative_neg, eval_neg]
    ring_nf
  | @step A B C D G P Ps hG hGA hGB hbez hP h ih =>
    have hDC : D.eval x ≠ 0 ∨ C.eval x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hg : G.eval x = 0 := by rw [← hbez]; simp [hcon.1, hcon.2]
      obtain ⟨a, rfl⟩ := hGA
      obtain ⟨b, rfl⟩ := hGB
      rcases hx with hx | hx <;> simp [hg] at hx
    have hd := ((P.hasDerivAt x).arctan).add (ih hDC)
    have hfun : atanSum (P :: Ps) = fun y => Real.arctan (P.eval y) + atanSum Ps y := by
      funext y; simp [atanSum]
    rw [hfun]
    convert hd using 1
    set a := A.eval x; set b := B.eval x; set c := C.eval x; set d := D.eval x
    set g := G.eval x; set p := P.eval x
    set a' := (derivative A).eval x; set b' := (derivative B).eval x
    set c' := (derivative C).eval x; set d' := (derivative D).eval x
    set g' := (derivative G).eval x; set p' := (derivative P).eval x
    have e1 : b * d - a * c = g := by simpa using congrArg (eval x) hbez
    have e2 : a * d + b * c = p * g := by simpa using congrArg (eval x) hP
    have e1' : b' * d + b * d' - (a' * c + a * c') = g' := by
      simpa [derivative_mul] using congrArg (fun q => eval x (derivative q)) hbez
    have e2' : a' * d + a * d' + (b' * c + b * c') = p' * g + p * g' := by
      simpa [derivative_mul] using congrArg (fun q => eval x (derivative q)) hP
    have hab : a ^ 2 + b ^ 2 ≠ 0 := by
      rcases hx with hx | hx <;> positivity
    have hcd : d ^ 2 + c ^ 2 ≠ 0 := by
      rcases hDC with h | h <;> positivity
    have hp : 1 + p ^ 2 ≠ 0 := by positivity
    have K : (b * a' - a * b') * (c ^ 2 + d ^ 2) = g ^ 2 * p' + (c * d' - d * c') * (a ^ 2 + b ^ 2) := by
      linear_combination (-(b' * d + b * d' - a' * c - a * c')) * e2 + (-(p * g)) * e1' +
        (a' * d + a * d' + b' * c + b * c') * e1 + g * e2'
    have Br : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = g ^ 2 * (1 + p ^ 2) := by
      linear_combination (a * d + b * c + p * g) * e2 + (b * d - a * c + g) * e1
    rw [show 1 / (1 + p ^ 2) * p' + (c * d' - d * c') / (d ^ 2 + c ^ 2) =
        (p' * (d ^ 2 + c ^ 2) + (c * d' - d * c') * (1 + p ^ 2)) / ((1 + p ^ 2) * (d ^ 2 + c ^ 2)) by
          field_simp, div_eq_div_iff hab (mul_ne_zero hp hcd)]
    linear_combination (1 + p ^ 2) * K - p' * Br

/-! ### R-A's helpers: arguments up to one unit constant -/

/-- `s = ‖s‖·u·exp(iθ)` on `J` for one unit `u`. -/
def ArgU (J : Set ℝ) (s : ℝ → ℂ) (θ : ℝ → ℝ) : Prop :=
  ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ x ∈ J, s x = (‖s x‖ : ℂ) * u * Complex.exp (θ x * Complex.I)

theorem ArgU.mul {J : Set ℝ} {s₁ s₂ : ℝ → ℂ} {θ₁ θ₂ : ℝ → ℝ} (h₁ : ArgU J s₁ θ₁) (h₂ : ArgU J s₂ θ₂) :
    ArgU J (fun x => s₁ x * s₂ x) (fun x => θ₁ x + θ₂ x) := by
  obtain ⟨u₁, hu₁, e₁⟩ := h₁
  obtain ⟨u₂, hu₂, e₂⟩ := h₂
  refine ⟨u₁ * u₂, by rw [norm_mul, hu₁, hu₂, one_mul], fun x hx => ?_⟩
  dsimp only
  rw [e₁ x hx, e₂ x hx]
  have hn₁ : ‖(‖s₁ x‖ : ℂ) * u₁ * Complex.exp (θ₁ x * Complex.I)‖ = ‖s₁ x‖ := by
    rw [norm_mul, norm_mul, hu₁, Complex.norm_exp_ofReal_mul_I]; simp
  have hn₂ : ‖(‖s₂ x‖ : ℂ) * u₂ * Complex.exp (θ₂ x * Complex.I)‖ = ‖s₂ x‖ := by
    rw [norm_mul, norm_mul, hu₂, Complex.norm_exp_ofReal_mul_I]; simp
  rw [norm_mul, hn₁, hn₂]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- A real function of constant sign: `u = ±1`, `θ = 0`. -/
theorem argU_real {J : Set ℝ} (hJc : IsPreconnected J) {r : ℝ → ℝ} (hr : ContinuousOn r J)
    (h0 : ∀ x ∈ J, r x ≠ 0) : ArgU J (fun x => (r x : ℂ)) (fun _ => 0) := by
  have hsign : (∀ x ∈ J, 0 < r x) ∨ (∀ x ∈ J, r x < 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨x, hx, hxr⟩, ⟨y, hy, hyr⟩⟩ := hcon
    have hxr' : r x < 0 := lt_of_le_of_ne hxr (h0 x hx)
    have hyr' : 0 < r y := lt_of_le_of_ne hyr (h0 y hy).symm
    have hc := (hJc.image r hr).ordConnected
    obtain ⟨z, hz, hz0⟩ := hc.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hxr'.le, hyr'.le⟩
    exact h0 z hz hz0
  rcases hsign with h | h
  · refine ⟨1, by simp, fun x hx => ?_⟩
    simp [Real.norm_eq_abs, abs_of_pos (h x hx)]
  · refine ⟨-1, by simp, fun x hx => ?_⟩
    simp [Real.norm_eq_abs, abs_of_neg (h x hx)]

/-- `p + i = ‖p + i‖·i·exp(−i·arctan p)` for real `p`. -/
theorem add_I_eq (p : ℝ) :
    (p : ℂ) + Complex.I = (‖(p : ℂ) + Complex.I‖ : ℂ) * Complex.I * Complex.exp ((-Real.arctan p : ℝ) * Complex.I) := by
  have hn : ‖(p : ℂ) + Complex.I‖ = √(1 + p ^ 2) := by
    rw [show (p : ℂ) + Complex.I = (p : ℂ) + ((1 : ℝ) : ℂ) * Complex.I by simp, Complex.norm_add_mul_I]
    congr 1; ring
  have hs : 0 < √(1 + p ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hsq : √(1 + p ^ 2) ^ 2 = 1 + p ^ 2 := Real.sq_sqrt (by positivity)
  rw [hn]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.I_re, Complex.mul_re, Complex.I_im,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Real.cos_arctan, Real.sin_arctan, Complex.mul_im]
    field_simp
    ring_nf
  · simp only [Complex.add_im, Complex.ofReal_re, Complex.I_re, Complex.mul_re, Complex.I_im,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Real.cos_arctan, Real.sin_arctan, Complex.mul_im]
    field_simp
    ring_nf

theorem argU_addI {J : Set ℝ} (p : ℝ → ℝ) :
    ArgU J (fun x => (p x : ℂ) + Complex.I) (fun x => -Real.arctan (p x)) :=
  ⟨Complex.I, by simp, fun x _ => by dsimp only; conv_lhs => rw [add_I_eq (p x)]⟩

/-- A positive real factor changes neither `u` nor `θ`. -/
theorem ArgU.pos_mul {J : Set ℝ} {s : ℝ → ℂ} {θ : ℝ → ℝ} (h : ArgU J s θ) {r : ℝ → ℝ}
    (hr : ∀ x ∈ J, 0 < r x) : ArgU J (fun x => (r x : ℂ) * s x) θ := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨u, hu, fun x hx => ?_⟩
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr x hx)]
  conv_lhs => rw [e x hx]
  push_cast; ring

/-- A unit factor changes `u` only. -/
theorem ArgU.unit_mul {J : Set ℝ} {s : ℝ → ℂ} {θ : ℝ → ℝ} (h : ArgU J s θ) {w : ℂ} (hw : ‖w‖ = 1) :
    ArgU J (fun x => w * s x) θ := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨w * u, by rw [norm_mul, hw, hu, one_mul], fun x hx => ?_⟩
  dsimp only
  rw [norm_mul, hw, one_mul]
  conv_lhs => rw [e x hx]
  ring

theorem ArgU.congr {J : Set ℝ} {s s' : ℝ → ℂ} {θ θ' : ℝ → ℝ} (h : ArgU J s θ) (hs : ∀ x ∈ J, s' x = s x)
    (hθ : ∀ x ∈ J, θ' x = θ x) : ArgU J s' θ' := by
  obtain ⟨u, hu, e⟩ := h
  exact ⟨u, hu, fun x hx => by rw [hs x hx, hθ x hx]; exact e x hx⟩

/-- From `ArgU` to A6b's D-θ: shift by `arg u`. -/
theorem ArgU.contArg {J : Set ℝ} {s : ℝ → ℂ} {θ : ℝ → ℝ} (h : ArgU J s θ) (hθ : ContinuousOn θ J) :
    ∃ c : ℝ, ContArg J s (fun x => c + θ x) := by
  obtain ⟨u, hu, e⟩ := h
  refine ⟨Complex.arg u, continuousOn_const.add hθ, fun x hx => ?_⟩
  have hu' : u = Complex.exp (Complex.arg u * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I u, hu]
    simp
  rw [e x hx]
  conv_lhs => rw [hu']
  have hn : ‖(‖s x‖ : ℂ) * u * Complex.exp (θ x * Complex.I)‖ = ‖s x‖ := by
    rw [norm_mul, norm_mul, hu, Complex.norm_exp_ofReal_mul_I]; simp
  rw [hn]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

theorem atanSum_continuous (Ps : List ℝ[X]) : Continuous (atanSum Ps) := by
  induction Ps with
  | nil =>
    have : atanSum [] = fun _ => 0 := by funext y; simp [atanSum]
    rw [this]; exact continuous_const
  | cons P Ps ih =>
    have : atanSum (P :: Ps) = fun y => Real.arctan (P.eval y) + atanSum Ps y := by
      funext y; simp [atanSum]
    rw [this]
    exact (Real.continuous_arctan.comp P.continuous).add ih

/-- R-A's core: `A(g x) + i·B(g x)` has argument `−atanSum Ps (g x)` up to one unit. -/
theorem RiobooChain.argU {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {J : Set ℝ}
    (hJc : IsPreconnected J) {g : ℝ → ℝ} (hg : ContinuousOn g J)
    (h0 : ∀ x ∈ J, A.eval (g x) ≠ 0 ∨ B.eval (g x) ≠ 0) :
    ArgU J (fun x => ((A.eval (g x) : ℝ) : ℂ) + ((B.eval (g x) : ℝ) : ℂ) * Complex.I)
      (fun x => -atanSum Ps (g x)) := by
  induction hc with
  | @div A B P hB h =>
    subst h
    have hB0 : ∀ x ∈ J, B.eval (g x) ≠ 0 := fun x hx => by
      rcases h0 x hx with h | h
      · intro h'; simp [h'] at h
      · exact h
    have := (argU_real hJc ((B.continuous.comp_continuousOn hg)) hB0).mul
      (argU_addI (J := J) (fun x => P.eval (g x)))
    refine this.congr (fun x _ => ?_) (fun x _ => ?_)
    · simp only [eval_mul, Function.comp_apply]; push_cast; ring
    · simp [atanSum]
  | @swap A B Ps h ih =>
    have := (ih (fun x hx => by
      rcases h0 x hx with h | h
      · exact Or.inr h
      · exact Or.inl (by simpa using h))).unit_mul (w := -Complex.I) (by simp)
    refine this.congr (fun x _ => ?_) (fun x _ => rfl)
    simp only [eval_neg]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  | @step A B C D G P Ps hG hGA hGB hbez hP h ih =>
    have hDC : ∀ x ∈ J, D.eval (g x) ≠ 0 ∨ C.eval (g x) ≠ 0 := fun x hx => by
      by_contra hcon
      push Not at hcon
      have hgx : G.eval (g x) = 0 := by rw [← hbez]; simp [hcon.1, hcon.2]
      obtain ⟨a, rfl⟩ := hGA
      obtain ⟨b, rfl⟩ := hGB
      rcases h0 x hx with h | h <;> simp [hgx] at h
    have hG0 : ∀ x ∈ J, G.eval (g x) ≠ 0 := fun x hx hgx => by
      obtain ⟨a, rfl⟩ := hGA
      obtain ⟨b, rfl⟩ := hGB
      rcases h0 x hx with h | h <;> simp [hgx] at h
    have hpos : ∀ x ∈ J, 0 < 1 / ((C.eval (g x)) ^ 2 + (D.eval (g x)) ^ 2) := fun x hx => by
      rcases hDC x hx with h | h <;> positivity
    have := (((argU_real hJc (G.continuous.comp_continuousOn hg) hG0).mul
      (argU_addI (J := J) (fun x => P.eval (g x)))).mul (ih (hDC))).pos_mul hpos
    refine this.congr (fun x hx => ?_) (fun x _ => ?_)
    · have e1 : B.eval (g x) * D.eval (g x) - A.eval (g x) * C.eval (g x) = G.eval (g x) := by
        simpa using congrArg (eval (g x)) hbez
      have e2 : A.eval (g x) * D.eval (g x) + B.eval (g x) * C.eval (g x) = P.eval (g x) * G.eval (g x) := by
        simpa using congrArg (eval (g x)) hP
      have hcd : (C.eval (g x)) ^ 2 + (D.eval (g x)) ^ 2 ≠ 0 := by
        rcases hDC x hx with h | h <;> positivity
      apply Complex.ext
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im, Function.comp_apply]
        field_simp
        linear_combination (D.eval (g x)) * e2 - (C.eval (g x)) * e1
      · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_im, Complex.add_im, Complex.mul_im, Function.comp_apply]
        field_simp
        linear_combination (C.eval (g x)) * e2 + (D.eval (g x)) * e1
    · simp [atanSum]; ring

/-- **R-A (the continuous argument).** On a preconnected `J`, through any map `g` continuous on `J`, with no common
zero of `A ∘ g` and `B ∘ g` on `J`: `c − Σ arctan(P(g x))` is a continuous argument (A6b's D-θ) of
`A(g x) + i·B(g x)` on `J`, for some constant `c`. -/
theorem RiobooChain.contArg {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {J : Set ℝ}
    (hJc : IsPreconnected J) {g : ℝ → ℝ} (hg : ContinuousOn g J)
    (h0 : ∀ x ∈ J, A.eval (g x) ≠ 0 ∨ B.eval (g x) ≠ 0) :
    ∃ c : ℝ, ContArg J (fun x => ((A.eval (g x) : ℝ) : ℂ) + ((B.eval (g x) : ℝ) : ℂ) * Complex.I)
      (fun x => c - atanSum Ps (g x)) := by
  obtain ⟨c, hc'⟩ := (hc.argU hJc hg h0).contArg
    ((atanSum_continuous Ps).comp_continuousOn hg).neg
  refine ⟨c, ?_⟩
  have e : (fun x => c - atanSum Ps (g x)) = fun x => c + -atanSum Ps (g x) := by funext x; ring
  rw [e]; exact hc'

/-- **R-E (`LogToAtan` terminates; non-vacuity).** Every `(A, B)` with `B ≠ 0` has a chain. -/
theorem riobooChain_exists (A B : ℝ[X]) (hB : B ≠ 0) : ∃ Ps, RiobooChain A B Ps := by
  classical
  induction hn : B.natDegree using Nat.strong_induction_on generalizing A B with
  | _ n ih =>
  by_cases hdiv : B ∣ A
  · obtain ⟨P, hP⟩ := hdiv
    exact ⟨[P], .div hB (by rw [hP, mul_comm])⟩
  have hA : A ≠ 0 := by rintro rfl; exact hdiv (dvd_zero B)
  set G := EuclideanDomain.gcd A B with hGdef
  have hGA : G ∣ A := EuclideanDomain.gcd_dvd_left A B
  have hGB : G ∣ B := EuclideanDomain.gcd_dvd_right A B
  have hG : G ≠ 0 := fun h => hA (zero_dvd_iff.1 (h ▸ hGA))
  obtain ⟨a1, ha1⟩ := hGA
  obtain ⟨b1, hb1⟩ := hGB
  have ha1ne : a1 ≠ 0 := by rintro rfl; rw [mul_zero] at ha1; exact hA ha1
  have hb1ne : b1 ≠ 0 := by rintro rfl; rw [mul_zero] at hb1; exact hB hb1
  have hbez0 : G = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
    EuclideanDomain.gcd_eq_gcd_ab A B
  set s0 := EuclideanDomain.gcdA A B
  set t0 := EuclideanDomain.gcdB A B
  set t := t0 % a1
  set k := t0 / a1
  have ht : t0 = t + a1 * k := (EuclideanDomain.mod_add_div t0 a1).symm
  set s := s0 + b1 * k
  have hbez : A * s + B * t = G := by
    rw [ht] at hbez0
    linear_combination -hbez0 + (b1 * k) * ha1 - (a1 * k) * hb1
  -- `B ∣ G` would give `B ∣ A`
  have hnot : ¬ B ∣ G := fun h => hdiv (h.trans ⟨a1, ha1⟩)
  have hs : s ≠ 0 := by
    rintro hs0
    rw [hs0, mul_zero, zero_add] at hbez
    exact hnot ⟨t, hbez.symm⟩
  have hb1deg : 1 ≤ b1.natDegree := by
    by_contra hcon
    have h0 : b1.natDegree = 0 := by omega
    have hu : IsUnit b1 := by
      rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hb1ne, h0]; rfl
    exact hnot ⟨↑hu.unit⁻¹, by rw [hb1, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  have hnA : A.natDegree = G.natDegree + a1.natDegree := by rw [ha1, natDegree_mul hG ha1ne]
  have hnB : B.natDegree = G.natDegree + b1.natDegree := by rw [hb1, natDegree_mul hG hb1ne]
  have hAs : (A * s).natDegree = A.natDegree + s.natDegree := natDegree_mul hA hs
  have heq : A * s = G - B * t := by linear_combination hbez
  have hsdeg : s.natDegree < B.natDegree := by
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero, sub_zero] at heq
      have := congrArg natDegree heq
      rw [hAs] at this
      omega
    · have htlt : t.natDegree < a1.natDegree :=
        natDegree_lt_natDegree ht0 (EuclideanDomain.mod_lt t0 ha1ne)
      have h1 : (G - B * t).natDegree ≤ max G.natDegree (B * t).natDegree := natDegree_sub_le _ _
      have h2 : (B * t).natDegree ≤ B.natDegree + t.natDegree := natDegree_mul_le
      rw [← heq, hAs] at h1
      rcases le_max_iff.1 h1 with h | h <;> omega
  obtain ⟨Ps, hPs⟩ := ih (-s).natDegree (by rw [natDegree_neg]; omega) t (-s) (neg_ne_zero.2 hs) rfl
  refine ⟨(a1 * t - b1 * s) :: Ps, .step hG ⟨a1, ha1⟩ ⟨b1, hb1⟩ ?_ ?_ hPs⟩
  · linear_combination hbez
  · linear_combination t * ha1 - s * hb1

/-- Shifting every argument of a non-real root by a constant shifts the real form by a constant. -/
theorem realForm_shift {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (V : ℝ → ℂ)
    (U : Lvl n → ℝ → ℂ) (S : RootSumX n → ℂ → ℝ → ℂ) (θ : RootSumX n → ℂ → ℝ → ℝ)
    (K : RootSumX n → ℂ → ℝ) (t : ℝ) :
    realForm c V U S (fun rs α x => θ rs α x + K rs α) t =
      realForm c V U S θ t + (c.roots.map fun rs => ∑ α ∈ rootsC rs, -(α.im * K rs α)).sum := by
  simp only [realForm, add_assoc]
  congr 1
  congr 1
  rw [← List.sum_map_add]
  congr 1
  refine List.map_congr_left fun rs _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- **R-F (A6c with Rioboo's arguments: the definite integral in closed form).** With A6c-R∀'s hypotheses, the
continuous arguments replaced by chains: for every root-sum term at a non-real root a chain `(A, B, Ps)` with
`S_α = A + iB` on `J \ Z`. Between two points of `J \ Z` with no point of `Z` between them, the definite integral is
the real form with `θ_α = −Σ arctan P`, explicitly. -/
theorem realForm_rioboo_integral (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (Z : Set ℝ) (hZd : ∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z)
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (hV : RealRep (J \ Z) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (J \ Z) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ Z) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ Z, U cu.2 s ≠ 0)
    (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ Z, S rs α s ≠ 0)
    (A B : RootSumX o.n → ℂ → ℝ[X]) (Ps : RootSumX o.n → ℂ → List ℝ[X])
    (hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (Ps rs α) ∧
      ∀ s ∈ J \ Z, S rs α s = (((A rs α).eval s : ℝ) : ℂ) + (((B rs α).eval s : ℝ) : ℂ) * Complex.I)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) (hab : Set.uIcc a b ∩ Z = ∅) :
    ∫ x in a..b, realValAt x e = realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) b -
      realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) a := by
  classical
  set J' := connectedComponentIn (J \ Z) a with hJ'def
  have hJZo : IsOpen (J \ Z) := open_diff hJo hZd
  have hJ'o : IsOpen J' := hJZo.connectedComponentIn
  have hJ'c : IsPreconnected J' := isPreconnected_connectedComponentIn
  have hJ'sub : J' ⊆ J \ Z := connectedComponentIn_subset _ _
  have hsub : Set.uIcc a b ⊆ J := hJc.ordConnected.uIcc_subset ha.1 hb.1
  have hab' : Set.uIcc a b ⊆ J \ Z := fun x hx =>
    ⟨hsub hx, fun hxZ => (Set.eq_empty_iff_forall_notMem.1 hab) x ⟨hx, hxZ⟩⟩
  have hJ'ab : Set.uIcc a b ⊆ J' :=
    isPreconnected_uIcc.subset_connectedComponentIn Set.left_mem_uIcc hab'
  have hθ : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      ∃ k : ℝ, ContArg J' (S rs α) (fun x => -atanSum (Ps rs α) x + k) := by
    intro rs hrs α hα him
    obtain ⟨hchain, hSeq⟩ := hch rs hrs α hα him
    obtain ⟨k, hk⟩ := hchain.contArg hJ'c (g := id) continuousOn_id (fun x hx => by
      by_contra hcon
      push Not at hcon
      have h1 : (A rs α).eval x = 0 := hcon.1
      have h2 : (B rs α).eval x = 0 := hcon.2
      have := hSeq x (hJ'sub hx)
      rw [h1, h2] at this
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
      exact hS0 rs hrs α hα x (hJ'sub hx) this)
    refine ⟨k, hk.1.congr (fun x _ => by dsimp only [id]; ring), fun x hx => ?_⟩
    dsimp only
    rw [hSeq x (hJ'sub hx)]
    have hx2 := hk.2 x hx
    dsimp only [id] at hx2
    rw [show (-atanSum (Ps rs α) x + k : ℝ) = k - atanSum (Ps rs α) x by ring]
    exact hx2
  choose! K hK using hθ
  set θ' : RootSumX o.n → ℂ → ℝ → ℝ := fun rs α x => -atanSum (Ps rs α) x + K rs α
  obtain ⟨F, hF, hloc, -⟩ := realForm_cross e rc o h c hc hr J' hJ'o hJ'c
    (fun s hs => hcond s (hJ'sub hs).1) (fun s hs => φ s (hJ'sub hs).1) (fun s hs => hφ s _)
    (fun s hs => htop s _) ∅ (by simp) V U S θ'
    (fun t ht => hV t (hJ'sub ht.1)) (fun cu hcu t ht => hU cu hcu t (hJ'sub ht.1))
    (fun rs hrs α hα t ht => hS rs hrs α hα t (hJ'sub ht.1))
    (fun cu hcu t ht => hU0 cu hcu t (hJ'sub ht.1)) (fun rs hrs α hα t ht => hS0 rs hrs α hα t (hJ'sub ht.1))
    (fun rs hrs α hα him => by rw [Set.sdiff_empty]; exact hK rs hrs α hα him)
  have hI : ∫ x in a..b, realValAt x e = F b - F a :=
    cross_integral hJ'c (integrand_continuousOn e hJ'o fun s hs => hcond s (hJ'sub hs).1) hF
      (hJ'ab Set.left_mem_uIcc) (hJ'ab Set.right_mem_uIcc)
  have hconst := locConst_eq (g := fun y => F y - realForm c V U S θ' y) hJ'c
    (fun t ht => hloc t ⟨ht, id⟩) (hJ'ab Set.left_mem_uIcc) (hJ'ab Set.right_mem_uIcc)
  rw [hI]
  have e1 := realForm_shift c V U S (fun rs α x => -atanSum (Ps rs α) x) K b
  have e2 := realForm_shift c V U S (fun rs α x => -atanSum (Ps rs α) x) K a
  rw [sub_eq_sub_iff_sub_eq_sub] at hconst
  linarith

end Risch.Analytic.A6r

