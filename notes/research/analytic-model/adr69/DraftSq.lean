import Risch.Analytic.Tau

/-!
# ADR 0069 §29 (draft): the sq stage, form (b) for the Sq route, and the hyp real-part corollary

Statements for sign-off; proofs `sorry`. Definitions are proposed as written here.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0
  Risch.Sqrt Risch.Interval Risch.Analytic.Tau

/-! ## Definitions -/

/-- **D-SA.** `Y i` is a branch of `yᵢ² = Pᵢ` continued along `J`, for every radicand. -/
def SqAlong (P : List (Lvl 0)) (J : Set ℝ) (Y : ℕ → ℂ → ℂ) : Prop :=
  ∀ i < P.length, HypAlong (P.getD i 1) J (Y i)

/-- **D-SS.** The source integrand along the branches (`SqRealization.srcVal`, read along `Y`). -/
def sqSrcFn (inp : SqInput) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ℂ := inp.src.eval z (fun i => Y i z)

/-- **D-SY.** `y_S = ∏_{i ∈ S} yᵢ` along the branches (`SqRealization.yS`). -/
def ySFn (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  ((List.range P.length).map fun i => if n.testBit i then Y i z else 1).prod

/-- **D-ST.** A genus-0 component's coordinate `τ = Σ coord[i]·y_Sⁱ` along the branches (`sqCoord`). -/
def tauFn (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (coord : List (Lvl 0)) (z : ℂ) : ℂ :=
  (coord.zipIdx.map fun p => lvlFn p.1 z * ySFn P Y n z ^ p.2).sum

/-- **D-SV.** A component's algebraic part along the branches. -/
def compV (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : CompCert → ℂ → ℂ
  | .zero => fun _ => 0
  | .rat v _ _ => lvlFn v
  | .log w _ => fun z => lvlFn w z * ySFn P Y n z
  | .g0 _ _ coord v _ _ => fun z => lvlFn v (tauFn P Y n coord z)

/-- **D-SL.** A component's log terms along the branches: v1's in `x` (`rat`), HypB's pairs on `y_S` (`log`, the
nondegenerate ones, `nzB`), v1's in `t` read at `τ` (`g0`, `termsComp`). -/
def compT (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : CompCert → LTerms
  | .zero => []
  | .rat v logs roots => baseTerms (g := 0) ⟨v, logs, roots⟩
  | .log _ logs => (nzB logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * ySFn P Y n z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * ySFn P Y n z)]
  | .g0 _ _ coord v logs roots => termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) (tauFn P Y n coord)

/-- **D-SF.** An Sq certificate's log form along the branches: the sum over its components. -/
def sqV (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) (z : ℂ) : ℂ :=
  (c.comps.zipIdx.map fun p => compV inp.P Y p.2 p.1 z).sum

def sqTerms (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) : LTerms :=
  c.comps.zipIdx.flatMap fun p => compT inp.P Y p.2 p.1

/-- **D-RE.** The real reading of A6e-C's conclusion: a real antiderivative `F` of `G` on `J`, with
`F − Re(antiLF)` locally constant off `Z` and its differences the real parts of `jumpLF T`. -/
def FormRe (J : Set ℝ) (G : ℝ → ℝ) (V : ℂ → ℂ) (T : LTerms) : Prop :=
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re = F t - (antiLF V T ℓ t).re) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ j ∈ jumpLF T,
        (F t₂ - (antiLF V T ℓ t₂).re) - (F t₁ - (antiLF V T ℓ t₁).re) = j.re

/-- **D-SE.** The common conclusion of Sq-E′ (as `EAlong`). -/
def SqEAlong (inp : SqInput) (e : Expr) (J : Set ℝ) : Prop :=
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)

/-- **D-SR.** The common conclusion of Sq-RE (as `RAlong`). -/
def SqRAlong (inp : SqInput) (e : Expr) (J : Set ℝ) (c : SqCert) : Prop :=
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)

/-- **D-RR.** `RAlong`'s real reading (Hyp's six headlines). -/
def RAlongRe (inp : HypInput) (e : Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) : Prop :=
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ FormRe J (fun t => realValAt t e) (VT Y).1 (VT Y).2

/-- **D-SX.** The hypothesis Sq's bridge sibling meets (as `SibHyp`). -/
def SibSq (inp : SqInput) (e : Expr) : Prop :=
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X

/-! ## Sq-H, Sq-Z: the entry point -/

/-- **Sq-Z.** For a checked `integral` certificate, at any point where the `Yᵢ` are branches, no log term of the
form is identically zero nearby (discharges A6e-C's `hnz`; for `g0` components through τ-N). -/
theorem sq_hnz {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {t : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (inp.P.getD i 1) z) :
    ∀ cu ∈ sqTerms inp c Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := sorry

/-- **Sq-H.** For a checked `integral` certificate, any open preconnected `J`, any branches continued along `J` on
which the source integrand is analytic: A6e-C's conclusion for `sqSrcFn inp Y` and the log form
`(sqV inp c Y, sqTerms inp c Y)`. -/
theorem sq_along {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℕ → ℂ → ℂ} (hY : SqAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (sqSrcFn inp Y) t) :
    FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y) := sorry

/-! ## Sq-X, Sq-E′, Sq-RE, Sq-Re: the route -/

/-- **Sq-X.** `sq_bridge`'s existence half, with the realization reading `x` as `X`. -/
theorem sq_bridge_evX {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored) :
    SibSq (p.toSq s) e := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **Sq-E′.** At `routeExpr6`'s Sq answer: on `J` preconnected, with `e`'s real conditions at every point and every
radicand analytic and nonzero on `J`, some branches continued along `J` carry the source to `cval (toK e)` on
punctured neighbourhoods, and `cval (toK e)` is `e`'s real value on `J`. -/
theorem sq_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    SqEAlong (p.toSq s) e J := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **Sq-RE.** At `routeExpr6`'s Sq `integral` answer: branches along `J`, `cval (toK e)` the real integrand on `J`,
and A6e-C's conclusion for it with the certificate's log form (`hnz` discharged). -/
theorem sq_e_formB (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    SqRAlong (p.toSq s) e J c := sorry

/-! ## The real part -/

/-- **Re-B.** A6e-C's conclusion for an integrand real on `J` gives its real reading. -/
theorem formRe_of_formB {J : Set ℝ} {g V : ℂ → ℂ} {T : LTerms} {G : ℝ → ℝ} (hB : FormB J g V T)
    (hg : ∀ t ∈ J, g t = (G t : ℂ)) : FormRe J G V T := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **Sq-Re.** -/
theorem sq_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0) :
    ∃ Y : ℕ → ℂ → ℂ, SqAlong (p.toSq s).P J Y ∧
      FormRe J (fun t => realValAt t e) (sqV (p.toSq s) c Y) (sqTerms (p.toSq s) c Y) := sorry

/-- **Hyp-Re.** `RAlong` gives its real reading (the six A6e-RE headlines' corollary). -/
theorem rAlong_re {inp : HypInput} {e : Expr} {J : Set ℝ} {VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms}
    (h : RAlong inp e J VT) : RAlongRe inp e J VT := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **Hyp-Re (Hyp, normalized).** -/
theorem hyp_e_formRe (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0) :
    RAlongRe (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  rAlong_re (hyp_e_formB pr pr2 prF prG e p hp nq hq s r hr hf hJo hJc hcond hP)

end Risch.Analytic.A6e
