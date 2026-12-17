import Risch.Analytic.SqAlong

/-!
# ADR 0069 §31 (draft): form (b) for the G0K route, with separate `d > 0` and `d < 0` headlines

Statements for sign-off; proofs `sorry`. Definitions are proposed as written here.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6e

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig

/-! ## Definitions -/

/-- **D-GA.** `Y` is a branch of `yⁿ = P` continued along `J` (`HypAlong` is the case `n = 2`). -/
def PowAlong (n : ℕ) (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) : Prop :=
  ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ n = lvlFn P z

/-- **D-GS.** The source integrand along `Y` (`OrigRealizationK.srcVal`, read along `Y`). -/
def g0kSrcFn {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  inp.src.f.eval z (Y z) (fun _ => 0)

/-- **D-GT.** The coordinate `τ = Σ coord[i]·yⁱ` along `Y`, constants through `σ`. -/
def g0kTau {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (Y : ℂ → ℂ)
    (z : ℂ) : ℂ :=
  (inp.coord.zipIdx.map fun p => lvlKFn σ p.1 z * Y z ^ p.2).sum

/-- **D-GV, D-GL.** The certificate's log form read at `τ`: `v(τ)` and the terms `(σ cᵢ, Gᵢ(τ))`. -/
def g0kV {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k)
    (ic : IntegralCert k) (Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  lvlKFn σ (ofRatFnK ic.v) (g0kTau σ inp Y z)

def g0kTerms {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k)
    (ic : IntegralCert k) (Y : ℂ → ℂ) : LTerms :=
  ic.logs.map fun cG => (σ cG.1, fun z => lvlKFn σ (ofPolyK cG.2) (g0kTau σ inp Y z))

/-- **D-GX.** The hypothesis G0K's bridge sibling meets, for a fixed embedding `σ` of the constants. -/
def SibG0K {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (inp : G0KInput k) (e : Expr) : Prop :=
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealizationK inp ℂ K, ((R.ev (LvlK.x 0) : K) : L) = X ∧
        ((R.srcVal inp.src.f : K) : L) = e.eval S X ∧ ∀ c : k, ((R.ρ (LvlK.const c) : K) : L) = algebraMap ℂ L (σ c)

/-- **D-GE.** The common conclusion of G0K-E′. -/
def G0KEAlong {k : Type} [Field k] [DecidableEq k] [CharZero k] (inp : G0KInput k) (e : Expr) (J : Set ℝ) : Prop :=
  ∃ Y : ℂ → ℂ, PowAlong inp.n inp.a J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    g0kSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)

/-! ## G0K-Z, G0K-H: the entry point, every embedding -/

/-- **G0K-Z.** -/
theorem g0k_hnz {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {t : ℂ} {Y : ℂ → ℂ}
    (hY : AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 t, Y z ^ inp.n = lvlFn inp.a z) :
    ∀ cu ∈ g0kTerms σ inp ic Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 := sorry

/-- **G0K-H.** -/
theorem g0k_along {k : Type} [Field k] [DecidableEq k] [CharZero k] [Algebra.IsAlgebraic ℚ k] {inp : G0KInput k}
    {w : G0KWitness k} (hc : checkParamK inp w = true) (hs : checkSrcK inp w = true) {ic : IntegralCert k}
    (hi : checkIntegral (show Frac k from gOfK inp w).1 ic = true) (σ : k →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : PowAlong inp.n inp.a J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (g0kSrcFn inp Y) t) :
    FormB J (g0kSrcFn inp Y) (g0kV σ inp ic Y) (g0kTerms σ inp ic Y) := sorry

/-! ## The route: G0K-X, G0K-E′, and the two headlines -/

/-- **G0K-X.** `g0k_bridge`'s existence half, for every embedding `σ`, reading `x` as `X`. -/
theorem g0k_bridge_evX {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (hc : checkParamK (p.toG0K o.s) o.w = true) (σ : QF o.d →+* ℂ) : SibG0K σ (p.toG0K o.s) e := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **G0K-E′.** -/
theorem g0k_e_along (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    G0KEAlong (p.toG0K o.s) e J := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **G0K-R⁺ (`d > 0`).** The embedding is real, so the log coefficients are real: one real antiderivative `F` on
all of `J`, equal to the real log form `Re v(τ) + Σ σ(cᵢ)·log|Gᵢ(τ)|` up to **one** constant on `J \ Z` (no
jumps). -/
theorem g0k_e_real_pos (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : 0 < o.d) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (realValAt t e) t) ∧ ∃ C : ℝ,
        ∀ t ∈ J \ exclLF (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) J,
          F t = (g0kV σ (p.toG0K o.s) ic Y t).re +
            ((g0kTerms σ (p.toG0K o.s) ic Y).map fun cu => cu.1.re * Real.log ‖cu.2 t‖).sum + C := sorry

open Risch.G0F.Route Risch.GCRoute in
/-- **G0K-R⁻ (`d < 0`).** The embedding is not real: the complex form, and its real reading with jumps
`−2π·Im σ(c)`. -/
theorem g0k_e_formRe_neg (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (o : G0KOffer)
    (w : G0KWitness (QF o.d)) (hc : checkParamK (p.toG0K o.s) w = true) (hs : checkSrcK (p.toG0K o.s) w = true)
    (ic : IntegralCert (QF o.d)) (hi : checkIntegral (show Frac (QF o.d) from gOfK (p.toG0K o.s) w).1 ic = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.g0k p hp hk o (.integral w hc hs ic hi))))))
    (hd : o.d < 0) (σ : QF o.d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn p.a) t ∧ lvlFn p.a t ≠ 0) :
    ∃ Y : ℂ → ℂ, PowAlong p.n p.a J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) ∧
      FormRe J (fun t => realValAt t e) (g0kV σ (p.toG0K o.s) ic Y) (g0kTerms σ (p.toG0K o.s) ic Y) := sorry

end Risch.Analytic.A6e
