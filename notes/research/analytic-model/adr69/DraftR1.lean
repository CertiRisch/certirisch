import Risch.Analytic.TrigCross
import Risch.Analytic.Coverage2P

/-!
# ADR 0069 stage R1 draft v1 (for sign-off): Rioboo step 1 and the definite-integral statements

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

Proofs `sorry` (plan in ADR 0069 §9). Tests at the end.
-/

open Polynomial Filter Topology
open scoped Differential

noncomputable section

namespace Risch.Analytic.A6r

open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Build
  Risch.Interval

/-! ## DI: the definite-integral statement framework -/

/-- **DI-G (real).** -/
theorem integral_eq_lattice {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℝ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℝ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) := by
  sorry

/-- **DI-GC (complex).** -/
theorem integral_eq_latticeC {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℂ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℂ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) :
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- **R-A (the continuous argument).** On a preconnected `J`, through any map `g` continuous on `J`, with no common
zero of `A ∘ g` and `B ∘ g` on `J`: `c − Σ arctan(P(g x))` is a continuous argument (A6b's D-θ) of
`A(g x) + i·B(g x)` on `J`, for some constant `c`. -/
theorem RiobooChain.contArg {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {J : Set ℝ}
    (hJc : IsPreconnected J) {g : ℝ → ℝ} (hg : ContinuousOn g J)
    (h0 : ∀ x ∈ J, A.eval (g x) ≠ 0 ∨ B.eval (g x) ≠ 0) :
    ∃ c : ℝ, ContArg J (fun x => ((A.eval (g x) : ℝ) : ℂ) + ((B.eval (g x) : ℝ) : ℂ) * Complex.I)
      (fun x => c - atanSum Ps (g x)) := by
  sorry

/-- **R-E (`LogToAtan` terminates; non-vacuity).** Every `(A, B)` with `B ≠ 0` has a chain. -/
theorem riobooChain_exists (A B : ℝ[X]) (hB : B ≠ 0) : ∃ Ps, RiobooChain A B Ps := by
  sorry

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
  sorry

end Risch.Analytic.A6r

/-! ## Tests (draft) -/

namespace Risch.Analytic.A6r.Tests

open Risch Risch.Analytic Risch.Analytic.A6r Risch.Build Risch.Interval
open Polynomial hiding X
local notation "Xp" => Polynomial.X

/-! Bronstein, Example 2.8.1 (pp. 63–64): `∫₁² (x⁴ − 3x² + 6)/(x⁶ − 5x⁴ + 5x² + 4) dx = arctan 5 + arctan 8 ≈ 2.81`,
with `A = x³ − 3x`, `B = x² − 2` and the chain of p. 64's table. -/

/-- The integrand. -/
def fB (x : ℝ) : ℝ := (x ^ 4 - 3 * x ^ 2 + 6) / (x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4)

def AB : ℝ[X] := Xp ^ 3 - C 3 * Xp
def BB : ℝ[X] := Xp ^ 2 - C 2
/-- `(x⁵ − 3x³ + x)/2`. -/
def P1 : ℝ[X] := C (1 / 2) * Xp ^ 5 - C (3 / 2) * Xp ^ 3 + C (1 / 2) * Xp

/-- p. 64's table: `(x³ − 3x, x² − 2) → (x²/2 − 1/2, x/2) → (2x, 2)`, `P = (x⁵ − 3x³ + x)/2, x³, x`. -/
theorem chainB : RiobooChain AB BB [P1, Xp ^ 3, Xp] := by
  refine RiobooChain.step (C := C (1 / 2) * Xp) (D := C (1 / 2) * Xp ^ 2 - C (1 / 2)) (G := 1) one_ne_zero
    (one_dvd _) (one_dvd _) ?_ ?_ ?_
  · refine Polynomial.funext fun x => ?_; simp [AB, BB]; ring
  · refine Polynomial.funext fun x => ?_; simp [AB, BB, P1]; ring
  · refine RiobooChain.step (C := C 2) (D := C 2 * Xp) (G := 1) one_ne_zero (one_dvd _) (one_dvd _) ?_ ?_ ?_
    · refine Polynomial.funext fun x => ?_; simp; ring
    · refine Polynomial.funext fun x => ?_; simp; ring
    · exact RiobooChain.div (by simp) (by refine Polynomial.funext fun x => ?_; simp)

/-- The integrand is `(B·A′ − A·B′)/(A² + B²)` for this pair. -/
theorem fB_eq (x : ℝ) : fB x = (BB.eval x * (derivative AB).eval x - AB.eval x * (derivative BB).eval x) /
    (AB.eval x ^ 2 + BB.eval x ^ 2) := by
  simp [fB, AB, BB]; ring_nf

/-- **Path test (R-D, DI-G's `λ = 0` case): Bronstein's (2.14).** -/
theorem bronstein_integral : ∫ x in (1 : ℝ)..2, fB x = Real.arctan 5 + Real.arctan 8 := by
  have hnz : ∀ x : ℝ, AB.eval x ≠ 0 ∨ BB.eval x ≠ 0 := fun x => by
    by_cases hB : BB.eval x = 0
    · left
      have hx2 : x ^ 2 = 2 := by simp [BB] at hB; linarith
      have hx0 : x ≠ 0 := by rintro rfl; norm_num at hx2
      simp only [AB, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      have : x ^ 3 - 3 * x = -x := by
        have : x ^ 3 = x * x ^ 2 := by ring
        rw [this, hx2]; ring
      rw [this]; exact neg_ne_zero.2 hx0
    · exact Or.inr hB
  have hden : ∀ x : ℝ, x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 ≠ 0 := fun x => by
    have h := hnz x
    simp only [AB, BB, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h
    have : x ^ 6 - 5 * x ^ 4 + 5 * x ^ 2 + 4 = (x ^ 3 - 3 * x) ^ 2 + (x ^ 2 - 2) ^ 2 := by ring
    rw [this]
    rcases h with h | h <;> positivity
  have hd : ∀ x : ℝ, HasDerivAt (atanSum [P1, Xp ^ 3, Xp]) (fB x) x := fun x => by
    rw [fB_eq]; exact chainB.hasDerivAt (hnz x)
  have hc : Continuous fB := by
    unfold fB; exact Continuous.div (by fun_prop) (by fun_prop) hden
  rw [Risch.Analytic.A6c.cross_integral isPreconnected_univ hc.continuousOn (fun x _ => hd x)
    (Set.mem_univ 1) (Set.mem_univ 2)]
  have h12 : Real.arctan 2 + Real.arctan (1 / 2) = Real.pi / 2 := by
    rw [one_div, Real.arctan_inv_of_pos (by norm_num)]; ring
  simp only [atanSum, P1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, eval_add, eval_sub,
    eval_mul, eval_pow, eval_C, eval_X]
  norm_num [Real.arctan_one, Real.arctan_neg]
  linarith

/-- **Control (Bronstein's (2.18), p. 61).** The classical `arctan((x³ − 3x)/(x² − 2))` read by the fundamental
theorem of calculus gives `π/4 − arctan 2 ≈ −0.32`, which is not the integral. -/
theorem naive_wrong : Real.pi / 4 - Real.arctan 2 ≠ ∫ x in (1 : ℝ)..2, fB x := by
  rw [bronstein_integral]
  have h2 : Real.pi / 4 < Real.arctan 2 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  have h5 : 0 < Real.arctan 5 := Real.arctan_pos.2 (by norm_num)
  have h8 : 0 < Real.arctan 8 := Real.arctan_pos.2 (by norm_num)
  linarith

/-! The run on Bronstein's integrand (an `Expr`); its root sum is `R = Z² + 1/4`, `S = (x³ − 3x) + 2Z·(x² − 2)` over
`ℚ(x)`, so `S(i/2) = A + iB`: the path test above is the run's. Pinned by `#guard` (stand-ins; the kernel run is
measured at the build). -/

def xp (n : ℤ) : Expr := .zpow .x n
def eB : Expr := .mul (.add (.add (xp 4) (.mul (.rat (-3)) (xp 2))) (.rat 6))
  (.inv (.add (.add (.add (xp 6) (.mul (.rat (-5)) (xp 4))) (.mul (.rat 5) (xp 2))) (.rat 4)))

#guard match integrateExpr eB with
  | .ran _ o _ (.integral c _) => decide (o.n = 0) && decide (c.v = 0) && c.logs.isEmpty &&
      match c.roots with
      | [rs] => decide (rs.R.natDegree = 2) && decide (rs.R.coeff 0 = 1 / 4) && decide (rs.R.coeff 1 = 0) &&
          decide (rs.R.coeff 2 = 1) && decide (rs.S.natDegree = 1) &&
          decide (rs.S.coeff 0 = Lvl.x o.n ^ 3 - 3 * Lvl.x o.n) && decide (rs.S.coeff 1 = 2 * Lvl.x o.n ^ 2 - 4)
      | _ => false
  | _ => false

end Risch.Analytic.A6r.Tests
