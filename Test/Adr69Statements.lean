import Risch.Analytic.Rioboo
import Risch.Analytic.FloorForm

/-!
# ADR 0069's signed-off statements (stage R1), machine-checked against the repository

The statements of ADR 0069 stage R1 (and, below, stage A6d-1b: D-FF `floorForm` and D-OS `oddSign` pinned by their bodies, A6d-1b-G/L/T/P copied, signed off 2026-12-15, §15) (signed off by the lead 2026-12-15, §9.2–§9.3), each copied in `∀`-form and proved
by the repository theorem of the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADR 0068's check). **Pins** of D-RC `RiobooChain` (its recursor's type, which fixes every constructor) and D-AS
`atanSum` (its body). Negative controls, and the check that the path tests' statements are in `Test/Adr69.lean`:
`scripts/test_adr69_statements.py`. Docstrings are not compared.
-/

open Lean Elab Command in
/-- Fail unless two constants have the same leading binders: count, kinds, and names (instance
binders' names excepted). -/
elab "#same_binders " a:ident b:ident : command => do
  let sig (id : Ident) : CommandElabM (List String) := do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let ci ← getConstInfo n
    let rec go (e : Expr) (acc : List String) : List String :=
      match e with
      | .forallE nm _ body bi =>
        let k := match bi with
          | .default => s!"({nm})" | .implicit => "{" ++ toString nm ++ "}"
          | .strictImplicit => s!"⦃{nm}⦄" | .instImplicit => "[inst]"
        go body (acc ++ [k])
      | _ => acc
    return go ci.type []
  let sa ← sig a
  let sb ← sig b
  unless sa == sb do
    throwError "binders differ:\n  {a}: {sa}\n  {b}: {sb}"

set_option linter.unusedVariables false

noncomputable section

namespace Adr69Check

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A6r Risch.Build Risch.Interval

-- D-RC: `RiobooChain` (the recursor's type fixes the constructors and their hypotheses)
example : type_of% @Risch.Analytic.A6r.RiobooChain.rec =
    ∀ {motive : (a a_1 : ℝ[X]) → (a_2 : List ℝ[X]) → Risch.Analytic.A6r.RiobooChain a a_1 a_2 → Prop},
      (∀ {A B P : ℝ[X]} (hB : B ≠ 0) (h : A = P * B), motive A B [P] (Risch.Analytic.A6r.RiobooChain.div hB h)) →
      (∀ {A B : ℝ[X]} {Ps : List ℝ[X]} (h : Risch.Analytic.A6r.RiobooChain (-B) A Ps),
        motive (-B) A Ps h → motive A B Ps (Risch.Analytic.A6r.RiobooChain.swap h)) →
      (∀ {A B C D G P : ℝ[X]} {Ps : List ℝ[X]} (hG : G ≠ 0) (hGA : G ∣ A) (hGB : G ∣ B) (hbez : B * D - A * C = G)
          (hP : A * D + B * C = P * G) (h : Risch.Analytic.A6r.RiobooChain D C Ps),
        motive D C Ps h → motive A B (P :: Ps) (Risch.Analytic.A6r.RiobooChain.step hG hGA hGB hbez hP h)) →
      ∀ {a a_1 : ℝ[X]} {a_2 : List ℝ[X]} (t : Risch.Analytic.A6r.RiobooChain a a_1 a_2), motive a a_1 a_2 t := rfl

-- D-RC's constructors
example : type_of% @Risch.Analytic.A6r.RiobooChain.div =
    ∀ {A B P : ℝ[X]}, B ≠ 0 → A = P * B → Risch.Analytic.A6r.RiobooChain A B [P] := rfl
example : type_of% @Risch.Analytic.A6r.RiobooChain.swap =
    ∀ {A B : ℝ[X]} {Ps : List ℝ[X]}, Risch.Analytic.A6r.RiobooChain (-B) A Ps →
      Risch.Analytic.A6r.RiobooChain A B Ps := rfl
example : type_of% @Risch.Analytic.A6r.RiobooChain.step =
    ∀ {A B C D G P : ℝ[X]} {Ps : List ℝ[X]}, G ≠ 0 → G ∣ A → G ∣ B → B * D - A * C = G → A * D + B * C = P * G →
      Risch.Analytic.A6r.RiobooChain D C Ps → Risch.Analytic.A6r.RiobooChain A B (P :: Ps) := rfl

-- D-AS: `atanSum`
example (Ps : List ℝ[X]) (x : ℝ) :
    Risch.Analytic.A6r.atanSum Ps x = (Ps.map fun P => Real.arctan (P.eval x)).sum := rfl

-- integral_eq_lattice
theorem integral_eq_lattice :
    ∀ {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℝ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℝ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z),
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) :=
  @_root_.Risch.Analytic.A6r.integral_eq_lattice
example : type_of% @integral_eq_lattice = type_of% @_root_.Risch.Analytic.A6r.integral_eq_lattice := rfl
#same_binders integral_eq_lattice _root_.Risch.Analytic.A6r.integral_eq_lattice

-- integral_eq_latticeC
theorem integral_eq_latticeC :
    ∀ {J Z : Set ℝ} (hJc : IsPreconnected J) {f F G : ℝ → ℂ}
    (hf : ContinuousOn f J) (hF : ∀ t ∈ J, HasDerivAt F (f t) t)
    (hloc : ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - G y = F t - G t)
    (Λ : AddSubgroup ℂ) (hΛ : ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - G t₂) - (F t₁ - G t₁) ∈ Λ)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z),
    (∃ l ∈ Λ, ∫ x in a..b, f x = G b - G a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ → ∫ x in a..b, f x = G b - G a) :=
  @_root_.Risch.Analytic.A6r.integral_eq_latticeC
example : type_of% @integral_eq_latticeC = type_of% @_root_.Risch.Analytic.A6r.integral_eq_latticeC := rfl
#same_binders integral_eq_latticeC _root_.Risch.Analytic.A6r.integral_eq_latticeC

-- realForm_integral_all
theorem realForm_integral_all :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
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
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z),
    (∃ l ∈ jumpLattice c, ∫ x in a..b, realValAt x e = realForm c V U S θ b - realForm c V U S θ a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ →
        ∫ x in a..b, realValAt x e = realForm c V U S θ b - realForm c V U S θ a) :=
  @_root_.Risch.Analytic.A6r.realForm_integral_all
example : type_of% @realForm_integral_all = type_of% @_root_.Risch.Analytic.A6r.realForm_integral_all := rfl
#same_binders realForm_integral_all _root_.Risch.Analytic.A6r.realForm_integral_all

open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
-- trig_integral_all
theorem trig_integral_all :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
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
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z),
    (∃ l ∈ jumpLattice c,
      ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a + l) ∧
      (Set.uIcc a b ∩ Z = ∅ →
        ∫ x in a..b, (cvalL L e x).re = realForm c V U S θ b - realForm c V U S θ a) :=
  @_root_.Risch.Analytic.A6r.trig_integral_all
open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
example : type_of% @trig_integral_all = type_of% @_root_.Risch.Analytic.A6r.trig_integral_all := rfl
#same_binders trig_integral_all _root_.Risch.Analytic.A6r.trig_integral_all

open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
-- algAnti_along_integral
theorem algAnti_along_integral :
    ∀ {inp : AlgInput} (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C J Y) (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (hℓ : ContLogAlg a Y J (exclAlg a Y J) ℓ) {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J \ exclAlg a Y J)
    (h₂ : t₂ ∈ J \ exclAlg a Y J),
    (∃ l ∈ algJumpLattice a,
      ∫ x in t₁..t₂, gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁ + l) ∧
      (Set.uIcc t₁ t₂ ∩ exclAlg a Y J = ∅ →
        ∫ x in t₁..t₂, gFn inp Y x = algAntiFn a Y ℓ t₂ - algAntiFn a Y ℓ t₁) :=
  @_root_.Risch.Analytic.A6r.algAnti_along_integral
open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
example : type_of% @algAnti_along_integral = type_of% @_root_.Risch.Analytic.A6r.algAnti_along_integral := rfl
#same_binders algAnti_along_integral _root_.Risch.Analytic.A6r.algAnti_along_integral

open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
-- algAnti_interval_integral
theorem algAnti_interval_integral :
    ∀ {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀)
    (ℓ : PQ × List (PQ × AElt) → ℂ → PQ × AElt → ℝ → ℂ)
    (hℓ : ContLogAlg a (branchFn T inp.C.n t₀ c) J (exclAlg a (branchFn T inp.C.n t₀ c) J) ℓ)
    {t₁ t₂ : ℝ} (h₁ : t₁ ∈ J \ exclAlg a (branchFn T inp.C.n t₀ c) J)
    (h₂ : t₂ ∈ J \ exclAlg a (branchFn T inp.C.n t₀ c) J),
    (∃ l ∈ algJumpLattice a, ∫ x in t₁..t₂, gFn inp (branchFn T inp.C.n t₀ c) x =
        algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₂ - algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₁ + l) ∧
      (Set.uIcc t₁ t₂ ∩ exclAlg a (branchFn T inp.C.n t₀ c) J = ∅ →
        ∫ x in t₁..t₂, gFn inp (branchFn T inp.C.n t₀ c) x =
          algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₂ - algAntiFn a (branchFn T inp.C.n t₀ c) ℓ t₁) :=
  @_root_.Risch.Analytic.A6r.algAnti_interval_integral
open Risch.Analytic.AC2 Risch.Analytic.A8 Risch.AlgC Risch.GC Risch.AlgC.M2 in
example : type_of% @algAnti_interval_integral = type_of% @_root_.Risch.Analytic.A6r.algAnti_interval_integral := rfl
#same_binders algAnti_interval_integral _root_.Risch.Analytic.A6r.algAnti_interval_integral

-- RiobooChain.hasDerivAt
theorem RiobooChain.hasDerivAt :
    ∀ {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {x : ℝ}
    (hx : A.eval x ≠ 0 ∨ B.eval x ≠ 0),
    HasDerivAt (atanSum Ps)
      ((B.eval x * (derivative A).eval x - A.eval x * (derivative B).eval x) / (A.eval x ^ 2 + B.eval x ^ 2)) x :=
  @_root_.Risch.Analytic.A6r.RiobooChain.hasDerivAt
example : type_of% @RiobooChain.hasDerivAt = type_of% @_root_.Risch.Analytic.A6r.RiobooChain.hasDerivAt := rfl
#same_binders RiobooChain.hasDerivAt _root_.Risch.Analytic.A6r.RiobooChain.hasDerivAt

-- RiobooChain.contArg
theorem RiobooChain.contArg :
    ∀ {A B : ℝ[X]} {Ps : List ℝ[X]} (hc : RiobooChain A B Ps) {J : Set ℝ}
    (hJc : IsPreconnected J) {g : ℝ → ℝ} (hg : ContinuousOn g J)
    (h0 : ∀ x ∈ J, A.eval (g x) ≠ 0 ∨ B.eval (g x) ≠ 0),
    ∃ c : ℝ, ContArg J (fun x => ((A.eval (g x) : ℝ) : ℂ) + ((B.eval (g x) : ℝ) : ℂ) * Complex.I)
      (fun x => c - atanSum Ps (g x)) :=
  @_root_.Risch.Analytic.A6r.RiobooChain.contArg
example : type_of% @RiobooChain.contArg = type_of% @_root_.Risch.Analytic.A6r.RiobooChain.contArg := rfl
#same_binders RiobooChain.contArg _root_.Risch.Analytic.A6r.RiobooChain.contArg

-- riobooChain_exists
theorem riobooChain_exists :
    ∀ (A B : ℝ[X]) (hB : B ≠ 0),
    ∃ Ps, RiobooChain A B Ps :=
  @_root_.Risch.Analytic.A6r.riobooChain_exists
example : type_of% @riobooChain_exists = type_of% @_root_.Risch.Analytic.A6r.riobooChain_exists := rfl
#same_binders riobooChain_exists _root_.Risch.Analytic.A6r.riobooChain_exists

-- realForm_rioboo_integral
theorem realForm_rioboo_integral :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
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
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) (hab : Set.uIcc a b ∩ Z = ∅),
    ∫ x in a..b, realValAt x e = realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) b -
      realForm c V U S (fun rs α x => -atanSum (Ps rs α) x) a :=
  @_root_.Risch.Analytic.A6r.realForm_rioboo_integral
example : type_of% @realForm_rioboo_integral = type_of% @_root_.Risch.Analytic.A6r.realForm_rioboo_integral := rfl
#same_binders realForm_rioboo_integral _root_.Risch.Analytic.A6r.realForm_rioboo_integral

-- D-FF: `floorForm` (A6d-1b, signed off 2026-12-15, §15)
example (H : ℝ → ℝ) (Lm P : ℝ) (q : ℚ) (x : ℝ) :
    Risch.Analytic.A6r.floorForm H Lm P q x =
      (if Real.cos (q * x / 2) = 0 then Lm else H (Real.tan (q * x / 2))) +
        P * ⌊(q * x + Real.pi) / (2 * Real.pi)⌋ := rfl

-- D-OS: `oddSign`
example (P : ℝ[X]) :
    Risch.Analytic.A6r.oddSign P = if Odd P.natDegree then (SignType.sign P.leadingCoeff : ℝ) else 0 := rfl

-- floorForm_hasDerivAt
theorem floorForm_hasDerivAt :
    ∀ {q : ℚ} (hq : 0 < q) {H h f : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) {Lm Lp : ℝ}
    (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)) (hf : Continuous f)
    (hpull : ∀ x, Real.cos (q * x / 2) ≠ 0 →
      f x = h (Real.tan (q * x / 2)) * (q / 2 * (1 + Real.tan (q * x / 2) ^ 2))),
      ∀ x, HasDerivAt (floorForm H Lm (Lp - Lm) q) (f x) x :=
  @_root_.Risch.Analytic.A6r.floorForm_hasDerivAt
example : type_of% @floorForm_hasDerivAt = type_of% @_root_.Risch.Analytic.A6r.floorForm_hasDerivAt := rfl
#same_binders floorForm_hasDerivAt _root_.Risch.Analytic.A6r.floorForm_hasDerivAt

-- tendsto_of_bound
theorem tendsto_of_bound :
    ∀ {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hc : Continuous h) {M : ℝ}
    (hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)),
   ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) :=
  @_root_.Risch.Analytic.A6r.tendsto_of_bound
example : type_of% @tendsto_of_bound = type_of% @_root_.Risch.Analytic.A6r.tendsto_of_bound := rfl
#same_binders tendsto_of_bound _root_.Risch.Analytic.A6r.tendsto_of_bound

-- trig_floor
open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_floor :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t)
    {H : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (realValAt t p.et) t),
      ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) ∧
        (∀ x : ℝ, HasDerivAt (floorForm H Lm (Lp - Lm) p.q) (cvalL L e x).re x) ∧
        (∀ a b : ℝ, ∫ x in a..b, (cvalL L e x).re =
          floorForm H Lm (Lp - Lm) p.q b - floorForm H Lm (Lp - Lm) p.q a) ∧
        ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm :=
  @_root_.Risch.Analytic.A6r.trig_floor
example : type_of% @trig_floor = type_of% @_root_.Risch.Analytic.A6r.trig_floor := rfl
#same_binders trig_floor _root_.Risch.Analytic.A6r.trig_floor

-- trig_period_rioboo
theorem trig_period_rioboo :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (ho : o.n = 0)
    (hcond : ∀ s : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt s)
    (hbound : ∃ M, ∀ t, |realValAt t e| ≤ M / (1 + t ^ 2))
    (φ : ∀ s : ℝ, s ∈ (Set.univ : Set ℝ) → (Lvl o.n →+* M (s : ℂ)))
    (hφ : ∀ s (hs : s ∈ Set.univ), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
    (htop : ∀ s (hs : s ∈ Set.univ), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
    (V : ℝ → ℂ) (U : Lvl o.n → ℝ → ℂ) (S : RootSumX o.n → ℂ → ℝ → ℂ)
    (hV : RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 c.v) V)
    (hU : ∀ cu ∈ c.logs, RealRep (Set.univ \ ∅) (fun s hs => φ s hs.1 cu.2) (U cu.2))
    (hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (Set.univ \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (S rs α))
    (hU0 : ∀ cu ∈ c.logs, ∀ s, U cu.2 s ≠ 0) (hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s, S rs α s ≠ 0)
    (A B : RootSumX o.n → ℂ → ℝ[X]) (Ps : RootSumX o.n → ℂ → List ℝ[X])
    (hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (Ps rs α) ∧
      ∀ s, S rs α s = (((A rs α).eval s : ℝ) : ℂ) + (((B rs α).eval s : ℝ) : ℂ) * Complex.I),
      ∃ Lm Lp, Tendsto (realForm c V U S (fun rs α x => -atanSum (Ps rs α) x)) atBot (𝓝 Lm) ∧
        Tendsto (realForm c V U S (fun rs α x => -atanSum (Ps rs α) x)) atTop (𝓝 Lp) ∧
        Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
          α.im * ((Ps rs α).map oddSign).sum).sum :=
  @_root_.Risch.Analytic.A6r.trig_period_rioboo
example : type_of% @trig_period_rioboo = type_of% @_root_.Risch.Analytic.A6r.trig_period_rioboo := rfl
#same_binders trig_period_rioboo _root_.Risch.Analytic.A6r.trig_period_rioboo

end Adr69Check
