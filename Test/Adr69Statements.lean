import Risch.Analytic.Rioboo
import Risch.Analytic.FloorForm
import Risch.Analytic.Improper
import Risch.Analytic.RiobooCheck
import Risch.Analytic.HypAlong
import Risch.Analytic.RiobooTrigQ
import Risch.Analytic.TrigRoutedX
import Risch.Analytic.RiobooHalfQ
import Risch.Analytic.RiobooCheckK
import Risch.Analytic.TrigCellQ
import Risch.Analytic.G0Cross
import Risch.Analytic.Tau
import Risch.Analytic.SqAlong

/-!
# ADR 0069's signed-off statements (stage R1), machine-checked against the repository

The statements of ADR 0069 stage R1 (and, below, stage A6d-1b: D-FF `floorForm` and D-OS `oddSign` pinned by their bodies, A6d-1b-G/L/T/P copied, signed off 2026-12-15, §15) (signed off by the lead 2026-12-15, §9.2–§9.3), each copied in `∀`-form and proved
by the repository theorem of the same name, with `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`
(as ADR 0068's check). **Pins** of D-RC `RiobooChain` (its recursor's type, which fixes every constructor) and D-AS
`atanSum` (its body). Negative controls, and the check that the path tests' statements are in `Test/Adr69.lean`:
`scripts/test_adr69_statements.py`. Docstrings are not compared.

**Stage R2** (namespace `Adr69CheckR2`; amendment §13; for the lead's sign-off with the checker's diff): the checker's
definitions pinned by their bodies (`checkChain`, `checkRoots`, `gEval`, `gpow`, `gmul`, `noRootOn`, `polyE`, `polyIn`,
`partA`, `partB`, the generator's `genElt`, `genExpr`, `checkGen`, and `checkSubdiv`, `nonzeroPolys`, `checkRootW`,
`checkRioboo`); copies of `checkChain_sound`, `checkRoots_sound`, `noRootOn_sound`, R-F′
`realForm_rioboo_integral_comp` and R2-I `integrateExpr_definite`.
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

-- ADR 0069 item 1 (improper integrals over ℝ, §17)
-- integral_of_bound
theorem integral_of_bound :
    ∀ {H h : ℝ → ℝ} (hH : ∀ t, HasDerivAt H (h t) t) (hc : Continuous h) {M : ℝ}
    (hb : ∀ t, |h t| ≤ M / (1 + t ^ 2)) {Lm Lp : ℝ} (hm : Tendsto H atBot (𝓝 Lm)) (hp : Tendsto H atTop (𝓝 Lp)),
      MeasureTheory.Integrable h ∧ ∫ t, h t = Lp - Lm :=
  @_root_.Risch.Analytic.A6r.integral_of_bound
example : type_of% @integral_of_bound = type_of% @_root_.Risch.Analytic.A6r.integral_of_bound := rfl
#same_binders integral_of_bound _root_.Risch.Analytic.A6r.integral_of_bound

-- integral_rioboo
theorem integral_rioboo :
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
      MeasureTheory.Integrable (fun t => realValAt t e) ∧
        ∫ t, realValAt t e = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
          α.im * ((Ps rs α).map oddSign).sum).sum :=
  @_root_.Risch.Analytic.A6r.integral_rioboo
example : type_of% @integral_rioboo = type_of% @_root_.Risch.Analytic.A6r.integral_rioboo := rfl
#same_binders integral_rioboo _root_.Risch.Analytic.A6r.integral_rioboo

-- trig_period_integral
open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_period_integral :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (hcond : ∀ t : ℝ, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt t),
      MeasureTheory.Integrable (fun t => realValAt t p.et) ∧
        ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = ∫ t, realValAt t p.et :=
  @_root_.Risch.Analytic.A6r.trig_period_integral
example : type_of% @trig_period_integral = type_of% @_root_.Risch.Analytic.A6r.trig_period_integral := rfl
#same_binders trig_period_integral _root_.Risch.Analytic.A6r.trig_period_integral

-- ADR 0069 stage A6e-1 (§18)
-- D-L, D-F, D-H: bodies (A6e-1, signed off 2026-12-15, §18.11)
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (J : Set ℝ) :
    exclLF V T J = {t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0} := rfl
open Risch.Analytic.A6e in
example (T : LTerms) (J Z : Set ℝ) (ℓ : ℕ → ℝ → ℂ) :
    ContLogLF T J Z ℓ = ∀ i < T.length, ContinuousOn (ℓ i) (J \ Z) ∧
      ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = (T.getD i (0, 0)).2 t := rfl
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (ℓ : ℕ → ℝ → ℂ) (t : ℝ) :
    antiLF V T ℓ t = V t + ∑ i ∈ Finset.range T.length, (T.getD i (0, 0)).1 * ℓ i t := rfl
open Risch.Analytic.A6e in
example (T : LTerms) : jumpLF T = AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1} := rfl
open Risch.Analytic.A6e in
example (a : Lvl 0) : lvlFn a = AC1.ratFnC (show Frac ℚ from a).1 := rfl
open Risch.Analytic.A6e in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) :
    lvlKFn σ a z = (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).eval₂ σ z /
      (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).eval₂ σ z := rfl
open Risch.Analytic.A6e in
example (rs : RootSumX 0) (α z : ℂ) :
    rootFn rs α z = ∑ k ∈ Finset.range ((CompPoly.CPolynomial.toPoly rs.S).natDegree + 1),
      lvlFn ((CompPoly.CPolynomial.toPoly rs.S).coeff k) z * α ^ k := rfl
open Risch.Analytic.A6e in
example {g : Lvl 0} (c : TowerIntegralCert Tower.base g) :
    baseTerms c = c.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), lvlFn cu.2)) ++
      c.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootFn rs α) := rfl
open Risch.Analytic.A6e in
example (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) :
    HypAlong P J Y = ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z := rfl
open Risch.Analytic.A6e in
example (inp : Risch.Hyp.HypInput) (Y : ℂ → ℂ) (z : ℂ) :
    hypSrcFn inp Y z = inp.src.eval z (Y z) (fun _ => 0) := rfl
open Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypV f Y z = lvlFn f.base.v z + lvlFn f.odd z * Y z ∧ hypTerms f = baseTerms f.base := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypBV f Y z = lvlFn f.base.v z + lvlFn f.w z * Y z ∧
    hypBTerms f Y = baseTerms f.base ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * Y z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypKV σ f Y z = lvlFn f.base.v z + lvlKFn σ f.w z * Y z ∧
    hypKTerms σ f Y = baseTerms f.base ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z),
       (-σ l.c, fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e in
example (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) :
    FormB J g V T = let Z := exclLF V T J
      ((∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
        ∀ ℓ, ContLogLF T J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T) := rfl

-- logForm_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem logForm_along :
    ∀ {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {g V : ℂ → ℂ} {T : LTerms}
    (hg : ∀ t ∈ J, AnalyticAt ℂ g t) (hV : ∀ t ∈ J, MeromorphicAt V t)
    (hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)
    (hid : ∀ t ∈ J, g =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum),
      let Z := exclLF V T J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
        ∀ ℓ, ContLogLF T J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=
  @_root_.Risch.Analytic.A6e.logForm_along
example : type_of% @logForm_along = type_of% @_root_.Risch.Analytic.A6e.logForm_along := rfl
#same_binders logForm_along _root_.Risch.Analytic.A6e.logForm_along

-- contLogLF_exists
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem contLogLF_exists :
    ∀ {J : Set ℝ} (hJo : IsOpen J) (V : ℂ → ℂ) (T : LTerms),
      ∃ ℓ, ContLogLF T J (exclLF V T J) ℓ :=
  @_root_.Risch.Analytic.A6e.contLogLF_exists
example : type_of% @contLogLF_exists = type_of% @_root_.Risch.Analytic.A6e.contLogLF_exists := rfl
#same_binders contLogLF_exists _root_.Risch.Analytic.A6e.contLogLF_exists

-- hyp_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypV f Y) (hypTerms f) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
              jumpLF (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along
example : type_of% @hyp_along = type_of% @_root_.Risch.Analytic.A6e.hyp_along := rfl
#same_binders hyp_along _root_.Risch.Analytic.A6e.hyp_along

-- hypB_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
              (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along
example : type_of% @hypB_along = type_of% @_root_.Risch.Analytic.A6e.hypB_along := rfl
#same_binders hypB_along _root_.Risch.Analytic.A6e.hypB_along

-- hypK_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput) {f : HypKFull (QF d) inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
              (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along
example : type_of% @hypK_along = type_of% @_root_.Risch.Analytic.A6e.hypK_along := rfl
#same_binders hypK_along _root_.Risch.Analytic.A6e.hypK_along

-- hyp_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along6
example : type_of% @hyp_along6 = type_of% @_root_.Risch.Analytic.A6e.hyp_along6 := rfl
#same_binders hyp_along6 _root_.Risch.Analytic.A6e.hyp_along6

-- hypB_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along6
example : type_of% @hypB_along6 = type_of% @_root_.Risch.Analytic.A6e.hypB_along6 := rfl
#same_binders hypB_along6 _root_.Risch.Analytic.A6e.hypB_along6

-- hypK_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along6
example : type_of% @hypK_along6 = type_of% @_root_.Risch.Analytic.A6e.hypK_along6 := rfl
#same_binders hypK_along6 _root_.Risch.Analytic.A6e.hypK_along6

-- hyp_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypV f Y) (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along6_base
example : type_of% @hyp_along6_base = type_of% @_root_.Risch.Analytic.A6e.hyp_along6_base := rfl
#same_binders hyp_along6_base _root_.Risch.Analytic.A6e.hyp_along6_base

-- hypB_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along6_base
example : type_of% @hypB_along6_base = type_of% @_root_.Risch.Analytic.A6e.hypB_along6_base := rfl
#same_binders hypB_along6_base _root_.Risch.Analytic.A6e.hypB_along6_base

-- hypK_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along6_base
example : type_of% @hypK_along6_base = type_of% @_root_.Risch.Analytic.A6e.hypK_along6_base := rfl
#same_binders hypK_along6_base _root_.Risch.Analytic.A6e.hypK_along6_base

-- hyp_bridge_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_bridge_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealization (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hyp_bridge_evX
example : type_of% @hyp_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.hyp_bridge_evX := rfl
#same_binders hyp_bridge_evX _root_.Risch.Analytic.A6e.hyp_bridge_evX

-- hyp_bridge_norm_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_bridge_norm_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hyp_bridge_norm_evX
example : type_of% @hyp_bridge_norm_evX = type_of% @_root_.Risch.Analytic.A6e.hyp_bridge_norm_evX := rfl
#same_binders hyp_bridge_norm_evX _root_.Risch.Analytic.A6e.hyp_bridge_norm_evX

-- hypK_bridge_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_bridge_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hypK_bridge_evX
example : type_of% @hypK_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.hypK_bridge_evX := rfl
#same_binders hypK_bridge_evX _root_.Risch.Analytic.A6e.hypK_bridge_evX

-- hypK_bridge_norm_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_bridge_norm_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hypK_bridge_norm_evX
example : type_of% @hypK_bridge_norm_evX = type_of% @_root_.Risch.Analytic.A6e.hypK_bridge_norm_evX := rfl
#same_binders hypK_bridge_norm_evX _root_.Risch.Analytic.A6e.hypK_bridge_norm_evX

-- hyp_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_hnz :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f),
      ∀ cu ∈ hypTerms f, ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hyp_hnz
example : type_of% @hyp_hnz = type_of% @_root_.Risch.Analytic.A6e.hyp_hnz := rfl
#same_binders hyp_hnz _root_.Risch.Analytic.A6e.hyp_hnz

-- hypB_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_hnz :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {Y : ℂ → ℂ} {z : ℂ}
    (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w),
      ∀ cu ∈ hypBTerms f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hypB_hnz
example : type_of% @hypB_hnz = type_of% @_root_.Risch.Analytic.A6e.hypB_hnz := rfl
#same_binders hypB_hnz _root_.Risch.Analytic.A6e.hypB_hnz

-- hypK_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_hnz :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {Y : ℂ → ℂ} {z : ℂ} (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w),
      ∀ cu ∈ hypKTerms σ f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hypK_hnz
example : type_of% @hypK_hnz = type_of% @_root_.Risch.Analytic.A6e.hypK_hnz := rfl
#same_binders hypK_hnz _root_.Risch.Analytic.A6e.hypK_hnz

-- hyp_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along' :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypV f Y) (hypTerms f) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
              jumpLF (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along'
example : type_of% @hyp_along' = type_of% @_root_.Risch.Analytic.A6e.hyp_along' := rfl
#same_binders hyp_along' _root_.Risch.Analytic.A6e.hyp_along'

-- hypB_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along' :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
              (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along'
example : type_of% @hypB_along' = type_of% @_root_.Risch.Analytic.A6e.hypB_along' := rfl
#same_binders hypB_along' _root_.Risch.Analytic.A6e.hypB_along'

-- hypK_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along' :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
              (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along'
example : type_of% @hypK_along' = type_of% @_root_.Risch.Analytic.A6e.hypK_along' := rfl
#same_binders hypK_along' _root_.Risch.Analytic.A6e.hypK_along'

-- ADR 0069 stage A6e-1: A6e-E′ and A6e-RE (§19.3, §19.5)
-- A6e-E′/A6e-RE's conclusions (ADR 0069 §19.3, signed off §19.5)
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) :
    EAlong inp e J = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
      hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) :
    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (VT Y).1 (VT Y).2 := rfl

-- hyp_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hyp_e_along
example : type_of% @hyp_e_along = type_of% @_root_.Risch.Analytic.A6e.hyp_e_along := rfl
#same_binders hyp_e_along _root_.Risch.Analytic.A6e.hyp_e_along

-- hypB_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypB_e_along
example : type_of% @hypB_e_along = type_of% @_root_.Risch.Analytic.A6e.hypB_e_along := rfl
#same_binders hypB_e_along _root_.Risch.Analytic.A6e.hypB_e_along

-- hypK_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypK_e_along
example : type_of% @hypK_e_along = type_of% @_root_.Risch.Analytic.A6e.hypK_e_along := rfl
#same_binders hypK_e_along _root_.Risch.Analytic.A6e.hypK_e_along

-- hyp_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hyp_e_along_base
example : type_of% @hyp_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_along_base := rfl
#same_binders hyp_e_along_base _root_.Risch.Analytic.A6e.hyp_e_along_base

-- hypB_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypB_e_along_base
example : type_of% @hypB_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_along_base := rfl
#same_binders hypB_e_along_base _root_.Risch.Analytic.A6e.hypB_e_along_base

-- hypK_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypK_e_along_base
example : type_of% @hypK_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_along_base := rfl
#same_binders hypK_e_along_base _root_.Risch.Analytic.A6e.hypK_e_along_base

-- hyp_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formB
example : type_of% @hyp_e_formB = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formB := rfl
#same_binders hyp_e_formB _root_.Risch.Analytic.A6e.hyp_e_formB

-- hypB_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formB
example : type_of% @hypB_e_formB = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formB := rfl
#same_binders hypB_e_formB _root_.Risch.Analytic.A6e.hypB_e_formB

-- hypK_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formB
example : type_of% @hypK_e_formB = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formB := rfl
#same_binders hypK_e_formB _root_.Risch.Analytic.A6e.hypK_e_formB

-- hyp_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formB_base
example : type_of% @hyp_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formB_base := rfl
#same_binders hyp_e_formB_base _root_.Risch.Analytic.A6e.hyp_e_formB_base

-- hypB_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formB_base
example : type_of% @hypB_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formB_base := rfl
#same_binders hypB_e_formB_base _root_.Risch.Analytic.A6e.hypB_e_formB_base

-- hypK_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formB_base
example : type_of% @hypK_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formB_base := rfl
#same_binders hypK_e_formB_base _root_.Risch.Analytic.A6e.hypK_e_formB_base

-- ADR 0069 stage A6d-2 (§22.4–§22.5, signed off 2026-12-16; amended with `hbr`, §22.11)
-- radDeg, D-HXA, D-FX0, D-FX: bodies (A6d-2, signed off 2026-12-16, §22.5)
open Risch.Analytic.A6d2 in
example (P : Lvl 0) : radDeg P = (CompPoly.CPolynomial.toPoly (show Frac ℚ from P).1.num).natDegree := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (P : Lvl 0) (I : Set ℝ) (W : ℂ → ℂ) :
    HypAlongX q P I W = ∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl
open Risch.Analytic.A6d2 in
example (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) (z : ℂ) :
    yX q P W z = W z / Complex.cos (q * z / 2) ^ (radDeg P / 2) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (T : LTerms) : termsX q T = T.map fun cu => (cu.1, cu.2 ∘ tauq q) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.odd (tauq q z) * yX q inp.P W z ∧
      hypTermsX f q = termsX q (hypTerms f) := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypBVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.w (tauq q z) * yX q inp.P W z ∧
    hypBTermsX f q W = termsX q (baseTerms f.base) ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) + lvlFn l.b (tauq q z) * yX q inp.P W z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) - lvlFn l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypKVX σ f q W z = lvlFn f.base.v (tauq q z) + lvlKFn σ f.w (tauq q z) * yX q inp.P W z ∧
    hypKTermsX σ f q W = termsX q (baseTerms f.base) ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a (tauq q z) + lvlKFn σ l.b (tauq q z) * yX q inp.P W z),
       (-σ l.c, fun z => lvlKFn σ l.a (tauq q z) - lvlKFn σ l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩

-- trig_pullback_gen
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_pullback_gen :
    ∀ (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {x : ℝ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      cvalL L e =ᶠ[𝓝 (x : ℂ)] fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z :=
  @_root_.Risch.Analytic.A6d2.trig_pullback_gen
example : type_of% @trig_pullback_gen = type_of% @_root_.Risch.Analytic.A6d2.trig_pullback_gen := rfl
#same_binders trig_pullback_gen _root_.Risch.Analytic.A6d2.trig_pullback_gen

-- trig_hyp_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formB
example : type_of% @trig_hyp_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formB := rfl
#same_binders trig_hyp_formB _root_.Risch.Analytic.A6d2.trig_hyp_formB

-- trig_hypB_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r) {f : HypBFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formB
example : type_of% @trig_hypB_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formB := rfl
#same_binders trig_hypB_formB _root_.Risch.Analytic.A6d2.trig_hypB_formB

-- trig_hypK_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formB
example : type_of% @trig_hypK_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formB := rfl
#same_binders trig_hypK_formB _root_.Risch.Analytic.A6d2.trig_hypK_formB

-- trig_hyp_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r))) {f : HypFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formB_base
example : type_of% @trig_hyp_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formB_base := rfl
#same_binders trig_hyp_formB_base _root_.Risch.Analytic.A6d2.trig_hyp_formB_base

-- trig_hypB_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r)) {f : HypBFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formB_base
example : type_of% @trig_hypB_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formB_base := rfl
#same_binders trig_hypB_formB_base _root_.Risch.Analytic.A6d2.trig_hypB_formB_base

-- trig_hypK_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r)) {f : HypKFull (QF o.d) (pE.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formB_base
example : type_of% @trig_hypK_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formB_base := rfl
#same_binders trig_hypK_formB_base _root_.Risch.Analytic.A6d2.trig_hypK_formB_base

-- trig_hyp_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypVX f p.q W) (hypTermsX f p.q) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formBX
example : type_of% @trig_hyp_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formBX := rfl
#same_binders trig_hyp_formBX _root_.Risch.Analytic.A6d2.trig_hyp_formBX

-- trig_hypB_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r) {f : HypBFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypBVX f p.q W) (hypBTermsX f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formBX
example : type_of% @trig_hypB_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formBX := rfl
#same_binders trig_hypB_formBX _root_.Risch.Analytic.A6d2.trig_hypB_formBX

-- trig_hypK_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formBX
example : type_of% @trig_hypK_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formBX := rfl
#same_binders trig_hypK_formBX _root_.Risch.Analytic.A6d2.trig_hypK_formBX

-- trig_hyp_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r))) {f : HypFull (pE.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypVX f p.q W) (hypTermsX f p.q) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formBX_base
example : type_of% @trig_hyp_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formBX_base := rfl
#same_binders trig_hyp_formBX_base _root_.Risch.Analytic.A6d2.trig_hyp_formBX_base

-- trig_hypB_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r)) {f : HypBFull (pE.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypBVX f p.q W) (hypBTermsX f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formBX_base
example : type_of% @trig_hypB_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formBX_base := rfl
#same_binders trig_hypB_formBX_base _root_.Risch.Analytic.A6d2.trig_hypB_formBX_base

-- trig_hypK_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r)) {f : HypKFull (QF o.d) (pE.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formBX_base
example : type_of% @trig_hypK_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formBX_base := rfl
#same_binders trig_hypK_formBX_base _root_.Risch.Analytic.A6d2.trig_hypK_formBX_base

-- ADR 0069 stage R2-H (§23.2, signed off §23.7)
-- R2-H's checkers: bodies (ADR 0069 §23.2, signed off §23.7)
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) : shiftP p b up = CompPoly.CPolynomial.eval₂Hom CompPoly.CPolynomial.CHom
    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p := rfl
open Risch.Analytic.A6r in
example (l : List (ℚ × Poly ℚ)) : wsos l = (l.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : PosWH) : checkPosH p b up w =
    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&
    decide (shiftP p b up = CompPoly.CPolynomial.X ^ w.m *
      (CompPoly.CPolynomial.C w.w0.c + wsos w.w0.sq + CompPoly.CPolynomial.X * wsos w.w1))) := rfl
open Risch.Analytic.A6r in
example (b : ℚ) (up : Bool) : halfLine b up = if up then Set.Ioi (b : ℝ) else Set.Iio (b : ℝ) := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : NzWH) :
    checkNzH p b up w = checkPosH (if w.neg then -p else p) b up w.w := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.logArg a) b up w =
    match polyOf a with | some p => !w.neg && checkPosH p b up w.w | none => false := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.nonzero a) b up w =
    match polyOf a with | some p => checkNzH p b up w | none => false := rfl
open Risch.Analytic.A6r in
example (cert : RiobooCertQH) : cert.toQ = ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩ := rfl
open Risch.Analytic.A6r Risch.Build in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQH) :
    checkRiobooQH e c cert =
    (decide (c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2) &&
    c.logs.length == cert.logs.length &&
    (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2)) &&
    c.roots.length == cert.rootW.length &&
    (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (Lvl.x n) p.1 p.2) &&
    (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).length == cert.nzW.length &&
    ((nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
    e.conditions.length == cert.condW.length &&
    (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)) := rfl

-- evalR_shiftP
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem evalR_shiftP :
    ∀ (p : Poly ℚ) (b : ℚ) (up : Bool) (s : ℝ),
      evalR (shiftP p b up) s = evalR p (b + if up then s else -s) :=
  @_root_.Risch.Analytic.A6r.evalR_shiftP
example : type_of% @evalR_shiftP = type_of% @_root_.Risch.Analytic.A6r.evalR_shiftP := rfl
#same_binders evalR_shiftP _root_.Risch.Analytic.A6r.evalR_shiftP

-- checkPosH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkPosH_sound :
    ∀ {p : Poly ℚ} {b : ℚ} {up : Bool} {w : PosWH} (h : checkPosH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   0 < evalR p t :=
  @_root_.Risch.Analytic.A6r.checkPosH_sound
example : type_of% @checkPosH_sound = type_of% @_root_.Risch.Analytic.A6r.checkPosH_sound := rfl
#same_binders checkPosH_sound _root_.Risch.Analytic.A6r.checkPosH_sound

-- checkNzH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkNzH_sound :
    ∀ {p : Poly ℚ} {b : ℚ} {up : Bool} {w : NzWH} (h : checkNzH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   evalR p t ≠ 0 :=
  @_root_.Risch.Analytic.A6r.checkNzH_sound
example : type_of% @checkNzH_sound = type_of% @_root_.Risch.Analytic.A6r.checkNzH_sound := rfl
#same_binders checkNzH_sound _root_.Risch.Analytic.A6r.checkNzH_sound

-- checkCondH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkCondH_sound :
    ∀ {cd : Expr.Cond} {b : ℚ} {up : Bool} {w : NzWH} (h : checkCondH cd b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   cd.RealHoldsAt t :=
  @_root_.Risch.Analytic.A6r.checkCondH_sound
example : type_of% @checkCondH_sound = type_of% @_root_.Risch.Analytic.A6r.checkCondH_sound := rfl
#same_binders checkCondH_sound _root_.Risch.Analytic.A6r.checkCondH_sound

-- integrateExpr_halfQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_halfQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQH)
    (hk : checkRiobooQH e c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      let J := halfLine cert.b cert.up
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_halfQ
example : type_of% @integrateExpr_halfQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_halfQ := rfl
#same_binders integrateExpr_halfQ _root_.Risch.Analytic.A6r.integrateExpr_halfQ

-- ADR 0069 stage R2-K (§23.3, signed off §23.7)
-- R2-K's checkers: bodies (ADR 0069 §23.3, signed off §23.7)
open Risch.Analytic.A6r in
example (d : ℚ) (u : KE) : kpow d u 0 = ((1, 0), (0, 0)) := rfl
open Risch.Analytic.A6r in
example (d : ℚ) (u : KE) (k : ℕ) : kpow d u (k + 1) = kmul d (kpow d u k) u := rfl
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u v : ℚ × ℚ) :
    smul d u v =
    (
      (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u v : KE) :
    kmul d u v =
    (
      (smul d u.1 v.1 - smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (R : Poly ℚ) (u : KE) :
    kEval d R u =
    (
      ((List.range (R.natDegree + 1)).map fun k => (R.coeff k • (kpow d u k).1, R.coeff k • (kpow d u k).2)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) :
    nonSq d =
    (
      decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u : ℚ × ℚ) :
    toS d u =
    (
      u.1 + u.2 * Real.sqrt d) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u : KE) :
    toCK d u =
    (
      (toS d u.1 : ℂ) + (toS d u.2 : ℂ) * Complex.I) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (R : Poly ℚ) (rts : List KE) :
    checkRootsK d R rts =
    (
      nonSq d && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (qs : List (Poly ℚ)) (r : KE) :
    partAK d qs r =
    (
      ((List.range qs.length).map fun k =>
        (CompPoly.CPolynomial.C (kpow d r k).1.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).1.2 * qs.getD k 0)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (qs : List (Poly ℚ)) (r : KE) :
    partBK d qs r =
    (
      ((List.range qs.length).map fun k =>
        (CompPoly.CPolynomial.C (kpow d r k).2.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).2.2 * qs.getD k 0)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example {n : ℕ} (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWK) :
    checkRootWK d θ rs w =
    (
      w.qs.length == rs.S.natDegree + 1 &&
        (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
        checkRootsK d rs.R w.roots && w.chains.length == w.roots.length &&
        (w.roots.zip w.chains).all fun rc => rc.1.2 == (0, 0) ||
          (checkChainQ d (partAK d w.qs rc.1) (partBK d w.qs rc.1) rc.2).isSome) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWK) :
    nonzeroPolysK d v logs rootW =
    (
      [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
        rootW.flatMap fun w => w.roots.map fun r =>
          if r.2 = (0, 0) then qnorm d (partAK d w.qs r)
          else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertK) :
    RiobooCertK.vq cert =
    (
      ⟨cert.d, cert.gen, cert.v, cert.logs, [], cert.l, cert.u, cert.pts, cert.prec⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n}
    (c : TowerIntegralCert T f) (cert : RiobooCertK) (a b : ℚ) :
    checkRiobooK e vals c cert a b =
    (
      let θ := genElt vals cert.gen
      let s := genExpr e vals cert.gen
      checkGen e vals cert.gen &&
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
      checkSubdiv cert.pts cert.l cert.u &&
      (pairs cert.pts).all (fun p =>
        let I := Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)
        (nonzeroPolysK cert.d cert.v cert.logs cert.rootW).all (fun q => noRootOn cert.prec q s p.1 p.2) &&
        e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd) &&
        s.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertKL) :
    RiobooCertKL.toK cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKL) :
    checkRiobooKL e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
      e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertKH) :
    RiobooCertKH.toK cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKH) :
    checkRiobooKH e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
      e.conditions.length == cert.condW.length &&
      (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)) := rfl

-- toCK_injective
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem toCK_injective :
    ∀ {d : ℚ} (h : nonSq d = true),
   Function.Injective (toCK d) :=
  @_root_.Risch.Analytic.A6r.toCK_injective
example : type_of% @toCK_injective = type_of% @_root_.Risch.Analytic.A6r.toCK_injective := rfl
#same_binders toCK_injective _root_.Risch.Analytic.A6r.toCK_injective

-- checkRootsK_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkRootsK_sound :
    ∀ {n : ℕ} (rs : RootSumX n) {d : ℚ} {rts : List KE}
    (h : checkRootsK d rs.R rts = true),
   nonSq d = true ∧ rootsC rs = (rts.map (toCK d)).toFinset :=
  @_root_.Risch.Analytic.A6r.checkRootsK_sound
example : type_of% @checkRootsK_sound = type_of% @_root_.Risch.Analytic.A6r.checkRootsK_sound := rfl
#same_binders checkRootsK_sound _root_.Risch.Analytic.A6r.checkRootsK_sound

-- svalK_ne_zero
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem svalK_ne_zero :
    ∀ {d : ℚ} (hd : 0 ≤ d) {qs : List (Poly ℚ)} {r : KE} {x : ℝ}
    (h : evalR (if r.2 = (0, 0) then qnorm d (partAK d qs r)
      else qnorm d (qmul d (partAK d qs r) (partAK d qs r) + qmul d (partBK d qs r) (partBK d qs r))) x ≠ 0),
      (((toRd d (partAK d qs r)).eval x : ℝ) : ℂ) + (((toRd d (partBK d qs r)).eval x : ℝ) : ℂ) * Complex.I ≠ 0 :=
  @_root_.Risch.Analytic.A6r.svalK_ne_zero
example : type_of% @svalK_ne_zero = type_of% @_root_.Risch.Analytic.A6r.svalK_ne_zero := rfl
#same_binders svalK_ne_zero _root_.Risch.Analytic.A6r.svalK_ne_zero

-- integrateExpr_definiteK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_definiteK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertK) (a b : ℚ)
    (hk : checkRiobooK e o.vals c cert a b = true),
      ∫ x in (a : ℝ)..b, realValAt x e =
        realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
            (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) b -
          realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
            (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) a :=
  @_root_.Risch.Analytic.A6r.integrateExpr_definiteK
example : type_of% @integrateExpr_definiteK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_definiteK := rfl
#same_binders integrateExpr_definiteK _root_.Risch.Analytic.A6r.integrateExpr_definiteK

-- integrateExpr_lineK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_lineK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKL)
    (hk : checkRiobooKL e c cert = true),
      let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
        (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
      (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ (∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a) ∧
        ∀ t : ℝ, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_lineK
example : type_of% @integrateExpr_lineK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_lineK := rfl
#same_binders integrateExpr_lineK _root_.Risch.Analytic.A6r.integrateExpr_lineK

-- integrateExpr_halfK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_halfK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKH)
    (hk : checkRiobooKH e c cert = true),
      let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
        (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
      let J := halfLine cert.b cert.up
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_halfK
example : type_of% @integrateExpr_halfK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_halfK := rfl
#same_binders integrateExpr_halfK _root_.Risch.Analytic.A6r.integrateExpr_halfK

-- ADR 0069 §25 (U4: R2-B, T-I, T-X; signed off §25.8)
-- U4's checkers: bodies (ADR 0069 §25, signed off §25.8)
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) :
    moebP p b1 b2 =
    (
      ((List.range (p.natDegree + 1)).map fun k => CompPoly.CPolynomial.C (p.coeff k) *
        (CompPoly.CPolynomial.C b1 + CompPoly.CPolynomial.C b2 * CompPoly.CPolynomial.X) ^ k *
        (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ (p.natDegree - k)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) (w : PosWH) :
    checkPosB p b1 b2 w =
    (
      decide (b1 < b2) && checkPosH (moebP p b1 b2) 0 true w) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) (w : NzWH) :
    checkNzB p b1 b2 w =
    (
      checkPosB (if w.neg then -p else p) b1 b2 w.w) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertQB) :
    RiobooCertQB.toQ cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQB) :
    checkRiobooQB e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzB p.1 cert.b1 cert.b2 p.2) &&
      e.conditions.length == cert.condW.length &&
      (e.conditions.zip cert.condW).all (fun p => checkCondB p.1 cert.b1 cert.b2 p.2)) := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.logArg a) b1 b2 w =
    match polyOf a with | some p => !w.neg && checkPosB p b1 b2 w.w | none => false := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.nonzero a) b1 b2 w =
    match polyOf a with | some p => checkNzB p b1 b2 w | none => false := rfl

-- evalR_moebP
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem evalR_moebP :
    ∀ (p : Poly ℚ) (b1 b2 : ℚ) {u : ℝ} (hu : 1 + u ≠ 0),
      evalR (moebP p b1 b2) u = (1 + u) ^ p.natDegree * evalR p ((b1 + b2 * u) / (1 + u)) :=
  @_root_.Risch.Analytic.A6r.evalR_moebP
example : type_of% @evalR_moebP = type_of% @_root_.Risch.Analytic.A6r.evalR_moebP := rfl
#same_binders evalR_moebP _root_.Risch.Analytic.A6r.evalR_moebP

-- checkPosB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkPosB_sound :
    ∀ {p : Poly ℚ} {b1 b2 : ℚ} {w : PosWH} (h : checkPosB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2),
   0 < evalR p s :=
  @_root_.Risch.Analytic.A6r.checkPosB_sound
example : type_of% @checkPosB_sound = type_of% @_root_.Risch.Analytic.A6r.checkPosB_sound := rfl
#same_binders checkPosB_sound _root_.Risch.Analytic.A6r.checkPosB_sound

-- checkNzB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkNzB_sound :
    ∀ {p : Poly ℚ} {b1 b2 : ℚ} {w : NzWH} (h : checkNzB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2),
   evalR p s ≠ 0 :=
  @_root_.Risch.Analytic.A6r.checkNzB_sound
example : type_of% @checkNzB_sound = type_of% @_root_.Risch.Analytic.A6r.checkNzB_sound := rfl
#same_binders checkNzB_sound _root_.Risch.Analytic.A6r.checkNzB_sound

-- checkCondB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkCondB_sound :
    ∀ {cd : Expr.Cond} {b1 b2 : ℚ} {w : NzWH} (h : checkCondB cd b1 b2 w = true) {t : ℝ}
    (ht : t ∈ Set.Ioo (b1 : ℝ) b2),
   cd.RealHoldsAt t :=
  @_root_.Risch.Analytic.A6r.checkCondB_sound
example : type_of% @checkCondB_sound = type_of% @_root_.Risch.Analytic.A6r.checkCondB_sound := rfl
#same_binders checkCondB_sound _root_.Risch.Analytic.A6r.checkCondB_sound

-- integrateExpr_boundedQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_boundedQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQB)
    (hk : checkRiobooQB e c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      let J := Set.Ioo (cert.b1 : ℝ) cert.b2
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_boundedQ
example : type_of% @integrateExpr_boundedQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_boundedQ := rfl
#same_binders integrateExpr_boundedQ _root_.Risch.Analytic.A6r.integrateExpr_boundedQ
-- trig_cell_lineQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_lineQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQL) (hkc : checkRiobooQL p.et c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_lineQ
example : type_of% @trig_cell_lineQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_lineQ := rfl
#same_binders trig_cell_lineQ _root_.Risch.Analytic.A6r.trig_cell_lineQ

-- trig_cell_halfQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_halfQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQH) (hkc : checkRiobooQH p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ halfLine cert.b cert.up),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_halfQ
example : type_of% @trig_cell_halfQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_halfQ := rfl
#same_binders trig_cell_halfQ _root_.Risch.Analytic.A6r.trig_cell_halfQ

-- trig_cell_boundedQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_boundedQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQB) (hkc : checkRiobooQB p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ Set.Ioo (cert.b1 : ℝ) cert.b2),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_boundedQ
example : type_of% @trig_cell_boundedQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_boundedQ := rfl
#same_binders trig_cell_boundedQ _root_.Risch.Analytic.A6r.trig_cell_boundedQ

-- trig_chart_cross
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_chart_cross :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {x₁ x₀ x₂ : ℝ}
    (h₁ : x₁ < x₀) (h₂ : x₀ < x₂) (hx₀ : Real.cos (p.q * x₀ / 2) = 0)
    (hcos : ∀ x ∈ Set.Ioo x₁ x₂, x ≠ x₀ → Real.cos (p.q * x / 2) ≠ 0)
    (hk : ∀ x ∈ Set.Ioo x₁ x₂, KHypsK e x L (D x))
    (cp cm : RiobooCertQH) (hkp : checkRiobooQH p.et c cp = true) (hkm : checkRiobooQH p.et c cm = true)
    (hup : cp.up = true) (hdn : cm.up = false)
    (hJp : ∀ x ∈ Set.Ioo x₁ x₀, Real.tan (p.q * x / 2) ∈ halfLine cp.b cp.up)
    (hJm : ∀ x ∈ Set.Ioo x₀ x₂, Real.tan (p.q * x / 2) ∈ halfLine cm.b cm.up),
      let Hp := realForm c (vFnQ cp.toQ id) (uFnQ c cp.toQ id) (sFnQ c cp.toQ id)
        (fun rs α x => -atanSum (psOfQ c cp.toQ rs α) x)
      let Hm := realForm c (vFnQ cm.toQ id) (uFnQ c cm.toQ id) (sFnQ c cm.toQ id)
        (fun rs α x => -atanSum (psOfQ c cm.toQ rs α) x)
      ∃ Lp Lm, Tendsto Hp atTop (𝓝 Lp) ∧ Tendsto Hm atBot (𝓝 Lm) ∧
        let F := fun x => if x < x₀ then Hp (Real.tan (p.q * x / 2)) - Lp
          else if x = x₀ then 0 else Hm (Real.tan (p.q * x / 2)) - Lm
        (∀ x ∈ Set.Ioo x₁ x₂, HasDerivAt F (cvalL L e x).re x) ∧
          ∀ a ∈ Set.Ioo x₁ x₂, ∀ b ∈ Set.Ioo x₁ x₂, ∫ x in a..b, (cvalL L e x).re = F b - F a :=
  @_root_.Risch.Analytic.A6r.trig_chart_cross
example : type_of% @trig_chart_cross = type_of% @_root_.Risch.Analytic.A6r.trig_chart_cross := rfl
#same_binders trig_chart_cross _root_.Risch.Analytic.A6r.trig_chart_cross
-- ADR 0069 §24 (A6e-2: the G0 route's interval meaning; signed off §25.8)
-- g0_family_exists
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem g0_family_exists :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)),
      ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
      ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
        (∀ a, CohF J fun x hx => φ x hx a) ∧
        ∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx) :=
  @_root_.Risch.Analytic.A6e2.g0_family_exists
example : type_of% @g0_family_exists = type_of% @_root_.Risch.Analytic.A6e2.g0_family_exists := rfl
#same_binders g0_family_exists _root_.Risch.Analytic.A6e2.g0_family_exists

-- g0_cross_of_hyps
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem g0_cross_of_hyps :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)),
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
            ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t :=
  @_root_.Risch.Analytic.A6e2.g0_cross_of_hyps
example : type_of% @g0_cross_of_hyps = type_of% @_root_.Risch.Analytic.A6e2.g0_cross_of_hyps := rfl
#same_binders g0_cross_of_hyps _root_.Risch.Analytic.A6e2.g0_cross_of_hyps

-- trig_g0_cross
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem trig_g0_cross :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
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
    (hbr : ∀ x ∈ J, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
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
            ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t :=
  @_root_.Risch.Analytic.A6e2.trig_g0_cross
example : type_of% @trig_g0_cross = type_of% @_root_.Risch.Analytic.A6e2.trig_g0_cross := rfl
#same_binders trig_g0_cross _root_.Risch.Analytic.A6e2.trig_g0_cross

end Adr69Check

/-! ## Stage R2 (amendment §13): the checker's definitions pinned, and its statements -/

namespace Adr69CheckR2

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6r Risch.Build
  Risch.Interval

-- D-CC: `checkChain` (its three equations)
example (A B P : Poly ℚ) : checkChain A B (.div P) = if B ≠ 0 ∧ A = P * B then some [P] else none := rfl
example (A B : Poly ℚ) (w : ChainW) : checkChain A B (.swap w) = checkChain (-B) A w := rfl
example (A B C D G P qa qb : Poly ℚ) (w : ChainW) : checkChain A B (.step C D G P qa qb w) =
    if G ≠ 0 ∧ A = G * qa ∧ B = G * qb ∧ B * D - A * C = G ∧ A * D + B * C = P * G then
      (checkChain D C w).map (P :: ·) else none := rfl

-- D-RT: `checkRoots`, `gEval`, `gpow`, `gmul`
example (R : Poly ℚ) (rts : List (ℚ × ℚ)) : checkRoots R rts =
    (decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => gEval R u == (0, 0)) := rfl
example (R : Poly ℚ) (u : ℚ × ℚ) : gEval R u =
    ((List.range (R.natDegree + 1)).map fun k => (R.coeff k * (gpow u k).1, R.coeff k * (gpow u k).2)).foldr
      (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0) := rfl
example (u : ℚ × ℚ) (k : ℕ) : gpow u (k + 1) = gmul (gpow u k) u := rfl
example (u : ℚ × ℚ) : gpow u 0 = (1, 0) := rfl
example (u v : ℚ × ℚ) : gmul u v = (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1) := rfl

-- D-NR: `noRootOn`, `polyE`; the witnesses `polyIn`, `partA`, `partB`
example (prec : ℕ) (q : Poly ℚ) (s : Expr) (l u : ℚ) : noRootOn prec q s l u =
    (posB (evalIAt prec (Inclusion.Interval.Icc (dDown l prec) (dUp u prec)) (polyE q s)) ||
      negB (evalIAt prec (Inclusion.Interval.Icc (dDown l prec) (dUp u prec)) (polyE q s))) := rfl
example (q : Poly ℚ) (s : Expr) : polyE q s = ((List.range (q.natDegree + 1)).map fun k =>
    (Expr.mul (.rat (q.coeff k)) (.zpow s k))).foldr .add (.rat 0) := rfl
example (n : ℕ) (θ : Lvl n) (q : Poly ℚ) : polyIn θ q =
    ((List.range (q.natDegree + 1)).map fun k => ((q.coeff k : ℚ) : Lvl n) * θ ^ k).sum := rfl
example (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partA qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (gpow r k).1 * qs.getD k 0).sum := rfl
example (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partB qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (gpow r k).2 * qs.getD k 0).sum := rfl

-- the generator: `genElt`, `genExpr`, `checkGen`
example (n : ℕ) (vals : List (ℕ × Lvl n)) (k : ℕ) : genElt vals (some k) = (vals.getD k (0, Lvl.x n)).2 := rfl
example (n : ℕ) (vals : List (ℕ × Lvl n)) : genElt vals none = Lvl.x n := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) (k : ℕ) :
    genExpr e vals (some k) = e.subterms.getD (vals.getD k (0, Lvl.x n)).1 .x := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) : genExpr e vals none = .x := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) (k : ℕ) : checkGen e vals (some k) =
    (decide (k < vals.length) && decide ((vals.getD k (0, Lvl.x n)).1 < e.subterms.length)) := rfl

-- D-RK: `checkSubdiv`, `nonzeroPolys`, `checkRootW`, `checkRioboo`
example (pts : List ℚ) (l u : ℚ) : checkSubdiv pts l u =
    (pts.head? == some l && pts.getLast? == some u && (pairs pts).all fun p => decide (p.1 < p.2)) := rfl
example (cert : RiobooCert) : nonzeroPolys cert =
    [cert.v.2] ++ cert.logs.flatMap (fun w => [w.1, w.2]) ++
      cert.rootW.flatMap fun w => w.roots.map fun r =>
        if r.2 = 0 then partA w.qs r else partA w.qs r * partA w.qs r + partB w.qs r * partB w.qs r := rfl
example (n : ℕ) (θ : Lvl n) (rs : RootSumX n) (w : RootW) : checkRootW θ rs w =
    (w.qs.length == rs.S.natDegree + 1 &&
      (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
      checkRoots rs.R w.roots && w.chains.length == w.roots.length &&
      (w.roots.zip w.chains).all fun rc => rc.1.2 == 0 ||
        (checkChain (partA w.qs rc.1) (partB w.qs rc.1) rc.2).isSome) := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (cert : RiobooCert) (a b : ℚ) : checkRioboo e vals c cert a b =
    (checkGen e vals cert.gen &&
      decide (c.v = polyIn (genElt vals cert.gen) cert.v.1 / polyIn (genElt vals cert.gen) cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p =>
        decide (p.1.2 = polyIn (genElt vals cert.gen) p.2.1 / polyIn (genElt vals cert.gen) p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootW (genElt vals cert.gen) p.1 p.2) &&
      decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
      checkSubdiv cert.pts cert.l cert.u &&
      (pairs cert.pts).all (fun p =>
        (nonzeroPolys cert).all (fun q => noRootOn cert.prec q (genExpr e vals cert.gen) p.1 p.2) &&
        e.conditions.all (fun cd => checkRealAt cert.prec
          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd) &&
        (genExpr e vals cert.gen).conditions.all (fun cd => checkRealAt cert.prec
          (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd))) := rfl

-- checkChain_sound
theorem checkChain_sound :
    ∀ {A B : Poly ℚ} {w : ChainW} {Ps : List (Poly ℚ)}
    (h : checkChain A B w = some Ps),
    RiobooChain (toR A) (toR B) (Ps.map toR) :=
  @_root_.Risch.Analytic.A6r.checkChain_sound
example : type_of% @checkChain_sound = type_of% @_root_.Risch.Analytic.A6r.checkChain_sound := rfl
#same_binders checkChain_sound _root_.Risch.Analytic.A6r.checkChain_sound

-- checkRoots_sound
theorem checkRoots_sound :
    ∀ {n : ℕ} (rs : RootSumX n) {rts : List (ℚ × ℚ)} (h : checkRoots rs.R rts = true),
    rootsC rs = (rts.map toC).toFinset :=
  @_root_.Risch.Analytic.A6r.checkRoots_sound
example : type_of% @checkRoots_sound = type_of% @_root_.Risch.Analytic.A6r.checkRoots_sound := rfl
#same_binders checkRoots_sound _root_.Risch.Analytic.A6r.checkRoots_sound

-- noRootOn_sound
theorem noRootOn_sound :
    ∀ {prec : ℕ} {q : Poly ℚ} {s : Risch.Build.Expr} {l u : ℚ} (h : noRootOn prec q s l u = true)
    {t : ℝ} (hl : (l : ℝ) ≤ t) (hu : t ≤ u),
    evalR q (Risch.Interval.realValAt t s) ≠ 0 :=
  @_root_.Risch.Analytic.A6r.noRootOn_sound
example : type_of% @noRootOn_sound = type_of% @_root_.Risch.Analytic.A6r.noRootOn_sound := rfl
#same_binders noRootOn_sound _root_.Risch.Analytic.A6r.noRootOn_sound

-- realForm_rioboo_integral_comp
theorem realForm_rioboo_integral_comp :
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
    (A B : RootSumX o.n → ℂ → ℝ[X]) (Ps : RootSumX o.n → ℂ → List ℝ[X]) (g : ℝ → ℝ)
    (hg : ContinuousOn g J)
    (hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (Ps rs α) ∧
      ∀ s ∈ J \ Z, S rs α s = (((A rs α).eval (g s) : ℝ) : ℂ) + (((B rs α).eval (g s) : ℝ) : ℂ) * Complex.I)
    {a b : ℝ} (ha : a ∈ J \ Z) (hb : b ∈ J \ Z) (hab : Set.uIcc a b ∩ Z = ∅),
    ∫ x in a..b, realValAt x e = realForm c V U S (fun rs α x => -atanSum (Ps rs α) (g x)) b -
      realForm c V U S (fun rs α x => -atanSum (Ps rs α) (g x)) a :=
  @_root_.Risch.Analytic.A6r.realForm_rioboo_integral_comp
example : type_of% @realForm_rioboo_integral_comp = type_of% @_root_.Risch.Analytic.A6r.realForm_rioboo_integral_comp := rfl
#same_binders realForm_rioboo_integral_comp _root_.Risch.Analytic.A6r.realForm_rioboo_integral_comp

-- integrateExpr_definite
theorem integrateExpr_definite :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCert) (a b : ℚ)
    (hk : checkRioboo e o.vals c cert a b = true),
    ∫ x in (a : ℝ)..b, realValAt x e =
      realForm c (vFn cert (gFn e o.vals cert.gen)) (uFn c cert (gFn e o.vals cert.gen))
          (sFn c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOf c cert rs α) (gFn e o.vals cert.gen x)) b -
        realForm c (vFn cert (gFn e o.vals cert.gen)) (uFn c cert (gFn e o.vals cert.gen))
          (sFn c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOf c cert rs α) (gFn e o.vals cert.gen x)) a :=
  @_root_.Risch.Analytic.A6r.integrateExpr_definite
example : type_of% @integrateExpr_definite = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_definite := rfl
#same_binders integrateExpr_definite _root_.Risch.Analytic.A6r.integrateExpr_definite

end Adr69CheckR2

/-! ## Stage R2-Q (§20, signed off §20.6): the checkers' definitions pinned, and their statements -/

namespace Adr69CheckR2Q

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6r Risch.Build
  Risch.Interval

-- D-QP, D-QR: `qmul`, `qnorm`, `toRd`
example (d : ℚ) (u v : QPoly) : qmul d u v =
    (u.1 * v.1 + CompPoly.CPolynomial.C d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl
example (d : ℚ) (u : QPoly) : qnorm d u = u.1 * u.1 - CompPoly.CPolynomial.C d * (u.2 * u.2) := rfl
example (d : ℚ) (u : QPoly) : toRd d u = toR u.1 + Polynomial.C (Real.sqrt d) * toR u.2 := rfl

-- D-CCQ: `checkChainQ` (its three equations)
example (d : ℚ) (A B P : QPoly) :
    checkChainQ d A B (.div P) = if qnorm d B ≠ 0 ∧ A = qmul d P B then some [P] else none := rfl
example (d : ℚ) (A B : QPoly) (w : ChainWQ) : checkChainQ d A B (.swap w) = checkChainQ d (-B) A w := rfl
example (d : ℚ) (A B C D G P qa qb : QPoly) (w : ChainWQ) : checkChainQ d A B (.step C D G P qa qb w) =
    if qnorm d G ≠ 0 ∧ A = qmul d G qa ∧ B = qmul d G qb ∧ qmul d B D - qmul d A C = G ∧
        qmul d A D + qmul d B C = qmul d P G then
      (checkChainQ d D C w).map (P :: ·) else none := rfl

-- D-RTQ, D-QC: `checkRootsQ`, `dEval`, `dpow`, `dmul`, `toCd`
example (d : ℚ) (R : Poly ℚ) (rts : List (ℚ × ℚ)) : checkRootsQ d R rts =
    (decide (0 < d) && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => dEval d R u == (0, 0)) :=
  rfl
example (d : ℚ) (R : Poly ℚ) (u : ℚ × ℚ) : dEval d R u =
    ((List.range (R.natDegree + 1)).map fun k => (R.coeff k * (dpow d u k).1, R.coeff k * (dpow d u k).2)).foldr
      (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0) := rfl
example (d : ℚ) (u : ℚ × ℚ) (k : ℕ) : dpow d u (k + 1) = dmul d (dpow d u k) u := rfl
example (d : ℚ) (u : ℚ × ℚ) : dpow d u 0 = (1, 0) := rfl
example (d : ℚ) (u v : ℚ × ℚ) : dmul d u v = (u.1 * v.1 - d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1) := rfl
example (d : ℚ) (u : ℚ × ℚ) : toCd d u = (u.1 : ℂ) + (u.2 : ℂ) * (Real.sqrt d : ℂ) * Complex.I := rfl

-- D-RKQ: `partAQ`, `partBQ`, `nonzeroPolysQ`, `checkRootWQ`, `checkRiobooQ`
example (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partAQ d qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).1 * qs.getD k 0).sum := rfl
example (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : partBQ d qs r =
    ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).2 * qs.getD k 0).sum := rfl
example (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWQ) :
    nonzeroPolysQ d v logs rootW = [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
      rootW.flatMap fun w => w.roots.map fun r =>
        if r.2 = 0 then partAQ d w.qs r
        else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r) := rfl
example (n : ℕ) (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWQ) : checkRootWQ d θ rs w =
    (w.qs.length == rs.S.natDegree + 1 &&
      (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
      checkRootsQ d rs.R w.roots && w.chains.length == w.roots.length &&
      (w.roots.zip w.chains).all fun rc => rc.1.2 == 0 ||
        (checkChainQ d (partAQ d w.qs rc.1, 0) (0, partBQ d w.qs rc.1) rc.2).isSome) := rfl
example (e : Expr) (n : ℕ) (vals : List (ℕ × Lvl n)) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (cert : RiobooCertQ) (a b : ℚ) : checkRiobooQ e vals c cert a b =
    (checkGen e vals cert.gen &&
      decide (c.v = polyIn (genElt vals cert.gen) cert.v.1 / polyIn (genElt vals cert.gen) cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p =>
        decide (p.1.2 = polyIn (genElt vals cert.gen) p.2.1 / polyIn (genElt vals cert.gen) p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (genElt vals cert.gen) p.1 p.2) &&
      decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
      checkSubdiv cert.pts cert.l cert.u &&
      (pairs cert.pts).all (fun p =>
        (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).all
          (fun q => noRootOn cert.prec q (genExpr e vals cert.gen) p.1 p.2) &&
        e.conditions.all (fun cd =>
          checkRealAt cert.prec (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd) &&
        (genExpr e vals cert.gen).conditions.all (fun cd =>
          checkRealAt cert.prec (Inclusion.Interval.Icc (dDown p.1 cert.prec) (dUp p.2 cert.prec)) cd))) := rfl

-- D-PW, D-PC, D-NW: `checkPos`, `checkNz`
example (p : Poly ℚ) (w : PosW) : checkPos p w =
    (decide (0 < w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&
      decide (p = CompPoly.CPolynomial.C w.c + (w.sq.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum)) :=
  rfl
example (p : Poly ℚ) (w : NzW) : checkNz p w = checkPos (if w.neg then -p else p) w.w := rfl

-- D-PO: `polyOf` (its equations)
example : polyOf .x = some CompPoly.CPolynomial.X := rfl
example (q : ℚ) : polyOf (.rat q) = some (CompPoly.CPolynomial.C q) := rfl
example (a b : Expr) : polyOf (.add a b) = (polyOf a).bind fun p => (polyOf b).map fun q => p + q := rfl
example (a b : Expr) : polyOf (.mul a b) = (polyOf a).bind fun p => (polyOf b).map fun q => p * q := rfl
example (a : Expr) : polyOf (.neg a) = (polyOf a).map fun p => -p := rfl
example (a : Expr) (k : ℤ) : polyOf (.zpow a k) = if 0 ≤ k then (polyOf a).map fun p => p ^ k.toNat else none := rfl
example (a : Expr) : polyOf (.inv a) = none := rfl
example (a : Expr) : polyOf (.exp a) = none := rfl
example (a : Expr) : polyOf (.log a) = none := rfl

-- D-CL: `checkCondL`
example (a : Expr) (w : NzW) : checkCondL (.nonzero a) w =
    match polyOf a with | some p => checkNz p w | none => false := rfl
example (a : Expr) (w : NzW) : checkCondL (.logArg a) w =
    match polyOf a with | some p => !w.neg && checkPos p w.w | none => false := rfl
example (a : Expr) (w : NzW) : checkCondL (.expArg a) w = true := rfl

-- D-RCL, D-RKL: `RiobooCertQL.toQ`, `checkRiobooQL`
example (cert : RiobooCertQL) : cert.toQ = ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩ := rfl
example (e : Expr) (n : ℕ) (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f) (cert : RiobooCertQL) :
    checkRiobooQL e c cert =
    (decide (c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (Lvl.x n) p.1 p.2) &&
      (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).length == cert.nzW.length &&
      ((nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
      e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)) :=
  rfl

-- checkChainQ_sound
theorem checkChainQ_sound :
    ∀ {d : ℚ} (hd : 0 ≤ d) {A B : QPoly} {w : ChainWQ} {Ps : List QPoly}
    (h : checkChainQ d A B w = some Ps),
   RiobooChain (toRd d A) (toRd d B) (Ps.map (toRd d)) :=
  @_root_.Risch.Analytic.A6r.checkChainQ_sound
example : type_of% @checkChainQ_sound = type_of% @_root_.Risch.Analytic.A6r.checkChainQ_sound := rfl
#same_binders checkChainQ_sound _root_.Risch.Analytic.A6r.checkChainQ_sound

-- checkRootsQ_sound
theorem checkRootsQ_sound :
    ∀ {n : ℕ} (rs : RootSumX n) {d : ℚ} {rts : List (ℚ × ℚ)}
    (h : checkRootsQ d rs.R rts = true),
   0 < d ∧ rootsC rs = (rts.map (toCd d)).toFinset :=
  @_root_.Risch.Analytic.A6r.checkRootsQ_sound
example : type_of% @checkRootsQ_sound = type_of% @_root_.Risch.Analytic.A6r.checkRootsQ_sound := rfl
#same_binders checkRootsQ_sound _root_.Risch.Analytic.A6r.checkRootsQ_sound

-- checkPos_sound
theorem checkPos_sound :
    ∀ {p : Poly ℚ} {w : PosW} (h : checkPos p w = true) (t : ℝ),
   0 < evalR p t :=
  @_root_.Risch.Analytic.A6r.checkPos_sound
example : type_of% @checkPos_sound = type_of% @_root_.Risch.Analytic.A6r.checkPos_sound := rfl
#same_binders checkPos_sound _root_.Risch.Analytic.A6r.checkPos_sound

-- checkNz_sound
theorem checkNz_sound :
    ∀ {p : Poly ℚ} {w : NzW} (h : checkNz p w = true) (t : ℝ),
   evalR p t ≠ 0 :=
  @_root_.Risch.Analytic.A6r.checkNz_sound
example : type_of% @checkNz_sound = type_of% @_root_.Risch.Analytic.A6r.checkNz_sound := rfl
#same_binders checkNz_sound _root_.Risch.Analytic.A6r.checkNz_sound

-- polyOf_sound
theorem polyOf_sound :
    ∀ {a : Expr} {p : Poly ℚ}, polyOf a = some p → ∀ t, realValAt t a = evalR p t :=
  @_root_.Risch.Analytic.A6r.polyOf_sound
example : type_of% @polyOf_sound = type_of% @_root_.Risch.Analytic.A6r.polyOf_sound := rfl
#same_binders polyOf_sound _root_.Risch.Analytic.A6r.polyOf_sound

-- checkCondL_sound
theorem checkCondL_sound :
    ∀ {cd : Expr.Cond} {w : NzW} (h : checkCondL cd w = true) (t : ℝ),
   cd.RealHoldsAt t :=
  @_root_.Risch.Analytic.A6r.checkCondL_sound
example : type_of% @checkCondL_sound = type_of% @_root_.Risch.Analytic.A6r.checkCondL_sound := rfl
#same_binders checkCondL_sound _root_.Risch.Analytic.A6r.checkCondL_sound

-- integrateExpr_definiteQ
theorem integrateExpr_definiteQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQ) (a b : ℚ)
    (hk : checkRiobooQ e o.vals c cert a b = true),
      ∫ x in (a : ℝ)..b, realValAt x e =
        realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
            (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) b -
          realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
            (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) a :=
  @_root_.Risch.Analytic.A6r.integrateExpr_definiteQ
example : type_of% @integrateExpr_definiteQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_definiteQ := rfl
#same_binders integrateExpr_definiteQ _root_.Risch.Analytic.A6r.integrateExpr_definiteQ

-- integrateExpr_lineQ
theorem integrateExpr_lineQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQL)
    (hk : checkRiobooQL e c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ (∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a) ∧
        ∀ t : ℝ, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_lineQ
example : type_of% @integrateExpr_lineQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_lineQ := rfl
#same_binders integrateExpr_lineQ _root_.Risch.Analytic.A6r.integrateExpr_lineQ

-- trig_floor_checked
open Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_floor_checked :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ))
    (hk : ∀ s : ℝ, KHypsK e s L (D s)) (cert : RiobooCertQL) (hkc : checkRiobooQL p.et c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      ∃ Lm Lp, Tendsto H atBot (𝓝 Lm) ∧ Tendsto H atTop (𝓝 Lp) ∧
        Lp - Lm = Real.pi * (c.roots.map fun rs => ∑ α ∈ rootsC rs,
          α.im * ((psOfQ c cert.toQ rs α).map oddSign).sum).sum ∧
        (∀ x : ℝ, HasDerivAt (floorForm H Lm (Lp - Lm) p.q) (cvalL L e x).re x) ∧
        (∀ a b : ℝ, ∫ x in a..b, (cvalL L e x).re =
          floorForm H Lm (Lp - Lm) p.q b - floorForm H Lm (Lp - Lm) p.q a) ∧
        ∀ x₀ : ℝ, ∫ x in x₀..x₀ + 2 * Real.pi / p.q, (cvalL L e x).re = Lp - Lm :=
  @_root_.Risch.Analytic.A6r.trig_floor_checked
example : type_of% @trig_floor_checked = type_of% @_root_.Risch.Analytic.A6r.trig_floor_checked := rfl
#same_binders trig_floor_checked _root_.Risch.Analytic.A6r.trig_floor_checked

end Adr69CheckR2Q

/-! ## ADR 0069 §28: the τ step (signed off §28.8; τ-N′ `rootFn_rational'`, `comp_hnz'`, `rootFn_rational_den` signed off §28.10)

Copies of the signed-off statements of §28.3 (from the signed draft, `ae4300d5`), less `rootFn_rational`, which is
false (`Test/Adr69Tau.lean`, `ctl_rootFn_rational_false`), with τ-N′ in its place (§28.10); pins of D-τN and D-τT. -/

namespace Adr69CheckTau

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6e Risch.Analytic.Tau Risch.G0

-- D-τN, D-τT (pinned by their bodies)
example (s : ℂ) (τ : ℂ → ℂ) : NonConstAt s τ = ∀ c : ℂ, ∃ᶠ w in 𝓝[≠] s, τ w ≠ c := rfl
example (T : LTerms) (τ : ℂ → ℂ) : termsComp T τ = T.map fun cu => (cu.1, fun w => cu.2 (τ w)) := rfl

-- lvlFn_comp_mero (§28.3)
theorem lvlFn_comp_mero :
    ∀ (a : Lvl 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => lvlFn a (τ w)) s :=
  @_root_.Risch.Analytic.Tau.lvlFn_comp_mero
example : type_of% @lvlFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.lvlFn_comp_mero := rfl
#same_binders lvlFn_comp_mero _root_.Risch.Analytic.Tau.lvlFn_comp_mero

-- rootFn_comp_mero (§28.3)
theorem rootFn_comp_mero :
    ∀ (rs : RootSumX 0) (α : ℂ) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => rootFn rs α (τ w)) s :=
  @_root_.Risch.Analytic.Tau.rootFn_comp_mero
example : type_of% @rootFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.rootFn_comp_mero := rfl
#same_binders rootFn_comp_mero _root_.Risch.Analytic.Tau.rootFn_comp_mero

-- lvlKFn_comp_mero (§28.3)
theorem lvlKFn_comp_mero :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      MeromorphicAt (fun w => lvlKFn σ a (τ w)) s :=
  @_root_.Risch.Analytic.Tau.lvlKFn_comp_mero
example : type_of% @lvlKFn_comp_mero = type_of% @_root_.Risch.Analytic.Tau.lvlKFn_comp_mero := rfl
#same_binders lvlKFn_comp_mero _root_.Risch.Analytic.Tau.lvlKFn_comp_mero

-- baseTerms_comp_mero (§28.3)
theorem baseTerms_comp_mero :
    ∀ {g : Lvl 0} (c : TowerIntegralCert Tower.base g) {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s),
      ∀ cu ∈ termsComp (baseTerms c) τ, MeromorphicAt cu.2 s :=
  @_root_.Risch.Analytic.Tau.baseTerms_comp_mero
example : type_of% @baseTerms_comp_mero = type_of% @_root_.Risch.Analytic.Tau.baseTerms_comp_mero := rfl
#same_binders baseTerms_comp_mero _root_.Risch.Analytic.Tau.baseTerms_comp_mero

-- germ_lvlFn_comp (§28.3)
theorem germ_lvlFn_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0))) (a : Lvl 0),
      GermOf s (fun w => lvlFn a (τ w)) (φ a) :=
  @_root_.Risch.Analytic.Tau.germ_lvlFn_comp
example : type_of% @germ_lvlFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_lvlFn_comp := rfl
#same_binders germ_lvlFn_comp _root_.Risch.Analytic.Tau.germ_lvlFn_comp

-- germ_rootFn_comp (§28.3)
theorem germ_rootFn_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} (φ : Lvl 0 →+* M s) (hτ : GermOf s τ (φ (Lvl.x 0))) (rs : RootSumX 0) (α : ℂ),
      GermOf s (fun w => rootFn rs α (τ w)) (rootArg s φ rs α) :=
  @_root_.Risch.Analytic.Tau.germ_rootFn_comp
example : type_of% @germ_rootFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_rootFn_comp := rfl
#same_binders germ_rootFn_comp _root_.Risch.Analytic.Tau.germ_rootFn_comp

-- germ_lvlKFn_comp (§28.3)
theorem germ_lvlKFn_comp :
    ∀ {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {s : ℂ} {τ : ℂ → ℂ} (ψ : LvlK k 0 →+* M s) (hc : ∀ c : k, ψ (LvlK.const c) = algebraMap ℂ (M s) (σ c)) (hτ : GermOf s τ (ψ (LvlK.x 0))) (a : LvlK k 0),
      GermOf s (fun w => lvlKFn σ a (τ w)) (ψ a) :=
  @_root_.Risch.Analytic.Tau.germ_lvlKFn_comp
example : type_of% @germ_lvlKFn_comp = type_of% @_root_.Risch.Analytic.Tau.germ_lvlKFn_comp := rfl
#same_binders germ_lvlKFn_comp _root_.Risch.Analytic.Tau.germ_lvlKFn_comp

-- evalAt_eq_hom (§28.3)
theorem evalAt_eq_hom :
    ∀ {s : ℂ} {t : M s} (ht : t ∉ (algebraMap ℂ (M s)).range),
      ∃ φ : Lvl 0 →+* M s, φ (Lvl.x 0) = t ∧ ∀ g : Lvl 0, Risch.Sqrt.evalAt ℂ t g = φ g :=
  @_root_.Risch.Analytic.Tau.evalAt_eq_hom
example : type_of% @evalAt_eq_hom = type_of% @_root_.Risch.Analytic.Tau.evalAt_eq_hom := rfl
#same_binders evalAt_eq_hom _root_.Risch.Analytic.Tau.evalAt_eq_hom

-- not_const_of_param (§28.3)
theorem not_const_of_param :
    ∀ {s : ℂ} {t : M s} (X : Lvl 0) (h : Risch.Sqrt.evalAt ℂ t X = Analytic.X s),
      t ∉ (algebraMap ℂ (M s)).range :=
  @_root_.Risch.Analytic.Tau.not_const_of_param
example : type_of% @not_const_of_param = type_of% @_root_.Risch.Analytic.Tau.not_const_of_param := rfl
#same_binders not_const_of_param _root_.Risch.Analytic.Tau.not_const_of_param

-- nonConst_of_germ (§28.3)
theorem nonConst_of_germ :
    ∀ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (h : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range),
      NonConstAt s τ :=
  @_root_.Risch.Analytic.Tau.nonConst_of_germ
example : type_of% @nonConst_of_germ = type_of% @_root_.Risch.Analytic.Tau.nonConst_of_germ := rfl
#same_binders nonConst_of_germ _root_.Risch.Analytic.Tau.nonConst_of_germ

-- germ_certValAt_comp (§28.3)
theorem germ_certValAt_comp :
    ∀ {s : ℂ} {τ : ℂ → ℂ} {t : M s} (hτ : GermOf s τ t) (ht : t ∉ (algebraMap ℂ (M s)).range) (v : Lvl 0) (logs : List (ℚ × Lvl 0)) (roots : List (RootSumX 0)),
      GermOf s (fun w => deriv (fun u => lvlFn v (τ u)) w +
        ((termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) τ).map fun cu => cu.1 * logDeriv cu.2 w).sum)
      (Risch.Sqrt.certValAt ℂ t v logs roots) :=
  @_root_.Risch.Analytic.Tau.germ_certValAt_comp
example : type_of% @germ_certValAt_comp = type_of% @_root_.Risch.Analytic.Tau.germ_certValAt_comp := rfl
#same_binders germ_certValAt_comp _root_.Risch.Analytic.Tau.germ_certValAt_comp

-- comp_eventually_ne (§28.3)
theorem comp_eventually_ne :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, p.eval (τ w) / q.eval (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_eventually_ne
example : type_of% @comp_eventually_ne = type_of% @_root_.Risch.Analytic.Tau.comp_eventually_ne := rfl
#same_binders comp_eventually_ne _root_.Risch.Analytic.Tau.comp_eventually_ne

-- comp_hnz (§28.3)
theorem comp_hnz :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ} (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_hnz
example : type_of% @comp_hnz = type_of% @_root_.Risch.Analytic.Tau.comp_hnz := rfl
#same_binders comp_hnz _root_.Risch.Analytic.Tau.comp_hnz

-- lvlFn_rational (§28.3)
theorem lvlFn_rational :
    ∀ (a : Lvl 0),
      ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, lvlFn a z = p.eval z / q.eval z :=
  @_root_.Risch.Analytic.Tau.lvlFn_rational
example : type_of% @lvlFn_rational = type_of% @_root_.Risch.Analytic.Tau.lvlFn_rational := rfl
#same_binders lvlFn_rational _root_.Risch.Analytic.Tau.lvlFn_rational

-- rootFn_rational' (τ-N′, signed off §28.10)
theorem rootFn_rational' :
    ∀ (rs : RootSumX 0) (α : ℂ),
      ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → rootFn rs α z = p.eval z / q.eval z :=
  @_root_.Risch.Analytic.Tau.rootFn_rational'
example : type_of% @rootFn_rational' = type_of% @_root_.Risch.Analytic.Tau.rootFn_rational' := rfl
#same_binders rootFn_rational' _root_.Risch.Analytic.Tau.rootFn_rational'

-- comp_hnz' (τ-N′, signed off §28.10)
theorem comp_hnz' :
    ∀ {τ : ℂ → ℂ} {s : ℂ} (hτ : MeromorphicAt τ s) (hnc : NonConstAt s τ) {U : ℂ → ℂ} (hU : ∃ p q : ℂ[X], q ≠ 0 ∧ ∀ z, q.eval z ≠ 0 → U z = p.eval z / q.eval z) (h0 : ∃ z₀, ∃ᶠ w in 𝓝[≠] z₀, U w ≠ 0),
      ∀ᶠ w in 𝓝[≠] s, U (τ w) ≠ 0 :=
  @_root_.Risch.Analytic.Tau.comp_hnz'
example : type_of% @comp_hnz' = type_of% @_root_.Risch.Analytic.Tau.comp_hnz' := rfl
#same_binders comp_hnz' _root_.Risch.Analytic.Tau.comp_hnz'

-- rootFn_rational_den (τ-N′, which `q`; signed off §28.10)
theorem rootFn_rational_den :
    ∀ (rs : RootSumX 0) (α : ℂ),
    let N := (CompPoly.CPolynomial.toPoly rs.S).natDegree
    let D := fun k => ((eRF ((CompPoly.CPolynomial.toPoly rs.S).coeff k)).denom.map (algebraMap ℚ ℂ))
    (∏ k ∈ Finset.range (N + 1), D k) ≠ 0 ∧ ∃ p : ℂ[X], ∀ z, (∏ k ∈ Finset.range (N + 1), D k).eval z ≠ 0 →
      rootFn rs α z = p.eval z / (∏ k ∈ Finset.range (N + 1), D k).eval z :=
  @_root_.Risch.Analytic.Tau.rootFn_rational_den
example : type_of% @rootFn_rational_den = type_of% @_root_.Risch.Analytic.Tau.rootFn_rational_den := rfl
#same_binders rootFn_rational_den _root_.Risch.Analytic.Tau.rootFn_rational_den

end Adr69CheckTau

/-! ## ADR 0069 §29: the sq stage (signed off §29.11) -/

namespace Adr69CheckSq

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route
  Risch.G0 Risch.Sqrt Risch.Interval Risch.Analytic.Tau Risch.HypK Risch.G0K Risch.Trig Risch.Analytic.A6e
  Risch.G0F.Route Risch.GCRoute

-- D-SA … D-SX (§29.2, pinned by their bodies)
example (P : List (Lvl 0)) (J : Set ℝ) (Y : ℕ → ℂ → ℂ) :
    SqAlong P J Y = ∀ i < P.length, HypAlong (P.getD i 1) J (Y i) := rfl
example (inp : SqInput) (Y : ℕ → ℂ → ℂ) (z : ℂ) : sqSrcFn inp Y z = inp.src.eval z (fun i => Y i z) := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (z : ℂ) :
    ySFn P Y n z = ((List.range P.length).map fun i => if n.testBit i then Y i z else 1).prod := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) (coord : List (Lvl 0)) (z : ℂ) :
    tauFn P Y n coord z = (coord.zipIdx.map fun p => lvlFn p.1 z * ySFn P Y n z ^ p.2).sum := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : compV P Y n .zero = fun _ => 0 := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) v logs roots : compV P Y n (.rat v logs roots) = lvlFn v := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) w logs :
    compV P Y n (.log w logs) = fun z => lvlFn w z * ySFn P Y n z := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) X Y' coord v logs roots :
    compV P Y n (.g0 X Y' coord v logs roots) = fun z => lvlFn v (tauFn P Y n coord z) := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) : compT P Y n .zero = [] := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) v logs roots :
    compT P Y n (.rat v logs roots) = baseTerms (g := 0) ⟨v, logs, roots⟩ := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) w logs :
    compT P Y n (.log w logs) = (nzB logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * ySFn P Y n z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * ySFn P Y n z)] := rfl
example (P : List (Lvl 0)) (Y : ℕ → ℂ → ℂ) (n : ℕ) X Y' coord v logs roots :
    compT P Y n (.g0 X Y' coord v logs roots) = termsComp (baseTerms (g := 0) ⟨v, logs, roots⟩) (tauFn P Y n coord) :=
  rfl
example (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) (z : ℂ) :
    sqV inp c Y z = (c.comps.zipIdx.map fun p => compV inp.P Y p.2 p.1 z).sum := rfl
example (inp : SqInput) (c : SqCert) (Y : ℕ → ℂ → ℂ) :
    sqTerms inp c Y = c.comps.zipIdx.flatMap fun p => compT inp.P Y p.2 p.1 := rfl
example (J : Set ℝ) (G : ℝ → ℝ) (V : ℂ → ℂ) (T : LTerms) : FormRe J G V T = (
  let Z := exclLF V T J
  (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
  ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (G t) t) ∧
    ∀ ℓ, ContLogLF T J Z ℓ →
      (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - (antiLF V T ℓ y).re = F t - (antiLF V T ℓ t).re) ∧
      ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, ∃ j ∈ jumpLF T,
        (F t₂ - (antiLF V T ℓ t₂).re) - (F t₁ - (antiLF V T ℓ t₁).re) = j.re) := rfl
example (inp : SqInput) (e : Expr) (J : Set ℝ) : SqEAlong inp e J = (
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
    sqSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ)) := rfl
example (inp : SqInput) (e : Expr) (J : Set ℝ) (c : SqCert) : SqRAlong inp e J c = (
  ∃ Y : ℕ → ℂ → ℂ, SqAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
    FormB J (cval (toK e)) (sqV inp c Y) (sqTerms inp c Y)) := rfl
example (inp : HypInput) (e : Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) : RAlongRe inp e J VT = (
  ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ FormRe J (fun t => realValAt t e) (VT Y).1 (VT Y).2) := rfl
example (inp : SqInput) (e : Expr) : SibSq inp e = (
  ∀ {L : Type} [Field L] [Differential L] [Algebra ℂ L], (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) →
    (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ → e.Defined S X →
    ∃ (K : IntermediateField ℂ L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : SqRealization inp ℂ K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X) := rfl

-- sq_hnz (§29.3)
theorem sq_hnz :
    ∀ {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {t : ℂ} {Y : ℕ → ℂ → ℂ}
    (hY : ∀ i < inp.P.length, AnalyticAt ℂ (Y i) t ∧ ∀ᶠ z in 𝓝 t, Y i z ^ 2 = lvlFn (inp.P.getD i 1) z),
      ∀ cu ∈ sqTerms inp c Y, MeromorphicAt cu.2 t ∧ ∃ᶠ w in 𝓝[≠] t, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.sq_hnz
example : type_of% @sq_hnz = type_of% @_root_.Risch.Analytic.A6e.sq_hnz := rfl
#same_binders sq_hnz _root_.Risch.Analytic.A6e.sq_hnz

-- sq_along (§29.3)
theorem sq_along :
    ∀ {inp : SqInput} {c : SqCert}
    (h : checkIndep inp.P c.indep && checkSrcQ inp && checkAllComps inp c = true) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℕ → ℂ → ℂ} (hY : SqAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (sqSrcFn inp Y) t),
      FormB J (sqSrcFn inp Y) (sqV inp c Y) (sqTerms inp c Y) :=
  @_root_.Risch.Analytic.A6e.sq_along
example : type_of% @sq_along = type_of% @_root_.Risch.Analytic.A6e.sq_along := rfl
#same_binders sq_along _root_.Risch.Analytic.A6e.sq_along

-- sq_bridge_evX (§29.3)
theorem sq_bridge_evX :
    ∀ {e : Expr} {p : XYkProblem} (hp : toXYk e = some p) (s : SqStored),
      SibSq (p.toSq s) e :=
  @_root_.Risch.Analytic.A6e.sq_bridge_evX
example : type_of% @sq_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.sq_bridge_evX := rfl
#same_binders sq_bridge_evX _root_.Risch.Analytic.A6e.sq_bridge_evX

-- sq_e_along (§29.3)
theorem sq_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (r : SqResult (p.toSq s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s r)))))
    {J : Set ℝ} (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      SqEAlong (p.toSq s) e J :=
  @_root_.Risch.Analytic.A6e.sq_e_along
example : type_of% @sq_e_along = type_of% @_root_.Risch.Analytic.A6e.sq_e_along := rfl
#same_binders sq_e_along _root_.Risch.Analytic.A6e.sq_e_along

-- sq_e_formB (§29.3)
theorem sq_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      SqRAlong (p.toSq s) e J c :=
  @_root_.Risch.Analytic.A6e.sq_e_formB
example : type_of% @sq_e_formB = type_of% @_root_.Risch.Analytic.A6e.sq_e_formB := rfl
#same_binders sq_e_formB _root_.Risch.Analytic.A6e.sq_e_formB

-- formRe_of_formB (§29.3)
theorem formRe_of_formB :
    ∀ {J : Set ℝ} {g V : ℂ → ℂ} {T : LTerms} {G : ℝ → ℝ} (hB : FormB J g V T)
    (hg : ∀ t ∈ J, g t = (G t : ℂ)),
      FormRe J G V T :=
  @_root_.Risch.Analytic.A6e.formRe_of_formB
example : type_of% @formRe_of_formB = type_of% @_root_.Risch.Analytic.A6e.formRe_of_formB := rfl
#same_binders formRe_of_formB _root_.Risch.Analytic.A6e.formRe_of_formB

-- sq_e_formRe (§29.3)
theorem sq_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYkProblem) (hp : toXYk e = some p) (s : SqStored) (c : SqCert)
    (hc : checkIndep (p.toSq s).P c.indep && checkSrcQ (p.toSq s) && checkAllComps (p.toSq s) c = true)
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.sq p hp s (.integral c hc))))))
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ i < p.P.length, ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.P.getD i 1)) t ∧ lvlFn (p.P.getD i 1) t ≠ 0),
      ∃ Y : ℕ → ℂ → ℂ, SqAlong (p.toSq s).P J Y ∧
      FormRe J (fun t => realValAt t e) (sqV (p.toSq s) c Y) (sqTerms (p.toSq s) c Y) :=
  @_root_.Risch.Analytic.A6e.sq_e_formRe
example : type_of% @sq_e_formRe = type_of% @_root_.Risch.Analytic.A6e.sq_e_formRe := rfl
#same_binders sq_e_formRe _root_.Risch.Analytic.A6e.sq_e_formRe

-- rAlong_re (§29.3)
theorem rAlong_re :
    ∀ {inp : HypInput} {e : Expr} {J : Set ℝ} {VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms}
    (h : RAlong inp e J VT),
      RAlongRe inp e J VT :=
  @_root_.Risch.Analytic.A6e.rAlong_re
example : type_of% @rAlong_re = type_of% @_root_.Risch.Analytic.A6e.rAlong_re := rfl
#same_binders rAlong_re _root_.Risch.Analytic.A6e.rAlong_re

-- hyp_e_formRe (§29.3)
theorem hyp_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formRe
example : type_of% @hyp_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formRe := rfl
#same_binders hyp_e_formRe _root_.Risch.Analytic.A6e.hyp_e_formRe

-- hypB_e_formRe (§29.3, by shape (A6e-RE's hypotheses))
theorem hypB_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formRe
example : type_of% @hypB_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formRe := rfl
#same_binders hypB_e_formRe _root_.Risch.Analytic.A6e.hypB_e_formRe

-- hypK_e_formRe (§29.3, by shape (A6e-RE's hypotheses))
theorem hypK_e_formRe :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlongRe (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formRe
example : type_of% @hypK_e_formRe = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formRe := rfl
#same_binders hypK_e_formRe _root_.Risch.Analytic.A6e.hypK_e_formRe

-- hyp_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hyp_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formRe_base
example : type_of% @hyp_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formRe_base := rfl
#same_binders hyp_e_formRe_base _root_.Risch.Analytic.A6e.hyp_e_formRe_base

-- hypB_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hypB_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formRe_base
example : type_of% @hypB_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formRe_base := rfl
#same_binders hypB_e_formRe_base _root_.Risch.Analytic.A6e.hypB_e_formRe_base

-- hypK_e_formRe_base (§29.3, by shape (A6e-RE's hypotheses))
theorem hypK_e_formRe_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlongRe (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formRe_base
example : type_of% @hypK_e_formRe_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formRe_base := rfl
#same_binders hypK_e_formRe_base _root_.Risch.Analytic.A6e.hypK_e_formRe_base

end Adr69CheckSq
