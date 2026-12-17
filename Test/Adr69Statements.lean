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
