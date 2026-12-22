import Risch.Analytic.Coverage4c
import Risch.Analytic.Coverage4d
import Risch.Analytic.Endpoint

/-!
# ADR 0068's signed-off statements, part b (AC-4 P3, AC4-MC, EP), machine-checked against the repository

Split from `Test/Adr68Statements.lean` (the lead, 2026-12-21: its negative-control script reached the 900 s
self-test limit); the sections, rows and pins moved unchanged. Negative control: `scripts/test_adr68b_statements.py`.

- **AC-4 P3** (signed off 2026-12-19, §17.10; namespace `Adr68CheckAC4P3`): body pins of D-P3a `aAt`, D-P3q `qAt`,
  D-P3f `evalXY`, D-P3r `realExpLog`; copies of P3-3, P3-3N, P3-12, P3-12N (§17.12).
- **AC4-MC** (signed off 2026-12-20, §17.14; namespace `Adr68CheckAC4MC`): copies of AC4-MC, AC4-MCN, AC4-MCR.
- **EP** (signed off 2026-12-21, §17.18; namespace `Adr68CheckEP`): body pins of `EndCert`, `bPow`, `endLhs`,
  `rootInCell`, `checkEnd`; copies of EP-G/G′, EP-F, EP-B/B′, EP-W, EP-A/A′, EP-U3/U3′.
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

namespace Adr68CheckAC4P3

open Risch Risch.G0 Risch.Build Risch.Route Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2
  Risch.Analytic.AC4 Risch.Analytic.A8 Risch.Analytic.AC1 Risch.C7a Risch.Sturm Risch.Interval Risch.GCRoute
  Risch.Analytic.AC4.P3 Polynomial Filter Topology
open scoped Differential

-- D-P3a, D-P3q, D-P3f: `aAt`, `qAt`, `evalXY`
example (p : XYProblem) (t : ℝ) : aAt p t = (toR p.a.1.num).eval t / (toR p.a.1.den).eval t := rfl
example (p : XYProblem) (t : ℝ) : qAt p t = (toR p.a.1.den).eval t := rfl
example (F : List PQ) (t c : ℝ) :
    evalXY F t c = ((List.range F.length).map fun i => (toR (F.getD i 0)).eval t * c ^ i).sum := rfl
-- D-P3r: `realExpLog` (the zero derivation, as a local instance)
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.A) = ⊤ := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.P) = Set.Ioi 0 := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.E) = Real.exp := rfl
example : (letI : Differential ℝ := ⟨0⟩; realExpLog.Lg) = Real.log := rfl

-- real_reading_form3
theorem real_reading_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (a : AlgAntider2) (ha : runC7a inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)),
    (∀ t ∈ g.set E, 0 < aAt p t) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.P3.real_reading_form3
example : type_of% @real_reading_form3 = type_of% @_root_.Risch.Analytic.AC4.P3.real_reading_form3 := rfl
#same_binders real_reading_form3 _root_.Risch.Analytic.AC4.P3.real_reading_form3

-- notElementary_form3
theorem notElementary_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput}
    (hi : inpOf3 p = some inp) (hs : checkSrc3 p inp = true) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧
      (∀ t ∈ g.set E, Y t = ((qAt p t * aAt p t ^ ((1 : ℝ) / p.n) : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t →
          (gFn inp Y t).re = realValAt t e) ∧
      ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.P3.notElementary_form3
example : type_of% @notElementary_form3 = type_of% @_root_.Risch.Analytic.AC4.P3.notElementary_form3 := rfl
#same_binders notElementary_form3 _root_.Risch.Analytic.AC4.P3.notElementary_form3

-- real_reading_form12
theorem real_reading_form12 :
    ∀ {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (a : AlgAntider2)
    (ha : runC7a inp = .integral a) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs))
    {g : Gap} (hg : g ∈ gs) (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ}
    (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0),
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      ∃ Fn : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt Fn (gFn inp Y t).re t) ∧
        (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (Fn t₂ - realAlgFn a Y θ t₂) - (Fn t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.P3.real_reading_form12
example : type_of% @real_reading_form12 = type_of% @_root_.Risch.Analytic.AC4.P3.real_reading_form12 := rfl
#same_binders real_reading_form12 _root_.Risch.Analytic.AC4.P3.real_reading_form12

-- notElementary_form12
theorem notElementary_form12 :
    ∀ {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ} (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0),
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧
        ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.P3.notElementary_form12
example : type_of% @notElementary_form12 = type_of% @_root_.Risch.Analytic.AC4.P3.notElementary_form12 := rfl
#same_binders notElementary_form12 _root_.Risch.Analytic.AC4.P3.notElementary_form12

end Adr68CheckAC4P3

/-! ## ADR 0068 AC-4 §17.14: AC4-MC, interval readings for `integrateMC` -/

namespace Adr68CheckAC4MC

open Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.A8
  Risch.Analytic.AC1 Polynomial Filter Topology
open scoped Differential

-- interval_gap_MC
theorem interval_gap_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℂ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot c),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t) t) ∧
        ∀ ℓ, ContLogAlg a Y (g.set E) (exclAlg a Y (g.set E)) ℓ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a :=
  @_root_.Risch.Analytic.AC4.interval_gap_MC
example : type_of% @interval_gap_MC = type_of% @_root_.Risch.Analytic.AC4.interval_gap_MC := rfl
#same_binders interval_gap_MC _root_.Risch.Analytic.AC4.interval_gap_MC

-- notElementary_gap_MC
theorem notElementary_gap_MC :
    ∀ {inp : AlgInput} (h : Risch.GC.C6c7.integrateMC inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {Y : ℂ → ℂ} (hY : BranchAlong inp.C (g.set E) Y),
    ¬ ∃ F : ℂ → ℂ, ElementaryOn (g.set E) F ∧ ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = gFn inp Y z :=
  @_root_.Risch.Analytic.AC4.notElementary_gap_MC
example : type_of% @notElementary_gap_MC = type_of% @_root_.Risch.Analytic.AC4.notElementary_gap_MC := rfl
#same_binders notElementary_gap_MC _root_.Risch.Analytic.AC4.notElementary_gap_MC

-- real_interval_gap_MC
theorem real_interval_gap_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2)
    (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    {c : ℝ} (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t ∧ (gFn inp Y t).im = 0) ∧
        ∀ θ, ContArgAlg a Y (g.set E) (exclAlg a Y (g.set E)) θ →
          ∀ t₁ ∈ g.set E \ exclAlg a Y (g.set E), ∀ t₂ ∈ g.set E \ exclAlg a Y (g.set E),
            (F t₂ - realAlgFn a Y θ t₂) - (F t₁ - realAlgFn a Y θ t₁) ∈ realJumpLattice a :=
  @_root_.Risch.Analytic.AC4.real_interval_gap_MC
example : type_of% @real_interval_gap_MC = type_of% @_root_.Risch.Analytic.AC4.real_interval_gap_MC := rfl
#same_binders real_interval_gap_MC _root_.Risch.Analytic.AC4.real_interval_gap_MC

end Adr68CheckAC4MC

/-! ## ADR 0068 step (1), EP (§17.17, signed off §17.18): endpoint integrability -/

namespace Adr68CheckEP

universe u

open Risch Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.Analytic Risch.Analytic.AC2 Risch.Analytic.AC4 Risch.Analytic.A8
  Risch.Analytic.AC1 Risch.Analytic.AC4.P3 Risch.Analytic.AC4.EP Risch.Build Risch.Sturm Polynomial Filter Topology
  MeasureTheory Set Risch.C7a Risch.Route Risch.G0 Risch.GCRoute Risch.Interval
open scoped Differential

-- D-EC1: `EndCert` (witnesses only)
example : type_of% @EndCert.mk =
    (List PQ → List PQ → PQ → PQ → PQ → PQ → ℕ → PQ → PQ → PQ → List ℕ → List PQ → EndCert) := rfl
example (w : EndCert) : w = ⟨w.G, w.H, w.s, w.sE, w.su, w.sv, w.d, w.q, w.qu, w.qv, w.j, w.qs⟩ := rfl
-- `bPow`, `endLhs`, `rootInCell`
example (p : List PQ) : bPow p 0 = [1] := rfl
example (p : List PQ) (k : ℕ) : bPow p (k + 1) = bMul (bPow p k) p := rfl
example (inp : AlgInput) (G : List PQ) : endLhs inp G = (let n := G.length - 1
    (List.range (n + 1)).foldr
      (fun k acc => bAdd (bScale (G.getD k 0 * inp.den ^ (n - k)) (bPow inp.num k)) acc) []) := rfl
example (s : PQ) (r : ℚ) : rootInCell s (.pt r) = (s.eval r == 0) := rfl
example (s : PQ) (l u : ℚ) : rootInCell s (.ivl l u) = decide (s.eval l * s.eval u < 0) := rfl
-- D-EC2: `checkEnd`
example (inp : AlgInput) (E : PQ) (c : Cell) (w : EndCert) : checkEnd inp E c w = (let n := w.G.length - 1
    decide (1 ≤ n) && w.G.getLastD 0 != 0 &&
    (bAdd (endLhs inp w.G) (bScale (-1) (bMul w.H (curveList inp.C)))).all (· == 0) &&
    E == w.s * w.sE && w.su * w.s + w.sv * CompPoly.CPolynomial.derivative w.s == 1 && rootInCell w.s c &&
    w.G.getLastD 0 == w.s ^ w.d * w.q && w.qu * w.s + w.qv * w.q == 1 &&
    w.j.length == n && w.qs.length == n &&
    (List.range n).all fun k =>
      w.G.getD k 0 == w.s ^ w.j.getD k 0 * w.qs.getD k 0 &&
      (w.G.getD k 0 == 0 || decide (w.d < w.j.getD k 0 + (n - k)))) := rfl

-- limit_left_of_integrable
theorem limit_left_of_integrable :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c),
    ∃ L, Tendsto F (𝓝[>] a) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in a..c, f t = F c - L :=
  @_root_.Risch.Analytic.AC4.EP.limit_left_of_integrable
example : type_of% @limit_left_of_integrable.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.limit_left_of_integrable.{u} := rfl
#same_binders limit_left_of_integrable _root_.Risch.Analytic.AC4.EP.limit_left_of_integrable

-- limit_right_of_integrable
theorem limit_right_of_integrable :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {F f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hF : ∀ t ∈ Ioo a b, HasDerivAt F (f t) t) (hi : ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b),
    ∃ L, Tendsto F (𝓝[<] b) (𝓝 L) ∧ ∀ c ∈ Ioo a b, ∫ t in c..b, f t = L - F c :=
  @_root_.Risch.Analytic.AC4.EP.limit_right_of_integrable
example : type_of% @limit_right_of_integrable.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.limit_right_of_integrable.{u} := rfl
#same_binders limit_right_of_integrable _root_.Risch.Analytic.AC4.EP.limit_right_of_integrable

-- fujiwara
theorem fujiwara :
    ∀ {n : ℕ} (c : ℕ → ℂ) (hn : c n ≠ 0) {M : ℝ} (hM : 0 ≤ M) (hc : ∀ k < n, ‖c k / c n‖ ≤ M ^ (n - k)) {z : ℂ}
    (hz : ∑ k ∈ Finset.range (n + 1), c k * z ^ k = 0),
    ‖z‖ ≤ 2 * M :=
  @_root_.Risch.Analytic.AC4.EP.fujiwara
example : type_of% @fujiwara = type_of% @_root_.Risch.Analytic.AC4.EP.fujiwara := rfl
#same_binders fujiwara _root_.Risch.Analytic.AC4.EP.fujiwara

-- integrable_left_of_bound
theorem integrable_left_of_bound :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ Ioo a b, t - a < δ → ‖f t‖ ≤ K * (t - a) ^ (-α)),
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume a c :=
  @_root_.Risch.Analytic.AC4.EP.integrable_left_of_bound
example : type_of% @integrable_left_of_bound.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.integrable_left_of_bound.{u} := rfl
#same_binders integrable_left_of_bound _root_.Risch.Analytic.AC4.EP.integrable_left_of_bound

-- integrable_right_of_bound
theorem integrable_right_of_bound :
    ∀ {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] {f : ℝ → V} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Ioo a b)) {δ K α : ℝ} (hδ : 0 < δ) (hα : α < 1)
    (hb : ∀ t ∈ Ioo a b, b - t < δ → ‖f t‖ ≤ K * (b - t) ^ (-α)),
    ∀ c ∈ Ioo a b, IntervalIntegrable f volume c b :=
  @_root_.Risch.Analytic.AC4.EP.integrable_right_of_bound
example : type_of% @integrable_right_of_bound.{u} = type_of% @_root_.Risch.Analytic.AC4.EP.integrable_right_of_bound.{u} := rfl
#same_binders integrable_right_of_bound _root_.Risch.Analytic.AC4.EP.integrable_right_of_bound

-- checkEnd_bound
theorem checkEnd_bound :
    ∀ {inp : AlgInput} {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) {c : Cell} (hc : g.lo = some c ∨ g.hi = some c) {cert : EndCert}
    (hce : checkEnd inp E c cert = true),
    ∃ δ > 0, ∃ K α : ℝ, α < 1 ∧ ∀ Y : ℂ → ℂ, ∀ t ∈ g.set E, |t - cellRoot E c| < δ →
      (fibreC inp.C t).IsRoot (Y t) → ‖gFn inp Y t‖ ≤ K * |t - cellRoot E c| ^ (-α) :=
  @_root_.Risch.Analytic.AC4.EP.checkEnd_bound
example : type_of% @checkEnd_bound = type_of% @_root_.Risch.Analytic.AC4.EP.checkEnd_bound := rfl
#same_binders checkEnd_bound _root_.Risch.Analytic.AC4.EP.checkEnd_bound

-- endpoint_left_MC
theorem endpoint_left_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cl : Cell} (hlo : g.lo = some cl) {cert : EndCert}
    (hce : checkEnd inp E cl cert = true),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, (gFn inp Y s).re = F t - L :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_left_MC
example : type_of% @endpoint_left_MC = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_left_MC := rfl
#same_binders endpoint_left_MC _root_.Risch.Analytic.AC4.EP.endpoint_left_MC

-- endpoint_right_MC
theorem endpoint_right_MC :
    ∀ {inp : AlgInput} (hv : inp.C.Valid = true) (a : AlgAntider2) (h : Risch.GC.C6c7.integrateMC inp = .integral a)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs) {c : ℝ}
    (hc : (fibreC inp.C ((g.sample : ℚ) : ℝ)).IsRoot (c : ℂ)) {cr : Cell} (hhi : g.hi = some cr) {cert : EndCert}
    (hce : checkEnd inp E cr cert = true),
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ Y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, (Y t).im = 0) ∧
      ∃ F : ℝ → ℝ, (∀ t ∈ g.set E, HasDerivAt F (gFn inp Y t).re t) ∧
        ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
          ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), (gFn inp Y s).re = L - F t :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_right_MC
example : type_of% @endpoint_right_MC = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_right_MC := rfl
#same_binders endpoint_right_MC _root_.Risch.Analytic.AC4.EP.endpoint_right_MC

-- endpoint_left_form3
theorem endpoint_left_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) {cl : Cell} (hlo : g.lo = some cl)
    {cert : EndCert} (hce : checkEnd inp E cl cert = true) {F : ℝ → ℝ}
    (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t),
    ∃ L : ℝ, Tendsto F (𝓝[>] (cellRoot E cl)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in (cellRoot E cl)..t, realValAt s e = F t - L :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_left_form3
example : type_of% @endpoint_left_form3 = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_left_form3 := rfl
#same_binders endpoint_left_form3 _root_.Risch.Analytic.AC4.EP.endpoint_left_form3

-- endpoint_right_form3
theorem endpoint_right_form3 :
    ∀ {e : Expr} {p : XYProblem} (hp : toXY e = some p) {inp : AlgInput} (hi : inpOf3 p = some inp)
    (hs : checkSrc3 p inp = true) {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap}
    (hg : g ∈ gs) (hpos : 0 < aAt p ((g.sample : ℚ) : ℝ))
    (hd : ∀ t ∈ g.set E, (Risch.Printed.DExpr.ofExpr e).DefinedAt (fun _ => 0) t) {cr : Cell} (hhi : g.hi = some cr)
    {cert : EndCert} (hce : checkEnd inp E cr cert = true) {F : ℝ → ℝ}
    (hF : ∀ t ∈ g.set E, HasDerivAt F (realValAt t e) t),
    ∃ L : ℝ, Tendsto F (𝓝[<] (cellRoot E cr)) (𝓝 L) ∧
      ∀ t ∈ g.set E, ∫ s in t..(cellRoot E cr), realValAt s e = L - F t :=
  @_root_.Risch.Analytic.AC4.EP.endpoint_right_form3
example : type_of% @endpoint_right_form3 = type_of% @_root_.Risch.Analytic.AC4.EP.endpoint_right_form3 := rfl
#same_binders endpoint_right_form3 _root_.Risch.Analytic.AC4.EP.endpoint_right_form3

end Adr68CheckEP

end
