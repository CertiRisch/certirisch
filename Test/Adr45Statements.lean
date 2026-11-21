import Risch

/-!
# ADR 0045's signed-off statements, machine-checked against the repository

The statements of ADR 0045 (R1, routing to the general-curve runs; signed off by the lead as draft
v2, 2026-11-21), Appendix A: GC-S1–GC-S7 (all of them). Each copy is the signed-off text, proved by
the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0043's check; universe-polymorphic statements are compared at
universe `0`). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr45_statements.py`. Docstrings are not compared.
-/

universe u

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


namespace Adr45Check

open Risch Risch.Build Risch.Route Risch.G0 Risch.G0F Risch.G0F.Route Risch.GC Risch.GCInt Risch.GCRoute
open CompPoly Polynomial
open scoped Differential

-- routeExpr6_base_of_not_trigger (GC-S1): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem routeExpr6_base_of_not_trigger (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (h : gcTrigger (routeExpr5 pr pr2 prF e) = false) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  exact _root_.Risch.GCRoute.routeExpr6_base_of_not_trigger (pr := pr) (pr2 := pr2) (prF := prF) (prG := prG) (e := e) (h := h)

example : type_of% @routeExpr6_base_of_not_trigger = type_of% @_root_.Risch.GCRoute.routeExpr6_base_of_not_trigger := rfl
#same_binders routeExpr6_base_of_not_trigger _root_.Risch.GCRoute.routeExpr6_base_of_not_trigger

-- routeExpr6_base_of_verdict (GC-S2): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem routeExpr6_base_of_verdict (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) {b : Bool} (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    routeExpr6 pr pr2 prF prG e = .base (routeExpr5 pr pr2 prF e) := by
  exact _root_.Risch.GCRoute.routeExpr6_base_of_verdict (pr := pr) (pr2 := pr2) (prF := prF) (prG := prG) (e := e) (b := b) (h := h)

example : type_of% @routeExpr6_base_of_verdict = type_of% @_root_.Risch.GCRoute.routeExpr6_base_of_verdict := rfl
#same_binders routeExpr6_base_of_verdict _root_.Risch.GCRoute.routeExpr6_base_of_verdict

-- routeExpr6_verdict_of (GC-S3): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem routeExpr6_verdict_of (pr : Producers) (pr2 : Producers2) (prF : ProducerF)
    (prG : ProducerGC) (e : Expr) (b : Bool) (h : (routeExpr5 pr pr2 prF e).verdict = some b) :
    (routeExpr6 pr pr2 prF prG e).verdict = some b := by
  exact _root_.Risch.GCRoute.routeExpr6_verdict_of (pr := pr) (pr2 := pr2) (prF := prF) (prG := prG) (e := e) (b := b) (h := h)

example : type_of% @routeExpr6_verdict_of = type_of% @_root_.Risch.GCRoute.routeExpr6_verdict_of := rfl
#same_binders routeExpr6_verdict_of _root_.Risch.GCRoute.routeExpr6_verdict_of

-- routeExpr6_gc (GC-S4): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem routeExpr6_gc (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (p : XYProblem) (hp : toXY e = some p) (st : GCStored) (r : GResult5b (inpOf p st))
    (h : routeExpr6 pr pr2 prF prG e = .gc p hp st r) :
    gcTrigger (routeExpr5 pr pr2 prF e) = true ∧ (routeExpr5 pr pr2 prF e).verdict = none ∧
      ∃ c, prG p = some (st, c) ∧ checkSrcGC p st = true ∧ checkDegGC p st = true ∧
        r = rischGC5b (fun _ => c) (inpOf p st) ∧ gcAnswer r = true := by
  exact _root_.Risch.GCRoute.routeExpr6_gc (pr := pr) (pr2 := pr2) (prF := prF) (prG := prG) (e := e) (p := p) (hp := hp) (st := st) (r := r) (h := h)

example : type_of% @routeExpr6_gc = type_of% @_root_.Risch.GCRoute.routeExpr6_gc := rfl
#same_binders routeExpr6_gc _root_.Risch.GCRoute.routeExpr6_gc

-- irreducible_of_checkDegGC (GC-S5): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem irreducible_of_checkDegGC (p : XYProblem) (st : GCStored) (h : checkDegGC p st = true)
    (hn : 1 ≤ p.n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    Irreducible ((X : (RatFunc C)[X]) ^ p.n -
      Polynomial.C (algebraMap C[X] (RatFunc C) ((CPolynomial.toPoly (curveT p)).map
        (algebraMap ℚ C)))) := by
  exact _root_.Risch.GCRoute.irreducible_of_checkDegGC (p := p) (st := st) (h := h) (hn := hn) (C := C)

example : type_of% @irreducible_of_checkDegGC.{0} = type_of% @_root_.Risch.GCRoute.irreducible_of_checkDegGC.{0} := rfl
#same_binders irreducible_of_checkDegGC _root_.Risch.GCRoute.irreducible_of_checkDegGC

-- gc_bridge (GC-S6): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem gc_bridge {L : Type u} [Field L] [Differential L] (C : Type u) [Field C] [IsAlgClosed C]
    [CharZero C] [Algebra C L] [CharZero L] (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (e : Expr) (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) (p : XYProblem) (hp : toXY e = some p) (st : GCStored)
    (hs : checkSrcGC p st = true) (hd : checkDegGC p st = true) :
    ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : GReal (inpOf p st) C K, ((R.gVal : K) : L) = e.eval S X ∧
        (HasElementaryIntegralAnyConstants L (e.eval S X) →
          HasElementaryIntegralAnyConstants K R.gVal) := by
  exact _root_.Risch.GCRoute.gc_bridge (L := L) (C := C) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (e := e) (hgen := hgen) (hdef := hdef) (p := p) (hp := hp) (st := st) (hs := hs) (hd := hd)

example : type_of% @gc_bridge.{0} = type_of% @_root_.Risch.GCRoute.gc_bridge.{0} := rfl
#same_binders gc_bridge _root_.Risch.GCRoute.gc_bridge

-- routeExpr6_sound (GC-S7): text of ADR 0045 Appendix A (signed off 2026-11-21, draft v2)
theorem routeExpr6_sound {L : Type u} [Field L] [Differential L] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L] [CharZero L] (pr : Producers) (pr2 : Producers2)
    (prF : ProducerF) (prG : ProducerGC) (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (routeExpr6 pr pr2 prF prG e).Holds C S X := by
  exact _root_.Risch.GCRoute.routeExpr6_sound (L := L) (C := C) (pr := pr) (pr2 := pr2) (prF := prF) (prG := prG) (e := e) (hconst := hconst) (hC := hC) (S := S) (X := X) (hX := hX) (hgen := hgen) (hdef := hdef)

example : type_of% @routeExpr6_sound.{0} = type_of% @_root_.Risch.GCRoute.routeExpr6_sound.{0} := rfl
#same_binders routeExpr6_sound _root_.Risch.GCRoute.routeExpr6_sound

end Adr45Check
