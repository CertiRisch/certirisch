import Risch.Tor.Run

/-!
# ADR 0020's signed-off statements, machine-checked against the repository

The statements of ADR 0020 (signed off 2026-11-11, draft v2, Appendix A; U6 amended with `hnd`
on 2026-11-11, found during the build) proved so far: U1 (`model_spec`), U2 (`toPoint_addPt`),
U3 (`kernel_torsion_free`), U4 (`checkTor_infinite_order`), U5 (`trager_step`), U6 (`abel_jacobi`, as amended), U7–U11 (`rischTor_sound`, `rischTor_base`,
`rischTor_refused_iff`, `checkTor_consistent`, `exists_realization_tor`): all of ADR 0020's statements.
Each copy is the signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0017's check). If a
repository statement drifts from its signed-off text, this file stops compiling. The file grows
with each stage. Negative control: `scripts/test_adr20_statements.py`. Docstrings are not
compared.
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

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor
open scoped Differential

namespace Risch.Tor.Adr20Statements

section Statements

open Classical

-- model_spec: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem model_spec {inp : HypInput} {c : TorCert} (h : checkTorCurve inp c = true)
    (F : Type*) [Field F] [CharZero F] :
    (model inp.P).toW.Δ ≠ 0 ∧
    ∀ x y : F, y ^ 2 = Polynomial.eval₂ (algebraMap ℚ F) x ((numQ inp.P)) →
      ((model inp.P).toW.baseChange F).toAffine.Equation
        ((model inp.P).c₃ * x) ((model inp.P).c₃ * y) := by
  exact _root_.Risch.Tor.model_spec (inp := inp) (c := c) (h := h) (F := F)

example : type_of% @model_spec.{u} = type_of% @_root_.Risch.Tor.model_spec.{u} := rfl
#same_binders model_spec _root_.Risch.Tor.model_spec

-- toPoint_addPt: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem toPoint_addPt {d : ℚ} [Fact (¬ IsSquare d)] (M : Model) (hΔ : M.toW.Δ ≠ 0)
    {P Q : Pt d} (hP : ∀ x y, P = some (x, y) →
      (M.toW.baseChange (QF d)).toAffine.Nonsingular x y)
    (hQ : ∀ x y, Q = some (x, y) → (M.toW.baseChange (QF d)).toAffine.Nonsingular x y) :
    toPoint M (addPt M P Q) = toPoint M P + toPoint M Q := by
  exact _root_.Risch.Tor.toPoint_addPt (d := d) (M := M) (hΔ := hΔ) (P := P) (Q := Q) (hP := hP) (hQ := hQ)

example : type_of% @toPoint_addPt = type_of% @_root_.Risch.Tor.toPoint_addPt := rfl
#same_binders toPoint_addPt _root_.Risch.Tor.toPoint_addPt

-- kernel_torsion_free: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem kernel_torsion_free {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (W : WeierstrassCurve ℚ_[p])
    (hW : W.a₁ = 0 ∧ W.a₃ = 0 ∧ ‖W.a₂‖ ≤ 1 ∧ ‖W.a₄‖ ≤ 1 ∧ ‖W.a₆‖ ≤ 1)
    {x y : ℚ_[p]} (h : W.toAffine.Nonsingular x y) (hx : 1 < ‖x‖)
    {n : ℕ} (hn : 1 ≤ n)
    (htor : n • (WeierstrassCurve.Affine.Point.some x y h : W.toAffine.Point) = 0) : False := by
  exact _root_.Risch.Tor.kernel_torsion_free (p := p) (hp := hp) (W := W) (hW := hW) (x := x) (y := y) (h := h) (hx := hx) (n := n) (hn := hn) (htor := htor)

example : type_of% @kernel_torsion_free = type_of% @_root_.Risch.Tor.kernel_torsion_free := rfl
#same_binders kernel_torsion_free _root_.Risch.Tor.kernel_torsion_free

-- checkTor_infinite_order: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem checkTor_infinite_order {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (N : ℕ) (hN : 1 ≤ N) :
    haveI := checkTor_fact h
    N • toPoint (model inp.P) (pointS inp c) ≠ 0 := by
  exact _root_.Risch.Tor.checkTor_infinite_order (inp := inp) (c := c) (h := h) (N := N) (hN := hN)

example : type_of% @checkTor_infinite_order = type_of% @_root_.Risch.Tor.checkTor_infinite_order := rfl
#same_binders checkTor_infinite_order _root_.Risch.Tor.checkTor_infinite_order

section U6

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- abel_jacobi: text of ADR 0020 Appendix A (signed off 2026-11-11; amended with hnd the same day)
theorem abel_jacobi {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (h3 : pdeg inp.P = 3) (R : HypRealization inp C L)
    (pts : List (C × C × ℤ))
    (hpts : ∀ q ∈ pts, q.2.1 ^ 2 = Polynomial.eval q.1 (Pk (C := C) inp) ∧ q.2.1 ≠ 0)
    (hnd : (pts.map (·.1)).Nodup)
    {m : ℕ} {w : L} (hw : w ≠ 0)
    (hord : ∀ q ∈ pts, ordAt hc R q.1 q.2.1 w = m * q.2.2 ∧ ordAt hc R q.1 (-q.2.1) w = -(m * q.2.2))
    (hrest : ∀ q : Place inp C, IsUsed hc q →
      (∀ r ∈ pts, q.s ≠ algebraMap C (LaurentSeries C) r.1 + T) → (q.phi hc R w).order = 0) :
    m • (pts.map fun q => (2 * q.2.2) • mkPt ((model inp.P).toW.baseChange C)
        ((model inp.P).c₃ * q.1) ((model inp.P).c₃ * q.2.1)).sum = 0 := by
  exact _root_.Risch.Tor.abel_jacobi (hc := hc) (h3 := h3) (R := R) (pts := pts) (hpts := hpts) (hnd := hnd) (m := m) (w := w) (hw := hw) (hord := hord) (hrest := hrest)

example : type_of% @abel_jacobi.{u} = type_of% @_root_.Risch.Tor.abel_jacobi.{u} := rfl
#same_binders abel_jacobi _root_.Risch.Tor.abel_jacobi

end U6

section S4

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- trager_step: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem trager_step {inp : HypInput} {c : TorCert} (h : checkTor inp c = true)
    (R : HypRealization inp C L) (σ : QF c.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (m : ℕ) (w : L), 1 ≤ m ∧ w ≠ 0 ∧
      (∀ pl ∈ c.places,
        ordAt (checkTor_curve h)
          R (σ pl.α) (σ pl.β) w = m * pl.n ∧
        ordAt (checkTor_curve h)
          R (σ pl.α) (-σ pl.β) w = -(m * pl.n)) ∧
      (∀ q : Place inp C, IsUsed (checkTor_curve h) q →
        (∀ pl ∈ c.places, q.s ≠ algebraMap C (LaurentSeries C) (σ pl.α) + T) →
        (q.phi (checkTor_curve h) R w).order = 0) := by
  exact _root_.Risch.Tor.trager_step (h := h) (R := R) (σ := σ) (he := he)

example : type_of% @trager_step.{u} = type_of% @_root_.Risch.Tor.trager_step.{u} := rfl
#same_binders trager_step _root_.Risch.Tor.trager_step

-- rischTor_sound: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem rischTor_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischTor prodA prodL prodK prodT inp).Holds R := by
  exact _root_.Risch.Tor.rischTor_sound (prodA := prodA) (prodL := prodL) (prodK := prodK) (prodT := prodT) (inp := inp) (R := R)

example : type_of% @rischTor_sound.{u} = type_of% @_root_.Risch.Tor.rischTor_sound.{u} := rfl
#same_binders rischTor_sound _root_.Risch.Tor.rischTor_sound

-- rischTor_base: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem rischTor_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (inp : HypInput) {r : HypKResult K inp} (hr : rischHypK prodA prodL prodK inp = r)
    (hnr : ∀ a b c, r ≠ .refused a b c) :
    rischTor prodA prodL prodK prodT inp = .base r := by
  exact _root_.Risch.Tor.rischTor_base (prodA := prodA) (prodL := prodL) (prodK := prodK) (prodT := prodT) (inp := inp) (hr := hr) (hnr := hnr)

example : type_of% @rischTor_base = type_of% @_root_.Risch.Tor.rischTor_base := rfl
#same_binders rischTor_base _root_.Risch.Tor.rischTor_base

-- rischTor_refused_iff: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem rischTor_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (inp : HypInput) {a b c} (hr :
      rischHypK prodA prodL prodK inp = .refused a b c) :
    (rischTor prodA prodL prodK prodT inp = .refused a b c .noCertificate ↔ prodT inp = none) ∧
    (∀ t, prodT inp = some t →
      (rischTor prodA prodL prodK prodT inp = .refused a b c .checkFails ↔
        checkTor inp t = false)) := by
  exact _root_.Risch.Tor.rischTor_refused_iff (prodA := prodA) (prodL := prodL) (prodK := prodK) (prodT := prodT) (inp := inp) (hr := hr)

example : type_of% @rischTor_refused_iff = type_of% @_root_.Risch.Tor.rischTor_refused_iff := rfl
#same_binders rischTor_refused_iff _root_.Risch.Tor.rischTor_refused_iff

-- checkTor_consistent: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem checkTor_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}
    (h : checkTor inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  exact _root_.Risch.Tor.checkTor_consistent (h := h) (hK := hK)

example : type_of% @checkTor_consistent = type_of% @_root_.Risch.Tor.checkTor_consistent := rfl
#same_binders checkTor_consistent _root_.Risch.Tor.checkTor_consistent

-- exists_realization_tor: text of ADR 0020 Appendix A (signed off 2026-11-11)
theorem exists_realization_tor [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorCert}
    (h : checkTor inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  exact _root_.Risch.Tor.exists_realization_tor (h := h) (C := C) (σ := σ)

example : type_of% @exists_realization_tor = type_of% @_root_.Risch.Tor.exists_realization_tor := rfl
#same_binders exists_realization_tor _root_.Risch.Tor.exists_realization_tor

end S4

end Statements

end Risch.Tor.Adr20Statements
