import Risch.Jac.Bounds
import Risch.Jac.RunSpec

/-!
# ADR 0023's signed-off statements, machine-checked against the repository

The statements of ADR 0023 (signed off 2026-11-12 as v3 final, Appendix A) proved so far: V7
(`kernel_padic`) and V21 (`kernel_padic_nonvacuous`), stage J1–J4; V1 (`cadd_valid`), V2
(`reduceStep_div`), V3 (`compose_div`) and V4 (`chain_div`), stage J5a; V5 (`trager_step_odd`),
stage J5; V6 (`principal_descent`, as amended 2026-11-13), stage J5j; V8 (`divisor_facts`), stages
J5b–J5h; V9–V20, stage J5i. All 21 statements. Each copy is the signed-off text,
proved by the repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0020's check). If a repository statement drifts from its
signed-off text, this file stops compiling. The file grows with each stage. Negative control:
`scripts/test_adr23_statements.py`. Docstrings are not compared.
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

open Polynomial

namespace Risch.Jac.Adr23Statements

-- kernel_padic: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem kernel_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g d M : ℕ} (hdg : d ≤ g) (hM : 1 ≤ M)
    {f A B : Polynomial ℤ_[p]} (hf : f.natDegree = 2 * g + 1)
    (hfo : Odd (f.map (PadicInt.toZMod (p := p))).natDegree)
    (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => PadicInt.toZMod (x i))
    (Y : Fin d → PowerSeries ℤ_[p])
    (hY : ∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) :
      PowerSeries ℤ_[p]))
    (hYu : ∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0)
    (τ : Fin d → ℤ_[p]) (hτ : ∀ i, PadicInt.toZMod (τ i) = 0) (hτ0 : τ ≠ 0)
    (u u' : Fin d → PowerSeries ℤ_[p]) (hu : ∀ i, IsUnit (u i))
    (hU : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) +
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        (((Polynomial.X - Polynomial.C (τ i)) ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u i)
    (hι : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) -
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        ((Polynomial.X ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u' i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d * M)) : False := by
  exact _root_.Risch.Jac.kernel_padic hp2 hdg hM hf hfo x hx Y hY hYu τ hτ hτ0 u u' hu hU hι hinf

example : type_of% @kernel_padic = type_of% @_root_.Risch.Jac.kernel_padic := rfl
#same_binders kernel_padic _root_.Risch.Jac.kernel_padic

-- kernel_padic_nonvacuous: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem kernel_padic_nonvacuous [Fact (Nat.Prime 3)] :
    ∃ (x : Fin 1 → ℤ_[3]) (Y : Fin 1 → PowerSeries ℤ_[3]) (τ : Fin 1 → ℤ_[3])
      (u u' : Fin 1 → PowerSeries ℤ_[3]) (A B : Polynomial ℤ_[3]),
      let f : Polynomial ℤ_[3] := Polynomial.X ^ 5 - Polynomial.X + 1
      f.natDegree = 2 * 2 + 1 ∧ Odd (f.map (PadicInt.toZMod (p := 3))).natDegree ∧
      (Function.Injective fun i => PadicInt.toZMod (x i)) ∧
      (∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) :
        PowerSeries ℤ_[3])) ∧
      (∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0) ∧
      (∀ i, PadicInt.toZMod (τ i) = 0) ∧ τ = 0 ∧ (∀ i, IsUnit (u i)) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) +
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          (((Polynomial.X - Polynomial.C (τ i)) ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u i) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) -
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          ((Polynomial.X ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u' i) ∧
      (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (1 * 1) := by
  exact _root_.Risch.Jac.kernel_padic_nonvacuous

example : type_of% @kernel_padic_nonvacuous = type_of% @_root_.Risch.Jac.kernel_padic_nonvacuous := rfl
#same_binders kernel_padic_nonvacuous _root_.Risch.Jac.kernel_padic_nonvacuous

section J5a

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly
open Classical

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- cadd_valid: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem cadd_valid {K : Type} [Field K] [DecidableEq K] {g : ℕ} {P : Poly K}
    (hP : (CPolynomial.toPoly P).natDegree = 2 * g + 1) {D₁ D₂ : MP K}
    (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :
    (cadd g P D₁ D₂).Valid P ∧ (cadd g P D₁ D₂).u.natDegree ≤ g := by
  exact _root_.Risch.Jac.cadd_valid hP h₁ h₂

example : type_of% @cadd_valid = type_of% @_root_.Risch.Jac.cadd_valid := rfl
#same_binders cadd_valid _root_.Risch.Jac.cadd_valid

-- reduceStep_div: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem reduceStep_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D : MP (QF d)) (hD : D.Valid (polyQF d inp.P))
    (hdeg : genus inp.P < D.u.natDegree) :
    ∃ h : L, HasDivG hc R h (mpDiv σ (reduceStep (polyQF d inp.P) D) - mpDiv σ D) := by
  exact _root_.Risch.Jac.reduceStep_div hc hodd R σ D hD hdeg

example : type_of% @reduceStep_div = type_of% @_root_.Risch.Jac.reduceStep_div := rfl
#same_binders reduceStep_div _root_.Risch.Jac.reduceStep_div

-- compose_div: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem compose_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D₁ D₂ : MP (QF d)) (h₁ : D₁.Valid (polyQF d inp.P))
    (h₂ : D₂.Valid (polyQF d inp.P)) :
    ∃ h : L, HasDivG hc R h
      (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (compose (polyQF d inp.P) D₁ D₂)) := by
  exact _root_.Risch.Jac.compose_div hc hodd R σ D₁ D₂ h₁ h₂

example : type_of% @compose_div = type_of% @_root_.Risch.Jac.compose_div := rfl
#same_binders compose_div _root_.Risch.Jac.compose_div

-- chain_div: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem chain_div {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((c.jp.m : ℤ) • mpDiv σ (resDiv inp.P c.res) -
        (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) := by
  exact _root_.Risch.Jac.chain_div h R σ

example : type_of% @chain_div = type_of% @_root_.Risch.Jac.chain_div := rfl
#same_binders chain_div _root_.Risch.Jac.chain_div

-- trager_step_odd: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem trager_step_odd {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare res.d)] (σ : QF res.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w
      ((M : ℤ) • mpDiv σ (resDiv inp.P res)) := by
  exact _root_.Risch.Jac.trager_step_odd hc R σ he

example : type_of% @trager_step_odd = type_of% @_root_.Risch.Jac.trager_step_odd := rfl
#same_binders trager_step_odd _root_.Risch.Jac.trager_step_odd

-- principal_descent: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final; amended at the
-- build, signed off by the lead 2026-11-13: `hodd` added, `hEc`, `hBc` dropped)
theorem principal_descent {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P))
    {d : ℚ} [Fact (¬ IsSquare d)] (E B : MP (QF d)) (hE : E.Valid (polyQF d inp.P))
    (hB : B.Valid (polyQF d inp.P))
    (N : ℕ) (R : HypRealization inp C L) (σ : QF d →+* C)
    (hprin : ∃ h : L, HasDivG hc R h ((N : ℤ) • (mpDiv σ E - mpDiv σ B))) :
    ∃ A B₁ : Poly (QF d), (A ≠ 0 ∨ B₁ ≠ 0) ∧
      ((∀ i, (E.u.coeff i).im = 0 ∧ (E.v.coeff i).im = 0 ∧ (B.u.coeff i).im = 0 ∧
          (B.v.coeff i).im = 0) → ∀ i, (A.coeff i).im = 0 ∧ (B₁.coeff i).im = 0) ∧
      ∀ (C' L' : Type) [Field C'] [IsAlgClosed C'] [CharZero C'] [Field L'] [Differential L']
        [Algebra C' L'] (R' : HypRealization inp C' L') (σ' : QF d →+* C'),
        HasDivG hc R'
          ((Polynomial.aeval R'.x ((CPolynomial.toPoly A).map σ') +
              Polynomial.aeval R'.x ((CPolynomial.toPoly B₁).map σ') * R'.y) /
            Polynomial.aeval R'.x ((CPolynomial.toPoly B.u).map σ') ^ N)
          ((N : ℤ) • (mpDiv σ' E - mpDiv σ' B)) := by
  exact _root_.Risch.Jac.principal_descent hc hodd E B hE hB N R σ hprin

example : type_of% @principal_descent = type_of% @_root_.Risch.Jac.principal_descent := rfl
#same_binders principal_descent _root_.Risch.Jac.principal_descent

-- divisor_facts: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem divisor_facts {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N)
    (hprin : ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by
  exact _root_.Risch.Jac.divisor_facts h R σ N hN hprin

example : type_of% @divisor_facts = type_of% @_root_.Risch.Jac.divisor_facts := rfl
#same_binders divisor_facts _root_.Risch.Jac.divisor_facts

end J5a

section J5i

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly
open Classical

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- checkJac_infinite_order: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem checkJac_infinite_order {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  exact _root_.Risch.Jac.checkJac_infinite_order h R σ N hN

example : type_of% @checkJac_infinite_order = type_of% @_root_.Risch.Jac.checkJac_infinite_order := rfl
#same_binders checkJac_infinite_order _root_.Risch.Jac.checkJac_infinite_order

-- checkJac_not_elementary: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem checkJac_not_elementary {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  exact _root_.Risch.Jac.checkJac_not_elementary h R

example : type_of% @checkJac_not_elementary = type_of% @_root_.Risch.Jac.checkJac_not_elementary := rfl
#same_binders checkJac_not_elementary _root_.Risch.Jac.checkJac_not_elementary

-- rischJac_sound: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischJac prodA prodL prodK prodT prodR b inp).Holds R := by
  exact _root_.Risch.Jac.rischJac_sound prodA prodL prodK prodT prodR b inp R

example : type_of% @rischJac_sound = type_of% @_root_.Risch.Jac.rischJac_sound := rfl
#same_binders rischJac_sound _root_.Risch.Jac.rischJac_sound

-- rischJac_base: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds)
    (inp : HypInput) {r : TorResult K inp} (hr : rischTor prodA prodL prodK prodT inp = r)
    (hnr : ∀ a b c t, r ≠ .refused a b c t) :
    rischJac prodA prodL prodK prodT prodR b inp = .base r := by
  exact _root_.Risch.Jac.rischJac_base prodA prodL prodK prodT prodR b inp hr hnr

example : type_of% @rischJac_base = type_of% @_root_.Risch.Jac.rischJac_base := rfl
#same_binders rischJac_base _root_.Risch.Jac.rischJac_base

-- rischJac_noCertificate_iff: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_noCertificate_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b) ↔
      torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  exact _root_.Risch.Jac.rischJac_noCertificate_iff prodA prodL prodK prodT prodR b inp hr hrr hres hc

example : type_of% @rischJac_noCertificate_iff = type_of% @_root_.Risch.Jac.rischJac_noCertificate_iff := rfl
#same_binders rischJac_noCertificate_iff _root_.Risch.Jac.rischJac_noCertificate_iff

-- rischJac_noCertificate_src: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_noCertificate_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b b' : SearchBounds) (inp : HypInput) (r : TorResult K inp) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') →
      b' = b ∧ rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d),
          torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  exact _root_.Risch.Jac.rischJac_noCertificate_src prodA prodL prodK prodT prodR b b' inp r

example : type_of% @rischJac_noCertificate_src = type_of% @_root_.Risch.Jac.rischJac_noCertificate_src := rfl
#same_binders rischJac_noCertificate_src _root_.Risch.Jac.rischJac_noCertificate_src

-- rischJac_torsion_src: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_torsion_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) (r : TorResult K inp) (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) →
      rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d), torsionOrder inp res b.maxN = some n := by
  exact _root_.Risch.Jac.rischJac_torsion_src prodA prodL prodK prodT prodR b inp r n

example : type_of% @rischJac_torsion_src = type_of% @_root_.Risch.Jac.rischJac_torsion_src := rfl
#same_binders rischJac_torsion_src _root_.Risch.Jac.rischJac_torsion_src

-- rischJac_torsion_iff: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem rischJac_torsion_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) ↔
      torsionOrder inp res b.maxN = some n := by
  exact _root_.Risch.Jac.rischJac_torsion_iff prodA prodL prodK prodT prodR b inp hr hrr hres hc n

example : type_of% @rischJac_torsion_iff = type_of% @_root_.Risch.Jac.rischJac_torsion_iff := rfl
#same_binders rischJac_torsion_iff _root_.Risch.Jac.rischJac_torsion_iff

-- torsionOrder_spec: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem torsionOrder_spec {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (maxN n : ℕ) :
    (torsionOrder inp res maxN = some n ↔
      1 ≤ n ∧ n ≤ maxN ∧
      (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u = 1 ∧
      ∀ n', 1 ≤ n' → n' < n →
        (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n').u ≠ 1) ∧
    (torsionOrder inp res maxN = some n → ∀ (R : HypRealization inp C L) (σ : QF res.d →+* C),
      ∃ w : L, HasDivG (checkCurve_of_checkRes hc) R w
        ((n : ℤ) • mpDiv σ (resDiv inp.P res))) := by
  exact _root_.Risch.Jac.torsionOrder_spec hc maxN n

example : type_of% @torsionOrder_spec = type_of% @_root_.Risch.Jac.torsionOrder_spec := rfl
#same_binders torsionOrder_spec _root_.Risch.Jac.torsionOrder_spec

-- searchJac_none_iff: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem searchJac_none_iff (b : SearchBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] (hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ))) :
    searchJac b inp res = none ↔
      ∀ p ≤ b.maxP, ∀ (hp : Nat.Prime p), ∀ s ∈ sqrtsFor p inp res,
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        ∀ Dbar, redMP p s (resDiv inp.P res) = some Dbar →
        ∀ m, ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuel p (genus inp.P)) = some m →
          ∀ t < (shiftMenu res.d inp.P).length, ∀ k ≤ b.maxK,
            checkJac inp ⟨res, ⟨p, s, k, m, t⟩⟩ = false := by
  exact _root_.Risch.Jac.searchJac_none_iff b inp res hd

example : type_of% @searchJac_none_iff = type_of% @_root_.Risch.Jac.searchJac_none_iff := rfl
#same_binders searchJac_none_iff _root_.Risch.Jac.searchJac_none_iff

-- checkJac_consistent: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem checkJac_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  exact _root_.Risch.Jac.checkJac_consistent h hK

example : type_of% @checkJac_consistent = type_of% @_root_.Risch.Jac.checkJac_consistent := rfl
#same_binders checkJac_consistent _root_.Risch.Jac.checkJac_consistent

-- exists_realization_jac: text of ADR 0023 Appendix A (signed off 2026-11-12, v3 final)
theorem exists_realization_jac [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  exact _root_.Risch.Jac.exists_realization_jac h C σ

example : type_of% @exists_realization_jac = type_of% @_root_.Risch.Jac.exists_realization_jac := rfl
#same_binders exists_realization_jac _root_.Risch.Jac.exists_realization_jac

end J5i

end Risch.Jac.Adr23Statements
