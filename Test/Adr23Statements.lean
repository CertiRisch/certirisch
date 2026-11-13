import Risch

/-!
# ADR 0023's signed-off statements, machine-checked against the repository

The statements of ADR 0023 (signed off 2026-11-12 as v3 final, Appendix A) proved so far: V7
(`kernel_padic`) and V21 (`kernel_padic_nonvacuous`), stage J1–J4; V1 (`cadd_valid`), V2
(`reduceStep_div`), V3 (`compose_div`) and V4 (`chain_div`), stage J5a; V5 (`trager_step_odd`),
stage J5; V6 (`principal_descent`, as amended 2026-11-13), stage J5j; V8 (`divisor_facts`), stages
J5b–J5h. Each copy is the signed-off text,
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

end Risch.Jac.Adr23Statements
