import Risch

/-!
# ADR 0023's signed-off statements, machine-checked against the repository

The statements of ADR 0023 (signed off 2026-11-12 as v3 final, Appendix A) proved so far: V7
(`kernel_padic`) and V21 (`kernel_padic_nonvacuous`), stage J1–J4. Each copy is the signed-off text,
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

end Risch.Jac.Adr23Statements
