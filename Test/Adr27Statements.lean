import Risch

/-!
# ADR 0027's signed-off statements, machine-checked against the repository

The statements of ADR 0027 (draft v2, K0–K5 signed off 2026-11-14, Appendix A) proved so far: T1
(`log_congr`), T2 (`log_congr_conj`), T3 (`psum_gen`), T4 (`res_psum`), T5 (`rank_hermite`) and T6
(`kernel_core`), stage K1 (complete); T7 (`kcheck_pattern`), stage K4; T23 (`kcheck_nonvacuous`),
stage K0. Each copy is
the signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0023's check). If a
repository statement drifts from its signed-off text, this file stops compiling. The file grows
with each stage. Negative control: `scripts/test_adr27_statements.py`. Docstrings are not compared.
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

namespace Risch.JacK.Adr27Statements

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac Risch.JacK CompPoly

section K1

variable {p : ℕ} [Fact p.Prime]

local notation "PSQ" => PowerSeries ℚ_[p]
local notation "∂" => PowerSeries.derivative

-- log_congr: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem log_congr (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {P Q L : PSQ}
    (hP0 : PowerSeries.constantCoeff P = 1) (hQ0 : PowerSeries.constantCoeff Q = 1)
    (hQ : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Q - 1))
    (hδ : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (P - Q))
    (hL0 : PowerSeries.constantCoeff L = 0) (hL : P * Q * ∂ L = -(∂ P * Q - P * ∂ Q)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + (P - Q)) := by
  exact _root_.Risch.JacK.log_congr hp2 hμ hP0 hQ0 hQ hδ hL0 hL

example : type_of% @log_congr = type_of% @_root_.Risch.JacK.log_congr := rfl
#same_binders log_congr _root_.Risch.JacK.log_congr

-- log_congr_conj: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem log_congr_conj (hp2 : p ≠ 2) {μ : ℕ} (hμ : 1 ≤ μ) {a : ℚ_[p]} (ha : ‖a‖ = 1)
    {A B L : PSQ} (hA0 : PowerSeries.constantCoeff A = 1) (hB0 : PowerSeries.constantCoeff B = 0)
    (hA : Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (A - 1))
    (hB : Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) B)
    (hL0 : PowerSeries.constantCoeff L = 0)
    (hL : (A ^ 2 - PowerSeries.C a * B ^ 2) * ∂ L = -2 * (A * ∂ B - B * ∂ A)) :
    Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (L + 2 * B) := by
  exact _root_.Risch.JacK.log_congr_conj hp2 hμ ha hA0 hB0 hA hB hL0 hL

example : type_of% @log_congr_conj = type_of% @_root_.Risch.JacK.log_congr_conj := rfl
#same_binders log_congr_conj _root_.Risch.JacK.log_congr_conj

-- rank_hermite: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem rank_hermite {k : Type*} [Field k] {r g t : ℕ} (hg : 1 ≤ g) (c : Fin r → k)
    (hc : Function.Injective c) (m : Fin r → ℕ) (hsum : ∑ i, m i + t ≤ g) (a : (i : Fin r) → Fin (m i) → k)
    (b : Fin t → k) :
    ∃ h : Polynomial k, h.natDegree < g ∧
      (∀ i (j : Fin (m i)), (h.comp (Polynomial.X + Polynomial.C (c i))).coeff j = a i j) ∧
      (∀ j : Fin t, h.coeff (g - 1 - j) = b j) := by
  exact _root_.Risch.JacK.rank_hermite hg c hc m hsum a b

example : type_of% @rank_hermite.{u} = type_of% @_root_.Risch.JacK.rank_hermite.{u} := rfl
#same_binders rank_hermite _root_.Risch.JacK.rank_hermite

-- kernel_core: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem kernel_core {ι : Type*} [Fintype ι] {g : ℕ} (κ : ι → ℚ_[p]) (hκ : ∀ i, ‖κ i‖ = 1)
    (c : ι → Fin g → ℕ → ℚ_[p]) (hc : ∀ i j n, ‖c i j n‖ ≤ 1)
    (ℓ Δ : ι → PSQ) (cols : ι → Finset ℕ)
    (hsupp : ∀ i n, n ∉ cols i → PowerSeries.coeff n (Δ i) = 0)
    (hΔ1 : ∀ i, Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (Δ i))
    (hcong : ∀ μ : ℕ, 1 ≤ μ → (∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-(μ : ℤ))) (Δ i)) →
      ∀ i, Risch.Jac.Padic.Bdd ((p : ℝ) ^ (-((μ : ℤ) + 1))) (ℓ i + Δ i))
    (hsum : ∀ i j, Summable (fun n => c i j n * PowerSeries.coeff n (ℓ i)))
    (hΛ : ∀ j, ∑ i, κ i * ∑' n, c i j n * PowerSeries.coeff n (ℓ i) = 0)
    (hrank : ∀ x : (Σ i, cols i) → ℚ_[p], (∀ col, ‖x col‖ ≤ 1) → (∃ col, ‖x col‖ = 1) →
      ∃ j, ‖∑ col, κ col.1 * c col.1 j col.2 * x col‖ = 1) :
    ∀ i, Δ i = 0 := by
  exact _root_.Risch.JacK.kernel_core κ hκ c hc ℓ Δ cols hsupp hΔ1 hcong hsum hΛ hrank

example : type_of% @kernel_core.{u} = type_of% @_root_.Risch.JacK.kernel_core.{u} := rfl
#same_binders kernel_core _root_.Risch.JacK.kernel_core

-- psum_gen: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem psum_gen {W : Polynomial ℤ_[p]} (hW : W.Monic) :
    revPS W * PowerSeries.mk (fun n => if n = 0 then 0 else psumZ W n) =
      -(PowerSeries.X * ∂ (revPS W)) := by
  exact _root_.Risch.JacK.psum_gen hW

example : type_of% @psum_gen = type_of% @_root_.Risch.JacK.psum_gen := rfl
#same_binders psum_gen _root_.Risch.JacK.psum_gen

-- res_psum: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem res_psum {W : Polynomial ℤ_[p]} (hW : Risch.Jac.Padic.Dist W) {F : PSQ}
    (hF : Risch.Jac.Padic.Growth F) :
    Summable (fun n => PowerSeries.coeff n F * psumZ W n) ∧
    Risch.Jac.Padic.res W (F * Risch.Jac.Padic.ps (Polynomial.derivative W)) =
      ∑' n, PowerSeries.coeff n F * psumZ W n := by
  exact _root_.Risch.JacK.res_psum hW hF

example : type_of% @res_psum = type_of% @_root_.Risch.JacK.res_psum := rfl
#same_binders res_psum _root_.Risch.JacK.res_psum

end K1

-- kcheck_nonvacuous: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem kcheck_nonvacuous :
    ∃ (P : Lvl 0) (d : ℚ) (_ : Fact (¬ IsSquare d)) (e : PEmb) (_ : Fact (Nat.Prime e.p))
      (X : MP (QF d)) (w : KWit), kcheck P e X w = true ∧
        ∃ σ : QF d →+* PadicAlgCl e.p, EmbAgrees σ e (ratMP X) := by
  exact _root_.Risch.JacK.kcheck_nonvacuous

example : type_of% @kcheck_nonvacuous = type_of% @_root_.Risch.JacK.kcheck_nonvacuous := rfl
#same_binders kcheck_nonvacuous _root_.Risch.JacK.kcheck_nonvacuous

-- kcheck_pattern: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem kcheck_pattern {P : Lvl 0} {d : ℚ} [Fact (¬ IsSquare d)] {e : PEmb} [Fact (Nat.Prime e.p)]
    {X : MP (QF d)} {w : KWit} (hk : kcheck P e X w = true) (σ : QF d →+* PadicAlgCl e.p)
    (hσ : EmbAgrees σ e (ratMP X)) :
    K1Pattern (polyCl σ (polyQF d P)) (polyCl σ X.u) (polyCl σ X.v) := by
  exact _root_.Risch.JacK.kcheck_pattern hk σ hσ

example : type_of% @kcheck_pattern = type_of% @_root_.Risch.JacK.kcheck_pattern := rfl
#same_binders kcheck_pattern _root_.Risch.JacK.kcheck_pattern

end Risch.JacK.Adr27Statements
