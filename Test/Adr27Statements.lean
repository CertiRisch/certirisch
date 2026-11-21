import Risch.Jac.Bounds
import Risch.JacK.EligibleK
import Risch.JacK.NonVacuous
import Risch.JacK.NonVacuousK

/-!
# ADR 0027's signed-off statements, machine-checked against the repository

The statements of ADR 0027 (draft v2, K0–K5 signed off 2026-11-14, Appendix A) proved so far: T1
(`log_congr`), T2 (`log_congr_conj`), T3 (`psum_gen`), T4 (`res_psum`), T5 (`rank_hermite`) and T6
(`kernel_core`), stage K1 (complete); T7 (`kcheck_pattern`), stage K4; T23 (`kcheck_nonvacuous`),
stage K0; T8 (`kernel_K`, with `hcen` as amended 2026-11-14), T9–T18 and T22 (`kernel_K_nonvacuous`,
with the `hcen` conjunct), stage K5; T19 (`stepK_complete`), T20 (`exists_eligible`) and T21
(`rischK_total`), stage K6. Each copy is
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

section K5

open Classical

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]
variable {p : ℕ} [Fact p.Prime]

-- kernel_K: text of ADR 0027 Appendix A (signed off 2026-11-14 (as amended 2026-11-14: hcen))
theorem kernel_K (hp2 : p ≠ 2) {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (hgood : GoodRed p inp.P)
    {L : Type} [Field L] [Differential L] [Algebra (PadicAlgCl p) L]
    (R : HypRealization inp (PadicAlgCl p) L) (σ : QF res.d →+* PadicAlgCl p)
    (X : MP (QF res.d)) (hX : X.Valid (polyQF res.d inp.P)) (hdeg : X.u.natDegree ≤ genus inp.P)
    (hX0 : 1 ≤ X.u.natDegree)
    (hσ : ratMP X = true ∨ ∃ r : ℚ_[p], σ (QF.ω res.d) = (r : PadicAlgCl p))
    (hK1 : K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v))
    (hcen : ∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[p], ‖α - (c : PadicAlgCl p)‖ < 1)
    (N : ℕ) (hN : 1 ≤ N) :
    ¬ Prin (checkCurve_of_checkRes hres) R ((N : ℤ) • mpDiv σ X) := by
  exact _root_.Risch.JacK.kernel_K hp2 hres hgood R σ X hX hdeg hX0 hσ hK1 hcen N hN

example : type_of% @kernel_K = type_of% @_root_.Risch.JacK.kernel_K := rfl
#same_binders kernel_K _root_.Risch.JacK.kernel_K

-- divisor_factsK: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem divisor_factsK {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (XK inp c)) := by
  exact _root_.Risch.JacK.divisor_factsK h R σ N hN

example : type_of% @divisor_factsK = type_of% @_root_.Risch.JacK.divisor_factsK := rfl
#same_binders divisor_factsK _root_.Risch.JacK.divisor_factsK

-- checkK_infinite_order: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem checkK_infinite_order {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkK, Bool.and_eq_true] at h; exact h.1)) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  exact _root_.Risch.JacK.checkK_infinite_order h R σ N hN

example : type_of% @checkK_infinite_order = type_of% @_root_.Risch.JacK.checkK_infinite_order := rfl
#same_binders checkK_infinite_order _root_.Risch.JacK.checkK_infinite_order

-- checkK_not_elementary: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem checkK_not_elementary {inp : HypInput} {c : KCert} (h : checkK inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  exact _root_.Risch.JacK.checkK_not_elementary h R

example : type_of% @checkK_not_elementary = type_of% @_root_.Risch.JacK.checkK_not_elementary := rfl
#same_binders checkK_not_elementary _root_.Risch.JacK.checkK_not_elementary

-- rischK_sound: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem rischK_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (bK : KBounds) (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischK prodA prodL prodK prodT prodR b bK inp).Holds R := by
  exact _root_.Risch.JacK.rischK_sound prodA prodL prodK prodT prodR b bK inp R

example : type_of% @rischK_sound = type_of% @_root_.Risch.JacK.rischK_sound := rfl
#same_binders rischK_sound _root_.Risch.JacK.rischK_sound

-- rischK_jac: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem rischK_jac (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {j : JacResult K inp} (hj : rischJac prodA prodL prodK prodT prodR b inp = j)
    (hnc : ∀ r b', j ≠ .refused r (.noCertificate b')) :
    rischK prodA prodL prodK prodT prodR b bK inp = .jac j := by
  exact _root_.Risch.JacK.rischK_jac prodA prodL prodK prodT prodR b bK inp hj hnc

example : type_of% @rischK_jac = type_of% @_root_.Risch.JacK.rischK_jac := rfl
#same_binders rischK_jac _root_.Risch.JacK.rischK_jac

-- checkK_consistent: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem checkK_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : KCert}
    (h : checkK inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  exact _root_.Risch.JacK.checkK_consistent h hK

example : type_of% @checkK_consistent = type_of% @_root_.Risch.JacK.checkK_consistent := rfl
#same_binders checkK_consistent _root_.Risch.JacK.checkK_consistent

-- checkKTor_principal: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem checkKTor_principal {inp : HypInput} {c : KCert} (h : checkKTor inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkRes (by
        simp only [checkKTor, Bool.and_eq_true] at h; exact h.1.1)) R w
      ((c.m : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  exact _root_.Risch.JacK.checkKTor_principal h R σ

example : type_of% @checkKTor_principal = type_of% @_root_.Risch.JacK.checkKTor_principal := rfl
#same_binders checkKTor_principal _root_.Risch.JacK.checkKTor_principal

-- checkK_checkKTor: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem checkK_checkKTor {inp : HypInput} {c c' : KCert} (h : checkK inp c = true)
    (h' : checkKTor inp c' = true) (hres : c.res = c'.res) : False := by
  exact _root_.Risch.JacK.checkK_checkKTor h h' hres

example : type_of% @checkK_checkKTor = type_of% @_root_.Risch.JacK.checkK_checkKTor := rfl
#same_binders checkK_checkKTor _root_.Risch.JacK.checkK_checkKTor

-- searchK_none_iff: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem searchK_none_iff (bK : KBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] :
    searchK bK inp res = none ↔
      ∀ p, p ≤ bK.maxP → (hp : Nat.Prime p) →
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        stepK bK inp res p = none := by
  exact _root_.Risch.JacK.searchK_none_iff bK inp res

example : type_of% @searchK_none_iff = type_of% @_root_.Risch.JacK.searchK_none_iff := rfl
#same_binders searchK_none_iff _root_.Risch.JacK.searchK_none_iff

-- rischK_src: text of ADR 0027 Appendix A (signed off 2026-11-14)
theorem rischK_src (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (bK : KBounds) (inp : HypInput)
    {res' : KResult K inp} (hres' : rischK prodA prodL prodK prodT prodR b bK inp = res')
    (hnot : ∀ j, res' ≠ .jac j) (hscope : ∀ r b', res' ≠ .refused r (.outOfScope b')) :
    ∃ r b' res, rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') ∧
      prodR inp = some res ∧ checkRes inp res = true ∧ inScopeK inp = true ∧
      ((searchK bK inp res = none ∧ res' = .refused r (.noPrime b' bK)) ∨
       ∃ c, searchK bK inp res = some c ∧ c.res = res ∧
         ((checkKTor inp c = true ∧ res' = .refused r (.torsionK c.m)) ∨
          (∃ h : checkK inp c = true, res' = .notElementaryK c h))) := by
  exact _root_.Risch.JacK.rischK_src prodA prodL prodK prodT prodR b bK inp hres' hnot hscope

example : type_of% @rischK_src = type_of% @_root_.Risch.JacK.rischK_src := rfl
#same_binders rischK_src _root_.Risch.JacK.rischK_src

-- kernel_K_nonvacuous: text of ADR 0027 Appendix A (signed off 2026-11-14 (as amended 2026-11-14: hcen))
theorem kernel_K_nonvacuous :
    ∃ (inp : HypInput) (res : TorCert) (hres : checkRes inp res = true)
      (_ : Fact (¬ IsSquare res.d)) (L : Type) (_ : Field L) (_ : Differential L)
      (_ : Algebra (PadicAlgCl 3) L) (R : HypRealization inp (PadicAlgCl 3) L)
      (σ : QF res.d →+* PadicAlgCl 3) (X : MP (QF res.d)),
      GoodRed 3 inp.P ∧ X.Valid (polyQF res.d inp.P) ∧ X.u.natDegree ≤ genus inp.P ∧
      1 ≤ X.u.natDegree ∧ (ratMP X = true ∨ ∃ r : ℚ_[3], σ (QF.ω res.d) = (r : PadicAlgCl 3)) ∧
      K1Pattern (polyCl σ (polyQF res.d inp.P)) (polyCl σ X.u) (polyCl σ X.v) ∧
      (∀ α ∈ (polyCl σ X.u).roots, ‖α‖ ≤ 1 → ∃ c : ℤ_[3], ‖α - (c : PadicAlgCl 3)‖ < 1) := by
  exact _root_.Risch.JacK.kernel_K_nonvacuous

example : type_of% @kernel_K_nonvacuous = type_of% @_root_.Risch.JacK.kernel_K_nonvacuous := rfl
#same_binders kernel_K_nonvacuous _root_.Risch.JacK.kernel_K_nonvacuous

end K5

section K6

open Classical

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- stepK_complete: text of ADR 0027 Appendix A (K6 plan signed off 2026-11-15, no statement changes)
theorem stepK_complete {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    (hscope : inScopeK inp = true) [Fact (¬ IsSquare res.d)] {p : ℕ} (hel : Eligible inp res p) :
    ∃ k0, ∀ bK : KBounds, k0 ≤ bK.maxK →
      haveI : Fact (Nat.Prime p) := ⟨hel.1⟩
      (stepK bK inp res p).isSome := by
  exact _root_.Risch.JacK.stepK_complete hres hscope hel

example : type_of% @stepK_complete = type_of% @_root_.Risch.JacK.stepK_complete := rfl
#same_binders stepK_complete _root_.Risch.JacK.stepK_complete

-- exists_eligible: text of ADR 0027 Appendix A (K6 plan signed off 2026-11-15, no statement changes)
theorem exists_eligible {inp : HypInput} {res : TorCert} (hres : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] : ∃ p, Eligible inp res p := by
  exact _root_.Risch.JacK.exists_eligible hres

example : type_of% @exists_eligible = type_of% @_root_.Risch.JacK.exists_eligible := rfl
#same_binders exists_eligible _root_.Risch.JacK.exists_eligible

-- rischK_total: text of ADR 0027 Appendix A (K6 plan signed off 2026-11-15, no statement changes)
theorem rischK_total (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds) (inp : HypInput) {res : TorCert}
    (hR : prodR inp = some res) (hres : checkRes inp res = true) (hscope : inScopeK inp = true) :
    ∃ B : KBounds, ∀ bK : KBounds, B.maxP ≤ bK.maxP → B.maxK ≤ bK.maxK →
      ∀ r b' b'', rischK prodA prodL prodK prodT prodR b bK inp ≠ .refused r (.noPrime b' b'') := by
  exact _root_.Risch.JacK.rischK_total prodA prodL prodK prodT prodR b inp hR hres hscope

example : type_of% @rischK_total = type_of% @_root_.Risch.JacK.rischK_total := rfl
#same_binders rischK_total _root_.Risch.JacK.rischK_total

end K6

end Risch.JacK.Adr27Statements
