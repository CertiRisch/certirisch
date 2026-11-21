import Risch.Analytic.TrigGerm2

/-!
# ADR 0048's signed-off statements (stage A5b), machine-checked against the repository

The statements of ADR 0048 (signed off by the lead 2026-11-21 as draft v2, with the re-review's
Lows folded in at A5b-b: `pair_to_ratio`, L-2), generated from `Risch/Analytic/TrigGerm2.lean` by
`~/scratch/a5b/stmt/gen_stmts48.py` and committed as text. Each copy is the signed-off statement,
proved by the repository lemma of the same name (`apply … <;> assumption`), plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo`, in sections that repeat the
library's `variable`, `include` and `omit` lines, so the leading binders are the same. **Body pins**
for every definition A5b signs off (`RatioBranches`, `antiHypBr`, `antiHypKr`, `valAlg`, `embS`,
`tGerm`, `TrigG0Reads`, `TrigHypReads`, `TrigHypBReads`, `TrigHypKReads`, `TrigHypBReadsR`,
`TrigHypKReadsR`, `TrigDirectReads`; `KHypsK` by its four fields both ways), each `rfl` or
`Iff.rfl`, so a changed body fails to compile even when its type is unchanged. Negative controls,
and the check that the trig path tests' signed-off statements are in `Test/Adr46Path.lean` and
`Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`: `scripts/test_adr48_statements.py`. Docstrings are not
compared.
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





set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

noncomputable section

namespace Adr48Check
open Risch.Analytic.A5b
open Risch Risch.Analytic Risch.Analytic.Alg Risch.Build Risch.G0 Risch.Hyp Risch.HypK
open Risch.Hyp.EvenPart Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology
section Embed
variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι
-- map_logDeriv_w
theorem map_logDeriv_w (a : K) : ι (Differential.logDeriv a) = w * Differential.logDeriv (ι a) := by
  apply _root_.Risch.Analytic.A5b.map_logDeriv_w <;> assumption
example : type_of% @map_logDeriv_w = type_of% @_root_.Risch.Analytic.A5b.map_logDeriv_w := rfl
#same_binders map_logDeriv_w _root_.Risch.Analytic.A5b.map_logDeriv_w

-- certVal_map_w
theorem certVal_map_w {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = w * certVal ℂ (ι.toRingHom.comp ψ) ic := by
  apply _root_.Risch.Analytic.A5b.certVal_map_w <;> assumption
example : type_of% @certVal_map_w = type_of% @_root_.Risch.Analytic.A5b.certVal_map_w := rfl
#same_binders certVal_map_w _root_.Risch.Analytic.A5b.certVal_map_w

end Embed
section Ratio
variable (z₀ : ℂ)
-- RatioBranches (body pin)
example {τ : Type} (logs : List τ) (u v lam : τ → M z₀) :
    RatioBranches z₀ logs u v lam ↔
    ∀ l ∈ logs, lam l ∈ AnG z₀ ∧ expAn z₀ (lam l) = u l / v l := Iff.rfl

-- antiHypBr (body pin)
example {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀) :
    antiHypBr z₀ φ Y f ℓ ρ lam =
    antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * lam l).sum := rfl

-- antiHypKr (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀) :
    antiHypKr z₀ φ φk Y f ℓ ρ lam =
    antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * lam l).sum := rfl

-- ratioSum_deriv
theorem ratioSum_deriv {τ : Type} (logs : List τ) (c u v lam : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (huv : ∀ l ∈ logs, u l ≠ 0 ∧ v l ≠ 0)
    (h : RatioBranches z₀ logs u v lam) :
    ((logs.map fun l => c l * lam l).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  apply _root_.Risch.Analytic.A5b.ratioSum_deriv <;> assumption
example : type_of% @ratioSum_deriv = type_of% @_root_.Risch.Analytic.A5b.ratioSum_deriv := rfl
#same_binders ratioSum_deriv _root_.Risch.Analytic.A5b.ratioSum_deriv

-- pair_to_ratio
theorem pair_to_ratio {τ : Type} (logs : List τ) (u v lp lm : τ → M z₀)
    (h : PairBranches z₀ logs u v lp lm) :
    RatioBranches z₀ logs u v (fun l => lp l - lm l) := by
  apply _root_.Risch.Analytic.A5b.pair_to_ratio <;> assumption
example : type_of% @pair_to_ratio = type_of% @_root_.Risch.Analytic.A5b.pair_to_ratio := rfl
#same_binders pair_to_ratio _root_.Risch.Analytic.A5b.pair_to_ratio

end Ratio
section Struct
variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
include hι
-- g0_germ_struct_w
theorem g0_germ_struct_w (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by
  apply _root_.Risch.Analytic.A5b.g0_germ_struct_w <;> assumption
example : type_of% @g0_germ_struct_w = type_of% @_root_.Risch.Analytic.A5b.g0_germ_struct_w := rfl
#same_binders g0_germ_struct_w _root_.Risch.Analytic.A5b.g0_germ_struct_w

-- hyp_germ_struct_w
theorem hyp_germ_struct_w (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    w * (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  apply _root_.Risch.Analytic.A5b.hyp_germ_struct_w <;> assumption
example : type_of% @hyp_germ_struct_w = type_of% @_root_.Risch.Analytic.A5b.hyp_germ_struct_w := rfl
#same_binders hyp_germ_struct_w _root_.Risch.Analytic.A5b.hyp_germ_struct_w

-- hypB_germ_struct_w
theorem hypB_germ_struct_w (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    w * (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  apply _root_.Risch.Analytic.A5b.hypB_germ_struct_w <;> assumption
example : type_of% @hypB_germ_struct_w = type_of% @_root_.Risch.Analytic.A5b.hypB_germ_struct_w := rfl
#same_binders hypB_germ_struct_w _root_.Risch.Analytic.A5b.hypB_germ_struct_w

-- hypK_germ_struct_w
theorem hypK_germ_struct_w {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    w * (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  apply _root_.Risch.Analytic.A5b.hypK_germ_struct_w <;> assumption
example : type_of% @hypK_germ_struct_w = type_of% @_root_.Risch.Analytic.A5b.hypK_germ_struct_w := rfl
#same_binders hypK_germ_struct_w _root_.Risch.Analytic.A5b.hypK_germ_struct_w

-- hypB_germ_struct_wr
theorem hypB_germ_struct_wr (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam) :
    w * (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ = ι R.srcVal := by
  apply _root_.Risch.Analytic.A5b.hypB_germ_struct_wr <;> assumption
example : type_of% @hypB_germ_struct_wr = type_of% @_root_.Risch.Analytic.A5b.hypB_germ_struct_wr := rfl
#same_binders hypB_germ_struct_wr _root_.Risch.Analytic.A5b.hypB_germ_struct_wr

-- hypK_germ_struct_wr
theorem hypK_germ_struct_wr {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam) :
    w * (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
      ι R.srcVal := by
  apply _root_.Risch.Analytic.A5b.hypK_germ_struct_wr <;> assumption
example : type_of% @hypK_germ_struct_wr = type_of% @_root_.Risch.Analytic.A5b.hypK_germ_struct_wr := rfl
#same_binders hypK_germ_struct_wr _root_.Risch.Analytic.A5b.hypK_germ_struct_wr

end Struct
-- integral_germ_struct_w
theorem integral_germ_struct_w {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) {z₀ : ℂ} {K : Type} [Field K] [Differential K]
    [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′)
    (ψ : Lvl n →+* K) (hψ : ∀ a, ψ (T.D a) = (ψ a)′) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp ψ) c ρ) :
    w * (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = ι (ψ f) := by
  apply _root_.Risch.Analytic.A5b.integral_germ_struct_w <;> assumption
example : type_of% @integral_germ_struct_w = type_of% @_root_.Risch.Analytic.A5b.integral_germ_struct_w := rfl
#same_binders integral_germ_struct_w _root_.Risch.Analytic.A5b.integral_germ_struct_w

section Trig
-- valAlg (body pin)
example {L : Type} [Field L] (w : L) {C : Type} [Field C] [Algebra C L] :
    (valAlg w : Scaled L w →ₐ[C] L) =
    { (Scaled.ringEquiv w).toRingHom with commutes' := fun _ => rfl } := rfl

-- embS (body pin)
example {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (w : F)
    (K' : IntermediateField ℂ (Scaled F w)) :
    embS F w K' =
    F.val.comp ((valAlg w).comp K'.val) := rfl

-- embS_deriv
theorem embS_deriv {z₀ : ℂ} (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F) (w : F) :
    let _ := restrictDifferential F hF
    ∀ (K' : IntermediateField ℂ (Scaled F w)) (hK' : ∀ z ∈ K', z′ ∈ K'),
    let _ := restrictDifferential K' hK'
    ∀ a : K', embS F w K' a′ = (w : M z₀) * (embS F w K' a)′ := by
  apply _root_.Risch.Analytic.A5b.embS_deriv <;> assumption
example : type_of% @embS_deriv = type_of% @_root_.Risch.Analytic.A5b.embS_deriv := rfl
#same_binders embS_deriv _root_.Risch.Analytic.A5b.embS_deriv

-- tGerm (body pin)
example {z₀ : ℂ} (D : ExpDomain z₀) (q : ℚ) :
    tGerm D q =
    tOf (σZ z₀) (uOf (σZ z₀) D.toExpLog (X z₀) q) := rfl

-- ev_x_offset
theorem ev_x_offset {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K]
    (ι : K →ₐ[ℂ] M z₀) (w : M z₀) (hι : ∀ a : K, ι a′ = w * (ι a)′) (t : M z₀)
    (hw : w = (t′)⁻¹) (x : K) (hx : x′ = 1) :
    ∃ c : ℂ, ι x = t + algebraMap ℂ (M z₀) c := by
  apply _root_.Risch.Analytic.A5b.ev_x_offset <;> assumption
example : type_of% @ev_x_offset = type_of% @_root_.Risch.Analytic.A5b.ev_x_offset := rfl
#same_binders ev_x_offset _root_.Risch.Analytic.A5b.ev_x_offset

-- coe_wOf
theorem coe_wOf {z₀ : ℂ} (D : ExpDomain z₀) (F : IntermediateField ℂ (M z₀))
    (hF : ∀ z ∈ F, z′ ∈ F) (σF : QI →+* F) (hσ : ∀ c, (σF c : M z₀) = σZ z₀ c) (XF : F)
    (hX : (XF : M z₀) = X z₀) (q : ℚ)
    (hmem : D.toExpLog.E ((σF (ι * (q : QI)) * XF : F) : M z₀) ∈ F) :
    let _ := restrictDifferential F hF
    ((wOf σF (restrictExpLog D.toExpLog F hF) XF q : F) : M z₀) = ((tGerm D q)′)⁻¹ := by
  apply _root_.Risch.Analytic.A5b.coe_wOf <;> assumption
example : type_of% @coe_wOf = type_of% @_root_.Risch.Analytic.A5b.coe_wOf := rfl
#same_binders coe_wOf _root_.Risch.Analytic.A5b.coe_wOf

-- KHypsK (body pin: the four fields, both ways)
example (e : ExprK QI) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (h : KHypsK e z₀ L D) :
    (∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A) ∧
    (∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :=
  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩
example (e : ExprK QI) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (h1 : ∀ a, ExprK.log a ∈ e.subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (h2 : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cvalL L a z₀ ≠ 0)
    (h3 : ∀ a, ExprK.exp a ∈ e.subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (h4 : ∀ a, ExprK.log a ∈ e.subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) : KHypsK e z₀ L D :=
  ⟨h1, h2, h3, h4⟩

-- TrigG0Reads (body pin)
example (e : ExprK QI) (q : ℚ) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigG0Reads e q inp ic z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : OrigRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigHypReads (body pin)
example (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigHypReads e q inp f z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigHypBReads (body pin)
example (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigHypBReads e q inp f z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigHypKReads (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigHypKReads e q inp f z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigHypBReadsR (body pin)
example (e : ExprK QI) (q : ℚ) (inp : HypInput) (f : HypBFull inp) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigHypBReadsR e q inp f z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealization inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lam →
          (antiHypBr z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigHypKReadsR (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : ExprK QI) (q : ℚ)
    (inp : HypInput) (f : HypKFull k inp) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigHypKReadsR e q inp f z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ R : HypRealizationK k inp ℂ K,
        (∃ c : ℂ, ι (R.ev (Lvl.x 0)) = tGerm D q + algebraMap ℂ (M z₀) c) ∧
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lam : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          RatioBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lam →
          (antiHypKr z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lam)′ =
            mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- TrigDirectReads (body pin)
example (e : ExprK QI) (q : ℚ) (o : RepOut) (c : TowerIntegralCert o.T o.top)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    TrigDirectReads e q o c z₀ L D ↔
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀)
        (w : M z₀), w ≠ 0 ∧ w = ((tGerm D q)′)⁻¹ ∧ (∀ a : K, ι a′ = w * (ι a)′) ∧
        ∃ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) ∧ ι (ψ (Lvl.x o.n)) = tGerm D q ∧
          ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀) (w : M z₀),
      w ≠ 0 → (∀ a : K, ι a′ = w * (ι a)′) → ∀ ψ : Lvl o.n →+* K, (∀ a, ψ (o.T.D a) = (ψ a)′) →
        ι (ψ o.top) = w * mk z₀ (cvalL L e) hF.meromorphicAt →
        ∀ (ℓ : Lvl o.n → M z₀) (ρ : RootSumX o.n → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp ψ) c ℓ → RootBranches z₀ (ι.toRingHom.comp ψ) c ρ →
          (antiGerm z₀ (ι.toRingHom.comp ψ) c ℓ ρ)′ = mk z₀ (cvalL L e) hF.meromorphicAt := Iff.rfl

-- trig_model
theorem trig_model (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (hv : (routeExpr3 pr pr2 p.et).verdict = some true) {z₀ : ℂ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    e.Defined (σZ z₀) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L e) z₀,
    ∃ (F : IntermediateField ℂ (M z₀)) (hFs : ∀ z ∈ F, z′ ∈ F),
      let _ := restrictDifferential F hFs
      ∃ (σF : QI →+* F) (SF : ExpLog F) (XF : F),
        wOf σF SF XF p.q ≠ 0 ∧
        trueReads3 ℂ (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))
          (routeExpr3 pr pr2 p.et) ∧
        (((p.et.eval (SF.scale (wOf σF SF XF p.q)) (Scaled.of (tOf σF (uOf σF SF XF p.q)))).val :
          F) : M z₀) = ((wOf σF SF XF p.q : F) : M z₀) * mk z₀ (cvalL L e) hF.meromorphicAt ∧
        ((wOf σF SF XF p.q : F) : M z₀) = ((tGerm D p.q)′)⁻¹ := by
  apply _root_.Risch.Analytic.A5b.trig_model <;> assumption
example : type_of% @trig_model = type_of% @_root_.Risch.Analytic.A5b.trig_model := rfl
#same_binders trig_model _root_.Risch.Analytic.A5b.trig_model

-- trig_g0_germ
theorem trig_g0_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigG0Reads e p.q (pE.toG0 s) ic z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_g0_germ <;> assumption
example : type_of% @trig_g0_germ = type_of% @_root_.Risch.Analytic.A5b.trig_g0_germ := rfl
#same_binders trig_g0_germ _root_.Risch.Analytic.A5b.trig_g0_germ

-- trig_hyp_germ
theorem trig_hyp_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e p.q (nq.q.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hyp_germ <;> assumption
example : type_of% @trig_hyp_germ = type_of% @_root_.Risch.Analytic.A5b.trig_hyp_germ := rfl
#same_binders trig_hyp_germ _root_.Risch.Analytic.A5b.trig_hyp_germ

-- rischHypK_none_ne_base
theorem rischHypK_none_ne_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    (prodK : HypInput → Option (HypLogCertK k)) (inp : HypInput) (r' : HypBResult inp) :
    rischHypK (fun _ => none) (fun _ => none) prodK inp ≠ .base r' := by
  apply _root_.Risch.Analytic.A5b.rischHypK_none_ne_base <;> assumption
example : type_of% @rischHypK_none_ne_base = type_of% @_root_.Risch.Analytic.A5b.rischHypK_none_ne_base := rfl
#same_binders rischHypK_none_ne_base _root_.Risch.Analytic.A5b.rischHypK_none_ne_base

-- trig_hypB_germ
theorem trig_hypB_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e p.q (nq.q.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypB_germ <;> assumption
example : type_of% @trig_hypB_germ = type_of% @_root_.Risch.Analytic.A5b.trig_hypB_germ := rfl
#same_binders trig_hypB_germ _root_.Risch.Analytic.A5b.trig_hypB_germ

-- trig_hypK_germ
theorem trig_hypK_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e p.q (nq.q.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypK_germ <;> assumption
example : type_of% @trig_hypK_germ = type_of% @_root_.Risch.Analytic.A5b.trig_hypK_germ := rfl
#same_binders trig_hypK_germ _root_.Risch.Analytic.A5b.trig_hypK_germ

-- trig_hyp_germ_base
theorem trig_hyp_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r)))
    {f : HypFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypReads e p.q (pE.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hyp_germ_base <;> assumption
example : type_of% @trig_hyp_germ_base = type_of% @_root_.Risch.Analytic.A5b.trig_hyp_germ_base := rfl
#same_binders trig_hyp_germ_base _root_.Risch.Analytic.A5b.trig_hyp_germ_base

-- trig_hypB_germ_base
theorem trig_hypB_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReads e p.q (pE.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypB_germ_base <;> assumption
example : type_of% @trig_hypB_germ_base = type_of% @_root_.Risch.Analytic.A5b.trig_hypB_germ_base := rfl
#same_binders trig_hypB_germ_base _root_.Risch.Analytic.A5b.trig_hypB_germ_base

-- trig_hypK_germ_base
theorem trig_hypK_germ_base (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReads e p.q (pE.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypK_germ_base <;> assumption
example : type_of% @trig_hypK_germ_base = type_of% @_root_.Risch.Analytic.A5b.trig_hypK_germ_base := rfl
#same_binders trig_hypK_germ_base _root_.Risch.Analytic.A5b.trig_hypK_germ_base

-- trig_hypB_germR
theorem trig_hypB_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypB_germR <;> assumption
example : type_of% @trig_hypB_germR = type_of% @_root_.Risch.Analytic.A5b.trig_hypB_germR := rfl
#same_binders trig_hypB_germR _root_.Risch.Analytic.A5b.trig_hypB_germR

-- trig_hypK_germR
theorem trig_hypK_germR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (nq.q.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypK_germR <;> assumption
example : type_of% @trig_hypK_germR = type_of% @_root_.Risch.Analytic.A5b.trig_hypK_germR := rfl
#same_binders trig_hypK_germR _root_.Risch.Analytic.A5b.trig_hypK_germR

-- trig_hypB_germ_baseR
theorem trig_hypB_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r))
    {f : HypBFull (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypBReadsR e p.q (pE.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypB_germ_baseR <;> assumption
example : type_of% @trig_hypB_germ_baseR = type_of% @_root_.Risch.Analytic.A5b.trig_hypB_germ_baseR := rfl
#same_binders trig_hypB_germ_baseR _root_.Risch.Analytic.A5b.trig_hypB_germ_baseR

-- trig_hypK_germ_baseR
theorem trig_hypK_germ_baseR (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r))
    {f : HypKFull (QF o.d) (pE.toHyp s)} (hf : r.fullCert = some f)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigHypKReadsR e p.q (pE.toHyp s) f z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_hypK_germ_baseR <;> assumption
example : type_of% @trig_hypK_germ_baseR = type_of% @_root_.Risch.Analytic.A5b.trig_hypK_germ_baseR := rfl
#same_binders trig_hypK_germ_baseR _root_.Risch.Analytic.A5b.trig_hypK_germ_baseR

-- trig_direct_germ
theorem trig_direct_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHypsK e z₀ L D) :
    TrigDirectReads e p.q o c z₀ L D := by
  apply _root_.Risch.Analytic.A5b.trig_direct_germ <;> assumption
example : type_of% @trig_direct_germ = type_of% @_root_.Risch.Analytic.A5b.trig_direct_germ := rfl
#same_binders trig_direct_germ _root_.Risch.Analytic.A5b.trig_direct_germ

end Trig
section Lifts
-- routeExpr4_base_eq
theorem routeExpr4_base_eq (pr : Producers) (pr2 : Producers2) (e : Expr) (r : Routed3 e)
    (h : routeExpr4 pr pr2 e = .base r) : routeExpr3 pr pr2 e = r := by
  apply _root_.Risch.Analytic.A5b.routeExpr4_base_eq <;> assumption
example : type_of% @routeExpr4_base_eq = type_of% @_root_.Risch.Analytic.A5b.routeExpr4_base_eq := rfl
#same_binders routeExpr4_base_eq _root_.Risch.Analytic.A5b.routeExpr4_base_eq

-- routeExpr5_base_base_eq
theorem routeExpr5_base_base_eq (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF)
    (e : Expr) (r : Routed3 e) (h : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base r)) :
    routeExpr3 pr pr2 e = r := by
  apply _root_.Risch.Analytic.A5b.routeExpr5_base_base_eq <;> assumption
example : type_of% @routeExpr5_base_base_eq = type_of% @_root_.Risch.Analytic.A5b.routeExpr5_base_base_eq := rfl
#same_binders routeExpr5_base_base_eq _root_.Risch.Analytic.A5b.routeExpr5_base_base_eq

-- hyp_germ5
theorem hyp_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hyp p hp nq hq s r)))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.A5b.hyp_germ5 <;> assumption
example : type_of% @hyp_germ5 = type_of% @_root_.Risch.Analytic.A5b.hyp_germ5 := rfl
#same_binders hyp_germ5 _root_.Risch.Analytic.A5b.hyp_germ5

-- hypB_germ5
theorem hypB_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypB p hp nq hq s r)))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.A5b.hypB_germ5 <;> assumption
example : type_of% @hypB_germ5 = type_of% @_root_.Risch.Analytic.A5b.hypB_germ5 := rfl
#same_binders hypB_germ5 _root_.Risch.Analytic.A5b.hypB_germ5

-- hypK_germ5
theorem hypK_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq)
    (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : G0F.Route.routeExpr5 pr pr2 prF e = .base (.base (.hypK p hp nq hq s o r)))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.A5b.hypK_germ5 <;> assumption
example : type_of% @hypK_germ5 = type_of% @_root_.Risch.Analytic.A5b.hypK_germ5 := rfl
#same_binders hypK_germ5 _root_.Risch.Analytic.A5b.hypK_germ5

-- g0_germ5
theorem g0_germ5 (pr : Producers) (pr2 : Producers2) (prF : G0F.Route.ProducerF) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : G0F.Route.routeExpr5 pr pr2 prF e =
      .base (.base (.base (.base (.g0 p hp hk' s (.answer c hc hs (.integral ic hic)))))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  apply _root_.Risch.Analytic.A5b.g0_germ5 <;> assumption
example : type_of% @g0_germ5 = type_of% @_root_.Risch.Analytic.A5b.g0_germ5 := rfl
#same_binders g0_germ5 _root_.Risch.Analytic.A5b.g0_germ5

end Lifts
end Adr48Check
