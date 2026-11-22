import Risch.TanP.Complete

/-!
# ADR 0053's signed-off statements and definitions, machine-checked against the repository

ADR 0053 (the tan-pullback stage over `K(t)`; signed off by the lead 2026-11-22 as v3, Appendix A).
Each theorem copy is the signed-off text (TP-S0a–TP-S10), proved by the repository theorem of the
same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0047's
check). The definitions TD1–TD9 are pinned by copies of their bodies equal to the repository's
(`rfl`), the recursive ones by their defining equations, the inductive and structure types by
their constructors' types (and, for the inductive types, a match or case split that is exhaustive
exactly for those constructors). If a repository statement or definition drifts from its
signed-off text, this file stops compiling. Negative control: `scripts/test_adr53_statements.py`.
Docstrings are not compared.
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

universe u

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option warn.classDefReducibility false

/-! ## Theorems -/

namespace Adr53Check
open Risch.TanP

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF
open scoped Differential


/-! ## TP-S0: `TrigFns`'s derived laws (proof helpers, no new meaning) -/

section TrigLaws

variable {L : Type u} [Field L] [Differential L] [CharZero L] (T : TrigFns L)

/-- **TP-S0a.** `S 0 = 0`, `C 0 = 1`, parity. *Plan: the addition laws at `(0, 0)` and
`(a, −a)` with `S² + C² = 1` (the only solution of `S0 = 2·S0·C0`, `C0 = C0² − S0²`,
`S0² + C0² = 1` is `(0, 1)`).* -/
-- TrigFns.zero_neg: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem TrigFns.zero_neg (a : L) (ha : a ∈ T.A) :
    T.S 0 = 0 ∧ T.C 0 = 1 ∧ T.S (-a) = -T.S a ∧ T.C (-a) = T.C a := by
  first | exact _root_.Risch.TanP.TrigFns.zero_neg | (apply _root_.Risch.TanP.TrigFns.zero_neg <;> assumption)
example : type_of% @Adr53Check.TrigFns.zero_neg.{u} = type_of% @_root_.Risch.TanP.TrigFns.zero_neg.{u} := rfl
#same_binders Adr53Check.TrigFns.zero_neg _root_.Risch.TanP.TrigFns.zero_neg

/-- **TP-S0b. The half-angle form.** If `a ∈ A`, `a′ ≠ 0`, then `1 + C a ≠ 0`, and with
`t = S a / (1 + C a)`: `1 + t² ≠ 0`, `S a = 2t/(1+t²)`, `C a = (1−t²)/(1+t²)`,
`t′ = a′·(1 + t²)/2`. *Plan: `C a = −1` forces `S a = 0` (`S² + C² = 1`), then
`0 = (S a)′ = a′·C a = −a′`; the rest is field algebra and the derivative laws (`deriv_S`,
TP-S0c).* -/
-- TrigFns.half_angle: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem TrigFns.half_angle (a : L) (ha : a ∈ T.A) (ha' : a′ ≠ 0) :
    1 + T.C a ≠ 0 ∧
      (let t := T.S a / (1 + T.C a)
       1 + t ^ 2 ≠ 0 ∧ T.S a = 2 * t / (1 + t ^ 2) ∧ T.C a = (1 - t ^ 2) / (1 + t ^ 2) ∧
         t′ = a′ * (1 + t ^ 2) / 2) := by
  first | exact _root_.Risch.TanP.TrigFns.half_angle | (apply _root_.Risch.TanP.TrigFns.half_angle <;> assumption)
example : type_of% @Adr53Check.TrigFns.half_angle.{u} = type_of% @_root_.Risch.TanP.TrigFns.half_angle.{u} := rfl
#same_binders Adr53Check.TrigFns.half_angle _root_.Risch.TanP.TrigFns.half_angle

/-- **TP-S0c. `cos`'s derivative law** (review L-2: no longer a field of `TrigFns`). *Plan:
differentiate `S² + C² = 1`: `2C·(C′ + a′S) = 0`; if `C a ≠ 0`, done; if `C a = 0`, then
`S a² = 1`, so `C (2a) = −1`, `S (2a) = 0`, and `0 = (S (2a))′ = 2a′·C (2a) = −2a′` gives `a′ = 0`
(characteristic `0`), so both sides are `0`.* -/
-- TrigFns.deriv_C: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem TrigFns.deriv_C (a : L) (ha : a ∈ T.A) : (T.C a)′ = -(a′ * T.S a) := by
  first | exact _root_.Risch.TanP.TrigFns.deriv_C | (apply _root_.Risch.TanP.TrigFns.deriv_C <;> assumption)
example : type_of% @Adr53Check.TrigFns.deriv_C.{u} = type_of% @_root_.Risch.TanP.TrigFns.deriv_C.{u} := rfl
#same_binders Adr53Check.TrigFns.deriv_C _root_.Risch.TanP.TrigFns.deriv_C

end TrigLaws

/-! ## TP-S1: the front end's readers -/

section Readers

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S1a. `ratOf?` decides rationality** (sound and complete). *Plan: `frame_lin` at `F = [1]`
gives `frame [1] (r·1) = r • frame [1] 1`; `frame_inj` gives `frame [1] 1 ≠ 0`; the final
`(r : K) = c` check gives soundness.* -/
-- ratOf?_spec: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem ratOf?_spec (c : K) (r : ℚ) : ratOf? c = some r ↔ c = (r : K) := by
  first | exact _root_.Risch.TanP.ratOf?_spec | (apply _root_.Risch.TanP.ratOf?_spec <;> assumption)
example : type_of% @Adr53Check.ratOf?_spec = type_of% @_root_.Risch.TanP.ratOf?_spec := rfl
#same_binders Adr53Check.ratOf?_spec _root_.Risch.TanP.ratOf?_spec

/-- **TP-S1b. `linT` reads exactly the affine forms** of TD8. *Plan: induction on `e`; `Affine`'s
`mulL`/`mulR` split as `linT`'s `a₁ = 0` test.* -/
-- linT_iff: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem linT_iff (e : ExprT K) (α β : K) : linT e = some (α, β) ↔ Affine e α β := by
  first | exact _root_.Risch.TanP.linT_iff | (apply _root_.Risch.TanP.linT_iff <;> assumption)
example : type_of% @Adr53Check.linT_iff = type_of% @_root_.Risch.TanP.linT_iff := rfl
#same_binders Adr53Check.linT_iff _root_.Risch.TanP.linT_iff

/-- **TP-S1c. `qgcd`.** For a nonempty list of nonzero rationals, `qgcd rs > 0`, every `r` is an
integer multiple of it, and it is an integer combination of them. *Plan: `Nat.gcd`/`Nat.lcm`
folds; Bézout for the numerators over the common denominator.* -/
-- qgcd_spec: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem qgcd_spec (rs : List ℚ) (hne : rs ≠ []) (h0 : ∀ r ∈ rs, r ≠ 0) :
    0 < qgcd rs ∧ (∀ r ∈ rs, (r / qgcd rs).den = 1) ∧
      ∃ m : List ℤ, m.length = rs.length ∧ qgcd rs = (List.zipWith (fun (a : ℤ) (r : ℚ) => (a : ℚ) * r) m rs).sum := by
  first | exact _root_.Risch.TanP.qgcd_spec | (apply _root_.Risch.TanP.qgcd_spec <;> assumption)
example : type_of% @Adr53Check.qgcd_spec = type_of% @_root_.Risch.TanP.qgcd_spec := rfl
#same_binders Adr53Check.qgcd_spec _root_.Risch.TanP.qgcd_spec

end Readers

/-! ## TP-S2: the pullback identity -/

section Pullback

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {L : Type u} [Field L] [Differential L] [CharZero L]

/-- **TP-S2. The pullback.** If `toTan e = .ok p` and `e` is defined at `X` (`X′ = 1`,
constants `σ` with `(σ c)′ = 0`), then `θ₀ = σ(q·a₀)·X + σ(q·b₀) ∈ T.A`, `1 + C θ₀ ≠ 0`, and with
`t = S θ₀/(1 + C θ₀)` there is a ring hom `φ : K(t) → L` extending `σ` with `φ x = t`, and
`e`'s value is `φ g · t′` with `t′ ≠ 0`. *Plan: `θ₀` is an integer combination of the trig
arguments (TP-S1c), so in `T.A`; `θ₀′ = σ(q·a₀) ≠ 0`; TP-S0b; `t′ ≠ 0`, so `t` is transcendental
over `σ(K)` (a constant field: an algebraic element over constants is constant in characteristic
`0`), which gives `φ` (`Frac`'s lift); induction on `e` with `pull`'s cases, `scn` by the
addition laws and TP-S0a, each `inv` defined since `pull` checked `v ≠ 0` and `φ` is injective.* -/
-- pull_eval: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem pull_eval (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) (σ : K →+* L)
    (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1) (hdef : e.Defined σ T X) :
    let θ₀ := σ ((p.q : K) * p.a₀) * X + σ ((p.q : K) * p.b₀)
    θ₀ ∈ T.A ∧ 1 + T.C θ₀ ≠ 0 ∧
      (let t := T.S θ₀ / (1 + T.C θ₀)
       t′ ≠ 0 ∧ ∃ φ : LvlK K 0 →+* L, (∀ c, φ (LvlK.const c) = σ c) ∧ φ (LvlK.x 0) = t ∧
         e.eval σ T X = φ p.g * t′) := by
  first | exact _root_.Risch.TanP.pull_eval | (apply _root_.Risch.TanP.pull_eval <;> assumption)
example : type_of% @Adr53Check.pull_eval.{u} = type_of% @_root_.Risch.TanP.pull_eval.{u} := rfl
#same_binders Adr53Check.pull_eval _root_.Risch.TanP.pull_eval

end Pullback

/-! ## TP-S3: soundness -/

section Sound

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S3. The stage is sound.** For every `κ : K →+* C` (a field hom: the parameters go to
constants algebraically independent over `ℚ`) and every `T`, `X` (`X′ = 1`) at which `e` is
defined, `tanRun e`'s answer holds. No generation hypothesis is needed: the only answer the run
gives is `integral` (TP-S4). *Plan: TP-S2; `B = C⟮t⟯ ⊆ Scaled L s` (`s = (t′)⁻¹`; `ChangeGen`'s
`imageField`, `D`-stable, `L`'s constants) realizes the base level over `K` (`x ↦ t`, `κ`); S2's
soundness of `rischK₀` there (ADR 0039, D6e) gives an elementary integral of `g(t)` over `B`;
`ChangeGen.hasElementaryIntegral_of_changeGen` (`g(t) = s·f`) carries it to `f` over `L`. The
other cases are excluded by TP-S4.* -/
-- tanRun_sound: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem tanRun_sound (e : ExprT K) {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C]
    [Field L] [Differential L] [Algebra C L] (κ : K →+* C)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined ((algebraMap C L).comp κ) T X) : (tanRun e).Holds κ T X := by
  first | exact _root_.Risch.TanP.tanRun_sound | (apply _root_.Risch.TanP.tanRun_sound <;> assumption)
example : type_of% @Adr53Check.tanRun_sound.{u} = type_of% @_root_.Risch.TanP.tanRun_sound.{u} := rfl
#same_binders Adr53Check.tanRun_sound _root_.Risch.TanP.tanRun_sound

/-- **TP-S3A. At independent parameter values** (ADR 0044's P-S9A, over ADR 0047's `FQ k`): for
algebraically independent `γ`, the reading `cᵢ ↦ γᵢ` exists and TP-S3 holds for it.
*Plan: `evalFQ_exists`, then TP-S3.* -/
-- tanRun_sound_indepFQ: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem tanRun_sound_indepFQ (k : ℕ) (e : ExprT (FQ k)) {C L : Type u} [Field C] [IsAlgClosed C]
    [CharZero C] [Field L] [Differential L] [Algebra C L]
    (γ : Fin (k + 1) → C) (hγ : AlgebraicIndependent ℚ γ) :
    ∃ κ : FQ k →+* C, (∀ i, κ (FQ.fvar k i) = γ i) ∧
      ∀ (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
        (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (T : TrigFns L) (X : L),
        X′ = 1 → e.Defined ((algebraMap C L).comp κ) T X → (tanRun e).Holds κ T X := by
  first | exact _root_.Risch.TanP.tanRun_sound_indepFQ | (apply _root_.Risch.TanP.tanRun_sound_indepFQ <;> assumption)
example : type_of% @Adr53Check.tanRun_sound_indepFQ.{u} = type_of% @_root_.Risch.TanP.tanRun_sound_indepFQ.{u} := rfl
#same_binders Adr53Check.tanRun_sound_indepFQ _root_.Risch.TanP.tanRun_sound_indepFQ

end Sound

/-! ## TP-S4 to TP-S10: completeness under the precondition, non-vacuity, refusals -/

section Complete

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TP-S4. Totality: whenever the problem is computed, the answer is `integral`** (never
`unknown`, `invalidTower` or `notElementary`). *Plan: `checkTowerS .base = .regular`; at level 0
`runXK` is `baseRunK`, which returns only `.int` or `.internalError`; `PD_total` (P-S8) excludes
`internalError` and a failing certificate check (`integrateP_ne_unknown` at `n = 0`).* -/
-- tanRun_total: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem tanRun_total (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    ∃ c h, tanRun e = .ran p hp (.integral c h) := by
  first | exact _root_.Risch.TanP.tanRun_total | (apply _root_.Risch.TanP.tanRun_total <;> assumption)
example : type_of% @Adr53Check.tanRun_total = type_of% @_root_.Risch.TanP.tanRun_total := rfl
#same_binders Adr53Check.tanRun_total _root_.Risch.TanP.tanRun_total

/-- **TP-S5. A computed problem means `e` is in the class.** *Plan: TP-S9 (`toTan = .ok` passes
`front` and `¬ bareX`, i.e. `inTanClass? e`).* -/
-- inTanClass_of_toTan: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem inTanClass_of_toTan (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p) :
    InTanClass e := by
  first | exact _root_.Risch.TanP.inTanClass_of_toTan | (apply _root_.Risch.TanP.inTanClass_of_toTan <;> assumption)
example : type_of% @Adr53Check.inTanClass_of_toTan = type_of% @_root_.Risch.TanP.inTanClass_of_toTan := rfl
#same_binders Adr53Check.inTanClass_of_toTan _root_.Risch.TanP.inTanClass_of_toTan

/-- **TP-S6. Completeness under the precondition (⇒).** If `e` is in the class and defined in
some model (constants `σ` with `(σ c)′ = 0`, `X′ = 1`), the problem is computed, so (TP-S4) the
run answers `integral`. *Plan: TP-S9 gives `front e = some (q, a₀, b₀)` and `¬ bareX e`; TP-S1a–c
give the multiples. TP-S2 does not apply (its hypothesis is `toTan e = .ok p`), so the proof uses
a lemma on `pull` itself (review L-1; no new statement for sign-off, counted in T5): for `q`, `a₀`,
`b₀` from `front e`, every subterm `s` of `e` with `pull q a₀ b₀ s = some v` has
`s.eval σ T X = φ v`, with `φ` built from `θ₀` as in TP-S2. So `pull` can fail only at an
`inv`/negative `zpow` of `v = 0`, which `φ` maps to the subterm's value `0`, contradicting
`hdef`.* -/
-- toTan_complete: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem toTan_complete (e : ExprT K) (he : InTanClass e) {L : Type u} [Field L] [Differential L]
    [CharZero L] (σ : K →+* L) (hσ : ∀ c, (σ c)′ = 0) (T : TrigFns L) (X : L) (hX : X′ = 1)
    (hdef : e.Defined σ T X) : ∃ p, toTan e = .ok p := by
  exact _root_.Risch.TanP.toTan_complete e he σ hσ T X hX hdef
example : type_of% @Adr53Check.toTan_complete.{u} = type_of% @_root_.Risch.TanP.toTan_complete.{u} := rfl
#same_binders Adr53Check.toTan_complete _root_.Risch.TanP.toTan_complete

/-- **TP-S7. Non-vacuity** (checklist item 10): for every computed problem and every `κ : K →+* ℂ`,
the germ field `M z₀` (ADR 0037) at any `z₀` carries `TrigFns` at which `e` is defined, with
TP-S3's hypotheses (constants `ℂ`, `(X z₀)′ = 1`). *Plan: `S a = (expAn(i·a) − expAn(−i·a))/(2i)`,
`C a = (expAn(i·a) + expAn(−i·a))/2` on the analytic germs (`expAn_add`, `deriv`); `X_deriv`,
`const_deriv`, `constants`; definedness: TP-S2's `φ` is injective (`t` is a nonconstant germ, so
transcendental over `ℂ`), and `pull` checked every inverted `v ≠ 0`; affine arguments are
analytic.* -/
-- tanRun_nonvacuous: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem tanRun_nonvacuous (e : ExprT K) (p : TanProblem K) (hp : toTan e = .ok p)
    (κ : K →+* ℂ) (z₀ : ℂ) :
    ∃ T : TrigFns (Risch.Analytic.M z₀),
      (∀ c : ℂ, (algebraMap ℂ (Risch.Analytic.M z₀) c)′ = 0) ∧
      (∀ y : Risch.Analytic.M z₀, y′ = 0 → y ∈ (algebraMap ℂ (Risch.Analytic.M z₀)).range) ∧
      (Risch.Analytic.X z₀)′ = 1 ∧
      e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀) := by
  first | exact _root_.Risch.TanP.tanRun_nonvacuous | (apply _root_.Risch.TanP.tanRun_nonvacuous <;> assumption)
example : type_of% @Adr53Check.tanRun_nonvacuous = type_of% @_root_.Risch.TanP.tanRun_nonvacuous := rfl
#same_binders Adr53Check.tanRun_nonvacuous _root_.Risch.TanP.tanRun_nonvacuous

/-- **TP-S7b. Independent parameter values exist in `ℂ`** (so TP-S3A and TP-S7 are not vacuous
over `FQ k`). *Plan: `ℂ` is uncountable and the algebraic closure of a finitely generated field
over `ℚ` is countable; choose `γᵢ` outside it, inductively.* -/
-- exists_indep_complex: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem exists_indep_complex (k : ℕ) : ∃ γ : Fin (k + 1) → ℂ, AlgebraicIndependent ℚ γ := by
  first | exact _root_.Risch.TanP.exists_indep_complex | (apply _root_.Risch.TanP.exists_indep_complex <;> assumption)
example : type_of% @Adr53Check.exists_indep_complex = type_of% @_root_.Risch.TanP.exists_indep_complex := rfl
#same_binders Adr53Check.exists_indep_complex _root_.Risch.TanP.exists_indep_complex

/-- **TP-S8a. `outOfClass`, exactly** (review M-1: one iff per reason). *Plan: `toTan` refuses
with `outOfClass` exactly when `inTanClass? e = false`; TP-S9.* -/
-- toTan_outOfClass_iff: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem toTan_outOfClass_iff (e : ExprT K) :
    toTan e = .error .outOfClass ↔ ¬ InTanClass e := by
  first | exact _root_.Risch.TanP.toTan_outOfClass_iff | (apply _root_.Risch.TanP.toTan_outOfClass_iff <;> assumption)
example : type_of% @Adr53Check.toTan_outOfClass_iff = type_of% @_root_.Risch.TanP.toTan_outOfClass_iff := rfl
#same_binders Adr53Check.toTan_outOfClass_iff _root_.Risch.TanP.toTan_outOfClass_iff

/-- **TP-S8b. `undefined`, exactly:** in the class and defined in no germ model. Stated for
constant fields that embed in `ℂ` (`FQ k`: TP-S7b with `evalFQ_exists`). *Plan (review L-1's
directions): (⇒) `toTan` passed the class check, so `InTanClass e` (TP-S9); a germ model in which
`e` is defined would give `toTan e = .ok _` by TP-S6 (a germ model is one of TP-S6's: `const_deriv`,
`X_deriv`), so `¬ TanValid e`. (⇐) not `outOfClass` by TP-S8a; not `.ok p`, since then TP-S7 at
`hK`'s `κ` gives `TanValid e`; `toTan` has no other result.* -/
-- toTan_undefined_iff: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem toTan_undefined_iff (e : ExprT K) (hK : Nonempty (K →+* ℂ)) :
    toTan e = .error .undefined ↔ InTanClass e ∧ ¬ TanValid e := by
  first | exact _root_.Risch.TanP.toTan_undefined_iff | (apply _root_.Risch.TanP.toTan_undefined_iff <;> assumption)
example : type_of% @Adr53Check.toTan_undefined_iff = type_of% @_root_.Risch.TanP.toTan_undefined_iff := rfl
#same_binders Adr53Check.toTan_undefined_iff _root_.Risch.TanP.toTan_undefined_iff

/-- **TP-S9. The class is decided on the input alone** (ADR 0052's R1; review M-1), without `K(t)`
arithmetic. *Plan: (⇒) `front`'s readers give `RatTrig`'s witnesses: `α = q·a₀`, `β = q·b₀`, each
node's multiple `r/q` (nonzero, TP-S1c), `Affine` by TP-S1b, `RatTrig` by induction with
`¬ bareX`. (⇐) the witnesses `α`, `β`, `r` determine the forms: TP-S1b gives `linT`, the first
form is `r₀·(α, β)` with `r₀ ≠ 0` so `a₀ ≠ 0`, each ratio to it is `r/r₀ ≠ 0` (TP-S1a), and
`qgcd > 0` (TP-S1c); `RatTrig` has no `x` constructor, so `¬ bareX`.* -/
-- inTanClass?_iff: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem inTanClass?_iff (e : ExprT K) : inTanClass? e = true ↔ InTanClass e := by
  first | exact _root_.Risch.TanP.inTanClass?_iff | (apply _root_.Risch.TanP.inTanClass?_iff <;> assumption)
example : type_of% @Adr53Check.inTanClass?_iff = type_of% @_root_.Risch.TanP.inTanClass?_iff := rfl
#same_binders Adr53Check.inTanClass?_iff _root_.Risch.TanP.inTanClass?_iff

/-- **TP-S10. The stage is `CompleteOn` its class** (TD9, ADR 0052's A-D6; review M-1), for
constant fields that embed in `ℂ`. *Plan: `sound` TP-S3; `total` TP-S6 on the germ model `TanValid`
gives, then TP-S4; `refused_of_invalid` TP-S8a/S8b (`¬ TanValid` means outside the class or
`undefined`, since a computed problem is valid by TP-S7); `refused_meaning` TP-S8a, TP-S8b.* -/
-- tanRun_completeOn: text of ADR 0053 Appendix A (signed off 2026-11-22, v3)
theorem tanRun_completeOn (hK : Nonempty (K →+* ℂ)) :
    TanCompleteOn (K := K) InTanClass tanRun := by
  first | exact _root_.Risch.TanP.tanRun_completeOn | (apply _root_.Risch.TanP.tanRun_completeOn <;> assumption)
example : type_of% @Adr53Check.tanRun_completeOn = type_of% @_root_.Risch.TanP.tanRun_completeOn := rfl
#same_binders Adr53Check.tanRun_completeOn _root_.Risch.TanP.tanRun_completeOn

end Complete


end Adr53Check

/-! ## Definitions -/

namespace Adr53Check.D
open Risch Risch.S2 Risch.PF Risch.Run Risch.TanP
open scoped Differential

/-! ### TD1: `ExprT` (constructors, exhaustively), the sugar, `trigArgs` (equations) -/

example : type_of% @ExprT.x = ∀ {K : Type}, ExprT K := rfl
example : type_of% @ExprT.cst = ∀ {K : Type}, K → ExprT K := rfl
example : type_of% @ExprT.add = ∀ {K : Type}, ExprT K → ExprT K → ExprT K := rfl
example : type_of% @ExprT.mul = ∀ {K : Type}, ExprT K → ExprT K → ExprT K := rfl
example : type_of% @ExprT.neg = ∀ {K : Type}, ExprT K → ExprT K := rfl
example : type_of% @ExprT.inv = ∀ {K : Type}, ExprT K → ExprT K := rfl
example : type_of% @ExprT.zpow = ∀ {K : Type}, ExprT K → ℤ → ExprT K := rfl
example : type_of% @ExprT.sin = ∀ {K : Type}, ExprT K → ExprT K := rfl
example : type_of% @ExprT.cos = ∀ {K : Type}, ExprT K → ExprT K := rfl
-- exactly these constructors (a match that is exhaustive only for them)
def exprT_ctor {K : Type} : ExprT K → ℕ
  | .x => 0 | .cst _ => 1 | .add _ _ => 2 | .mul _ _ => 3 | .neg _ => 4 | .inv _ => 5
  | .zpow _ _ => 6 | .sin _ => 7 | .cos _ => 8

-- tan, cot, sec, csc: bodies of ADR 0053 Appendix A (signed off 2026-11-22, v3)
def tan_C {K : Type} (a : ExprT K) : ExprT K := .mul (.sin a) (.inv (.cos a))
example : @tan_C = @ExprT.tan := rfl
def cot_C {K : Type} (a : ExprT K) : ExprT K := .mul (.cos a) (.inv (.sin a))
example : @cot_C = @ExprT.cot := rfl
def sec_C {K : Type} (a : ExprT K) : ExprT K := .inv (.cos a)
example : @sec_C = @ExprT.sec := rfl
def csc_C {K : Type} (a : ExprT K) : ExprT K := .inv (.sin a)
example : @csc_C = @ExprT.csc := rfl

section TrigArgs
variable {K : Type} (a b : ExprT K) (c : K) (k : ℤ)
-- trigArgs: equations of ADR 0053 Appendix A
example : (ExprT.x : ExprT K).trigArgs = [] := by rw [ExprT.trigArgs]
example : (ExprT.cst c).trigArgs = [] := by rw [ExprT.trigArgs]
example : (ExprT.add a b).trigArgs = a.trigArgs ++ b.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.mul a b).trigArgs = a.trigArgs ++ b.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.neg a).trigArgs = a.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.inv a).trigArgs = a.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.zpow a k).trigArgs = a.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.sin a).trigArgs = a :: a.trigArgs := by rw [ExprT.trigArgs]
example : (ExprT.cos a).trigArgs = a :: a.trigArgs := by rw [ExprT.trigArgs]
end TrigArgs

/-! ### TD2: `TrigFns` (constructor), `eval`, `Defined` (equations) -/

example : type_of% @TrigFns.mk = ∀ {L : Type u} [inst : Field L] [inst_1 : Differential L]
    (A : AddSubgroup L) (S C : L → L), (∀ a ∈ A, (S a)′ = a′ * C a) →
    (∀ a ∈ A, ∀ b ∈ A, S (a + b) = S a * C b + C a * S b) →
    (∀ a ∈ A, ∀ b ∈ A, C (a + b) = C a * C b - S a * S b) →
    (∀ a ∈ A, S a ^ 2 + C a ^ 2 = 1) → TrigFns L := rfl

section Eval
variable {K : Type} [Field K] {L : Type u} [Field L] [Differential L]
variable (σ : K →+* L) (T : TrigFns L) (X : L) (a b : ExprT K) (c : K) (k : ℤ)
-- eval: equations of ADR 0053 Appendix A
example : (ExprT.x : ExprT K).eval σ T X = X := by rw [ExprT.eval]
example : (ExprT.cst c).eval σ T X = σ c := by rw [ExprT.eval]
example : (ExprT.add a b).eval σ T X = a.eval σ T X + b.eval σ T X := by rw [ExprT.eval]
example : (ExprT.mul a b).eval σ T X = a.eval σ T X * b.eval σ T X := by rw [ExprT.eval]
example : (ExprT.neg a).eval σ T X = -a.eval σ T X := by rw [ExprT.eval]
example : (ExprT.inv a).eval σ T X = (a.eval σ T X)⁻¹ := by rw [ExprT.eval]
example : (ExprT.zpow a k).eval σ T X = a.eval σ T X ^ k := by rw [ExprT.eval]
example : (ExprT.sin a).eval σ T X = T.S (a.eval σ T X) := by rw [ExprT.eval]
example : (ExprT.cos a).eval σ T X = T.C (a.eval σ T X) := by rw [ExprT.eval]
-- Defined: equations of ADR 0053 Appendix A
example : (ExprT.x : ExprT K).Defined σ T X = True := by rw [ExprT.Defined]
example : (ExprT.cst c).Defined σ T X = True := by rw [ExprT.Defined]
example : (ExprT.add a b).Defined σ T X = (a.Defined σ T X ∧ b.Defined σ T X) := by
  rw [ExprT.Defined]
example : (ExprT.mul a b).Defined σ T X = (a.Defined σ T X ∧ b.Defined σ T X) := by
  rw [ExprT.Defined]
example : (ExprT.neg a).Defined σ T X = a.Defined σ T X := by rw [ExprT.Defined]
example : (ExprT.inv a).Defined σ T X = (a.Defined σ T X ∧ a.eval σ T X ≠ 0) := by
  rw [ExprT.Defined]
example : (ExprT.zpow a k).Defined σ T X = (a.Defined σ T X ∧ (k < 0 → a.eval σ T X ≠ 0)) := by
  rw [ExprT.Defined]
example : (ExprT.sin a).Defined σ T X = (a.Defined σ T X ∧ a.eval σ T X ∈ T.A) := by
  rw [ExprT.Defined]
example : (ExprT.cos a).Defined σ T X = (a.Defined σ T X ∧ a.eval σ T X ∈ T.A) := by
  rw [ExprT.Defined]
end Eval

/-! ### TD3, TD4: readers and the pullback -/

section Front
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable (a b : ExprT K) (c : K) (k : ℤ)

-- linT: equations of ADR 0053 Appendix A
example : linT (ExprT.x : ExprT K) = some (1, 0) := by rw [linT]
example : linT (ExprT.cst c) = some (0, c) := by rw [linT]
example : linT (ExprT.add a b) =
    (do let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b; pure (a₁ + a₂, b₁ + b₂)) := by rw [linT]
example : linT (ExprT.neg a) = (do let (a₁, b₁) ← linT a; pure (-a₁, -b₁)) := by rw [linT]
example : linT (ExprT.mul a b) = (do
      let (a₁, b₁) ← linT a; let (a₂, b₂) ← linT b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none) := by rw [linT]
example : linT (ExprT.inv a) =
    (do let (a₁, b₁) ← linT a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none) := by rw [linT]
example : linT (ExprT.zpow a k) = none := rfl
example : linT (ExprT.sin a) = none := rfl
example : linT (ExprT.cos a) = none := rfl

-- ratOf?: body of ADR 0053 Appendix A
def ratOf?_C (c : K) : Option ℚ :=
  let w := ConstSpan.frame [(1 : K)] 1
  let v := ConstSpan.frame [(1 : K)] c
  match (List.finRange (ConstSpan.width [(1 : K)])).find? (fun j => w j ≠ 0) with
  | none => none
  | some j =>
    let r := v j / w j
    if (r : K) = c then some r else none
example : @ratOf?_C K _ _ _ _ = @ratOf? K _ _ _ _ := rfl

-- qgcd: body of ADR 0053 Appendix A
def qgcd_C (rs : List ℚ) : ℚ :=
  ((rs.foldl (fun (g : ℕ) r => Nat.gcd g r.num.natAbs) 0 : ℕ) : ℚ) /
    ((rs.foldl (fun (l : ℕ) r => Nat.lcm l r.den) 1 : ℕ) : ℚ)
example : qgcd_C = qgcd := rfl

-- ratioTo: body of ADR 0053 Appendix A
def ratioTo_C (a₀ b₀ : K) (ab : K × K) : Option ℚ := do
  let r ← ratOf? (ab.1 / a₀)
  if r ≠ 0 ∧ ab.1 = (r : K) * a₀ ∧ ab.2 = (r : K) * b₀ then pure r else none
example : @ratioTo_C K _ _ _ _ = @ratioTo K _ _ _ _ := rfl

-- tT, s1, c1: bodies of ADR 0053 Appendix A
example : (tT : LvlK K 0) = LvlK.x 0 := rfl
example : (s1 : LvlK K 0) = 2 * tT / (1 + tT ^ 2) := rfl
example : (c1 : LvlK K 0) = (1 - tT ^ 2) / (1 + tT ^ 2) := rfl

-- scNat: equations of ADR 0053 Appendix A
example : (scNat 0 : LvlK K 0 × LvlK K 0) = (0, 1) := by rw [scNat]
example (n : ℕ) : (scNat (n + 1) : LvlK K 0 × LvlK K 0) =
    (let p := scNat n; (p.1 * c1 + p.2 * s1, p.2 * c1 - p.1 * s1)) := by rw [scNat]

-- scn: body of ADR 0053 Appendix A
def scn_C (n : ℤ) : LvlK K 0 × LvlK K 0 :=
  if 0 ≤ n then scNat n.toNat else let p := scNat (-n).toNat; (-p.1, p.2)
example : @scn_C K _ _ _ = @scn K _ _ _ := rfl

-- mult: body of ADR 0053 Appendix A
def mult_C (q : ℚ) (a₀ b₀ : K) (arg : ExprT K) : Option ℤ := do
  let ab ← linT arg
  let r ← ratioTo a₀ b₀ ab
  let m := r / q
  if m.den = 1 then pure m.num else none
example : @mult_C K _ _ _ _ = @mult K _ _ _ _ := rfl

-- pull: equations of ADR 0053 Appendix A
variable (q : ℚ) (a₀ b₀ : K)
example : pull q a₀ b₀ (ExprT.x : ExprT K) = none := by rw [pull]
example : pull q a₀ b₀ (ExprT.cst c) = some (LvlK.const c) := by rw [pull]
example : pull q a₀ b₀ (ExprT.add a b) =
    (do pure ((← pull q a₀ b₀ a) + (← pull q a₀ b₀ b))) := by rw [pull]
example : pull q a₀ b₀ (ExprT.mul a b) =
    (do pure ((← pull q a₀ b₀ a) * (← pull q a₀ b₀ b))) := by rw [pull]
example : pull q a₀ b₀ (ExprT.neg a) = (do pure (-(← pull q a₀ b₀ a))) := by rw [pull]
example : pull q a₀ b₀ (ExprT.inv a) =
    (do let v ← pull q a₀ b₀ a; if v = 0 then none else pure v⁻¹) := by rw [pull]
example : pull q a₀ b₀ (ExprT.zpow a k) =
    (do let v ← pull q a₀ b₀ a; if k < 0 ∧ v = 0 then none else pure (v ^ k)) := by rw [pull]
example : pull q a₀ b₀ (ExprT.sin a) = (do pure (scn (← mult q a₀ b₀ a)).1) := by rw [pull]
example : pull q a₀ b₀ (ExprT.cos a) = (do pure (scn (← mult q a₀ b₀ a)).2) := by rw [pull]

/-! ### TD5: the class check and the problem -/

-- front: body of ADR 0053 Appendix A
def front_C (e : ExprT K) : Option (ℚ × K × K) := do
  let forms ← e.trigArgs.mapM linT
  let (a₀, b₀) ← forms.head?
  if a₀ = 0 then none
  let rs ← forms.mapM (ratioTo a₀ b₀)
  let q := qgcd rs
  if q = 0 then none
  pure (q, a₀, b₀)
example : @front_C K _ _ _ _ = @front K _ _ _ _ := rfl

-- bareX: equations of ADR 0053 Appendix A
example : bareX (ExprT.x : ExprT K) = true := by rw [bareX]
example : bareX (ExprT.cst c) = false := by rw [bareX]
example : bareX (ExprT.add a b) = (bareX a || bareX b) := by rw [bareX]
example : bareX (ExprT.mul a b) = (bareX a || bareX b) := by rw [bareX]
example : bareX (ExprT.neg a) = bareX a := by rw [bareX]
example : bareX (ExprT.inv a) = bareX a := by rw [bareX]
example : bareX (ExprT.zpow a k) = bareX a := by rw [bareX]
example : bareX (ExprT.sin a) = false := by rw [bareX]
example : bareX (ExprT.cos a) = false := by rw [bareX]

-- inTanClass?: body of ADR 0053 Appendix A
def inTanClass?_C (e : ExprT K) : Bool := (front e).isSome && !bareX e
example : @inTanClass?_C K _ _ _ _ = @inTanClass? K _ _ _ _ := rfl

-- TanRefuse: exactly two constructors
def tanRefuse_ctor : TanRefuse → ℕ
  | .outOfClass => 0 | .undefined => 1

-- TanProblem: its constructor
example : type_of% @TanProblem.mk = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K], ℚ → K → K → LvlK K 0 → TanProblem K := rfl

-- toTan: body of ADR 0053 Appendix A
def toTan_C (e : ExprT K) : Except TanRefuse (TanProblem K) :=
  match front e with
  | none => .error .outOfClass
  | some (q, a₀, b₀) =>
    if bareX e then .error .outOfClass
    else match pull q a₀ b₀ e with
      | none => .error .undefined
      | some f => .ok ⟨q, a₀, b₀, f * (2 / (LvlK.const ((q : K) * a₀) * (1 + tT ^ 2)))⟩
example : @toTan_C K _ _ _ _ = @toTan K _ _ _ _ := rfl

/-! ### TD6: the run -/

-- TanResult: its constructors, exactly
example : type_of% @TanResult.ran = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K] [inst_3 : ConstSpan K] {e : ExprT K} (p : TanProblem K)
    (hp : toTan e = .ok p), RischResultK (TowerK.base : TowerK K 0) p.g → TanResult e := rfl
example : type_of% @TanResult.refused = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K] [inst_3 : ConstSpan K] {e : ExprT K}, TanRefuse → TanResult e := rfl
def tanResult_ctor {e : ExprT K} : TanResult e → ℕ
  | .ran .. => 0 | .refused _ => 1

-- tanRun: body of ADR 0053 Appendix A
def tanRun_C (e : ExprT K) : TanResult e :=
  match h : toTan e with
  | .error why => .refused why
  | .ok p => .ran p h (rischK₀ PD checkTowerS TowerK.base p.g)
example : @tanRun_C K _ _ _ _ = @tanRun K _ _ _ _ := rfl

end Front

/-! ### TD7: meanings -/

section Meaning
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]
variable {e : ExprT K} (κ : K →+* C) (T : TrigFns L) (X : L)

-- TanResult.Holds: equations of ADR 0053 Appendix A
example (p : TanProblem K) (hp : toTan e = .ok p) (c : TowerIntegralCertK TowerK.base p.g)
    (h : checkTowerIntegralK TowerK.base p.g c = true) :
    (TanResult.ran p hp (.integral c h)).Holds κ T X =
      HasElementaryIntegral L (e.eval ((algebraMap C L).comp κ) T X) := by
  rw [TanResult.Holds]
example (p : TanProblem K) (hp : toTan e = .ok p) :
    (TanResult.ran p hp .notElementary).Holds κ T X =
      ¬ HasElementaryIntegralAnyConstants L (e.eval ((algebraMap C L).comp κ) T X) := by
  rw [TanResult.Holds]
example (p : TanProblem K) (hp : toTan e = .ok p) (w : TowerRelationK (TowerK.base : TowerK K 0)) :
    (TanResult.ran p hp (.invalidTower w)).Holds κ T X =
      ¬ IsRegularTowerK (TowerK.base : TowerK K 0) := by
  rw [TanResult.Holds]
example (p : TanProblem K) (hp : toTan e = .ok p) :
    (TanResult.ran p hp .unknown).Holds κ T X = True := by
  rw [TanResult.Holds]
example (why : TanRefuse) : (TanResult.refused (e := e) why).Holds κ T X = True := by
  rw [TanResult.Holds]
end Meaning

section Valid
variable {K : Type} [Field K]

-- TanValid: body of ADR 0053 Appendix A
def TanValid_C (e : ExprT K) : Prop :=
  ∃ (κ : K →+* ℂ) (z₀ : ℂ) (T : TrigFns (Risch.Analytic.M z₀)),
    e.Defined ((algebraMap ℂ (Risch.Analytic.M z₀)).comp κ) T (Risch.Analytic.X z₀)
example : @TanValid_C K _ = @TanValid K _ := rfl

variable [CharZero K] (S : ExprT K → Prop) (e : ExprT K)
-- TanRefuse.Meaning: equations of ADR 0053 Appendix A (v3: `undefined` without the scope)
example : TanRefuse.Meaning S e .outOfClass = ¬ S e := by rw [TanRefuse.Meaning]
example : TanRefuse.Meaning S e .undefined = ¬ TanValid e := by rw [TanRefuse.Meaning]
end Valid

/-! ### TD8: the class -/

section Class
variable {K : Type} [Field K]

-- Affine: its constructors
example : type_of% @Affine.x = ∀ {K : Type} [inst : Field K], Affine (.x : ExprT K) 1 0 := rfl
example : type_of% @Affine.cst = ∀ {K : Type} [inst : Field K] (c : K), Affine (.cst c) 0 c := rfl
example : type_of% @Affine.add = ∀ {K : Type} [inst : Field K] {a b : ExprT K} {α₁ β₁ α₂ β₂ : K},
    Affine a α₁ β₁ → Affine b α₂ β₂ → Affine (.add a b) (α₁ + α₂) (β₁ + β₂) := rfl
example : type_of% @Affine.neg = ∀ {K : Type} [inst : Field K] {a : ExprT K} {α β : K},
    Affine a α β → Affine (.neg a) (-α) (-β) := rfl
example : type_of% @Affine.mulL = ∀ {K : Type} [inst : Field K] {a b : ExprT K} {β₁ α₂ β₂ : K},
    Affine a 0 β₁ → Affine b α₂ β₂ → Affine (.mul a b) (β₁ * α₂) (β₁ * β₂) := rfl
example : type_of% @Affine.mulR = ∀ {K : Type} [inst : Field K] {a b : ExprT K} {α₁ β₁ β₂ : K},
    Affine a α₁ β₁ → α₁ ≠ 0 → Affine b 0 β₂ → Affine (.mul a b) (α₁ * β₂) (β₁ * β₂) := rfl
example : type_of% @Affine.inv = ∀ {K : Type} [inst : Field K] {a : ExprT K} {β : K},
    Affine a 0 β → β ≠ 0 → Affine (.inv a) 0 β⁻¹ := rfl
-- exactly these constructors
theorem affine_ctors {a : ExprT K} {α β : K} (h : Affine a α β) :
    a = .x ∨ (∃ c, a = .cst c) ∨ (∃ u v, a = .add u v) ∨ (∃ u, a = .neg u) ∨
      (∃ u v, a = .mul u v) ∨ (∃ u, a = .inv u) := by
  cases h <;> simp

-- RatTrig: its constructors
example : type_of% @RatTrig.cst = ∀ {K : Type} [inst : Field K] {α β : K} (c : K),
    RatTrig α β (.cst c) := rfl
example : type_of% @RatTrig.add = ∀ {K : Type} [inst : Field K] {α β : K} {a b : ExprT K},
    RatTrig α β a → RatTrig α β b → RatTrig α β (.add a b) := rfl
example : type_of% @RatTrig.mul = ∀ {K : Type} [inst : Field K] {α β : K} {a b : ExprT K},
    RatTrig α β a → RatTrig α β b → RatTrig α β (.mul a b) := rfl
example : type_of% @RatTrig.neg = ∀ {K : Type} [inst : Field K] {α β : K} {a : ExprT K},
    RatTrig α β a → RatTrig α β (.neg a) := rfl
example : type_of% @RatTrig.inv = ∀ {K : Type} [inst : Field K] {α β : K} {a : ExprT K},
    RatTrig α β a → RatTrig α β (.inv a) := rfl
example : type_of% @RatTrig.zpow = ∀ {K : Type} [inst : Field K] {α β : K} {a : ExprT K} (k : ℤ),
    RatTrig α β a → RatTrig α β (.zpow a k) := rfl
example : type_of% @RatTrig.sin = ∀ {K : Type} [inst : Field K] {α β : K} {a : ExprT K} (r : ℚ),
    r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.sin a) := rfl
example : type_of% @RatTrig.cos = ∀ {K : Type} [inst : Field K] {α β : K} {a : ExprT K} (r : ℚ),
    r ≠ 0 → Affine a ((r : K) * α) ((r : K) * β) → RatTrig α β (.cos a) := rfl
-- exactly these constructors
theorem ratTrig_ctors {α β : K} {e : ExprT K} (h : RatTrig α β e) :
    (∃ c, e = .cst c) ∨ (∃ u v, e = .add u v) ∨ (∃ u v, e = .mul u v) ∨ (∃ u, e = .neg u) ∨
      (∃ u, e = .inv u) ∨ (∃ u k, e = .zpow u k) ∨ (∃ u, e = .sin u) ∨ (∃ u, e = .cos u) := by
  cases h <;> simp

variable [CharZero K]
-- InTanClass: body of ADR 0053 Appendix A
def InTanClass_C (e : ExprT K) : Prop :=
  e.trigArgs ≠ [] ∧ ∃ α β : K, α ≠ 0 ∧ RatTrig α β e
example (e : ExprT K) : InTanClass_C e = InTanClass e := rfl
end Class

/-! ### TD9: `TanCompleteOn` (its constructor) -/

example : type_of% @TanCompleteOn.mk = ∀ {K : Type} [inst : Field K] [inst_1 : DecidableEq K]
    [inst_2 : CharZero K] [inst_3 : ConstSpan K] {S : ExprT K → Prop}
    {run : (e : ExprT K) → TanResult e},
    (∀ (e : ExprT K) (C L : Type) [inst_4 : Field C] [inst_5 : IsAlgClosed C] [inst_6 : CharZero C]
      [inst_7 : Field L] [inst_8 : Differential L] [inst_9 : Algebra C L] (κ : K →+* C),
      (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → ∀ (T : TrigFns L) (X : L), X′ = 1 →
      e.Defined ((algebraMap C L).comp κ) T X → (run e).Holds κ T X) →
    (∀ e, TanValid e → S e → ∀ why, run e ≠ .refused why) →
    (∀ e, ¬ TanValid e → ∃ why, run e = .refused why) →
    (∀ e why, run e = .refused why → why.Meaning S e) → TanCompleteOn S run := rfl

end Adr53Check.D
