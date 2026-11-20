import Risch

/-!
# ADR 0028's signed-off statements, machine-checked against the repository

The statements of ADR 0028 (signed off 2026-11-14 as draft v3, Appendix A) proved so far, each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020, 0022,
0023 and 0024). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr28_statements.py`. Docstrings are not compared.
Generated from Appendix A by `~/scratch/adr28/stmt/gen.py`; each later stage adds the statements
it proves, the same way.

Stage X1: X-S2 (`runG0X_integral_eq`, `runG0X_notElementary_eq`), X-S3 (`chain_integral`), the
helper `rho_ident`, X-S9 (`integral_holds_reads`), X-S10 (`integral_holds_forall`).
Stage X2: G1 (`nl_reduced_iff`), B2 (`bernoulli_specialSupport`), B2′ (`bernoulli_special_eq_X`), B3
(`bernoulli_noCancel`), B5 (`hasElementaryIntegralAnyConstants_lincomb`), B4 (`bernoulli_reduced_iff`): stage X2 complete.
Stage X3: X-S5 (`g0x_side`), X-S1 (`toG0X_sound`, as amended: A1). Stage X4a: X-S8 (`runG0X_total`), X-S4
(`chain_notElementary`). Stage X4b: X-S6 (`notPowerGuard_irreducible`), X-S7 (`runG0X_sound`): every
statement of Appendix A is proved.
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

namespace Risch.NLM.Adr28Statements

open Risch Risch.NLM Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

section Generic

open Polynomial

variable {K : Type u} [Field K] [Differential K]

/-- **G1. The reduced form (any nonlinear monomial with classified specials).** Over a field
`K` whose constants contain an algebraically closed `C` that is all of `K(t)`'s constants: if
the specials are supported by `S` (N2) with no cancellation at `S`'s factors (N3), then a Laurent
`f` has an elementary integral (any constants) iff `f = v′ + Σ cᵢ·uᵢ′/uᵢ` with `v` Laurent,
`cᵢ ∈ C`, and every `uᵢ ∈ K[t]` a nonzero divisor of a power of `t·S`. (The proof is Bronstein
SI-I Thm 5.7.1's argument at normal places, generic in `η` in `Risch/Monomial/`, plus N3 at the
factors of `S`.) -/
theorem nl_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C K]
    {η : K[X]} (hη : IsNonlinear η)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K η, y′ = 0 → y ∈ (algebraMap C (MonomialExt K η)).range)
    {S : K[X]} (hS0 : S ≠ 0) (hS : SpecialSupport η S)
    (hnc : ∀ p : K[X], p.Monic → Irreducible p → p ∣ S → NoCancelAt η p)
    {f : MonomialExt K η} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K η) f ↔
      ∃ v : MonomialExt K η, IsLaurent v ∧ ∃ (m : ℕ) (c : Fin m → C) (u : Fin m → K[X]),
        (∀ i, u i ≠ 0 ∧ ∃ N : ℕ, u i ∣ (X * S) ^ N) ∧
        f = v′ + ∑ i, algebraMap C (MonomialExt K η) (c i) *
          Differential.logDeriv (aeval (MonomialExt.t : MonomialExt K η) (u i)) :=
  by apply _root_.Risch.NLM.nl_reduced_iff <;> assumption

example : type_of% @nl_reduced_iff.{u} = type_of% @_root_.Risch.NLM.nl_reduced_iff.{u} := rfl
#same_binders nl_reduced_iff _root_.Risch.NLM.nl_reduced_iff


end Generic

section Bernoulli

open Polynomial

variable {K : Type u} [Field K] [CharZero K] [Differential K]

/-- **B2 (Lemma D; proved in the spike, `AlgExp.lean` `special_dvd`).** If `b` solves
`b′ = −nαb − nβ` and (F3) holds, every monic irreducible special `p ≠ t` divides `1 − b·tⁿ`. -/
theorem bernoulli_specialSupport {α β b : K} {n : ℕ} (hn : 0 < n)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n) :
    SpecialSupport (bernoulliEta α β n) (1 - C b * X ^ n) :=
  by apply _root_.Risch.NLM.bernoulli_specialSupport <;> assumption

example : type_of% @bernoulli_specialSupport.{u} = type_of% @_root_.Risch.NLM.bernoulli_specialSupport.{u} := rfl
#same_binders bernoulli_specialSupport _root_.Risch.NLM.bernoulli_specialSupport

/-- **B2′ (Lemma D′).** If `s′ = −nα·s − nβ` has no solution in `K`, `t` is the only monic
irreducible special. (An algebraic solution `s` gives `−p_{d−1}/d ∈ K`, a solution: Lemma A′.) -/
theorem bernoulli_special_eq_X {α β : K} {n : ℕ} (hn : 0 < n)
    (hno : ∀ s : K, s′ ≠ -(n : K) * α * s - n * β) :
    SpecialSupport (bernoulliEta α β n) 1 :=
  by apply _root_.Risch.NLM.bernoulli_special_eq_X <;> assumption

example : type_of% @bernoulli_special_eq_X.{u} = type_of% @_root_.Risch.NLM.bernoulli_special_eq_X.{u} := rfl
#same_binders bernoulli_special_eq_X _root_.Risch.NLM.bernoulli_special_eq_X

/-- **B3 (Lemma E; core proved in the spike, `no_cancel_at_special`).** No cancellation at the
factors of `1 − b·tⁿ`. -/
theorem bernoulli_noCancel {α β b : K} {n : ℕ} (hn : 0 < n) (hb0 : b ≠ 0)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (p : K[X]) (hmon : p.Monic) (hirr : Irreducible p) (hp : p ∣ 1 - C b * X ^ n) :
    NoCancelAt (bernoulliEta α β n) p :=
  by apply _root_.Risch.NLM.bernoulli_noCancel <;> assumption

example : type_of% @bernoulli_noCancel.{u} = type_of% @_root_.Risch.NLM.bernoulli_noCancel.{u} := rfl
#same_binders bernoulli_noCancel _root_.Risch.NLM.bernoulli_noCancel

/-- **B5. Closure** (v2, review M-1; v3, re-review L-1′): `C`-linear combinations of elements
of `K` with elementary integrals (any constants) have one, when `K`'s constants are
algebraically closed. Proof: H7 (`liouville_anyConstants`, needs `ConstantsAlgClosed K`) gives
Liouville forms for `a` and `b`; their `C`-combination is one (`c·cᵢ` is constant by
`hconst`); H8 (`hasElementaryIntegral_of_liouville`) gives the integral. Without
`ConstantsAlgClosed K` the two antiderivatives' extensions would need amalgamating. -/
theorem hasElementaryIntegralAnyConstants_lincomb {C : Type u} [Field C] [Algebra C K]
    (hK : ConstantsAlgClosed K)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0) {a b : K} (c d : C)
    (ha : HasElementaryIntegralAnyConstants K a) (hb : HasElementaryIntegralAnyConstants K b) :
    HasElementaryIntegralAnyConstants K (algebraMap C K c * a + algebraMap C K d * b) :=
  by apply _root_.Risch.NLM.hasElementaryIntegralAnyConstants_lincomb <;> assumption

example : type_of% @hasElementaryIntegralAnyConstants_lincomb.{u} = type_of% @_root_.Risch.NLM.hasElementaryIntegralAnyConstants_lincomb.{u} := rfl
#same_binders hasElementaryIntegralAnyConstants_lincomb _root_.Risch.NLM.hasElementaryIntegralAnyConstants_lincomb

/-- **B4. Theorem NL (Bernoulli).** With `β ≠ 0`, `b ≠ 0`, `b′ = −nαb − nβ`, (F3), `1 − b·tⁿ`
irreducible (the guard X4 gives this for G0X), **and `α` integrable over `K`** (`hα`; v2, review
M-1: the log of `S = 1 − btⁿ` is `S′/S = n·t′/t − nα`, and folding it into `c₀·t′/t` moves
`−nα·c₁` into `w`; without `hα` B4 is false, by the review's counterexamples (a), the zero
derivation, Appendix D §6, and (b), `K = C(x, eˣ)`): a Laurent `f` has an elementary integral
(any constants) iff `f = v′ + c₀·t′/t + w` with `v` Laurent, `c₀ ∈ C`, and `w ∈ K` having an
elementary integral over `K`. For G0X (`K = C(X)`) `hα` holds: every element of `C(X)` has an
elementary integral. (v3, re-review L-1′: `ConstantsAlgClosed K` follows from `hconst` and `hC`,
since `Const(K) ⊆ Const(K(t)) = C`; the proof uses it for H7 on `w`, then H8 over `K(t)`.) -/
theorem bernoulli_reduced_iff {C : Type u} [Field C] [IsAlgClosed C] [Algebra C K]
    {α β b : K} {n : ℕ} (hn : 0 < n) (hβ : β ≠ 0) (hb0 : b ≠ 0)
    (hconst : ∀ c : C, (algebraMap C K c)′ = 0)
    (hC : ∀ y : MonomialExt K (bernoulliEta α β n), y′ = 0 →
      y ∈ (algebraMap C (MonomialExt K (bernoulliEta α β n))).range)
    (hb : b′ = -(n : K) * α * b - n * β) (hexp : HExp α n)
    (hirr : Irreducible (1 - Polynomial.C b * X ^ n))
    (hα : HasElementaryIntegralAnyConstants K α)
    {f : MonomialExt K (bernoulliEta α β n)} (hf : IsLaurent f) :
    HasElementaryIntegralAnyConstants (MonomialExt K (bernoulliEta α β n)) f ↔
      ∃ v : MonomialExt K (bernoulliEta α β n), IsLaurent v ∧ ∃ (c₀ : C) (w : K),
        HasElementaryIntegralAnyConstants K w ∧
        f = v′ + algebraMap C _ c₀ * Differential.logDeriv (MonomialExt.t :
          MonomialExt K (bernoulliEta α β n)) + algebraMap K _ w :=
  by apply _root_.Risch.NLM.bernoulli_reduced_iff <;> assumption

example : type_of% @bernoulli_reduced_iff.{u} = type_of% @_root_.Risch.NLM.bernoulli_reduced_iff.{u} := rfl
#same_binders bernoulli_reduced_iff _root_.Risch.NLM.bernoulli_reduced_iff


end Bernoulli

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

section Statements

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem.
**Proved** (draft v2). -/
theorem runG0X_integral_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P} {v : Lvl 1}
    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w :=
  by apply _root_.Risch.NLM.runG0X_integral_eq <;> assumption

example : type_of% @runG0X_integral_eq = type_of% @_root_.Risch.NLM.runG0X_integral_eq := rfl
#same_binders runG0X_integral_eq _root_.Risch.NLM.runG0X_integral_eq

theorem runG0X_notElementary_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P}
    {j : ℕ} {m : ℤ} (hr : runG0X e = .notElementary P h j m) :
    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m :=
  by apply _root_.Risch.NLM.runG0X_notElementary_eq <;> assumption

example : type_of% @runG0X_notElementary_eq = type_of% @_root_.Risch.NLM.runG0X_notElementary_eq := rfl
#same_binders runG0X_notElementary_eq _root_.Risch.NLM.runG0X_notElementary_eq

/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). **Proved**
(draft v2; review L-1's calibration). -/
theorem chain_integral {α β : Lvl 0} {n : ℕ} {F v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chain α β n F = .integral v c₀ w) :
    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F :=
  by apply _root_.Risch.NLM.chain_integral <;> assumption

example : type_of% @chain_integral = type_of% @_root_.Risch.NLM.chain_integral := rfl
#same_binders chain_integral _root_.Risch.NLM.chain_integral

/-- `ρ` of the certificate's identity, for any `ρ` respecting `Dη` (helper; proved). -/
theorem rho_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
      ρ (Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w) :=
  _root_.Risch.NLM.rho_ident P ρ hD v c₀ w

example : type_of% @rho_ident.{u} = type_of% @_root_.Risch.NLM.rho_ident.{u} := rfl
#same_binders rho_ident _root_.Risch.NLM.rho_ident

/-- **X-S9. The `integral` meaning reads the certificate** (v2, review H-1; the review's R1;
restated over X9 as amended by ADR 0011 amendment B, with `hconst`).
For every `n`: if X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`. So the branch
forgery of R-exp-1244 (`−2x·√u`, whose identity is not `F`) fails X9 (Appendix D, F1′).
**Proved.** -/
theorem integral_holds_reads (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=
  _root_.Risch.NLM.integral_holds_reads hconst S X P h v c₀ w H

example : type_of% @integral_holds_reads.{u} = type_of% @_root_.Risch.NLM.integral_holds_reads.{u} := rfl
#same_binders integral_holds_reads _root_.Risch.NLM.integral_holds_reads

/-- **X-S10. The `∀ ρ` form** (the review's R3; restated over the amended X9 by ADR 0011
amendment B, with `hconst`, the complete certificate's identity): if X9 holds, the identity holds in **every**
realization that respects `Dη` and reads `e` as `F`. **Proved.** -/
theorem integral_holds_forall (hconst : ∀ c : C, (algebraMap C L c)′ = 0) {e : Expr}
    (S : ExpLog L) (X : L) (P : G0XProblem) (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ)
    (w : Lvl 0) (H : (G0XResult.integral P h v c₀ w).Holds C S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = G0XFull.val C ρ' ⟨v, c₀, w, Risch.Hyp.EvenPart.baseInt w⟩ :=
  _root_.Risch.NLM.integral_holds_forall hconst S X P h v c₀ w H ρ' hD' hF'

example : type_of% @integral_holds_forall.{u} = type_of% @_root_.Risch.NLM.integral_holds_forall.{u} := rfl
#same_binders integral_holds_forall _root_.Risch.NLM.integral_holds_forall

/-- **X-S5. (F3) and the side conditions for every computed problem**: `n ≥ 2`, `β ≠ 0`,
`b ≠ 0`, `b′ = −nαb − nβ`, and no nonzero `f ∈ ℚ(x)` with `f′ = N·(−nα)·f` (`N ≥ 1`):
`−nα = a′/a + q` with `q ≠ 0` (Lemma C on `f/aᴺ`). -/
theorem g0x_side (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    2 ≤ P.n ∧ betaOf P ≠ 0 ∧ P.b ≠ 0 ∧
    Tower.base.D P.b = -(P.n : Lvl 0) * alphaOf P * P.b - (P.n : Lvl 0) * betaOf P ∧
    ∀ N : ℕ, 0 < N → ∀ f : Lvl 0,
      Tower.base.D f = (N : Lvl 0) * (-(P.n : Lvl 0) * alphaOf P) * f → f = 0 :=
  by apply _root_.Risch.NLM.g0x_side <;> assumption

example : type_of% @g0x_side = type_of% @_root_.Risch.NLM.g0x_side := rfl
#same_binders g0x_side _root_.Risch.NLM.g0x_side

/-- **X-S1. The transfer (realization).** In any exp/log structure with `X′ = 1` over a field of
characteristic 0: for a problem the front end computed from `e`, there is an injective
`ρ : ℚ(x)(t) → L` with `ρ x = X`, `ρ ∘ Dη = ′ ∘ ρ`, `ρ(t)⁻ⁿ` the radicand's value
`a(X)·e^{qX} + b(X)`, and `e`'s value `ρ F`. (`q·X ∈ S.A` because `q` is one of `e`'s own
exponents; `t` is transcendental over `ℚ(X)` because `θ = e^{qX}` is, by Lemma C on `ℚ(x)`; the
radical nodes' values are powers of one `n`-th root by the `E`-additivity on `S.A`.) Amendment A1
(build, lead 2026-11-14): v3's constants `C` (algebraically closed) and `hconst` are dropped,
unused; only `CharZero L` is needed. -/
theorem toG0X_sound [CharZero L] (e : Expr) (P : G0XProblem) (hP : toG0X e = some P)
    (S : ExpLog L) (X : L) (hX : X′ = 1) (hdef : e.Defined S X) :
    ∃ ρ : Lvl 1 →+* L, Function.Injective ρ ∧ ρ (Lvl.x 1) = X ∧
      (∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) ∧
      (ρ (Lvl.t 0))⁻¹ ^ P.n = P.rad.eval S X ∧
      P.rad.eval S X = ρ (Lvl.up P.a) * S.E ((P.q : L) * X) + ρ (Lvl.up P.b) ∧
      e.eval S X = ρ P.F :=
  _root_.Risch.NLM.toG0X_sound e P hP S X hX hdef

example : type_of% @toG0X_sound.{u} = type_of% @_root_.Risch.NLM.toG0X_sound.{u} := rfl
#same_binders toG0X_sound _root_.Risch.NLM.toG0X_sound

/-- **X-S8. Completeness on the class**: on an input the front end accepts, the run never
refuses (the chain never answers `failed`: `rdeBase` has no `undecided`/`err` on `ℚ(x)`,
`rdeBase_spec`; the identity check passes by X-S3's construction). -/
theorem runG0X_total (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) :
    ∀ msg, runG0X e ≠ .refused msg :=
  by apply _root_.Risch.NLM.runG0X_total <;> assumption

example : type_of% @runG0X_total = type_of% @_root_.Risch.NLM.runG0X_total := rfl
#same_binders runG0X_total _root_.Risch.NLM.runG0X_total

/-- **X-S4. The chain's `notElementary` is exact** on every problem the front end computes:
no Laurent `v ∈ ℚ(x)(t)`, `c₀ ∈ ℚ`, `w ∈ ℚ(x)` give `F = Dη v + c₀·Dη t / t + w`. (Uses
`rdeBase_no`, (F3) for `P` (X-S5), `β ≠ 0` and uniqueness of every step; ADR §2.4.) -/
theorem chain_notElementary (e : Expr) (P : G0XProblem) (hP : toG0X e = some P) {j : ℕ} {m : ℤ}
    (h : chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m) :
    ¬ ∃ v : Lvl 1, IsLaurentB v = true ∧ ∃ (c₀ : ℚ) (w : Lvl 0),
      Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=
  by apply _root_.Risch.NLM.chain_notElementary <;> assumption

example : type_of% @chain_notElementary = type_of% @_root_.Risch.NLM.chain_notElementary := rfl
#same_binders chain_notElementary _root_.Risch.NLM.chain_notElementary

/-- **X-S6. The guard gives irreducibility** of `1 − b·tⁿ` over `C(x)`, `C` algebraically
closed (Capelli), for the image of `b` under any ring hom `φ : ℚ(x) → C(x)` with `φ x = x`. -/
theorem notPowerGuard_irreducible (b : Lvl 0) (n : ℕ) (hn : 2 ≤ n)
    (hg : notPowerGuard b n = true) (φ : Lvl 0 →+* RatFunc C) (hφ : φ (Lvl.x 0) = RatFunc.X) :
    Irreducible (1 - Polynomial.C (φ b) * X ^ n : (RatFunc C)[X]) :=
  by apply _root_.Risch.NLM.notPowerGuard_irreducible <;> assumption

example : type_of% @notPowerGuard_irreducible.{u} = type_of% @_root_.Risch.NLM.notPowerGuard_irreducible.{u} := rfl
#same_binders notPowerGuard_irreducible _root_.Risch.NLM.notPowerGuard_irreducible

/-- **X-S7. Soundness** (the house hypotheses of `integrateExpr_sound`): every answer holds. -/
theorem runG0X_sound (e : Expr) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X) : (runG0X e).Holds C S X :=
  _root_.Risch.NLM.runG0X_sound e hconst hC S X hX hgen hdef

example : type_of% @runG0X_sound.{u} = type_of% @_root_.Risch.NLM.runG0X_sound.{u} := rfl
#same_binders runG0X_sound _root_.Risch.NLM.runG0X_sound


end Statements

end G0X

end Risch.NLM.Adr28Statements

