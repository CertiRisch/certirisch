# ADR 0068: analytic coverage (staging the 2026-12-14 audit's gaps; draft, for sign-off)

**Status:**
- Draft v1 (2026-12-14), docs only, for the lead's sign-off. No Lean has been written and no build started.
- **Number:** reserved on `main` (`8a54f129`).
- **Branch:** `adr68-analytic-coverage` (`~/scratch/wt-adr68`).
- **Source:** `notes/analytic-coverage-audit-2026-12-14.md` (on `main`, `b330d4cb`). Its row numbers (T1–T15)
  are cited below.

## 0. The request (the lead, 2026-12-14), verbatim

```
Please write ADR 0068 (analytic coverage) for my
sign-off, staging the gaps in this order:
- AC-1, closure batch: integrateRational_sound's analytic reading; one
  generic transfer for all routed algebraic notElementary answers; the
  stated corollary that pointwise nonexistence rules out an elementary
  antiderivative on any interval; risch's tower corollary (a); and
  integrateK (a).
- AC-2: A8-G form (b) for milestones 1–3 and the S3 part of milestone 4,
  plus the six routed algebraic integral answers.
- AC-3: the parametric side (notElementary first, then integral (a), then
  (b)).
List A6e, trig-mixed, integrateC crossing, A8-B′ (after C2), class C (after
its answers exist), and the continuity polish as later or blocked. For each
stage give the statement texts, sizes and statement checks. Draft only; no
build until I sign off.
```

## 1. Summary

| stage | contents (audit rows) | new definitions for sign-off | size (new Lean lines, with tests and checks) |
|---|---|---|---|
| **AC-1** | `integrateRational` (a) and (b) (T1); one generic transfer for routed `notElementary` answers, five router instances and a real-point form (T11); `ElementaryOn` and the interval corollary of pointwise nonexistence, with instances (T2, T3′, T8, T11, T14); `risch`'s `integral` germ (a) (T2′); `integrateK` (a) on `ℚ(i)` (T5) | D-RF `ratFnC`; D-EO `ElementaryOn` | 1,100–2,000 |
| **AC-2** | AC-2a: A8-G form (b) on superelliptic curves, for milestones 1–3 and S3's part of milestone 4 (T14). AC-2b: form (a) for `routeExpr6`'s six unread algebraic `integral` answers: `g0k`, `sub`, `sq`, `g0x`, `g0f`, `gc` (T10) | D-YJ `branchFn`; D-CL `ContLogAlg`; D-AF `algAntiFn`; one antiderivative-germ definition per route, D-AG-k | 2,400–5,400 |
| **AC-3** | the parametric side (T12, T13): AC-3a `notElementary` (a); AC-3b `integral` (a); AC-3c `integral` (b) | D-AGK `antiGermK`, D-GK `realFormK` | 2,000–3,900 |

**Total:** 5,500–11,300. Each stage is drafted, then signed off, then built and gated, before the next starts
(the A8 pattern). The staging is the lead's. The proposed stop rule is each stage's upper bound plus 15%: past it,
the stage stops and reports.

The statements below are Lean shapes. Names are provisional, and binders may move at the stage's draft. The draft
compiles them, and the statement check pins the signed texts.

**Forms** (as in the audit):
- **(a)** a germ at a point, with chosen local branches.
- **(b)** one antiderivative on an open interval `J` minus an excluded set `Z`, with the branch continued along `J`.
  `Z` is closed and discrete in `J`; in AC-1 (1) it is finite.

## 2. AC-1: the closure batch

### 2.1 `integrateRational`'s analytic reading (T1)

`integrateRational_sound`'s `integral c` says `f = v′ + Σ aᵢ·(log Gᵢ)′` in `ℚ(x)`, with `aᵢ ∈ ℚ` and `Gᵢ ≠ 0`.

**D-RF (helper; for review).** `ratFnC (p : RatFn ℚ) (z : ℂ) : ℂ`: `p.toRatFunc`'s numerator over its denominator,
mapped to `ℂ[z]` and evaluated at `z`. It is fixed by `mk_ratFnC`: off the denominator's zeros, its germ is
`p.toRatFunc` evaluated at `X z₀`.

```lean
/-- AC-1-R (a). -/
theorem integrateRational_germ (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (z₀ : ℂ) (hpole : (f.toRatFunc.denom.map (algebraMap ℚ ℂ)).eval z₀ ≠ 0)
    (ℓ : Polynomial ℚ → M z₀)
    (hℓ : ∀ aG ∈ c.logs, ℓ aG.2.toPoly ∈ AnG z₀ ∧
      expAn z₀ (ℓ aG.2.toPoly) = (aG.2.toPoly.map (algebraMap ℚ ℂ)).eval₂ (algebraMap ℂ (M z₀)) (X z₀)) :
    ∃ hf : AnalyticAt ℂ (ratFnC f) z₀,
      (mk z₀ (ratFnC c.v) _ + (c.logs.map fun aG => (aG.1 : M z₀) * ℓ aG.2.toPoly).sum)′ =
        mk z₀ (ratFnC f) hf.meromorphicAt

/-- AC-1-R (b): a rational integrand on an interval free of its poles. The log arguments' real zeros in `J` are
finitely many, and the real form `v + Σ aᵢ·log|Gᵢ|` is, off them, one antiderivative on all of `J` up to a single
constant. There are no jumps: the coefficients are rational, so `jumpLattice` is `0`. -/
theorem integrateRational_real (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    let Z := {t ∈ J | ∃ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t = 0}
    Z.Finite ∧ ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J \ Z,
      F t = (ratFnC c.v t).re + (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C
```

**Proof plan.**
- **(a):** map `ℚ(x) → M z₀`, `x ↦ X z₀`. That is a differential hom, A8-B's `mk_eval_map` extended to quotients.
  Then use `logDeriv_expAn`.
- **(b):** `v` has no pole in `J`; Liouville gives poles of `v` ⊆ poles of `f`, which is to be proved as a lemma.
  Then apply A6d's `realForm_cross_gen` to the evaluation family `s ↦ (p ↦ germ of p at s)`, which is coherent
  because it is one rational function. The certificate becomes a `TowerIntegralCert` on the base tower, so
  `jumpLattice c = 0` (rational `cᵢ`, no root sums). Finiteness comes from finitely many roots. In practice `Z` is empty: a real root of `Gᵢ` in `J` would be a pole
  of `f` unless `aᵢ = 0`. The statement keeps `Z`, so that it does not depend on the producer's normalization.
- **Size:** 250–500.

### 2.2 One generic transfer for routed `notElementary` answers (T11)

Every router `routeExpr`…`routeExpr6` has a soundness theorem in E2E's shape: `Holds` in every exp/log structure
`S` on a field `L` generated over `C` by `X` and `e`'s values. `routeTrig3_notElementary_germ` already does the
transfer for the trig route. AC-1 does it once, for any such claim.

```lean
/-- AC-1-N: generic. Any claim of non-elementarity made in every generated structure transfers to germs. -/
theorem notElementary_germ_of_generated (e : Expr)
    (hall : ∀ (L C : Type) [Field L] [Differential L] [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]
      [CharZero L] (S : ExpLog L) (X : L), (∀ c : C, (algebraMap C L c)′ = 0) →
      (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) → X′ = 1 →
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤ →
      e.Defined S X → ¬ HasElementaryIntegralAnyConstants L (e.eval S X))
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀)

/-- AC-1-N6: the router instance (the top router; the others are the same, with `routeExprN_sound`). -/
theorem routeExpr6_notElementary_germ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false)
    (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval S (X z₀)

/-- AC-1-N6r: at real points, in the shape of `integrateExpr_notElementary_real`. -/
theorem routeExpr6_notElementary_real (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC)
    (e : Expr) (hv : (routeExpr6 pr pr2 prF prG e).verdict = some false) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt
```

**Instances:** `routeExpr_`, `routeExpr2_`, `routeExpr3_`, `routeExpr4_`, `routeExpr5_` and `routeExpr6_notElementary_germ`.
Each needs `routeExprN_verdict_false`, "`verdict = some false` and `Holds` give `¬ HasElementaryIntegralAnyConstants`"
(the `false` counterpart of `routeExpr5_integral`'s form, which exists today only for `true`). That covers every routed
algebraic `notElementary` exit, Tor, Jac and JacK's included where routed.

**Proof plan:**
1. `valField_germ` gives the values field `F ⊆ M z₀` with the restricted structure.
2. `hall` at `F` gives non-elementarity in `F`.
3. ADR 0037's T4 `not_elemOver_of_formal`, T5 `elemOver_mono` and T6 `ratZ_le_of_deriv_one` finish, as in
   `routeTrig3_notElementary_germ`.

**Size:** 200–400.

### 2.3 The interval corollary of pointwise nonexistence (T2, T3′, T8, T11, T14)

**D-EO (for sign-off).** `F` is elementary on a real set `J`: analytic at every point of `J`, with an elementary
germ there.

```lean
def ElementaryOn (J : Set ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ s ∈ J, ∃ h : AnalyticAt ℂ F s, IsElementaryGerm (s : ℂ) (mk (s : ℂ) F h.meromorphicAt)

/-- AC-1-I: one point of nonexistence rules out an elementary antiderivative on any set containing it. -/
theorem not_elementaryOn_of_germ {J : Set ℝ} {f : ℂ → ℂ} {s : ℝ} (hs : s ∈ J) (hf : AnalyticAt ℂ f s)
    (hno : ¬ ∃ g : M (s : ℂ), IsElementaryGerm (s : ℂ) g ∧ g′ = mk (s : ℂ) f hf.meromorphicAt) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z
```

**Instances, one each:** `integrateExpr_notElementary_on`, `routeTrig3_notElementary_on`, `routeExpr6_notElementary_on`
(from AC-1-N6r), `risch_notElementary_on` (through a realization into germs at each point) and `algC_notElementary_on`
(milestones 1–4, from `germ_M1`…`germ_M4` at a branch). Each says: if the run answers `notElementary`, then on any
open real interval where the conditions hold, no function elementary on it is an antiderivative.

**Size:** 100–200 for the definition, the theorem and five instances.

**Sanity tests (D-EO):**
- `x ↦ z`, `exp`, and `log` on `(0, ∞)` are `ElementaryOn` (positive);
- `ElementaryOn ∅ F` holds for every `F` (vacuous on `∅`, so instances need `J` nonempty and use one point);
- a function not analytic at a point of `J` is not `ElementaryOn J`.

### 2.4 `risch`'s tower corollary (a) (T2′)

```lean
/-- AC-1-T: `risch`'s `integral` answer as germs, for any differential hom of the tower into `M z₀` and any
local branches (A7's `certVal_eq_antiGerm_deriv` with the certificate's identity). -/
theorem risch_integral_germ {n : ℕ} (T : Tower n) (f : Lvl n) (c : TowerIntegralCert T f)
    (hc : checkTowerIntegral T f c = true) (hr : risch T f = .integral c hc)
    (z₀ : ℂ) (ρ : Lvl n →+* M z₀) (hρ : ∀ a, ρ (T.D a) = (ρ a)′)
    (ℓ : Lvl n → M z₀) (ρr : RootSumX n → ℂ → M z₀)
    (hℓ : LogBranches z₀ ρ c ℓ) (hρr : RootBranches z₀ ρ c ρr) :
    (antiGerm z₀ ρ c ℓ ρr)′ = ρ f
```

It needs no realization: the certificate's identity holds in `Lvl n` (`checkTowerIntegral_sound`), so it holds
after any differential hom. The proof is about 40 lines; with tests, 80–150.

### 2.5 `integrateK` (a), on `ℚ(i)` (T5)

`integrateK e G`'s `integral` means `e = G′` in every structure where both are defined. Form (a) reads both
through ADR 0041's `cvalL` with chosen branches. The instance is `K = ℚ(i)`, the README's "trigonometric answers
of `integrateK`". General number fields `K` need a `kbridge` over `σ : K →+* ℂ`; that is listed as an option, not
in AC-1.

```lean
/-- AC-1-K. -/
theorem integrateK_germ (e G : ExprK QI) (c : RepCertK) (o : RepOutK QI) (hrep hid)
    (h : integrateK e G = .integral c o hrep hid) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hk : KHypsK (ExprK.add e G) z₀ L D) :
    ∃ (he : AnalyticAt ℂ (cvalL L e) z₀) (hG : AnalyticAt ℂ (cvalL L G) z₀),
      (mk z₀ (cvalL L G) hG.meromorphicAt)′ = mk z₀ (cvalL L e) he.meromorphicAt
```

**Proof:** `kbridge` on `e + G` gives both defined in `D`'s structure, with their germs as values; then
`integrateK_sound` at `M z₀`. That needs `Algebra.IsAlgebraic ℚ QI`, which is in the library. **Size:** 200–400.

### 2.6 AC-1's statement check, tests and checklist

**`Test/Adr68Statements.lean`** pins:
- the D-RF and D-EO bodies;
- AC-1-R (a), (b); AC-1-N; the six router instances; AC-1-N6r; AC-1-I and its five instances; AC-1-T; AC-1-K.

**`scripts/test_adr68_statements.py`** follows `test_adr67_statements.py`'s pattern and joins `fullsuite.sh` and
`ci.yml`'s statement step in AC-1's merge (checklist item 14). Its negative controls, each a false statement or a
different type-correct body:
- AC-1-R (b) claiming `Z = ∅`;
- AC-1-R (a) with `aᵢ` read as `1`;
- AC-1-N with `hdef` dropped;
- AC-1-N6 for `verdict = some true`;
- D-EO without analyticity;
- AC-1-I concluding from `J` alone, without the point;
- AC-1-T with `ρ` not differential (`hρ` dropped);
- AC-1-K with `e` and `G` swapped;
- one binder kind.

**Path tests (`Test/Adr68.lean`, with kernel files where a run is needed):**
- `integrateRational` on `1/(x² − 1)`, real form `½ log|x − 1| − ½ log|x + 1|` on `(−1, 1)`, with `Z = ∅`;
- the same on `(1, ∞)`;
- `2x/(x² − 2)` on `(−√2, √2)` (`Z = ∅`) and on `(√2, ∞)`;
- a routed `notElementary` exit: a G0 or Sq entry whose `#guard` pins the verdict;
- `risch_integral_germ` on `x`'s tower, `∫ 1/x` at `z₀ = 1`;
- `integrateK` on a trig candidate (`G = sin x`, `e = cos x` in `ℚ(i)` form).

**Checklist items, for the draft:**
1. **Rule 9c:** branches are quantified; no producer supplies a witness.
2. **Degenerate settings:**
   - `f = 0` and constant `f`;
   - no log terms;
   - `z₀` at a pole, excluded by `hpole`, with a test that it is needed;
   - `e` undefined at `z₀`, excluded by `hdef`;
   - `J = ∅`, where D-EO is vacuous (test).
3. **Non-vacuity:** AC-1-R's hypotheses hold off a finite set; AC-1-N6r's existence part; the D-EO positives.

**Size:** 1,100–2,000.

## 3. AC-2: A8-G form (b) and the six routed algebraic `integral` answers

### 3.1 AC-2a: A8-G form (b) on superelliptic curves (T14)

**Scope:**
- inputs with `superF inp.C = some T`, which is milestones 1–3's scopes (`superM1`, `S3`) and S3's part of `S4`;
- an open interval `J ⊆ ℝ` where `T` and `den` have no real zero.

There `T/T(a)` keeps a constant sign (positive), so `Y(z) = c·exp(log(T(z)/T(a))/n)` is one analytic function on a
complex neighbourhood of `J`. It is A8-B's branch, continued along `J`.

**Definitions (for sign-off at AC-2's draft):**
- **D-YJ `branchFn T n a c z`:** `c·exp(log(T(z)/T(a))/n)`, `cⁿ = T(a)`. A8-B's formula as a function, with
  `branchFn_branch` (it is a branch at every point of `J`) and `branchFn_all` (every branch continued along `J` is
  `ω·branchFn`).
- **D-CL `ContLogAlg J Z u ℓ`:** `ℓ : ℝ → ℂ` is a continuous logarithm of `u` on `J \ Z`: continuous, with
  `exp ∘ ℓ = u`. This is ADR 0050's D-θ in complex form.
- **D-AF `algAntiFn a Y ℓ t`:** `v(t, Y(t)) + Σ_b Σ_ρ Σ_{(c,u) ∈ b} c(ρ)·ℓ_{b,ρ,(c,u)}(t)`, an answer's
  antiderivative along `J`, read through a branch function `Y` and continuous logarithms `ℓ`.

```lean
/-- AC-2a-S: an answer holding in every realization is, along a superelliptic branch continued on `J`, one
antiderivative of the integrand on all of `J`, up to locally constant jumps in `2πi·Σ ℤ·c(ρ)` across `Z`.
`Z` is the excluded set: zeros and poles of the log arguments along the branch, closed and discrete in `J`. -/
theorem algAnti_interval {inp : AlgInput} {T : PQ} (hT : Risch.G5.superF inp.C = some T)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (hTJ : ∀ t ∈ J, polyFn T t ≠ 0)
    (hdenJ : ∀ t ∈ J, polyFn inp.den t ≠ 0) (a : AlgAntider2)
    (h : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
      [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L), (AlgResult2.integral a).Holds R)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) (c : ℂ) (hc : c ^ inp.C.n = polyFn T t₀) :
    let Y := branchFn T inp.C.n t₀ c
    let Z := excl a Y J
    (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
    ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (gFn inp Y t) t) ∧
      ∀ ℓ, ContLogAlg' a Y J Z ℓ →
        (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - algAntiFn a Y ℓ y = F t - algAntiFn a Y ℓ t) ∧
        ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
          (F t₂ - algAntiFn a Y ℓ t₂) - (F t₁ - algAntiFn a Y ℓ t₁) ∈ algJumpLattice a

/-- AC-2a-M: the milestone corollaries (milestone 1 through `toR2`; milestone 4 on its S3 part). -/
theorem interval_M1 … (h1 : Risch.AlgC.M1.integrateM1 inp = .integral a') …   -- `S1b inp`, `toR2`
theorem interval_M2 … theorem interval_M3 …
theorem interval_M4_S3 (hS3 : Risch.AlgC.M3.S3 inp) …
/-- AC-2a-E: the hypotheses can be met: `ContLogAlg'` has a solution on every `J` (as A6c's `cross_reps_exist`). -/
theorem algLogs_exist …
```

`gFn inp Y t = (Σ numᵢ(t)·Y(t)ⁱ)/den(t)`. `excl` is the excluded set: zeros and poles of the log arguments
`u(ρ)(t, Y(t))`. `algJumpLattice a` is the subgroup `2πi·Σ ℤ·c(ρ)`.

**Proof plan:**
1. The family `s ↦ germReal s (Y's germ)` is coherent on `J` (`CohF`), since `Y` and every element are one function.
2. On each point of `J \ Z`, A8-G's `germ_holds` gives the identity of germs.
3. A6c's local crossing (`cross_local`) and global assembly (`cross_global`) are generic in the functions. They
   take `f = V′ + Σ cᵢ·logDeriv Uᵢ`, which is what (2) gives with `V = v(t, Y)` and `Uᵢ = u(ρ)(t, Y)`. They are
   reused directly; `realForm_cross_gen` is `TowerIntegralCert`-specific, so it is not.

**Size:** 1,200–2,500, including the existence of continuous logarithms (`algLogs_exist`) and the excluded set's
discreteness.

### 3.2 AC-2b: the six routed algebraic `integral` answers, form (a) (T10)

These are `g0k` (ADR 0017), `sub` (G0Sub), `sq` (`routeExpr2`), `g0x` (ADR 0028), `g0f` (ADR 0031) and `gc`
(ADR 0032). Each follows A7's pattern:
1. the route's certificate identity, in any realization of the routed problem;
2. read through an embedding `ι : K →ₐ[ℂ] M z₀` commuting with `′`;
3. `kbridge` for the integrand's reading;
4. a realization of the routed problem in the germ field, built from the radical's branch at `z₀`, as A7's
   headlines do through `KHyps`.

The antiderivative germ's definition differs per route (D-AG-k: e.g. G0F's `Σ` over nodes, GC's `gcReads` basis
`Σ c_{ji}xⁱvⱼ`); each is for sign-off at AC-2b's draft.

```lean
/-- AC-2b-k (template; one per route k ∈ {g0k, sub, sq, g0x, g0f, gc}). -/
theorem k_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (hr : routeExpr6 pr pr2 prF prG e = <route k's integral answer with certificate c>)
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D)
    (Yb : <the route's radical branch at z₀>) (hYb : <it is a branch>) (ℓ : _) (hℓ : <local logarithms>) :
    ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      (antiGerm_k z₀ c Yb ℓ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt
```

**Size:** 150–400 per route, so 900–2,400 for the six; the `gc` route (general curves) is the largest.
**Open point for the lead:** A7's realization step took the embedding as a hypothesis. AC-2b keeps that shape
(no new branch-existence proof) unless the lead wants each route's realization constructed, which adds about
100–200 per route.

### 3.3 AC-2's statement check and checklist

- **Statement check:** the AC-2 block of `Test/Adr68Statements.lean`, with body pins of D-YJ, D-CL, D-AF and D-AG-k.
- **Negative controls:**
  - AC-2a-S without `hTJ` (false at a real zero of `T`: `y² = x` on `(−1, 1)`);
  - `algJumpLattice` read as `0` (false for a non-real `c(ρ)`);
  - `branchFn` with `/2` for `/n`;
  - for each AC-2b-k, the antiderivative germ without its log part.
- **Path tests:**
  - `∫ dx/y`-type `integral` answers on `y² = x³ + 1` on `(0, ∞)`;
  - a milestone 3 input with several places at infinity;
  - one routed input per AC-2b route, its answer pinned by `#guard`.
- **Non-vacuity:** `algLogs_exist` and A8-B's `superF_branch` on every `J` free of real zeros of `T`.

## 4. AC-3: the parametric side (T12, T13)

### 4.1 AC-3a: `notElementary` (a)

**The gap.** `runE`'s answers hold in every exp/log structure on a field generated by `e₀`'s values (`ExpSound`).
Their hypotheses are discharged at `cS r` on the whole germ field (`hyp_real`, `hyp_real_indep`, `hypRad_of_N1`).
`M r` is not generated by `e₀`'s values, so nothing transfers today.

**The fix:** restrict `cS r` to the values field (A3's `valFieldK` pattern, over `FQ k` read by `κ`), carry
`Hyp` to the restriction, then apply T4–T6.

```lean
/-- AC-3a-S: a `notElementary` answer whose hypothesis holds at `cS r` holds as germs at `r`. -/
theorem runE_notElementary_germ (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    (e₀ : ExprK (FQ k)) (hne : (runE (towerBuilderFQ k) rep true e₀).IsNotElementary)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ)
    (hdef : e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)))
    (hyp : (runE (towerBuilderFQ k) rep true e₀).Hyp κ (cS r)) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))

/-- AC-3a-U: unconditional on `viaP` and `ranAbs` answers (`hyp_real`). -/
theorem runE_notElementary_germ_viaP_ranAbs …
/-- AC-3a-I: under ledger independence (the Schanuel boundary), `ranGen` too (`hyp_real_indep`). -/
theorem runE_notElementary_germ_indep … (hi : LedgerIndep (cfFQ rep k (nEL e₀)) e₀ κ r) …
/-- AC-3a-N1: `ranRel` under N1's class (`hypRad_of_N1`). -/
theorem runE_notElementary_germ_N1 …
```

**Risk R-3a:** `Hyp`'s clauses (`CertInA`, `LedgerConsistent`, `HypRad`) read the structure's domain `A`. In the
restriction, `A` becomes `A ∩ F`.
- If a certificate's element is not in the values field `F`, the clause does not transfer. Ledger constants are
  constants, so they lie in `F`, but certificate elements need a check.
- The draft's first step is to check this on the `ranAbs` and `ranGen` paths.
- If it fails, the alternative is a soundness theorem for structures **containing** the values (`ExpSound` with
  `adjoin ⊇` instead of `= ⊤`), which would touch S2b's proofs. That is costlier and would be reported before
  starting.

**Size:** 300–700, about 1,000 if the fallback is needed. This also makes the README's parametric `notElementary`
sentence true (the audit's finding).

### 4.2 AC-3b: `integral` (a)

**D-AGK (for sign-off).** `antiGermK r κ' φ c ℓ ρ`: A5a's `antiGerm` for `TowerIntegralCertK` certificates over
`FQ (k + J)`, with constants read by `κ'` (the answer's ledger valuation).

```lean
/-- AC-3b-S: an `integral` answer's certificate is an antiderivative germ at `r`, for every hom `φ` of the
answer's tower representing `e₀` there and every choice of local branches, given the answer's hypothesis. -/
theorem runE_integral_germ (rep : FQRep) (hrep : …) (e₀ : ExprK (FQ k))
    (c : <the answer's TowerIntegralCertK>) (hc : <runE answers integral with c>)
    (κ : FQ k →+* ℂ) (r : ℝ) (hκ : RealK κ) (hdef : …)
    (κ' : FQ (k + nEL e₀) →+* ℂ) (hκ' : <κ' extends κ and meets the answer's Hyp>)
    (φ : LvlK (FQ (k + nEL e₀)) n →+* M (r : ℂ)) (hφ : IsRepK … φ) (ℓ ρ) (hℓ : LogBranchesK …) (hρ : RootBranchesK …) :
    (antiGermK r κ' φ c ℓ ρ)′ = e₀.eval ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ))
```

There are corollaries as in AC-3a (`viaP`/`ranAbs` unconditional; `ranGen` and `ranRel` under their hypotheses).
`ranGen`'s `integral` answers stay conditional on `κ'` (ADR 0061's transfer is the separate fix).

**Size:** 600–1,200.

### 4.3 AC-3c: `integral` (b)

**D-GK `realFormK`:** A6b's real form for `TowerIntegralCertK`, with complex log coefficients read by `κ'`.

```lean
/-- AC-3c-S: as A6c's `realForm_cross_unconditional`, for `runE`'s `integral` answers at real parameter values. -/
theorem runE_realForm_cross (…) (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e₀.conditions, cd.RealHoldsAtK κ t) :
    ∃ Z : Set ℝ, (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ Z) ∧ ∃ F : ℝ → ℝ,
      (∀ t ∈ J, HasDerivAt F (realValAtK κ t e₀) t) ∧ ∃ V U S θ, <A6c's representatives> ∧
        ∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - realFormK c V U S θ y = F t - realFormK c V U S θ t
```

**Proof:** A6d's `realForm_cross_gen` pattern for `TowerIntegralCertK`, plus a coherence lemma for the run's
parametric towers at real `κ` (A6a's `run_gens`, for `FQ`). **Size:** 800–1,500.

### 4.4 AC-3's statement check and checklist

- **Statement check:** the AC-3 block of `Test/Adr68Statements.lean` (bodies of D-AGK, D-GK).
- **Negative controls:**
  - AC-3a-S without `hyp`: false at W-3's `x·log 2` with `κ(c₀) = log 2`, which is ADR 0051's spike, recorded;
  - AC-3b-S with `κ` for `κ'` (S2b-C's `1/((x − σ₀)(x − c₀))`);
  - AC-3c-S with `Z = ∅`.
- **Path tests:**
  - `x·e^{c₀x}` (a `viaP` answer);
  - a `ranAbs` input with `log 2`;
  - an N1 input with `√2` under `hR2`, if any is answered.
- **Item 10 (non-vacuity):** `hyp_real`'s cases, and the scope's `InTransClass` (defined at a real point).

## 5. Later or blocked (not staged)

| item | status | why, and what unblocks it | estimate |
|---|---|---|---|
| **A6e** (T9's (b)): A7's routes on intervals, the real branch of `√P` | later (unblocked) | not in the lead's order. Recorded in ADR 0066 §4.4; AC-2a's machinery (branch functions, continuous logarithms) is reusable there | 1,650–3,300 (ADR 0066) |
| **A6d-2** (T7's (b)): the trig route through G0/Hyp/HypB/HypK on intervals | blocked on A6e | A6e composed with A6d-1 (ADR 0066 §4.4) | 700–1,300 after A6e |
| **trig mixed with `exp`/`log`** (T6′) | blocked | needs a coherent choice of A5b's realization across points (ADR 0066 §17.7) | not scoped |
| **`integrateC` crossing** (T4) | later (unblocked) | an A6c analogue for candidates' log terms | 400–800 |
| **A8-B′** (branch existence on class-P plane curves) | **done** (ADR 0067 §21; merged `6f0301c5`, 2026-12-15) | the lead's ADR 0067 decision (3). AC-2a's extension to milestone 4's class-P part is AC-2a-P (§15, built §16) | AC-2a-P: 290–550 (§15.7) |
| **class C** (T15) | blocked until class C has answers | A8-G's `germ_holds` is curve-generic and applies as soon as class C's `AlgResult2` answers exist; it also needs A8-B′ | small once answers exist (instances only) |
| **`integrateK` (a) on general number fields** | later (option) | `kbridge` over `σ : K →+* ℂ` | 300–600 |
| **AC-3a on out-of-class rescaled answers** | not covered (the lead, 2026-12-14, option (a)) | a certificate with a rescaled exp generator (`genE` scale `d ≥ 2`) has its generator `e^{a/d}` outside the values field: e.g. `e^{2x}` in the field and `e^{x}` not. The values-field restriction then fails `CertInA`'s division clause (§12.1), and no other structure on the values field repairs it. In class the builder never rescales (`reached_scale`), so this affects only out-of-class answers. Unblocked by the fallback (§12.2 (b)): soundness on fields algebraic over the values field, which touches S2b's proofs | 1,000 or more |
| **AC-3c's `runE` corollary** | later (the lead, 2026-12-14, decision 2 of §13.3) | AC-3c-S is generic in the certificate; applying it to `runE`'s `integral` answers on an interval needs the run's maps to cohere along `J` (A6a's `run_gens` for `FQ`) and a real-value reading of `ExprK (FQ k)` at real `κ` (an analogue of `cbridge`, `realValAt`, `RealHoldsAt`) | +400–800 |
| **continuity polish** | shelved (ADR 0066 §19) | A6d-1b (floor-and-period formula), A6r (Rioboo, as a witness), Jeffrey–Rich rectification (unverified source), certified rewrites | not counted |

## 6. Decisions for the lead

1. **AC-1 as listed**, with D-RF (helper) and D-EO for sign-off now.
2. **AC-2b's realization step:** keep A7's shape (the embedding as a hypothesis), or construct each route's
   realization (+100–200 per route).
3. **AC-3a's fallback** if R-3a fails: report before taking the costlier route (proposed), or proceed.
4. **Stop rule:** each stage's upper bound plus 15% (AC-1 2,300; AC-2 6,200; AC-3 4,500).
5. **Statement check:** one file, `Test/Adr68Statements.lean`, grown per stage. It joins `ci.yml` in AC-1's merge.

## 7. Pre-sign-off checklist (for a scoping draft: items 1, 2, 4, 5 and 10; the rest at each stage's draft)

1. **Rule 9c:**
   - every branch (`ℓ`, `ρ`, `Y`, `c`) is quantified or constructed;
   - no producer supplies a witness;
   - the realizations in AC-2b follow A7: hypothesized, or constructed under decision 2.
2. **Degenerate settings,** listed per stage (§2.6, §3.3, §4.4) and machine-checked at each draft.
4. **No unstated signatures:** every stage has stated lemmas above. Provisional names are marked; placeholders
   `<…>` (AC-2b-k's route answer, AC-3b's certificate) are filled at the stage's draft from the route's own types.
5. **Path coverage:** each stage has an end-to-end path test on a real input (§2.6, §3.3, §4.4).
10. **Non-vacuity:** stated per stage. AC-1's D-EO instances need a nonempty `J` and use one point; AC-2a's need
    `algLogs_exist`; AC-3's are `hyp_real`'s cases.

**Stopped for the lead's sign-off.** No Lean has been written.

## 8. Decisions and sign-off (the lead, 2026-12-14)

Verbatim:

```
ADR 0068 v1: thanks, clear draft. Decisions:
1. AC-2b: construct the realization per route (+100–200 each); no
   realization-as-hypothesis.
2. AC-3a: report before taking the fallback.
3. Stop rule: each stage's upper bound + 15%.
4. Single Test/Adr68Statements.lean, grown per stage, joining CI in AC-1's
   merge.
AC-1 signed off as listed, with ratFnC and ElementaryOn, on one condition:
add positive controls proving ElementaryOn holds for known elementary
antiderivatives (at least 1/x on (0,1), 1/(1+x²), and one algebraic
integrand), so the notElementary-on-intervals results can't be vacuous
through a too-narrow definition. Include them in the statement checks.
Then build AC-1.
```

Recorded:
- **AC-2b** constructs each route's realization in the germ field. Its size becomes 1,500–3,600, and AC-2 becomes
  3,000–6,600 (stop rule 7,600).
- **AC-3a** reports before any fallback.
- **Stop rules:** AC-1 2,300; AC-2 7,600; AC-3 4,500.
- **Statement check:** one file, `Test/Adr68Statements.lean`, grown per stage.
- **AC-1 is signed off.** The positive controls for D-EO are part of AC-1 and pinned by the statement check:
  - `log` is `ElementaryOn (0, 1)`, with derivative `1/z`;
  - an antiderivative of `1/(1 + z²)` is `ElementaryOn ℝ`;
  - an algebraic case: `√(1 + z²)` is `ElementaryOn ℝ`, with derivative `z/√(1 + z²)`.

## 9. The AC-1 build (2026-12-14; branch `adr68-ac1`)

### 9.1 What was built

| File | Lines | Content |
|---|---|---|
| `Risch/Analytic/Coverage.lean` | 839 | AC-1 as signed off (§2), with the positive controls (§8) |
| `Test/Adr68.lean` | 171 | D-EO sanity tests and controls; path tests |
| `Test/Adr68Statements.lean` | 297 | body pins of `ElementaryOn`, `ratFnC`, `polyQ`; 22 statement copies in `∀`-form with `type_of%` `rfl` and `#same_binders` (generated from the library by `gen_stmts.py`, kept in `notes/research/analytic-model/adr68/`) |
| `scripts/test_adr68_statements.py` | 174 | 2 positive and 16 negative controls; the path check (10 statements and `#guard`s) with 3 controls |
| `scripts/fullsuite.sh`, `.github/workflows/ci.yml` | +1, +4 | the check joins both in this merge (§6 decision 4; established pattern, logic unchanged: reported, not for sign-off) |
| `Risch.lean` | +1 | the import |
| `notes/lemma-map.md` | +5 rows | RISCH-0068-1..5 |
| `notes/mathlib-feedback.md` | §2.15 | `Complex.arctan` has no derivative or analyticity lemma (the lead asked for the entry, 2026-12-14) |

**Total:** 1,481 new lines, against AC-1's estimate of 1,100–2,000 and its stop rule of 2,300.

**Where the build follows §2's texts, and where it differs:**
- **AC-1-R (a):** as signed, with `ratFnC_mero c.v z₀` in place of `_` for the germ's meromorphy proof.
- **AC-1-R (b):** as signed.
  - It goes through A6c's `cross_global` with the trivial lattice. `cross_real` gives jumps of `0`, because the
    coefficients are rational.
  - `v_noPole` shows that `v` has no pole where `f` has none: `cross_local` gives `0 ≤ ord v`, and `v`'s reduced
    numerator does not vanish at a root of its denominator (coprimality).
- **AC-1-N:** as signed. One lemma is added in `Risch.GCRoute`: `verdict6_false_holds`, the `false` counterpart of
  `verdict5_false_holds`. The router instances use the existing `verdict…_false_holds` (routers 1–5).
- **AC-1-I:** as signed, with five instances. `routeTrig3_notElementary_on` reads the integrand as
  `cval e`, the trig route's own reading.
- **AC-1-T, AC-1-K:** as signed. AC-1-K uses two helpers, `khypsK_add_left` and `khypsK_add_right`.
- **D-EO's positive controls** (§8):
  - `elementaryOn_inv`: `log` on `(0, 1)`.
  - `elementaryOn_arctan`: `log((1 + iz)/(1 − iz))/(2i)` on `ℝ`. Mathlib's `Complex.arctan` has no derivative
    lemma (`mathlib-feedback.md` §2.15).
  - `elementaryOn_sqrt`: `√(1 + z²)` on `ℝ`, derivative `z/√(1 + z²)`.
  - Two one-step lemmas carry them: `isElementaryGerm_of_logDeriv` and `isElementaryGerm_of_sq`.

### 9.2 Tests, path tests and stand-ins

**Sanity tests:**
- `elementaryOn_empty`: D-EO is vacuous on `∅`, which is why every instance uses one point of `J`.
- `inv_elementary_germ`: the first positive control gives an elementary germ at `1/2`.
- `gaussian_not_elementaryOn` (negative control): no function elementary on `ℝ` is an antiderivative of
  `e^{−z²}`. It goes through `risch_notElementary_on` and NV2's realization, given `risch`'s `notElementary`.

**Path tests,** with their stand-ins (checklist item 6; each run's answer is pinned by a `#guard` in the same
file):
- `path_rat_log`: `∫ 2x/(x² − 2)` on `(−1, 1)`, AC-1-R (b) on a real input. The pole hypothesis is discharged
  through `RatFunc.denom_div_dvd`. Its stand-in is `integrateRational fLog = .integral c`.
- `path_routed_gauss`: `routeExpr6` with empty producers on `e^{−x²}`, then AC-1-N6r and AC-1-I-R. The
  conditions and the real reading are discharged. Its stand-in is the verdict.
- `path_integrateK`: `integrateK` on `cos x` with the candidate `sin x`, both in `ℚ(i)` form. Its stand-ins are
  the answer and `KHypsK`.

### 9.3 Checks run

| Check | Command | Result |
|---|---|---|
| build | `heavy_run.sh --light lake build Risch.Analytic.Coverage` | exit 0 (5,681 jobs); no warning in the module |
| tests | `heavy_run.sh --light lake env lean -DautoImplicit=false Test/Adr68.lean` | exit 0; 4 `#guard`s pass; 13 axiom lines, all `[propext, Classical.choice, Quot.sound]`; 4.6 s, 4.9 GB |
| statement file | the same on `Test/Adr68Statements.lean` | exit 0, no output; 2.9 s |
| statement check | `heavy_run.sh --light python3 scripts/test_adr68_statements.py` | exit 0: "2 positive, 16 negative controls; path-test statement check passed (10 statements and #guards), 3 negative controls", 61 s |
| mutation | `heavy_run.sh --light python3 scripts/mutate_common.py ~/scratch/adr68/mutants-ac1.json --root .` (draft `Risch/Analytic/Coverage.lean`, tests `Test/Adr68.lean`) | exit 0; BASE clean; proofs-on summary: **9 caught**, 0 survivors |
| imports, lemma map, pre-flight | `check_imports.py`; `check_lemma_map.py --text-only`; `preflight.sh` | all pass |

**Every negative control is a false statement** (rule-9 checklist item 12), with its reason given in the script.
Two candidates from §2.6 were dropped because they are true:
- AC-1-R (b) "claiming `Z = ∅`": in practice `Z` is empty when `f` has no pole in `J`.
- AC-1-N "with `hdef` dropped": it fails only to elaborate.

They were replaced by `hpole` dropped (false for `1/x` on `(−1, 1)`) and the claim's negation dropped (false for
`e = x`).

### 9.4 Failure-site table

| failure site | excluded by |
|---|---|
| D-EO too narrow (known elementary antiderivatives rejected) | `elementaryOn_inv`, `elementaryOn_arctan`, `elementaryOn_sqrt`, `inv_elementary_germ` |
| D-EO too wide (non-elementary functions accepted) | `gaussian_not_elementaryOn`, `not_elementaryOn_of_germ` |
| the interval corollary vacuous on an empty set | `elementaryOn_empty`, `not_elementaryOn_of_germ` |
| a routed `notElementary` with no analytic meaning | `notElementary_germ_of_generated`, `routeExpr6_notElementary_germ`, `routeExpr6_notElementary_real`, `verdict6_false_holds` |
| `integrateRational`'s answer not an antiderivative as germs | `integrateRational_germ`, `integrateRational_identity`, `Φ_deriv` |
| the real form jumps, or misses a point, on an interval | `integrateRational_real`, `v_noPole`, `hid_at` |
| `risch`'s or `integrateK`'s `integral` answer with no germ reading | `risch_integral_germ`, `integrateK_germ` |
| a path test that does not run | `path_rat_log`, `path_routed_gauss`, `path_integrateK` |

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "9.4 Failure-site table" --draft ~/scratch/adr68/AllAC1check.lean`
(`AllAC1check.lean` is the module followed by the tests), exit 0:

```
failure-site check passed (8 rows, draft /home/claude/scratch/adr68/AllAC1check.lean)
```

**AC-1 is ready for its gate.** AC-2's draft (§3) comes next, for the lead's sign-off.

### 9.5 Gate, and the lead's follow-ups (2026-12-14)

**Gate:** AC-1 merged as `73dcdf4e`, with CI record `d0605fb2`. It passed in 44m51s; the machine was quiet
outside the container.

**The lead (2026-12-14):** "AC-1 looks good; the ElementaryOn positive controls are exactly what I wanted. The
ci.yml/fullsuite.sh edits are covered by decision 4. Two small follow-ups, not blocking the gate: 1. integrateRational
(b): if it's cheap (say under 150 lines), strengthen it to one antiderivative on the whole pole-free interval with
no excluded points, since the log arguments only vanish at poles. Otherwise record it as a possible follow-up.
2. Gaussian control: if the kernel-proved notElementary theorem can be imported instead of taken as a hypothesis,
cite it directly." Then: "(1) Record the integrateRational (b) strengthening in ADR 0068, and include it as an item
in AC-2's draft rather than leaving it open-ended. (2) The ADR 0037-style Gaussian arrangement is good."

1. **The `integrateRational` (b) strengthening is item AC-2c** (§10). It is estimated at 150–250 lines, over the
   150-line threshold. The plan:
   - Each log argument `gcdMonic D (A − aD′)` divides `D`, the squarefree denominator of `decompose f`'s log part,
     so a real zero of one is a zero of `D`.
   - `decompose_spec` gives `f = d.1′ + poly + A/D`, with `A` and `D` coprime.
   - `v = d.1 + ∫poly`, and `v_noPole` (AC-1) rules out a pole of `d.1`.
   - So `A/D`, and with it `f`, would have a pole at that zero, which contradicts the pole hypothesis on `J`.
   - Hence `Z = ∅`, and `F = v + Σ aᵢ·log|Gᵢ| + C` holds on all of `J`.
2. **The Gaussian control is done, on branch `adr68-ac1-fu`.**
   - `gaussian_not_elementaryOn` moves into `Risch/Analytic/Coverage.lean`, in hypothesis form, as ADR 0037's NV1
     is. Its statement copy is added to `Test/Adr68Statements.lean`, with a new negative control: the integrand
     read as `z³`, which is false because `z⁴/4` is elementary.
   - `Test/Kernel/ExitExamples.lean` gains `gaussian_not_elementaryOn_kernel`. It cites the kernel-proved
     `gaussian_risch` directly (through `tg37_eq_Tg`), with no new kernel run.
   - `Test/Adr68.lean` keeps only an `example` showing that the hypothesis is exactly `risch`'s answer.
   - **Checks:**
     - The module builds.
     - `Test/Adr68.lean` and `Test/Adr68Statements.lean` compile with standard axioms.
     - `Test/Kernel/ExitExamples.lean` passes: 82.5 s, 12.6 GB, within its 600 s and 20 GB budget.
     - `test_adr68_statements.py` passes: "2 positive, 17 negative controls; path-test statement check passed (9
       statements and #guards), 3 negative controls". The Gaussian's path pin became a statement pin, and its path
       control moved to `path_routed_gauss`'s integrand.

## 10. AC-2: draft v1 (2026-12-14), for sign-off

**Lean draft:** `~/scratch/adr68/ac2/DraftAC2.lean`, with a copy in `notes/research/analytic-model/adr68/ac2/`. It
holds AC-2a's and AC-2c's definitions and statements and compiles against `main` with AC-1. The definitions'
sanity tests are proved. The main statements' proofs are `sorry` in this scratch draft; they are built only after
sign-off. AC-2b's statements are given below as Lean shapes, since its per-route forms follow from one generic
definition (§10.2).

AC-2 has three items:
- **AC-2a:** A8-G form (b) on superelliptic curves (milestones 1–3, and the S3 part of milestone 4).
- **AC-2b:** the six routed algebraic `integral` answers in form (a), with each realization constructed (decision 1).
- **AC-2c:** `integrateRational` (b) with no excluded points (§9.5).

### 10.1 AC-2a: A8-G form (b) on superelliptic curves

**Definitions for sign-off** (Lean texts in the draft):

| | definition | what it is |
|---|---|---|
| D-YJ | `branchFn T n a c z = c·exp(log(T(z)/T(a))/n)` | A8-B's branch as a function, continued along any interval through `a` free of real zeros of `T` (there `T(t)/T(a) > 0`) |
| D-EF | `kxFn ρ a t`, `evalFn ρ e Y t`, `gFn inp Y t` | `AlgReal.kx`, `AlgReal.eval` and `AlgReal.gVal` as functions along a branch function `Y` |
| D-CL | `ContLogAlg a Y J Z ℓ` | continuous logarithms along `J \ Z` of the answer's log arguments `u(ρ)(t, Y(t))` |
| D-AF | `algAntiFn a Y ℓ t = v(t, Y(t)) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u)} c(ρ)·ℓ(t)` | the answer's antiderivative along `J` |
| D-ZA | `exclAlg a Y J` | points of `J` where a log argument or a denominator of the answer vanishes |
| D-ΛA | `algJumpLattice a = closure {2πi·c(ρ)}` | the jump lattice |

**Sanity tests (proved in the draft):**
- `algJumpLattice_nil`: with no log blocks the lattice is `0`.
- `algAntiFn_nil`: with no blocks the antiderivative is `v`.
- `branchFn_C3_branch`: `branchFn` at `c = 1`, `a = 0` is a branch of `y² = 1 + x³` at `0`, i.e. A8-B's branch.

At the draft of the proofs: `branchFn` is a branch at every point of `J` (`branchFn_branch`). Every branch
continued along `J` is `ω·branchFn` (from A8-B's `superF_branches`).

**Statements** (Lean texts in the draft):
- **AC-2a-S `algAnti_interval`:** an answer holding in every realization is, along `branchFn` on `J`, one
  antiderivative `F : ℝ → ℂ` of `gFn inp Y` on all of `J`. Across `exclAlg a Y J`, which is closed and discrete in
  `J`, it differs from `algAntiFn a Y ℓ` (for any continuous logarithms `ℓ`) by a locally constant function, with
  jumps in `algJumpLattice a`. Hypotheses: `superF inp.C = some T`; `J` is open and preconnected; `T` and `den`
  have no real zero on `J`; `cⁿ = T(t₀)` for some `t₀ ∈ J`.
- **AC-2a-E `algLogs_exist`:** continuous logarithms exist on every such `J`. This is AC-2a-S's non-vacuity.
- **AC-2a-M:**
  - `interval_M2` and `interval_M3`, directly;
  - `interval_M1`, through `toR2`;
  - `interval_M4_S3`, on milestone 4's S3 part.

  Each instantiates AC-2a-S with the milestone's `CompleteOn2.sound`. `superF` comes from `superM1_data` or
  `normC_eq`, as in A8-B's `realization_superM1` and `realization_S3`. The draft shows `interval_M3`; the other
  three have the same shape.

**Proof plan:**
1. The family `s ↦ germReal s (germ of branchFn)` is coherent on `J`, since `branchFn` and every answer element are
   single functions.
2. At each `t ∈ J \ Z`, A8-G's `germ_holds` gives the germ identity `g = v′ + Σ c·logDeriv u`.
3. A6c's `cross_local`, `cross_real` (complex form) and `cross_global` are generic in the functions, and are
   applied with `V = evalFn 0 a.v Y` and `Uᵢ = evalFn ρ cu.2 Y`.

### 10.2 AC-2b: the six routed algebraic `integral` answers, form (a), realizations constructed

**Realizations are constructed, not assumed (decision 1).** Every route's `integral` meaning (`g0kReads`,
`sqReads`, `gcReads`, `Routed.Holds` on `g0` and `sub`, `G0XResult.Holds`, `Routed5.Holds` on `g0f`) contains the
existence of a realization in a `′`-closed subfield, with the integrand's value as its source.
- Read at the values field `F ⊆ M z₀`, as AC-1-N does, the route's soundness theorem (`routeExpr6_sound`)
  therefore **constructs** a realization `R` in a subfield `K ⊆ F ⊆ M z₀`.
- The certificate identity holds for every such `R`.
- No branch-existence proof per route is needed; this replaces §3.2's estimate of +100–200 per route.

**One generic definition replaces the six D-AG-k:**
- **D-LF (for sign-off).** `logFormGerm V terms ℓ = V + Σ_{(c, u) ∈ terms} c·ℓ u`: a value germ plus logarithm
  germs, read with chosen local logarithms `ℓ`.
- **AC-2b-L.** If `f = V′ + Σ c·logDeriv u` in `M z₀` and each `ℓ u` is a local logarithm of `u`, then
  `(logFormGerm V terms ℓ)′ = f`. This is A5a's `antiGerm_deriv` argument, for any list of terms.
- Every route's identity is of that form:

| route | identity in `Holds R` | rewritten as `V′ + Σ c·logDeriv u` by | estimate |
|---|---|---|---|
| `g0` (ADR 0009) | `R.srcVal f = certVal C R.ρ ic` | A7's `certVal_eq_antiGerm_deriv` (`antiGerm` is `logFormGerm` with root sums) | 100–200 |
| `sub` (G0Sub) | `R.srcVal f = certVal C R.ρ ic` | the same | 100–200 |
| `g0f` (ADR 0031) | `CertHolds`: `R.srcVal = certVal C ρ ic` (base tower) | the same | 100–200 |
| `g0k` (ADR 0017) | `R.srcVal f = (R.ρ v)′ + Σ R.ρ(c)·logDeriv(R.ρ G)` | direct | 150–250 |
| `sq` (`routeExpr2`) | `R.srcVal = Σ compVal` (`rat` is `certVal`; `log` is `(w·y)′ + Σ c·(logDeriv(a + b·y) − logDeriv(a − b·y))`; `g0` is `certValAt`) | per component | 250–400 |
| `g0x` (ADR 0028) | `e = G0XFull.val ρ f = (ρ v)′ + c₀·logDeriv(ρ t) + certVal (ρ ∘ up) base` | direct plus `certVal` | 250–400 |
| `gc` (ADR 0032) | `R.gVal = (R.antider c)′ + R.logPart c ts + Σ R.rootPart c` | unfold `logPart` and `rootPart` | 300–500 |

**Statement template** (one per route `k`; Lean shape, filled at the build from the route's own types):

```lean
/-- AC-2b-k. A routed `integral` answer of route `k`, read at any germ field where `e` is defined: a realization of
the routed problem exists inside `M z₀` (constructed by the route's soundness at the values field), and for it and
any local logarithms of its log arguments, the certificate's antiderivative germ has derivative `e`'s value. -/
theorem k_germ6 (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (hr : routeExpr6 pr pr2 prF prG e = <route k's integral answer>) (z₀ : ℂ) (S : ExpLog (M z₀))
    (hdef : e.Defined S (X z₀)) :
    ∃ (K : IntermediateField ℂ (M z₀)) (hK : ∀ w ∈ K, w′ ∈ K) (R : <route k's realization in K>),
      ((R.srcVal : K) : M z₀) = e.eval S (X z₀) ∧
      ∀ ℓ, LogBranchesK z₀ (logTerms_k R) ℓ →
        (logFormGerm (valueGerm_k R) (logTerms_k R) ℓ)′ = e.eval S (X z₀)
```

At real points, a corollary for each route through `cbridge` (as AC-1-N6r) reads `e.eval (cS r) (X r)` as the germ
of the real integrand.

**Path tests:** one routed input per route, with its answer pinned by `#guard` and the producers that answer it.
Where the existing corpora have such an input, it is reused: `Test/Adr32BChecks.lean` for `gc`, the G0F corpus for
`g0f`, the Sq corpus for `sq`.

### 10.3 AC-2c: `integrateRational` with no excluded points

```lean
theorem integrateRational_real_all (f : RatFn ℚ) (c : IntegralCert ℚ) (h : integrateRational f = .integral c)
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hpole : ∀ t ∈ J, (f.toRatFunc.denom.map (algebraMap ℚ ℝ)).eval t ≠ 0) :
    (∀ t ∈ J, ∀ aG ∈ c.logs, (aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t ≠ 0) ∧
    ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (ratFnC f t).re t) ∧ ∃ C : ℝ, ∀ t ∈ J,
      F t = (ratFnC c.v t).re +
        (c.logs.map fun aG => (aG.1 : ℝ) * Real.log |(aG.2.toPoly.map (algebraMap ℚ ℝ)).eval t|).sum + C
```

The plan is §9.5's. It follows from AC-1-R (b) once `Z = ∅`. **Estimate:** 150–250.

### 10.4 Statement check, tests and checklist

- **Statement check:** `Test/Adr68Statements.lean` grows by AC-2's block, from `gen_stmts.py`. Body pins: D-YJ,
  D-EF, D-CL, D-AF, D-ZA, D-ΛA, D-LF. Copies: AC-2a-S, AC-2a-E, AC-2a-M, AC-2b-L, the seven AC-2b-k instances,
  AC-2c.
- **Negative controls** (each false):
  - AC-2a-S without `hTJ`: `y² = x` on `(−1, 1)` has no branch at `0`.
  - `algJumpLattice` read as `⊥`: false for a non-real `c(ρ)`.
  - `branchFn` with `/2` for `/n`: false for `n = 3`.
  - AC-2b-L without the local-logarithm hypothesis.
  - Each AC-2b-k without its log part: false on its path input.
  - AC-2c with `hpole` dropped: false for `1/x` on `(−1, 1)`.
- **Path tests:**
  - AC-2a on `y² = x³ + 1` (`C3`) on `(0, ∞)`, with milestone 3's answer on an `integral` input pinned by `#guard`;
  - one input per AC-2b route;
  - AC-2c on `2x/(x² − 2)` on `(−1, 1)` and on `(2, 3)`.
- **Checklist:**
  - **Item 1:** the branches and logarithms are quantified; the realizations come from the routes' soundness.
  - **Item 2, degenerate cases:**
    - `T` with a real zero in `J`, excluded by `hTJ`, with a test that it is needed;
    - an answer with no blocks: `algAntiFn_nil`, `algJumpLattice_nil`;
    - `n = 2` and `n ≥ 3`.
  - **Item 10, non-vacuity:** `algLogs_exist`; A8-B's `realization_superM1` and `realization_S3`; the routes'
    realization existence, which is part of their own meaning.
- The failure-site table and mutation run at the build. The draft's failure sites are below.

| failure site | excluded by |
|---|---|
| the branch is not continued along `J` (a jump of `Y` itself) | `branchFn`, `algAnti_interval` |
| the continued branch is not a branch of the curve | `branchFn_C3_branch`, `algAnti_interval` |
| no continuous logarithms exist (vacuous hypothesis) | `algLogs_exist` |
| jumps claimed where no logs exist | `algJumpLattice_nil` |
| a milestone's answer is not covered | `interval_M3`, `algAnti_interval` |
| `integrateRational`'s formula fails at an interior point | `integrateRational_real_all` |

### 10.5 Size and stop rule

| item | estimate |
|---|---|
| AC-2a | 1,200–2,500 |
| AC-2b | 1,250–2,150 (one generic D-LF; per-route rewriting lemmas; realizations from soundness) |
| AC-2c | 150–250 |
| statement check, tests | 400–700 |
| **AC-2** | **3,000–5,600** |

§8 had AC-2 at 3,000–6,600 with constructed realizations. The soundness route lowers AC-2b's upper bound. The stop
rule is AC-2's upper bound plus 15% (decision 3): **6,450**.

### 10.6 For the lead's sign-off

1. **Definitions:**
   - D-YJ `branchFn`;
   - D-EF `kxFn`, `evalFn`, `gFn`;
   - D-CL `ContLogAlg`;
   - D-AF `algAntiFn`;
   - D-ZA `exclAlg`;
   - D-ΛA `algJumpLattice`;
   - D-LF `logFormGerm`. This one replaces §3.2's per-route D-AG-k: one definition, plus a rewriting lemma per
     route.
2. **The statements** in §10.1–§10.3.
3. **AC-2b's realizations from the routes' soundness at the values field.** This satisfies decision 1
   (constructed, not hypothesized) without a branch-existence proof per route.
4. **Order of the build:** AC-2c first (small), then AC-2a, then AC-2b. Each part's commits stay separate. One
   gate at AC-2's end, as for a milestone (rule 12).

### 10.7 The lead's sign-off (2026-12-14)

"AC-2 signed off on all four points, with one condition on point 3: the AC-2b statements must make explicit that
the realization obtained from each route's soundness sends the integrand to the actual germ of e at z₀ (so it is
the user's function, not an abstract realization), and the tests must include at least one route where this is
shown concretely on a real example with a chosen branch, plus a negative control. Build order AC-2c, AC-2a, AC-2b
with one gate at the end: approved. Proceed."

How the condition is met (at the build, §11):
- Each AC-2b-k statement's first conjunct is `((R.srcVal : K) : M z₀) = e.eval S (X z₀)`: the realization's source
  value is `e`'s value at `z₀`, i.e. the germ of the user's function (`Expr.eval` at `X z₀` with `S` the germ
  field's exp/log). The statement docstrings say so, and the statement check pins that conjunct (a control drops it).
- A path test on a real routed input fixes the branch: the integrand's germ at a real point is written as an
  explicit `mk` of a chosen branch function, and the test proves that the route's realization sends the integrand to
  that germ, with a negative control (a different branch / function) shown false.

## 11. AC-2: build log (2026-12-14)

Branch `adr68-ac2-build` (worktree `~/scratch/wt-ac2b`). Build order as approved: AC-2c, AC-2a, AC-2b; one commit
per part (`96445584` AC-2c, `bd495fe8` AC-2a, `cec515d5` AC-2b), then tests (`dc7ccf72`) and the statement check
(`8ad107b6`). **Not gated yet**: the route fills of AC-2b (§11.3) are new definitions a signed-off statement depends
on, and come to the lead first.

### 11.1 What was built

| part | file | lines | headline(s) |
|---|---|---|---|
| AC-2c | `Risch/Analytic/Coverage2.lean` | ≈110 | `integrateRational_real_all` (with `integrateRational_logPart`, `logArg_ne_zero`) |
| AC-2a | `Risch/Analytic/Coverage2.lean` | ≈890 | `algAnti_interval`, `algLogs_exist`, `interval_M1`, `interval_M2`, `interval_M3`, `interval_M4_S3` |
| AC-2b | `Risch/Analytic/Coverage2b.lean` | 535 | `logFormGerm_deriv`; `g0_germ6`, `sub_germ6`, `g0f_germ6`, `g0k_germ6`, `sq_germ6`, `g0x_germ6`, `gc_germ6`, `gc5a_germ6` |
| tests | `Test/Adr68.lean` | +209 | sanity, path and the lead's concrete test (§11.4) |
| statement check | `Test/Adr68Statements.lean`, `scripts/test_adr68_statements.py` | +341, +44 | AC-2 block (§11.5) |

Total ≈2,130 lines (§10.5's estimate 3,000–5,600; stop rule 6,450). The definitions D-YJ, D-EF, D-CL, D-AF, D-ZA,
D-ΛA and D-LF are verbatim the signed-off texts.

**AC-2a's analytic layer.** A6c's crossing lemmas are real-valued (`cross_real` on `Re`, `cross_global` with
`Λ ⊆ ℝ`). AC-2a-S is complex-valued (continuous complex logarithms, lattice `2πi·Σℤ·c(ρ)` in `ℂ`), and taking real
and imaginary parts separately loses the pairing of the integers. So the layer has complex forms:
`slot_log_side` (a continuous logarithm on a side interval is `log|r| + iφ + L + 2πik`), `cross_complex` (one-sided
limits differ by `2πi·Σ kᵢ cᵢ`, from A6c's `cross_local`, `slot_factor`, `side_factor_*`), `cross_globalC` (as
`cross_global`, with `F` given, so `F` is chosen before `ℓ` as the statement requires), and `contLog_hasDerivAt`.
The germ reading (`germ_kx`, `germ_eval`, `germ_gVal`, `holds_fun`) turns the realization `ℂ(z, Y)`'s identity at
each point of `J` into `g = V′ + Σ c·logDeriv U` on a punctured neighbourhood; the triple sum over blocks, roots and
terms is flattened (`flat`, `nested_flat`).

### 11.2 Deviations from §10, for the lead

1. **AC-2b statement shape: an embedding, not a subfield.** §10.2's template has `∃ K : IntermediateField ℂ (M z₀)`.
   The g0k, sq and gc meanings give realizations in subfields `K′ ⊆ F` of the values field `F`, not of `M z₀`;
   moving them to a subfield of `M z₀` would need a transport lemma per realization structure. The statements use
   A7's form instead: `∃ (K : Type) … (ι : K →ₐ[ℂ] M z₀), (∀ a, ι a′ = (ι a)′) ∧ ∃ R, ι (R.srcVal) = e.eval S (X z₀) ∧ …`
   (A7's `G0GermReads` has the same form). The content is the same: the realization's field is a differential
   subfield of `M z₀` up to the embedding, and the integrand is sent to `e`'s germ.
2. **g0f's realization: `exists_reads`, not the meaning.** §10.2 said every route's meaning contains the existence of
   a realization. That is false for g0f: `Routed5.Holds` on `.g0f` is `HasElementaryIntegral ∧ ∀ R, …`, with no
   existence clause. The realization is constructed instead by G0-F's `exists_reads` (the bridge `routeExpr5_sound`
   itself uses) at the values field. Still constructed, not assumed (decision 1).
3. **g0f's statement** carries the clause G0-F's meaning gives: some answered factor `q ∈ ics` and its `ρ` with
   `ρ W = srcVal`; the log arguments are that certificate's along `ι ∘ ρ`.
4. **g0k's coefficients** lie in `ℚ(√d)`; read in a realization they are constants (`deriv_const_eq_zero`), so the
   images of complex numbers. `g0kCoef` picks that complex number (`g0kCoef_spec`: `algebraMap ℂ K (g0kCoef R c) =
   R.ρ (const c)`).
5. **gc has two `integral` forms** (GI5b's and GI5a's): two statements, `gc_germ6` and `gc5a_germ6`.

### 11.3 For sign-off: the route fills of the template

The template's `valueGerm_k R` and `logTerms_k R` are filled by these definitions (Lean texts pinned in
`Test/Adr68Statements.lean`):

| route | value germ | log arguments |
|---|---|---|
| g0, sub, g0f | `ι (ρ ic.v)` | `certTerms (ι ∘ ρ) ic`: `(q, ψ u)` per log term, `(α, S(α))` per root of each root sum |
| g0x | `g0xValue`: `ψ v + ψ (up base.v)` | `g0xTerms`: `(c₀, ψ t)` then `certTerms (ψ ∘ up) base` |
| gc | `ι (antider c)` | `gcTerms`: `(a, ι u)` per log term, `(α/e, ι u(α))` per root of each root term |
| g0k | `ι (ρ v)` | `g0kTerms`: `(g0kCoef R c, ι (ρ G))` |
| sq | `sqValue`: Σ `compValue` over components | `sqTerms`: per component `compTerms` (rat: `certTerms`; log: `(c, a + b y)`, `(−c, a − b y)`; g0: `certValAt`'s terms at the coordinate) |

Each is checked against the route's own identity by a proved rewriting lemma (`certVal_logForm`, `g0xVal_logForm`,
`gc_logForm`, `compVal_logForm`/`sq_logForm`, and inline for g0k), and the mutation run perturbs four of them
(§11.6).

### 11.4 The lead's condition (§10.7)

- Every AC-2b-k statement's first conjunct after the realization is `ι (srcVal) = e.eval S (X z₀)` (for g0x:
  `ι (ρ P.F) = e.eval S (X z₀)`, plus `ι (ρ x) = z`): the realization sends the integrand to `e`'s germ at `z₀`. The
  docstrings say so.
- **The concrete test** (`Test/Adr68.lean`): `routeExpr6` with empty producers answers `(3/2)(1 + eˣ)·√(x + eˣ)`
  through G0X (`#guard tag6 … == "g0x integral"`; antiderivative `(x + eˣ)^{3/2}`). `eG_germ`: at `0`, read at the
  real point (`cbridge`), `e`'s value is the germ of the **principal branch** `Fpos z = (3/2)(1 + eᶻ)·exp(½·log(z + eᶻ))`
  (positive on the real line near 0). `path_g0x_branch`: the route's realization sends the integrand to `Fpos`'s
  germ, `x` to `z`, and the certificate's antiderivative germ differentiates to it.
- **Negative control** `path_g0x_not_other`: the realization does not send the integrand to the other branch `−Fpos`
  (`Fpos_ne_neg`: `Fpos 0 = 3`, so the germs differ). In the statement check, a path control replaces `Fpos` by
  `−Fpos` in `path_g0x_branch` and must fail; three statement controls make AC-2b-g0x, -g0 and -sq send the integrand
  to `−e` or `2e` (false wherever `e ≠ 0`, by the meanings' `∀ R` half).

### 11.5 Tests and the statement check

- Sanity: `branchFn_C3_branch` (D-YJ is A8-B's branch); `algJumpLattice_nil`, `algAntiFn_nil` (library).
- Path tests: AC-2c `path_rat_log_all` on `(−1, 1)` and `path_rat_log_all'` on `(2, 3)`; AC-2a `path_M3_interval`
  (milestone 3 on `inpI`, `y = √(1 + x³)` continued on `(−1/2, ∞)`, answer pinned by `#guard`, a stand-in); AC-2b
  `path_g0x_branch`, `path_g0x_not_other`.
- Route path tests (`Test/Adr68Routes.lean`): corpus inputs copied verbatim with their producers, a `#guard` that
  `routeExpr6` answers through the route's `integral` constructor, and the route statement applied at a real point
  (`cbridge`: the realization sends the integrand to the germ of its real reading): **sq** `√x/√(1 − x)` at `1/2`
  (`Test/Route2Sq01.lean`), **g0k** `x³/√(3x² − 4x⁴)` at `1/2` over `ℚ(i)` (`Test/Route2G0k03.lean`), **g0f**
  `x·√(x + 1)` at `0` (`Test/G0FRouteChecks.lean`); with g0x (above), four of the seven routes.
- **Not done: path inputs for g0, sub and gc.** g0's corpus entries are large (`Test/Adr46Path.lean`'s stand-in, A7-D3:
  no kernel form fits 12 GB, and the interpreted run of its producers' data is the corpus file itself); no routed gc
  `integral` input with its `ProducerGC` data exists in the tests (`Test/Adr45Checks.lean` runs `rischGC5b` on curve
  inputs, not through `routeExpr6`); sub likewise has no small routed entry. Recorded as stand-ins (§11.9).
- `python3 scripts/test_adr68_statements.py`: **passed** (2 positive, 30 negative controls; path check 23 statements
  and `#guard`s, including `Test/Adr68Routes.lean`'s, 4 negative controls), 2m09s. AC-2's new rows (established pattern, logic unchanged): pins of
  `branchFn` (`/2`), `algJumpLattice` (`πi`), `logFormGerm` (no coefficients), `exclAlg` (no log zeros); AC-2c without
  `hpole` (false for `1/x` on `(−1, 1)`); AC-2a-S without `hTJ` (false on `y² = x`, `g = (3/2)y` on `(−1, 1)`: `Y`
  jumps at 0 and `g` has no antiderivative there); AC-2a-S with `2g` (false on `inpI`); AC-2a-E with `Z = ∅`; AC-2b-L
  without the local logarithms (false for `[(1, z)]`, `ℓ = 0`); the four §11.4 controls; one path control.

### 11.6 Mutation table

`python3 scripts/mutate_common.py ~/scratch/adr68/mutants-ac2.json` (draft: `Coverage2.lean`, `Coverage2b.lean`;
tests: `Test/Adr68.lean`; proofs-on mode), **exit 0**, 2m45s:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (5.5 s, peak 5925 MB)
BASE (proofs on): 0 #guard failures, 0 other errors (9.2 s, peak 6125 MB)
P1 branchFn with /2 for /n: caught (proofs on)
P2 algJumpLattice with πi for 2πi: caught (proofs on)
P3 exclAlg without the log arguments' zeros: caught (proofs on)
P4 kxFn with t^(j+1): caught (proofs on)
P5 logFormGerm without the coefficients: caught (proofs on)
P6 certTerms without the root-sum terms: caught (proofs on)
P7 gcTerms without 1/e: caught (proofs on)
P8 g0xTerms with −c₀: caught (proofs on)
P9 compTerms log without the conjugate's sign: caught (proofs on)
P10 AC-2c without hpole: caught (proofs on)
P11 AC-2a-S with 2g: caught (proofs on)
P12 AC-2b-g0x: F sent to −e: caught (proofs on)
P13 gFn without the denominator: caught (proofs on)
proofs-on summary: 13 caught, 0 listed survivors, 0 unexplained survivors
```

### 11.7 Failure sites (AC-2 build)

| failure site | excluded by |
|---|---|
| the branch is not continued along `J` (a jump of `Y` itself) | `branchFn_analytic`, `polyFn_ratio_pos`, `algAnti_interval` |
| the continued branch is not a branch of the curve | `branchFn_branch`, `algAnti_interval` |
| no continuous logarithms exist (vacuous hypothesis) | `algLogs_exist` |
| the excluded set is not discrete | `algAnti_interval`, `ev_ne_of_mk_ne` |
| jumps claimed where no logs exist | `algJumpLattice_nil`, `mem_algJumpLattice` |
| a jump outside the lattice | `cross_complex`, `cross_globalC` |
| a milestone's answer is not covered | `interval_M1`, `interval_M2`, `interval_M3`, `interval_M4_S3` |
| `integrateRational`'s formula fails at an interior point | `integrateRational_real_all`, `logArg_ne_zero` |
| a route's realization is assumed, not constructed | `holds6_at`, `g0f_germ6` |
| a route's realization reads a different function | `g0x_germ6`, `g0_germ6` |

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "11.7 Failure sites (AC-2
build)" --draft ~/scratch/adr68/ac2/AllAC2.lean` (the two library files concatenated): **failure-site check passed
(10 rows)**.

### 11.8 Open before the gate

1. The lead's sign-off of §11.3's route fills and of §11.2's statement shape and g0f's realization.
2. Path inputs for g0, sub and gc (§11.5). g0 and sub from the RouteNorm corpus (large entries); gc needs a routed
   input with its `ProducerGC` data, which the tests do not have yet (the spike producer would make one). Estimate
   +200–400 lines, or record them as stand-ins as A7 did for g0 (A7-Q3).
3. The gate (`scripts/ci_local/gate_merge.sh adr68-ac2-build`).

Items 1 and 2 are settled by §11.9.

### 11.9 The lead's sign-off of the build (2026-12-14)

The lead approved: (1) §11.3's route-fill definitions (`certTerms`, `g0xValue`/`g0xTerms`, `gcTerms`,
`g0kCoef`/`g0kTerms`, `sqCoord`/`compValue`/`compTerms`/`sqValue`/`sqTerms`, with `LogBranchesK` and `logFormVal`);
(2) the embedding statement shape `ι : K →ₐ[ℂ] M z₀` (§11.2, deviation 1); (3) the g0f correction: §10.2's claim
that every route's meaning includes a realization's existence was wrong for g0f, whose realization comes from
G0-F's `exists_reads` (§11.2, deviations 2–3). Then: record g0, sub and gc's path inputs as stand-ins, and run the gate.

**Stand-ins (checklist item 6), for AC-2b's completeness of path coverage.** Each route's statement is proved for
every input the route answers `integral`; only the end-to-end path test on a real input is missing for these three.

| Route | Stand-in | Reason | Supersession |
|---|---|---|---|
| **g0** (AC-2b-g0) | no routed path input; the statement `g0_germ6` is exercised only through its pins and controls | g0's corpus entries are large: as A7-Q3 found (ADR 0046), no kernel form of G0's run fits 12 GB on its smallest trig entry, and the interpreted run's data is the corpus file itself | re-run with a computed input if a small g0 entry, or a kernel form of G0's run, appears |
| **sub** (AC-2b-sub) | no routed path input | the RouteNorm corpus has no small entry that `routeExpr6` answers through `sub`; the substitution route's entries carry the large inner route's data | as for g0 |
| **gc** (AC-2b-gc, both GI5b and GI5a) | no routed path input | no routed gc `integral` input with its `ProducerGC` data exists in the tests (`Test/Adr45Checks.lean` runs `rischGC5b` on curve inputs, not through `routeExpr6`); making one needs the spike producer | **class C's integrator may supersede gc** (§5, T15): if it does, the path test is written for class C's answer instead, and gc's stand-in is retired with the route |

The three routes covered end to end are sq, g0k and g0f (`Test/Adr68Routes.lean`), and g0x (`Test/Adr68.lean`, the
lead's concrete test with its negative control).

**Gate (2026-12-14).** `scripts/ci_local/gate_merge.sh adr68-ac2-build`: **passed** in 0h45m13s (preflight passed;
local CI passed on the merge `b06a13b2`, record `notes/ci-runs/b06a13b22aa8180c6c6380dd8dbca7f336dc118f.md`, pushed
with the record commit `13e6b36a`). Not busy (mean 0.1 busy cores outside the container); container peak memory
23.7 GB. AC-2 is on `main`.

## 12. AC-3: risk R-3a checked (2026-12-14; branch `adr68-ac3`)

The lead (2026-12-14): as for AC-2, first check the subfield risk (§4.1, R-3a), then bring the Lean draft for
sign-off before any build; report before any fallback. AC-3a makes the README's parametric `notElementary` sentence
true: coordinate its wording with the main session when it lands.

### 12.1 The check

The restriction is A3's `restrictExpLog` (`Risch/Trig/Model.lean`) on the values field `F` of `e₀` in `M r`:
`A_F = {a ∈ A ∩ F : E a ∈ F}`, `P_F = {p ∈ P ∩ F : Lg p ∈ F}`. `ExpSound` needs the structure's field generated by
the values (`adjoin = ⊤`), so `F` itself, not a larger field. Each clause of `ResultE.Hyp`, read at `restrictExpLog
(cS r) F`:

| Clause | Reads | Transfers? |
|---|---|---|
| `LedgerDefined` (`ranAbs`) | `κ b₀ ∈ P` | yes: `κ b₀` is a constant, so in `F`; `Lg` of a constant is a constant (`deriv_Lg`), and `M r`'s constants are `ℂ ⊆ F` |
| `LedgerValues` (`ranAbs`) | `S.Lg (κ b₀)`, `S.E (κ a₀)` | yes: the restricted `E`, `Lg` agree on `A_F`, `P_F` |
| `LedgerConsistent` (`ranGen`), `LedgerInAψ`, `HypRad`'s ledger clause (`ranRel`) | `κ' a ∈ A`, `E (κ' a) = κ' b` | yes: constants, and `E` of a constant is a constant (`deriv_E`) |
| `CertInA`/`CertInAκ`/`HypRad`: shifts and exponents in `A` | constants in `A` | yes, as above |
| `HypRad`: linear independence over `κ'(F)` | constants only | yes (does not read `S`) |
| **`CertInA`/`CertInAκ`/`HypRad`: division clause** `∀ pa ∈ c.visit, genE d … → ∀ a ∈ A, a / d ∈ A` | every `a ∈ A_F` | **only when every `genE` scale is `d = 1`.** For `d ≥ 2` it asks `E (a/d) ∈ F` for every `a ∈ A_F`, e.g. `a = 2x` with `e^{2x} ∈ F` asks `e^x ∈ F`. At `cS r` it holds for every `d` (`Real.lean`: `A` is a `ℂ`-space); in `F` it fails in general. |
| `viaP` | `Hyp` is `True` | yes |

**No other `ExpLog` on `F` repairs it:** `e₀`'s exp arguments must lie in `A'` with `E'` the germ exponential (so that
the values agree), and closure under `/d` then forces `e^{a/d} ∈ F` again.

**Does `d ≥ 2` occur?** `genE`'s scale `d` comes from the builder's tower rescale (`rn.scale`, a restart). In class
there are no tower rescales (ADR 0055, repair (a), by L5: "every `genE` has `d = 1` and `cv = []`"), and S2b's proofs
carry `rn.scale = []` through restarts (`Risch/S2b/Claim.lean`, `hscale`, `hsc'`). Outside class the builder can
rescale. `hyp_real` (the `viaP`/`ranAbs` case) is stated on `S2bIn` inputs; `hyp_real_indep` on `NoWitRun`;
`hypRad_of_N1` on N1's class.

### 12.2 Result: R-3a fails in general; holds for unit scales

The restriction route proves AC-3a exactly for answers whose certificate has unit scales. Options:

- **(a) Unit scales, stated.** AC-3a's statements take `UnitScales c` (every `genE` in `c.visit` has `d = 1`), a
  decidable condition on the run's answer (`#guard`-able on path inputs). Then the corollaries discharge it where
  S2b already knows the run never rescales: if `Claim.lean`'s `hscale` invariant reaches the answer's certificate on
  `S2bIn` inputs, AC-3a-U is unconditional as §4.1 planned. Size: §4.1's 300–700, plus a connecting lemma (run's
  `rn.scale = []` ⇒ `UnitScales c`), about 100–300 if the invariant is where it appears to be.
- **(b) The fallback (§4.1):** a soundness theorem for structures on a field `L ⊇ F` algebraic over the values field
  (here `F(e^{a/d})`), instead of `adjoin = ⊤`. It touches S2b's proofs (`ExpSound`'s users). About 1,000 or more;
  not started.

Recommendation: (a). It covers every in-class answer, if the connecting lemma holds; out-of-class rescaled answers stay
silent, recorded as a stand-in. (b) only if the lead wants rescaled answers covered.

### 12.3 The lead's choice and the invariant confirmed (2026-12-14)

The lead chose (a): state AC-3a for unit-scale answers, with the connecting lemma from `rn.scale = []` for in-class
runs, after confirming the invariant reaches the final certificate. Out-of-class rescaled answers are recorded as not
covered (§5).

**Confirmed, by proof** (the draft's `ScaleCheck` part, all three standard axioms only, checked with
`lake env lean` against `main`'s tree):
- `bstep_scale`: a builder step appends annotations whose `genE` scale is `lookD rn.scale p 1` (the one construction
  site, `Builder.lean`'s exp step; the log rewrite's annotation is `rwL`, `logConstAnn_rwL`; witness pushes are `genW`).
- `bpass_scale`: so every `genE` of a pass's annotations has the run's scale at its position.
- `buildC_unitScales`: if every reached choice has `rn.scale = []`, every `genE` of the built certificate has `d = 1`
  (the candidates are pass 1's or pass 2's certificates, `pickC_mem`; pass 2 runs with pass 1's `rn.scale`).
- `reached_scale_S2bIn`: on `S2bIn` inputs every reached choice has `rn.scale = []` (`reached_scale`, TB L5, at the
  class's own witness point).
- `runE_unitScales` (**AC-3a-C**, proved): every certificate `runE`'s answers carry is the builder's (`zrDyn =
  zrNone`, as `integrateE_genB`), hence unit-scale on `S2bIn` inputs.

## 13. AC-3: draft v1 (2026-12-14), for sign-off

Lean draft: `notes/research/analytic-model/adr68/ac3-draft/` (`ScaleCheck.lean`, `DraftAC3.lean`; assembled as
`AllAC3.lean`). It type-checks against `main`'s tree with eight `sorry`s, the statements below that the build proves;
`ScaleCheck` and `runE_unitScales` are proved.

### 13.1 Definitions for sign-off

| Name | Body | Why |
|---|---|---|
| D-US `UnitScales c` | every `genE d …` in `c.visit` has `d = 1` | AC-3a's condition (option (a)); `unitScalesB` decides it (untrusted helper with its spec) |
| D-RC `ResultE.certs` | `[c]` for `ranAbs`, `ranGen`, `ranAbsW`, `ranGenW`, `ranRel`; `[]` otherwise | to state `UnitScales` on an answer (`AnsUnitScales`) |
| D-NE `ResultE.isNotEl` | `true` on the five single-result kinds with `.notElementary`; `ranRel`: some part `.notElementary`; else `false` | exactly where `ResultE.Holds` claims non-elementarity |
| D-AGK `antiGermK z₀ κ' φ c ℓ ρ` (with `rootsCK`, `rootArgK`, `LogBrK`, `RootBrK`) | `φ v + Σ κ'(cᵢ)·ℓ uᵢ + Σ_rs Σ_{α ∈ roots of κ'(R)} α·ρ_rs(α)` | A5a's D-A for `TowerIntegralCertK`, coefficients read by `κ'` |
| `RealizesK`, `CertGerm` | `φ` commutes with the derivations, reads constants by `κ'`, sends `top` to `g`; some such `φ` exists and every branch choice's `antiGermK` differentiates to `g` | AC-2b's form: the realization sends the integrand to `e₀`'s actual germ (the lead's AC-2 condition) |
| D-IG `ResultE.IntGerm κ z₀ S` | `viaP`, `ranAbs`: `CertGerm` read by `κ`; `ranGen`: by some `κ'` extending `κ`; else `True` | what an `integral` answer claims as germs |
| D-GK `realFormK κ' c V U S θ` | `Re V + Σ Re κ'(cᵢ)·log‖Uᵢ‖ + Σ (Re α·log‖S_α‖ − Im α·θ_α)` | A6b's D-G for `TowerIntegralCertK` |

### 13.2 Statements for sign-off

- **AC-3a-S** `integrateE_notElementary_germ` (any parameters, proposers, builder): `isNotEl`, `AnsUnitScales`, the
  answer's `Hyp κ S` and `Defined` in **any** structure `S` on `M z₀` ⇒ `¬ ∃ g, IsElementaryGerm z₀ g ∧ g′ = e₀`'s
  germ. Proof plan: `valFieldK`'s model generalized from `ℚ(i)` to `FQ k` read by `κ`; `Hyp` carried to
  `restrictExpLog` clause by clause (§12.1; the division clause by `UnitScales`); `integrateE_sound`; T4–T6 as
  AC-1-N.
- **AC-3a-C** `runE_unitScales` (proved).
- **AC-3a-U** `runE_notElementary_germ_U`: `S2bIn`, `viaP`/`ranAbs`, `RealK κ`, `Defined` at `cS r` ⇒ non-elementary
  at `r` (`hyp_real`, AC-3a-C).
- **AC-3a-I** `runE_notElementary_germ_I`: `S2bIn`, `NoWitRun`, `LedgerIndep`, not `ranRel` ⇒ the same, `ranGen`
  included (`hyp_real_indep`).
- **AC-3a-N1** `runE_notElementary_germ_N1`: `ranRel` given its `Hyp` at `cS r` (proved from AC-3a-S and AC-3a-C).
  Discharging `Hyp` from `hypRad_of_N1` needs glue from the answer to the run's pass, not in the library; it is the
  build's, or stays a hypothesis.
- **AC-3b-S** `integrateE_integral_germ`: the answer's `Hyp κ S` and `Defined` ⇒ `IntGerm`. **No unit-scale
  condition**: the realization is TB-S1/S2's (`repOfC_sound`, `repOfC_specialize_full`, `repOfS_sound`) in `M z₀`
  itself, where `cS r`'s `A` is closed under every division. `ranRel`'s `integral` answers claim nothing here (later).
- **AC-3b-U**, **AC-3b-I**: as AC-3a-U/I (`hyp_real`, `hyp_real_indep`).
- **AC-3c-S** `realForm_cross_K` (generic in the certificate, A6d's `realForm_cross_gen` pattern): a checked
  `TowerIntegralCertK`, a real `κ'`, a coherent family of differential homs on an open interval `J` reading constants
  by `κ'`, and an analytic `Fc` with germ `φ s f` ⇒ `Z` closed and discrete in `J`, representatives and continuous
  arguments on `J \ Z`, and an antiderivative `F` of `Re Fc` on `J` with `F − G_ℝ` locally constant on `J \ Z`.

### 13.3 Open items in the draft, for the lead

1. **AC-3c's `runE` corollary is not drafted.** It needs (i) the run's maps at each real point to cohere along `J`
   (A6a's `run_gens` for `FQ`, §4.3) and (ii) a real-value reading of `ExprK (FQ k)` at real `κ` (an analogue of
   `cbridge`, `realValAt`, `RealHoldsAt`; none exists). Both are new infrastructure: about +400–800 over §4.3's
   estimate. Recommendation: build AC-3c-S (generic) with AC-3a/3b, and scope the corollary as a follow-up.
2. **AC-3a-N1's hypothesis** stays a hypothesis unless the build adds the glue (about 150–300).
3. **`ranRel`'s `integral` answers** are not in AC-3b (their antiderivative is a sum over parts, realized through the
   radical specialization `ψ`); later.

### 13.4 Controls (statement check, rule 9/item 12: each genuinely false)

- AC-3a-S without `hyp`: false at W-3's `x·log 2` with `κ(c₀) = log 2` (ADR 0051's spike, recorded).
- AC-3a-S without `hne` (any answer): false for an `integral` answer (`x`: its germ has the elementary antiderivative
  `x²/2`).
- D-NE with `ranRel`'s `any` replaced by `all`: a pin (body control).
- AC-3b-S with `κ` for `κ'` in `ranGen`: false for S2b-C's `1/((x − σ₀)(x − c₀))`, `σ₀ = log 2`, at `κ c₀ = log 2`.
- AC-3b-S with `2·g` for `g` in `CertGerm`: false whenever `g ≠ 0` (a realization exists, so the `∀ ℓ ρ` half is
  inhabited by AC-3b-S's own branches).
- AC-3c-S with `Z = ∅`: false on `J = (−1, 1)` over `K₀ = ℚ` for the checked certificate `f = 0`, `v = 0`, logs
  `[(1, x), (−1, 2x)]` (`0 = 1/x − 2/(2x)`; both coefficients and arguments nonzero): `G_ℝ = log|x| − log|2x| =
  −log 2` off `0` and `G_ℝ(0) = 0` (Lean's `log 0 = 0`), while `F` is constant, so `F − G_ℝ` is not locally
  constant at `0`.
- Pins: `UnitScales`, `antiGermK` (`κ'` on the coefficients), `realFormK` (`Re κ'(cᵢ)`), `IntGerm` (`ranGen`'s
  `κ'` extends `κ`).

**Sanity tests** (Test/): `unitScalesB` on a certificate with `genE 1` (true) and `genE 2` (false); `isNotEl` on a
`viaP .notElementary` (true) and `viaP .integral` (false); `antiGermK` on the zero certificate is `φ v`.

**Path tests:** `x·e^{c₀x}` (a `viaP` answer: AC-3a-U or AC-3b-U); a `ranAbs` input with `log 2`; a `#guard` that the
input's `runE` certificate is unit-scale (`unitScalesB`).

### 13.5 Checklist and size

- Item 1 (rule 9c): the statements read only the run's answer and its certificate (witnesses computed by the run);
  `UnitScales` is a property of the run's own certificate, decided, not supplied.
- Item 2 (degenerate): `UnitScales` on a certificate with no exp generator holds vacuously (honest: no division
  clause to transfer); `isNotEl` on `refused` is `false`; `antiGermK` with empty logs and roots is `φ v`.
- Item 10 (non-vacuity): AC-3b's `CertGerm` asserts the realization's existence; AC-3a's hypotheses are met by
  `hyp_real`'s cases (`absorbed_nonvacuous`).
- **Size:** AC-3a 400–900 (the `valFieldK` generalization to `FQ k` and the clause-by-clause `Hyp` transfer, plus
  the proved connecting lemma's ~150 already written); AC-3b 500–1,000; AC-3c-S 800–1,500 (generic). Total
  1,700–3,400 against §4's 1,700–3,400 (300–700 + 600–1,200 + 800–1,500); the `runE` corollary of AC-3c is extra
  (§13.3). Stop rule: report at 4,000.

### 13.6 The lead's sign-off (2026-12-14)

The lead signed off §13: the definitions and statements as drafted, and decisions 1–4 of §13.3 (AC-3b with no
unit-scale condition; AC-3c's `runE` corollary as a follow-up, recorded in §5 with its +400–800 estimate; AC-3a-N1 with
`ranRel`'s hypothesis kept; `ranRel`'s `integral` answers later). **Stop rule: the upper bound + 15% = 3,910 lines.**
README coordination: the wording must distinguish three levels: unconditional (`viaP`/`ranAbs`), under `LedgerIndep`
(`ranGen`), and given its hypothesis (`ranRel`). Build AC-3.

## 14. AC-3: build log (2026-12-14)

Branch `adr68-ac3` (worktree `~/scratch/wt-ac3`). Files: `Risch/Analytic/Coverage3.lean` (AC-3a, 810 lines, of
which about 190 are the copied values-field model), `Coverage3b.lean` (AC-3b, 219), `Coverage3c.lean` (AC-3c, about
510); tests in `Test/Adr68.lean` (AC-3 section); the statement check's `Adr68Check3` block.

### 14.1 What was built

- **AC-3a.** The connecting lemma (§12.3) moved in (`bstep_scale`, `bpass_scale`, `buildC_unitScales`,
  `reached_scale_S2bIn`, `runE_unitScales`). `valFieldG`'s model (`TrigTransfer.lean`'s `valFieldK` model, `ℚ(i)`
  generalized to any coefficient field). The clause-by-clause transfer of `Hyp` to the values-field restriction
  (`ledgerDefined_restrict`, `ledgerValues_restrict`, `certInA_restrict`, `ledgerConsistent_restrict`,
  `certInAκ_restrict`, `hypRad_restrict`, assembled in `hyp_restrict`): every clause reads constants, which lie in
  the values field with their `E` and `Lg`; the division clause by `UnitScales`. `holds_notEl`; AC-3a-S, -U, -I, -N1.
- **AC-3b.** `antiGermK_deriv`, `certGerm_of` (S14′ over `K₀`, `checkTowerIntegralK_sound_gen`); AC-3b-S from TB-S1/S2's
  realizations in `M z₀` (`repOfS_sound`, `repOfC_specialize_full`, `repOfC_sound_κ`), -U, -I.
- **AC-3c.** A6d's generic layer ported to `κ'`-coefficients: `realForm_hasDerivAt_genK` (`Re(κ'(c)·L) = κ'(c)·Re L`
  by `RealK κ'`), `realForm_hasDerivAt_gen_onK`, `exclSetK`, `exclSet_discrete_genK`, `cross_reps_exist_genK`,
  `logArgK_ne_zero`, `rootArgK_ne_zero` (`rootOkC`'s `S·A − B = R·Q`, `B ≠ 0`), `rootArgK_coherent`, `v_mem_AnGK`; then
  AC-3c-S. The signed statement claims local constancy of `F − G_ℝ` off `Z` and a global antiderivative; its proof
  needs no crossing analysis (the FTC gives `F`; `F − G_ℝ` has derivative `0` on the open `J \ Z`).

### 14.2 Deviation from §13, for the lead

**AC-3a-S needs the soundness of the run's parameters.** The signed text quantified over "any parameters"; without
`hP : ∀ m, (P m).SoundE checkTowerS` (the hypothesis of `integrateE_sound`) the statement is false: unsound parameters
can answer `notElementary` on an integrable input. The built AC-3a-S adds `hP` (its only change); the corollaries
supply it for `runE` (`E1b.RunParamsE.dyn_sound`), so their statements are as signed. AC-3b-S does not need it (an
`integral` answer's certificate is checked inside the answer) and is as signed.

### 14.3 Tests, stand-ins and the statement check

- Sanity: `cert1_unit`, `cert2_not_unit` (D-US on scales `1`, `2`), `isNotEl_refused`, `antiGermK_nil`,
  `realFormK_nil`.
- Path tests at `r = 3` over `FQ 0`, on in-class inputs (`eLi_S2bIn`, `eLog_S2bIn`: defined in `cS 3`, chains
  transcendental by `chainTrans_of_expFree`): **AC-3a-U** on `1/log x` (`path_ac3a_li`: no elementary germ at `3` has
  derivative the germ of `1/log z`, `eLi_germ`); **AC-3b-U** on `log x` (`path_ac3b_log`); `runE`'s `ranGen` answer
  on `x·e^{(log 2)x}` is unit-scale (`#guard ansUnitB eGen`).
- **Stand-ins (checklist item 6):** the answers (`viaP notElementary`, `viaP integral`, the `hcase` matches) are pinned
  by compiled evaluation (`#guard`), and the path theorems take them as hypotheses: the kernel does not reduce `FQ`
  arithmetic (as `Test/Adr63NonVacuity.lean`). No `ranAbs` or `ranGen` path test applies AC-3a/3b (a `ranGen` one
  needs `LedgerIndep` at a real point, a Schanuel-type condition not provable for `log 2`'s symbol); no `runE` path
  test of AC-3c (its corollary is later, §5).
- `scripts/test_adr68_statements.py`: rows added in the established pattern (trust base, logic unchanged; reported):
  body pins of `UnitScales`, `isNotEl`, `antiGermK`, `CertGerm`, `IntGerm`, `realFormK` perturbed; AC-3a-S without
  `hyp` (W-3) and for any answer (`log x`); AC-3b-S without `hyp` (S2b-C); AC-3c-S with `Z = ∅` and with `2·Re Fc`;
  AC-3a-U's binder kind; the AC-3 path tests and `#guard`s; one path control (`path_ac3a_li`'s germ changed); the
  summary's control count.

### 14.4 Mutation table

`python3 scripts/mutate_common.py ~/scratch/adr68/mutants-ac3.json` (draft: `Coverage3.lean`, `Coverage3b.lean`,
`Coverage3c.lean`; tests: `Test/Adr68.lean`; spec copied in `notes/research/analytic-model/adr68/`), exit 0:

| mutant | result |
|---|---|
| P1 `UnitScales` with `d ≤ 2` for `d = 1` | caught (proofs on) |
| P2 `isNotEl` `ranRel` with all parts | caught (proofs on) |
| P3 `certs` drops `ranGen`'s certificate | caught (proofs on) |
| P4 `antiGermK` with doubled log coefficients | caught (proofs on) |
| P5 `rootsCK` without the root 1 | caught (proofs on) |
| P6 `realFormK` with `Im` of the log coefficients | caught (proofs on) |
| P7 `IntGerm`: `ranGen`'s `κ'` not extending `κ` | caught (proofs on) |
| P8 `RealizesK` without `φ top = g` | caught (proofs on) |
| P9 `LogBrK` without analyticity | caught (proofs on) |
| P10 `exclSetK` without the root-sum terms | caught (proofs on) |

Summary line: `proofs-on summary: 10 caught, 0 listed survivors, 0 unexplained survivors`.

### 14.5 Failure sites (AC-3 build)

| failure site | excluded by |
|---|---|
| a certificate's rescaled generator lies outside the values field | `buildC_unitScales`, `runE_unitScales`, `certInA_restrict` |
| a `Hyp` clause does not hold in the restricted structure | `hyp_restrict`, `ledgerValues_restrict`, `hypRad_restrict` |
| the restricted structure reads a different integrand | `valFieldG_model`, `integrateE_notElementary_germ` |
| an unsound parameter set answers `notElementary` | `integrateE_notElementary_germ` |
| the answer's realization is assumed, not constructed (no realization exists) | `integrateE_integral_germ`, `certGerm_of` |
| the realization reads a different function | `certGerm_of`, `runE_integral_germ_U` |
| `ranGen`'s constants read by a reading not extending `κ` | `integrateE_integral_germ` |
| a root-sum term vanishes identically (no logarithm) | `rootArgK_ne_zero`, `logArgK_ne_zero` |
| the excluded set is not discrete | `exclSet_discrete_genK` |
| the real form is not a local antiderivative off the excluded set | `realForm_hasDerivAt_genK`, `realForm_cross_K` |

### 14.6 Checks run

- `lake build` (the worktree, full): `Build completed successfully (6219 jobs)`.
- `lake env lean -DautoImplicit=false Test/Adr68.lean`: no errors; every `#guard` passes; `#print axioms` of AC-3a-S,
  -C, -U, -I, -N1, AC-3b-S, -U, -I, AC-3c-S and both AC-3 path tests: `[propext, Classical.choice, Quot.sound]`.
- `lake env lean -DautoImplicit=false Test/Adr68Statements.lean`: no errors.
- `python3 scripts/test_adr68_statements.py`: **passed** (2 positive, 42 negative controls; path-test statement check
  passed (34 statements and `#guard`s), 5 negative controls), 3m29s.
- `python3 scripts/mutate_common.py ~/scratch/adr68/mutants-ac3.json`: 10/10 caught, exit 0 (§14.4).
- `python3 scripts/check_failure_sites.py … --section "14.5 Failure sites (AC-3 build)" --draft
  ~/scratch/adr68/ac3/AllAC3built.lean` (the three library files concatenated): passed (10 rows).
- `python3 scripts/check_imports.py`: passed (2178 files). `python3 scripts/check_lemma_map.py`: passed (429 proved
  rows, 0 warnings). `scripts/check_axioms.sh`: passed (45045 declarations).

**Size:** library 1,514 lines (`Coverage3` 810, of which about 190 copied; `Coverage3b` 219; `Coverage3c` 485), tests
178, statement check 222, script 46: 1,960 in all, against §13.5's 1,700–3,400 and the stop rule 3,910.

### 14.7 Open before the gate

1. The lead's sign-off of §14.2 (AC-3a-S's added `hP`).
2. The trust-base rows added to `scripts/test_adr68_statements.py` (reported, §14.3).
3. The gate (`scripts/ci_local/gate_merge.sh adr68-ac3`), then the README coordination with the main session
   (three levels: unconditional `viaP`/`ranAbs`, under `LedgerIndep` `ranGen`, given its hypothesis `ranRel`).

### 14.8 The lead's sign-off of the build (2026-12-14)

The lead approved §14.2: AC-3a-S's added `hP` is a needed correction (the signed text was false without it; the
U/I/N1 corollaries are unchanged). Then: run the gate; after it lands, coordinate the README wording with the main
session (three levels), then scope A8-B′ (class-P branches) now that C2 is on main (draft only, no build).

### 14.9 Gate and README coordination (2026-12-15)

`scripts/ci_local/gate_merge.sh adr68-ac3`: **passed** in 0h46m52s (preflight passed; local CI passed on the merge
`bc0c3d43`, record `notes/ci-runs/bc0c3d43ed00e8625a30b5bf10ee8c1801a3e8a8.md`, pushed with the record commit
`901fd977`). Not busy (mean 0.5 busy cores outside the container); container peak memory 28.1 GB. AC-3 is on `main`.

README: the facts and a candidate wording for the three out-of-date passages (lines 47–48, 68–70, 228–232 of
`README.md` at `37eac3bb`), in the lead's three levels (unconditional `viaP`/`ranAbs`; under `LedgerIndep` `ranGen`;
given its hypothesis `ranRel`), sent to the main session (`Generic Risch integrator architecture`) as information,
with the text in `~/scratch/adr68/readme-ac3.md` (copied in `notes/research/analytic-model/adr68/readme-ac3.md`).

## 15. AC-2a-P: draft v1 (2026-12-15), for sign-off

The lead (2026-12-15): "After it lands, bring the AC-2a extension's draft (ADR 0068) for sign-off." A8-B′ (ADR 0067
§20–§21) landed on main as merge `6f0301c5` (record `88d808dc`). §20.7 decision (3): the AC-2a extension to class P lives
here.

Draft: `notes/research/analytic-model/adr68/ac2ap/DraftAC2aP.lean` (`~/scratch/ac2ap/DraftAC2aP.lean`); it
type-checks with `lake env lean -DautoImplicit=false` against main's tree (the three library statements `sorry`;
the tests are proved from them; its two `#guard`s pass; 12 s).

### 15.1 What changes

AC-2a-S (`algAnti_interval`, §10.1) uses its superelliptic branch `branchFn T n t₀ c` only through two facts, both at
every `t ∈ J`: `Y` is analytic at `t` (`branchFn_analytic`), and `Y`'s germ at `t` is a branch (`branchFn_branch`).
A8-B′'s D-BA `BranchAlong inp.C J Y` gives both (`(hY t ht).1` and `curveBranch_of_along`). So AC-2a-P is AC-2a-S
with the hypotheses `superF inp.C = some T`, `T ≠ 0 on J`, `cⁿ = T(t₀)` replaced by `hY : BranchAlong inp.C J Y`,
and the same conclusion with `Y` for `branchFn …`.

**No new definitions.** `gFn`, `exclAlg`, `ContLogAlg`, `algAntiFn`, `algJumpLattice` are §10.1's (signed off);
`BranchAlong` is ADR 0067's D-BA (signed off 2026-12-15).

### 15.2 Statements for sign-off

- **AC-2a-P-S `algAnti_along`:** for an answer holding in every realization, open preconnected `J` with `den ≠ 0` on
  `J`, and any `Y` with `BranchAlong inp.C J Y`: `exclAlg a Y J` is closed and discrete in `J`, and there is
  `F : ℝ → ℂ` with `F′ = gFn inp Y` on all of `J` such that, for all continuous logarithms `ℓ`, `F − algAntiFn a Y ℓ`
  is locally constant on `J \ Z` with differences in `algJumpLattice a` (AC-2a-S's conclusion verbatim).
- **AC-2a-P-E `algLogs_exist_along`:** continuous logarithms exist along every such `Y` (non-vacuity of AC-2a-P-S's
  `ℓ`).
- **AC-2a-P-M `interval_M4_along`:** milestone 4's `integral` answers (`completeOn_M4.sound`, its whole scope:
  class P as well as the S3 part), along every `BranchAlong` `Y`.
- **AC-2a-P-C `interval_M4_sep`:** with A8-B′-J: on an open preconnected `J` of separable fibres with `den ≠ 0`,
  through each root `c` of `f(t₀, ·)`, `∃ Y, BranchAlong inp.C J Y ∧ Y t₀ = c ∧` AC-2a-P-M's conclusion. (Proved in
  the draft from the other two.)

Milestones 1–3 need no `_along` corollaries: their scopes are superelliptic, where AC-2a-M already applies; AC-2a-P-S
covers them too, for any continued branch.

### 15.3 Proof plan

1. Refactor §11's proof of `algAnti_interval` into a core lemma `algAnti_core` with hypotheses `hYA : ∀ t ∈ J,
   AnalyticAt ℂ Y t` and `hYB : ∀ t ∈ J, CurveBranch t inp (mk t Y …)` (the body from "`hF`" on, unchanged), plus
   `J` nonempty handled by cases (the FTC base point). `algAnti_interval` becomes a two-line instance (statement
   unchanged); `algAnti_along` another.
2. `algLogs_exist` likewise through `algLogs_core` (uses only `hYA`).
3. `interval_M4_along` as `interval_M4_S3`, from `algAnti_along`.

### 15.4 Controls (statement check; each genuinely false or a binder change)

- AC-2a-P-S with `BranchAlong` weakened to "analytic at every point of `J`" (`Y = 0` is analytic but not a branch;
  for `inpY5` on `ℝ` the answer `v = y` gives `algAntiFn = 0` while `gFn inpY5 0 = −6x(x³ + 1)/E ≢ 0`).
- AC-2a-P-S without `den ≠ 0` on `J` (`∫ y dx/x` on `x³ + y³ = 8` (ADR 0062 P8) over `(−1, 1)`: `F′ = y/x` near
  `0` with `y(0) = 2` forces `F ~ 2 log|x|`, not differentiable at `0`).
- AC-2a-P-C without separability (no branch through `y = 0` at `x = 0` on `y² = x`, ADR 0067's `no_along_sq`).
- AC-2a-P-C with `Y t₀ = c + 1` (false: `BranchAlong` makes `Y t₀` a root of `f(t₀, ·)`; for `inpY5` at `t₀ = 0`,
  `c = 1`, `c + 1 = 2` is not a root of `y³ − 1`).
- `interval_M4_along` with `Y` explicit (binders).
- Path: `path_M4_C5`'s answer hypothesis changed.

### 15.5 Tests and path test

The lead (2026-12-15) asked for a non-superelliptic class-P path test (a curve with a cross term, integrand
`y′ = −F_x/F_y`), with `x³ + y³ = 8` kept only if that proved impractical. It was practical:

- **Curve:** `y³ + xy + x³ − 1`, ADR 0062's `C5` (`#guard classPB`; not superelliptic: the cross term `xy`).
- **Integrand:** `y′ = (−6x(x³ + 1) + x²(27x³ − 25)·y − 9(x³ + 1)·y²)/E`, `E = 27x⁶ − 50x³ + 27` (ADR 0062's sympy
  computation, pinned there by `colP`'s `#guard`; written with a denominator in `x` alone, as `AlgInput` requires).
- **Answer:** `#guard match integrateM4 inpY5 with | .integral a => a.blocks.isEmpty | _ => false` passes (the
  draft file, `#guard`s included, elaborates in 12 s).
- **Hypotheses:** the fibre discriminant is `−E`, and `E = 27u² − 50u + 27 > 0` (`u = x³`, negative discriminant),
  so every real fibre is separable and `den ≠ 0` on all of `ℝ`: **`J = ℝ`**. Proved in the draft: `fibreC_C5`,
  `C5_sep` (an explicit Bézout pair `A·f + B·f_y = E`, from sympy, checked by `ring`), `den_ne`, `root0`.
- **Path test `path_M4_C5`:** through `y = 1` at `x = 0`, A8-B′-J gives a branch on `ℝ` and AC-2a-P-M an
  antiderivative of `gFn inpY5 Y` on all of `ℝ`. Proved in the draft from AC-2a-P-C (the library statements are the
  draft's only `sorry`s). The answer enters as a hypothesis pinned by the `#guard` (a stand-in, as in AC-3's path
  tests; recorded at the build).

`x³ + y³ = 8` (`∫ y dx/x`) is no longer used as the path test.

### 15.6 Checklist (pre-sign-off)

1. Rule 9c: no witnesses; `Y` is any continued branch, and the conclusion holds for every one (the ∀-choice form
   over branches, as AC-2a over `c`).
2. Degenerate: `J = ∅` (vacuous, handled in the core lemma); no log blocks (`algJumpLattice_nil`, `algAntiFn_nil`,
   §10.1's tests apply unchanged); `Y` with `BranchAlong` on a `J` through a ramification point is impossible (A8-B′'s
   controls).
3. Honest inputs: `path_M4_C5` (integral answer), `algLogs_exist_along` (logs exist).
4. No unstated signatures: the four statements above; the core lemmas are proof refactors.
5. Path coverage: milestone 4's `integral` exit along class-P branches; its `notElementary` exit is AC-1/A8-G form
   (a), unchanged.
6. Stand-ins: the path test's answer hypothesis (above).
7. Failure sites: "no branch along `J`" (excluded by `branch_along`'s hypotheses, `hsep`); "a pole of `g` in `J`"
   (`hdenJ`); "no continuous logarithm" (`algLogs_exist_along`); "excluded set accumulates" (`algAnti_along`'s first
   conjunct).
10. Non-vacuity: `algLogs_exist_along`, and `path_M4_C5` (a branch on `ℝ` exists by A8-B′-J).

### 15.7 Size and stop rule

Library 150–300 (the core refactor moves about 120 existing lines; new: `algAnti_along`, `algLogs_exist_along`,
`interval_M4_along`, `interval_M4_sep`), tests 60–120, statement check 50–80, script rows 30–50: **290–550**; stop
rule (upper + 15%) **630**.

## 16. AC-2a-P: build log (2026-12-15; branch `adr68-ac2ap-build`)

The lead (2026-12-15): "AC-2a-P signed off: algAnti_along, algLogs_exist_along, interval_M4_along, interval_M4_sep as
in ADR 0068 §15, and the proof refactor of algAnti_interval and algLogs_exist (statements unchanged). Build it."

### 16.1 What was built

- **Refactor** (`Risch/Analytic/Coverage2.lean`): `algAnti_core` (AC-2a-S's argument for any `Y` with `hYA` analytic
  at every point of `J`, `hYB` a branch at every point of `J`, and an FTC base point `t₀ ∈ J`) and `algLogs_core`
  (`hYA` only). `algAnti_interval` and `algLogs_exist` are now instances of them; their statements are unchanged
  (checked by the existing `Test/Adr68Statements.lean` copies, `type_of%` and `#same_binders`). `algLogs_exist`'s now
  unused `hT`, `hc` are kept (statement unchanged) and named with `have _hT := hT` against the linter.
- **AC-2a-P** (`Risch/Analytic/Coverage2P.lean`, new; imported from `Risch.lean`): the four statements of §15.2,
  verbatim. `algAnti_along`: `J = ∅` by cases (every clause vacuous), otherwise `algAnti_core` with `(hY t ht).1` and
  `curveBranch_of_along`. `algLogs_exist_along`: `algLogs_core`. `interval_M4_along`: as `interval_M4_S3`, through
  `completeOn_M4.sound`. `interval_M4_sep`: as in the draft.
- **Tests** (`Test/Adr68.lean`, section "Stage AC-2a-P"): §15.5's path test on `y³ + xy + x³ − 1` over `ℝ`
  (`path_M4_C5`), with `fibreC_C5`, `C5_sep`, `den_ne`, `root0` and both `#guard`s, plus **`path_logs_C5`** (new
  since the draft: non-vacuity of AC-2a-P-E along the path's branch). First placed in a new `Test/Adr68P.lean`, then
  moved into `Test/Adr68.lean`, because `test_adr68_statements.py`'s path controls read that file: covering a second
  file would have changed the script's logic.
- **Stand-in (checklist item 6):** `path_M4_C5`'s answer `integrateM4 inpY5 = .integral a` is a hypothesis, pinned
  by `#guard match integrateM4 inpY5 with | .integral a => a.blocks.isEmpty | _ => false` (as AC-3's path tests).
- **Statement check** (rows only, reported here as the trust-base rule requires): `Test/Adr68Statements.lean`
  namespace `Adr68Check2P` with copies of the four statements; `scripts/test_adr68_statements.py` with 7 PERTURB rows
  (AC-2a-P-S with `BranchAlong` weakened to analyticity, and without `hdenJ`; AC-2a-P-E with `Z = ∅`; AC-2a-P-M with
  `2g`, and with `Y` explicit; AC-2a-P-C without `hsep`, and with `Y t₀ = c + 1`; the reasons in each row, from
  §15.4), 7 path pins (`path_M4_C5`, `path_logs_C5`, `C5_sep`, `C5`, `inpY5`, two `#guard`s) and one path control
  (`path_M4_C5`'s answer hypothesis read through `integrateM3`). The printed control count changed from 5 to 6.
- **Lemma map:** RISCH-0068-12.

### 16.2 Checks (as run)

| check | command | result |
|---|---|---|
| full build | `lake build` | Build completed successfully (6239 jobs) |
| axioms of the new and refactored theorems | `#print axioms` (scratch file) | `algAnti_along`, `algLogs_exist_along`, `interval_M4_along`, `interval_M4_sep`, `algAnti_interval`, `algLogs_exist`: [propext, Classical.choice, Quot.sound] |
| tests | `lake env lean -DautoImplicit=false Test/Adr68.lean` | 21 s; no errors; the 4 warnings are those of main's copy (lines 259, 312); the 4 new `#print axioms` lines standard |
| statement check | `python3 scripts/test_adr68_statements.py` | "2 positive, 49 negative controls; path-test statement check passed (41 statements and #guards), 6 negative controls", rc 0, 4m26s (`stmt-ac2ap.out`) |
| mutation | `heavy_run.sh --light python3 scripts/mutate_common.py notes/research/analytic-model/ac2ap/mutants-ac2ap.json --root .` | exit 0; BASE clean; proofs-on summary **6 caught**, 0 survivors (`mut-ac2ap.out`) |
| lemma map | `python3 scripts/check_lemma_map.py` | passed (435 proved rows, 0 warnings) |
| imports | `python3 scripts/check_imports.py` | passed (2191 files) |
| axiom audit | `scripts/check_axioms.sh` | passed (45291 declarations) |

Mutants (statement mutations of `Coverage2P.lean`, proofs on): P1 `BranchAlong` weakened to analyticity, P2 without
`hdenJ`, P3 `2g`, P4 without `hsep`, P5 `Y t₀ = c + 1`, P6 `Z = ∅`; all caught.

### 16.3 Size

325 lines added, 18 deleted (`Risch`, `Test`, `scripts`, lemma map), against the estimate 290–550 and the stop
rule 630.

## 17. AC-4: interval readings for class C's runs (C7a's `integrateM3`, `integrateM4`, `integrateMC0`)

### 17.1 The decision (the lead, 2026-12-19), verbatim

```
Interval readings plan: approved as AC-4 in ADR 0068, stop 3,100.
(1) Form 3: cover only p > 0, matching the tool's input reading of
p(x)^(k/n) (defined where p > 0); drop the p < 0 cases (they belong to
a future real-odd-root input). (2) Build in two parts, each gated: part
1 = P1, P2, P4, P6 (computed intervals with Sturm endpoints) and the
tests; part 2 = P5, the real form. P3 after C7a merges. (3) Send the
frozen statements for sign-off before building each part, with items
7/8. Coordinate with main on the lemmas C7a should expose.
```

The plan approved (2026-12-19), in short. A8-B′ (ADR 0067) already names the plane-curve branches, so this stage is AC-4.
- **P1:** the interval readings of the three runs, from `algAnti_along` (AC-2a-P-S), `not_elementaryOn_of_germ`
  (AC-1-I) and each run's soundness.
- **P2:** existence of the branch (`branch_along`).
- **P3:** reading back to the user's `y` through C7a's forms, after C7a merges.
- **P4:** real branches, and the positive root on `T > 0`.
- **P5:** the real form (part 2).
- **P6:** computed intervals, with Sturm endpoints.
- **Estimate:** 1,400–2,700 lines; stop at 3,100.

**Coordination with C7a (2026-12-19):** the facts sent to the main session were:
- the polynomial congruences of `checkSrc3` (form 3) and of `monicModel`'s round trip (forms 1–2), as lemmas;
- `Q`, `T` and `a(x)` as functions of the input;
- `runC7a_sound` as signed.

### 17.2 Part 1: frozen draft v1 (2026-12-19), for sign-off

Draft: `notes/research/analytic-model/adr68/ac4/DraftAC4.lean` (statements, proofs `sorry`) and `TestsAC4.lean`
(`#guard`s; appended to the draft by the mutation harness).

**Definitions (for sign-off).**
- **D-B:** executable arithmetic on polynomials in `y` over `ℚ[x]` (lists, lowest degree first): `bAdd`, `bScale`,
  `bMul`, `bDer`, `curveList C` (`yⁿ + Σ lowᵢ yⁱ`). Untrusted in the sense that only `checkSep_sound` is relied on, but
  `checkSep` uses them, so they are pinned.
- **D-SW `SepWit`, `sepRes`, `checkSep`:** a separability witness is a pair `A, B ∈ ℚ[x][y]`. Only the pair is
  supplied (rule 9c). `sepRes C w = A·f + B·f_y` is computed from the curve. `checkSep` accepts when that is a
  nonzero `D ∈ ℚ[x]`, and returns `D`.
- **D-GAP `Gap`, `gapsOf`, `Gap.sample`, `Gap.set`, `cellRoot`:** the open intervals between consecutive real roots
  of `E`, built from `isolate E`'s Sturm cells (ADR 0071). Each gap has:
  - a computable rational sample (the base point, and printed);
  - a set: strictly between the roots of its two neighbouring cells (unbounded on a missing side).
- **D-IV `ac4Gaps inp w`:** `E = D·den`; the gaps of `E`'s cells; `none` if the witness is refused or `E = 0`.

**Statements (for sign-off).**
- **AC4-W `checkSep_sound`:** a checked witness gives separable fibres wherever `D ≠ 0`.
- **AC4-G `gaps_spec`:** for `E ≠ 0`, every gap is open and preconnected, contains its sample and has no real zero of
  `E`; every real non-zero of `E` lies in some gap.
- **AC4-S `interval_gap` (P1, P2, P6):** on every computed gap, through every root `c` of the fibre at the sample, a
  branch continued along the gap. For an `integral` answer holding in every realization, AC-2a-P-S's conclusion holds
  on the whole gap.
- **AC4-E `logs_exist_gap`:** continuous logarithms exist along every such branch.
- **AC4-N `notElementary_gap`:** for a `notElementary` answer, no function elementary on a gap is an antiderivative
  along any branch continued along it.
- **AC4-M:** the instances for C7a's three runs: `interval_gap_M3`, `interval_gap_M4`, `interval_gap_MC0`,
  `notElementary_gap_runs`.
- **AC4-R `branchAlong_real` and AC4-RX `real_branch_exists` (P4):** a continued branch that is real at one point is
  real on the whole set, and a real branch exists through every real root.
- **AC4-P `positive_root_along` (P4, form 3 at the input's level):** on `wⁿ = T`, where `T > 0` the positive root
  `T(t)^(1/n)` is a continued branch. C7a's read-back `y = w/Q` is P3.

**Rule 9c.**
- The witness `(A, B)` is the only supplied datum, and the gaps are computed from it and from `inp`.
- The statements hold for every accepted witness. A different witness gives different gaps (another `D`), and each
  gap's reading holds. No completeness claim is made about which points are excluded.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| F1 | a ramification point (non-separable fibre) inside a gap | `checkSep_sound`, `gaps_spec` |
| F2 | a pole of the integrand (`den = 0`) inside a gap | `gaps_spec`, `interval_gap` |
| F3 | a forged witness: zero, a padded zero, or a `y`-dependent remainder | `checkSep_sound` |
| F4 | a real root of `E` missed between cells (a gap not free of zeros) | `gaps_spec` |
| F5 | the sample point outside its gap, or at a root | `gaps_spec` |
| F6 | no branch through the chosen root along the gap | `interval_gap` |
| F7 | the excluded set accumulates inside a gap | `interval_gap` |
| F8 | no continuous logarithm (the reading vacuous) | `logs_exist_gap` |
| F9 | a real root chosen but the continued branch not real | `branchAlong_real`, `real_branch_exists` |
| F10 | no real branch where `T > 0` (form 3) | `positive_root_along` |
| F11 | `notElementary` read on an interval where no branch is defined | `notElementary_gap` |
| F12 | no realization exists (checklist item 10) | `interval_gap`, `real_branch_exists` |

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "17.2 Part 1" --draft
notes/research/analytic-model/adr68/ac4/DraftAC4.lean`: "failure-site check passed (12 rows)", each row `ok`.

**Checklist (pre-sign-off).**
1. **Rule 9c:** above. `(A, B)` are witnesses; `E`, the cells, gaps and samples are computed.
2. **Degenerate settings**, each a `#guard` in `TestsAC4.lean`:
   - zero witness: refused;
   - padded zero witness `A = [0]`: refused, because `D ≠ 0` is required;
   - `y`-dependent remainder (`A = 1, B = 0` gives `f`): refused;
   - `den = 0`: `ac4Gaps` refuses;
   - `E` with no real root: one gap, `ℝ`;
   - a non-separable curve (`y² = x`): its `D = x` is accepted, and the gaps exclude `0`;
   - the empty gap list cannot occur (`gapsOf` always returns at least one gap).
   - The statements' own hypotheses were checked against these rows: `interval_gap` assumes only `ac4Gaps … = some`,
     so every row above either refuses or yields gaps where `checkSep_sound` and `gaps_spec` hold.
3. **Honest inputs:**
   - `C5`'s witness from ADR 0068 §15.5 is accepted with `D = 27x⁶ − 50x³ + 27`;
   - the gaps of `x(x − 1)(x + 1)` and of `x(x² − 2)` have the expected samples, in and between the roots;
   - an input on `C5` with `den = x − 3` gives two gaps.
4. **No unstated signatures:** every part-1 piece has a statement above. The producer of `SepWit` (extended Euclid over
   `ℚ(x)`, then clearing denominators) is untrusted and is not signed off; any accepted witness is sound.
5. **Path coverage:** the three runs' `integral` exits (`interval_gap_M3`, `_M4`, `_MC0`) and their `notElementary`
   exits (`notElementary_gap_runs`). `refused` has no reading. Path tests at the build:
   - `path_C5_gap`: the C5 input of §15.5 on its single gap `ℝ`, through `y = 1`;
   - a genus-0 `RootOf` answered by `integrateMC0`;
   - `y/x` on `y² = x³ − x` (`notElementary` on the gap `(0, 1)`).
6. **Stand-ins:** the path tests' run answers enter as hypotheses pinned by `#guard`s, as in AC-2a-P (recorded at the
   build).
7. **Failure sites:** above.
8. **Mutation table:** below.
9. **Corpus reach:** not claimed in part 1. The interval reading applies to every `integral` or `notElementary` answer
   of the three runs whose curve has an accepted witness. The share of C7a's 562 decided entries with a witness
   produced is measured at the build, through `ac4Gaps`.
10. **Non-vacuity:**
    - gaps exist (`gaps_spec`: every non-zero of `E` lies in one);
    - branches exist (`interval_gap`);
    - logarithms exist (`logs_exist_gap`);
    - real branches exist through real roots (`real_branch_exists`).
11. **Routing:** none changed.
12. **Negative controls are non-vacuous:** each forgery is near an honest witness (the padded zero has the honest
    shape; `A = 1` passes every check but the `y`-free test). The statement-check perturbations at the build will
    each be genuinely false, e.g. `gaps_spec` with the sample at a cell's root.
13. Not applicable: no level questions.

**Rule 14:** the build adds an `Adr68CheckAC4` block to `Test/Adr68Statements.lean` and rows to
`scripts/test_adr68_statements.py` (rows only, reported). The script is already in ci.yml's statement step and in
`fullsuite.sh`.

**Size of part 1** (within AC-4's 1,400–2,700 and the stop at 3,100):
- `Risch/Analytic/Coverage4.lean`: 500–1,000 (`gaps_spec` and `checkSep_sound` are the largest proofs);
- tests: 150–300;
- statement check and rows: 120–200;
- the untrusted witness producer: 100–250.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/mutants.json --root .` (output `mut1.out`), **exit 0**. BASE: 0 `#guard`
failures, 0 other errors (2.7 s).

| mutant | `#guard` failures | result |
|---|---|---|
| M1 `checkSep` without `D ≠ 0` | 1 | caught |
| M2 `checkSep` without the `y`-free test | 1 | caught |
| M3 `bDer` with exponent `i` (off by one) | 3 | caught |
| M4 `bMul` without the shift | 3 | caught |
| M5 `curveList` without the leading 1 | 2 | caught |
| M6 `sepRes` without the `B·f_y` term | 3 | caught |
| M7 `gapsOf` without the last gap | 4 | caught |
| M8 `gapsOf` without the first gap | 4 | caught |
| M9 sample at the lower cell's upper end | 2 | caught |
| M10 sample of the first gap at the cell's lower end | 2 | caught |
| M11 `ac4Gaps` with `E := D` (`den` dropped) | 2 | caught |
| M12 `ac4Gaps` without the `E = 0` refusal | 1 | caught |
| M13 `cellUpper` of an open cell is its lower end | 1 | caught |

Summary line: "13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors". Statement mutations
(proofs-on) come at the build, when the proofs exist.

**Frozen:** `DraftAC4.lean` sha256 `62c9d0437dba565d8a34938c321d7df7237fcc8eea9d18dd3fb8d9e308df4c93`. Type-checked against main's tree (`lake env lean -DautoImplicit=false`
on the draft and tests concatenated: no errors; only `sorry` warnings).

### 17.3 Part 1 signed off (the lead, 2026-12-19), verbatim

```
Signed off: AC-4 part 1 as frozen (sha256 62c9d043…, ADR 0068 §17,
730d4497d): D-B, D-SW, D-GAP, D-IV and AC4-W/G/S/E/N/M/R/RX/P. Build
it, with statement mutations at the build. One addition: either prove
that a separability witness exists for every accepted curve (Bézout in
ℚ(x)[y] after clearing denominators), or at least measure the
producer's success on all C7a corpus inputs and report any failures;
an input without a witness must say plainly that the interval reading
is unavailable, not stay silent.
```

### 17.4 Part 1: build log (2026-12-19; branch `adr68-ac4`)

**What was built.**
- **`Risch/Analytic/Coverage4.lean`** (667 lines; imported from `Risch.lean`):
  - the signed-off definitions D-B, D-SW, D-GAP and D-IV, verbatim, and the statements AC4-W/G/S/E/N/M/R/RX/P with their texts unchanged;
  - proofs throughout: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Proof route:**
  - `checkSep_sound` evaluates the lists at a point through a ring hom `PQ →+* ℂ` (`polyHom`, `bEval_add/_mul/_der`, `bEval_curveList`), giving a Bézout identity in `ℂ[y]`.
  - `gaps_spec` combines the per-cell facts from `isolate_spec` with generic lemmas on lists whose roots increase strictly: `head_le`, `le_last`, `consec_split`, `cover_split`.
  - `interval_gap` goes through `ac4Gaps_gap`, then `branch_along` and `algAnti_along`.
  - `notElementary_gap` uses `germ_holds`, `germ_gVal` and `algC_notElementary_on`.
  - `branchAlong_real` uses conjugate symmetry of the fibre at real points and `rootOn_unique`.
  - `positive_root_along` uses `branchFn` with `c = T(t₀)^(1/n)` and `Real.mul_rpow`.
- **`Risch/Analytic/SepWitProd.lean`** (90 lines; untrusted): the producer `sepWitOf` and `ac4GapsOf`.
  - `sepWitOf` runs an extended pseudo-remainder sequence in `y` over `ℚ[x]` with cofactors and content removal.
  - `ac4GapsOf` is the producer followed by `ac4Gaps`. `none` means the interval reading is unavailable for the input.

**The lead's addition (§17.3): the producer measured on all C7a corpus inputs.** The 637 `AlgInput`s of C7a's
measurement (`~/scratch/c7a/harness/Entries.lean`) were run through a scratch harness
(`producer-harness-Main.lean`, output `producer-c7a-corpus.tsv`): `sepWitOf`, then `checkSep`, then `ac4Gaps`.
- **Result: 637 of 637 `ok`.** Every input gets a witness that `checkSep` accepts and gaps: no `noWitness`, no
  refusal, no `E = 0`.
- **Degrees of `D`:** 1 (114), 2 (363), 3 (54), 4 (87), 5 (2), 6 (16), 8 (1).
- **Gaps per input:** 1 (116), 2 (194), 3 (165), 4 (99), 5 (46), 6 (17).
- **Time:** at most 20 ms per input, 565 ms in total.
- **The proof alternative** (a witness exists for every curve accepted with `f` irreducible over `ℚ(x)`: separable in
  characteristic 0, then Bézout in `ℚ(x)[y]`, then clearing denominators) is **not built**. The measurement found no
  failure, and an input without a witness still gets the explicit "interval reading unavailable" outcome
  (`ac4GapsOf = none`). The facts were sent to the main session, and copied into the C7a session's handover note
  (`~/scratch/c7a/HANDOVER.md` §9), so the tool's wording says so.
- **A permanent control:** `(y − x)²` has no witness, and the producer returns `none` (`#guard sepWitOf Crep = none`).

**Tests** (`Test/Adr68.lean`, section "Stage AC-4 part 1"):
- the frozen draft's 14 `#guard`s, verbatim;
- producer `#guard`s: `C5`, `y² = x` and `y² = x²` get a witness; `(y − x)²` gets none;
- three path tests:
  - `path_C5_gap`: M4 on `C5`'s single gap `ℝ`, through `y = 1`;
  - `path_ell_gap`: `y/x` on `y² = x³ − x`, `notElementary` on every gap, the gaps being `(−∞, −1), (−1, 0), (0, 1), (1, ∞)`;
  - `path_cub_gap`: `x·y` on `y³ = x + 1` answered by `integrateMC0`, gaps `(−∞, −1), (−1, ∞)`.
- **Stand-ins (checklist item 6):** the runs' answers enter as hypotheses pinned by `#guard`s, as in AC-2a-P, and so
  do the `ac4Gaps` equations, which the kernel would otherwise have to evaluate through Sturm.
- `lake env lean -DautoImplicit=false Test/Adr68.lean`: no errors. Its 53 `#print axioms` lines are all
  `[propext, Classical.choice, Quot.sound]`, including the 12 AC-4 statements and the 3 path tests.

**Statement check** (rows only, reported as the trust-base rule requires):
- `Test/Adr68Statements.lean` gains a namespace `Adr68CheckAC4`, with body pins of every signed definition and
  `∀`-form copies of the 12 statements (`type_of%` and `#same_binders`).
- `scripts/test_adr68_statements.py` gains:
  - 17 PERTURB rows: 6 body pins, 9 false statements and 2 binder changes, with the reasons in each row;
  - 13 path pins;
  - one path control (`path_C5_gap`'s answer hypothesis read through `integrateM3`).
- The printed path-control count changes from 6 to 7. This literal in the summary line is the only change that is not
  a row.
- Result: "Adr68Statements negative control passed (2 positive, 66 negative controls; path-test statement check
  passed (54 statements and #guards), 7 negative controls)" (`stmt.out`).

**Mutation (item 8, at the build, with statement mutations as the lead asked):**
- Command: `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
  notes/research/analytic-model/adr68/ac4/mutants-build.json --root . --strict-listings` (`mut-build.out`), **exit 0**.
- The spec is re-targeted to the library (rule 10): the drafts are `Coverage4.lean` and `SepWitProd.lean`, and the
  tests are `Test/Adr68.lean`.
- **`#guard` mutants: 13 caught**, the frozen table's M1–M13. M3 and M7's patterns were widened to their definition
  lines, because the library's lemmas quote the original text.
- **Statements and meanings with proofs on: 8 caught:**
  - P1 AC4-W without `D(z) ≠ 0`;
  - P2 AC4-G with the sample a zero;
  - P3 AC4-S with `Y(sample) = c + 1`;
  - P4 AC4-E with `Z = ∅`;
  - P5 AC4-R without the real point;
  - P6 AC4-P with `1/(n + 1)`;
  - P7 `Gap.set` with `≤`;
  - P8 `cellRoot` always `0`.
- 0 survivors.
- One mutant was dropped before the run, P9: AC4-N for `.refused default`. It could fail for an elaboration reason
  alone, and AC4-N is covered by the statement check's rows.

**Size:**
- library 757 (`Coverage4` 667, producer 90);
- tests 127;
- statement check 191 and script 53;
- lemma map 1 row (RISCH-0068-13).
- **Total 1,129**, against part 1's estimate of 870–1,750. AC-4 so far is at 1,129 of its stop at 3,100.

### 17.5 Part 1 merged; part 2 (P5, the real form): frozen draft v1 (2026-12-19), for sign-off

**Part 1 merged:** merge `840a3d0` (record `840a3d07`, 2026-12-19; 25 m 46 s, busy).

**Part 2.** Draft: `notes/research/analytic-model/adr68/ac4/DraftAC4b.lean` and `TestsAC4b.lean`. It follows ADR 0073's
`loc_real` (`realFormG`): along a real branch, the real form is
`Re v(t, Y) + Σ_b Σ_{μ_b(ρ)=0} Σ_{(c,u)} (Re c(ρ)·log|u(ρ)(t, Y)| − Im c(ρ)·θ(t))`, with `θ` continuous arguments of the
log arguments. A conjugate pair `ρ, ρ̄` gives twice one term: the `log` and `arctan` part of a printed formula.

**Definitions (for sign-off).**
- **D-CA `ContArgAlg a Y J Z θ`:** for every block, root and term, `θ` is continuous on `J \ Z` and
  `u = |u|·e^{iθ}` there.
- **D-RA `realAlgFn a Y θ t`:** the real form above.
- **D-RJ `realJumpLattice a`:** `AddSubgroup.closure {−2π·Im c(ρ)}`, the real parts of `algJumpLattice`.

**Pins, proved in the draft:**
- `realAlgFn_eq_re`: the real form is `Re algAntiFn` with `ℓ = log|u| + iθ`;
- `realAlgFn_nil` (`Re v`, with no blocks);
- `realJumpLattice_nil` (`⊥`, with no blocks);
- `re_mem_realJumpLattice` (complex jumps have real parts in the lattice);
- `contArg_of_contLog` (`θ = Im ℓ`).

**Statements (for sign-off).**
- **AC4-RF `real_interval_gap`:** on a computed gap, along a branch real on the gap:
  - the integrand `gFn inp Y` is real there;
  - for an `integral` answer holding in every realization, there is one real `F` with `F′ = Re gFn` on the whole gap;
  - for every continuous argument `θ`, `F − realAlgFn` is locally constant on `gap \ Z`, with jumps in
    `realJumpLattice`.
- **AC4-RA `args_exist_gap`:** continuous arguments exist along every branch continued along a gap. This is proved in
  the draft: part 1's `logs_exist_gap`, then `contArg_of_contLog`.
- **AC4-RM `real_interval_gap_runs`:** for C7a's three runs, through every real root at a gap's sample, a real branch
  carrying AC4-RF's reading.

**What a gap without a real root means.** AC4-RM needs a real root at the sample, and some gaps have none. On
`y² = x³ − x`, for example, the gap `(0, 1)` has `x³ − x < 0`. There the integrand has no real branch, so no real
reading exists. This is a fact, not a gap in the proof, and the tool must say so per gap: "y is not real on
(0, 1)". The number of real roots at the sample is computable (Sturm on the fibre at a rational point); counting
them is the tool's.

**Rule 9c:** no witnesses beyond part 1's. `θ` is quantified (∀-choice), and `Y` is any real branch.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| F1 | a log argument vanishes in the gap (the logarithm of `‖u‖` undefined there) | `real_interval_gap` |
| F2 | the branch is not real, so the real form is not an antiderivative of the integrand | `real_interval_gap`, `real_interval_gap_runs` |
| F3 | the integrand is not real on the gap | `real_interval_gap` |
| F4 | an argument jumps by 2π (θ not continuous) | `real_interval_gap`, `re_mem_realJumpLattice` |
| F5 | no continuous argument exists (the reading vacuous) | `args_exist_gap`, `contArg_of_contLog` |
| F6 | a conjugate pair's terms do not combine to a real value | `realAlgFn_eq_re` |
| F7 | a complex jump's real part is missing from the real lattice | `re_mem_realJumpLattice` |
| F8 | no realization: no real branch through the sample | `real_interval_gap_runs` |

**Checklist.**
- **Item 2, degenerate settings:**
  - no log blocks: `realAlgFn_nil` and `realJumpLattice_nil`;
  - a gap with no real root: AC4-RM's hypothesis cannot be met, and the tool says so;
  - `c(ρ)` real (`Im c = 0`): `θ` drops out and the form is `log|u|` only.
- **Item 3, honest inputs:** the path tests at the build are C5 on `ℝ` through `y = 1` with `realAlgFn = Re v`
  (no blocks), and an answer with a log block. Candidates: from the 401 `integral` C7a entries, which have blocks.
- **Item 10, non-vacuity:** `args_exist_gap` (proved), and `real_branch_exists` (part 1).
- **Item 12:** the statement-check perturbations at the build will each be genuinely false:
  - `+ Im c·θ`;
  - without the real branch, the integrand is not real (C5 at the branch through `e^{2πi/3}`);
  - with `Z = ∅`;
  - with `F′ = 2·Re g`.
- **Rule 14:** rows only, in `Test/Adr68Statements.lean` and `scripts/test_adr68_statements.py`.

**Size (estimate):**
- library 250–500 (AC4-RF's proof takes `Re` of part 1's `F`; the part-1 identity `realAlgFn_eq_re` relates the
  forms; jumps go through `re_mem_realJumpLattice`);
- tests 80–150;
- statement check 100–150.
- **Total 430–800.** With part 1's 1,129 that is 1,559–1,929, within AC-4's stop at 3,100.

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "17.5 Part 1 merged" --draft
notes/research/analytic-model/adr68/ac4/DraftAC4b.lean`: "failure-site check passed (8 rows)".

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/mutants-b.json --root . --strict-listings` (`mut-b.out`), **exit 0**. The
definitions are Prop-valued or noncomputable, so there are no `#guard` mutants; all 8 run with proofs on (rule 8),
caught through the proved pins:

| mutant | result |
|---|---|
| P1 `realAlgFn` with `+ Im c·θ` | caught (proofs on) |
| P2 `realAlgFn` with `Im v` | caught (proofs on) |
| P3 `realAlgFn` without the log | caught (proofs on) |
| P4 `realAlgFn` with `Im c` on the log | caught (proofs on) |
| P5 `realJumpLattice` with `Re c` | caught (proofs on) |
| P6 `ContArgAlg` with `e^θ` (no `i`) | caught (proofs on) |
| P7 `ContArgAlg` without `|u|` | caught (proofs on) |
| P8 `ContArgAlg` without continuity | caught (proofs on) |

A first run listed P8 as an expected survivor. It was caught, through `contArg_of_contLog`'s proof, so the stale
listing was removed and the run repeated (exit 0). The statement mutations of AC4-RF and AC4-RM run at the build,
when their proofs exist.

**Frozen:** `DraftAC4b.lean` sha256 `13c5735753daf22d3b88975fde370c4a1cf24d713347b086d6592f371bdc8c7f`. It type-checks against `main` (merge of `3d273b3d0`): no errors; the only
`sorry`s are in AC4-RF and AC4-RM. The pins, `contArg_of_contLog` and AC4-RA are proved.

### 17.6 Part 2 signed off (the lead, 2026-12-19), verbatim

```
Signed off: AC-4 part 2 as frozen (sha256 13c57357…, ADR 0068 §17.5,
ba9ead1c2): D-CA, D-RA, D-RJ and AC4-RF, AC4-RA, AC4-RM. Build and
gate it. P3 after C7a.
```

### 17.7 Part 2: build log (2026-12-19; branch `adr68-ac4`)

**What was built:** `Risch/Analytic/Coverage4b.lean` (189 lines; imported from `Risch.lean`).
- It holds D-CA, D-RA and D-RJ, the pins, and AC4-RF, AC4-RA and AC4-RM, verbatim from the frozen draft (sha256
  `13c57357…`).
- Everything is proved: no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`.
- **AC4-RF's proof:**
  - `F = Re Fc`, where `Fc` is AC-2a-P-S's complex antiderivative (taken through part 1's `ac4Gaps_gap`); its
    derivative comes from `Complex.reCLM`.
  - The integrand is real by conjugate symmetry: rational coefficients, `polyFn_real`, and a real `Y`.
  - For a continuous argument `θ`, the logarithms `ℓ = log|u| + iθ` are continuous on `gap \ Z`, because `u` is
    analytic and nonzero off `exclAlg`.
  - `realAlgFn_eq_re` makes `F − realAlgFn` the real part of `Fc − algAntiFn ℓ`, and `re_mem_realJumpLattice` maps
    the jumps.
- **AC4-RM:** `real_branch_exists` (part 1) gives the real branch, and the three runs' soundness gives the answer
  hypothesis.

**Tests** (`Test/Adr68.lean`, "Part 2"):
- the draft's sanity checks;
- path tests:
  - `path_C5_real`: M4 on `C5`'s gap `ℝ` through the real root `y = 1`, giving a real branch, a real integrand and a
    real antiderivative on all of `ℝ`;
  - `path_cub_real`: `integrateMC0` on `y³ = x + 1`, through real roots at the samples;
- the answers enter as `#guard`-pinned hypotheses (stand-ins, as in part 1);
- no errors. All 61 `#print axioms` lines are standard, including the 6 new theorems and the 2 path tests.

**Statement check** (rows only, reported):
- `Adr68CheckAC4` gains pins of D-CA, D-RA and D-RJ, and copies of AC4-RF, AC4-RA and AC4-RM.
- The script gains:
  - 8 PERTURB rows: 3 body pins, and 4 false statements (AC4-RF without the real branch, AC4-RF with `F′ = 2·Re g`,
    AC4-RA for `Z = ∅`, AC4-RM through a complex root);
  - one binder change (AC4-RF with `Y` explicit);
  - 2 path pins;
  - one path control.
- The printed path-control count goes from 7 to 8, the only change that is not a row.
- Result: "2 positive, 74 negative controls; path-test statement check passed (56 statements and #guards), 8
  negative controls" (`stmt2.out`).

**Mutation at the build** (`mutants-b-build.json`, re-targeted to `Coverage4b.lean` with `Test/Adr68.lean`;
`mut-b-build.out`), **exit 0**: **11 caught** with proofs on.
- P1–P8 are the frozen table's definition mutants.
- Statement mutations:
  - P9 AC4-RF without the real branch;
  - P10 AC4-RF with `F′ = 2·Re g`;
  - P11 AC4-RM through a complex root.
- One mutant was dropped before the run: a swap of a proof step, which tests nothing about a statement.

**Size:** library 189; tests 47; statement check 45 and script rows 30; lemma map 1 row (RISCH-0068-14). Part 2
totals about 312, under its estimate of 430–800. **AC-4 so far: about 1,441** of the stop at 3,100. What remains is P3,
after C7a.

### 17.8 Part 2 merged

Merge `8822b8d` (record `8822b8dd`, 2026-12-19; 25 m 34 s, not busy). AC-4 stands at about 1,441 lines of its stop at
3,100. P3 (the read-back to the user's `y` through C7a's forms) waits for C7a's merge and its lemmas (a)–(c)
(`~/scratch/c7a/HANDOVER.md` §7).

### 17.9 P3: frozen draft (2026-12-19), proofs complete, for sign-off

**The lead (2026-12-19), verbatim:**

```
C7a milestone A is on main (f2f801e5c), with the §29.8 lemmas
(checkSrc3_quot, b1–b3, monicModel_spec, toXY_g0_root, rOfXY_value).
P3 can start: re-check your drafted statements against main, then
proofs, tests, items 7/8, and send the frozen draft.
```

**Re-check against main.** The statements drafted against the `c7a` branch type-check unchanged against `main` (merge of
`27a5f81e9`, which contains `f2f801e5c`). They are now proved, with no change to their text (checked by `diff` against
the earlier draft `notes/research/analytic-model/adr68/ac4/p3/DraftP3.lean`, which this section supersedes).

**What was built** (branch `adr68-ac4`, not merged):
- `Risch/Analytic/Coverage4c.lean` (709 lines; imported from `Risch.lean`): the definitions, the three statements and
  their proofs;
- `Test/Adr68P3.lean` (about 170 lines; 55 s): path tests and sanity tests.

**Definitions (for sign-off).**
- **D-P3a `aAt p t`:** `a = p.a` at a real point, `P(t)/Q(t)` from `a`'s reduced numerator and denominator.
- **D-P3q `qAt p t`:** `Q(t)`.
- **D-P3f `evalXY F t c`:** `Σ Fᵢ(t)·cⁱ`, a list of polynomials in `x` read at `(t, c)`.
- **D-P3r `realExpLog`:** the exp/log structure on `ℝ` for the zero derivation: `A = ℝ`, `P = (0, ∞)`, `E = exp`,
  `Lg = log`. It is a `def` typed `@ExpLog ℝ _ ⟨0⟩`; the zero derivation enters only as a local instance inside proofs
  (`let _ : Differential ℝ := ⟨0⟩`), never as a global `instance` (CLAUDE.md, "any `instance` of `Differential`").
  It exists so that C7a's `toXY_g0_root` can be applied at a real point: there it names the user's `y` as
  `exp((1/n)·log A(t))`, and `e.eval realExpLog t = realValAt t e` (`eval_realExpLog`).

**Statements (for sign-off).**
- **P3-3 `real_reading_form3` (form 3, `integral`):** `toXY e = some p`, `inpOf3 p = some inp`, `checkSrc3`, `runC7a
  inp = integral a`, a computed gap `g` with `a > 0` at its sample. Then:
  - `a > 0` on the whole gap;
  - a branch `Y` continued along the gap with `Y(t) = Q(t)·a(t)^(1/n)` (the user's principal root, scaled by `Q`);
  - a real `F` with `F′ = Re gFn` on the whole gap;
  - at every point of the gap where `e` is defined (F1's `DefinedAt`), `Re gFn(t) = realValAt t e`;
  - for every continuous argument `θ`, `F − realAlgFn` has jumps in `realJumpLattice` (AC4-RF's reading).
- **P3-3N `notElementary_form3`:** the same hypotheses with `notElementary`: the same `Y` and the same value
  identification, and no function elementary on the gap is an antiderivative of `gFn inp Y`.
- **P3-12 `real_reading_form12` (forms 1–2):** `rOfXY F r = some (rNum, rDen)`, `monicModel F rNum rDen = some (inp,
  a_F)`, `runC7a inp = integral a`, a computed gap where `a_F ≠ 0`, and a real root `c` of `F(sample, ·)`. Then:
  - a continuous real branch `y` of `F` on the gap with `y(sample) = c`;
  - `Y = a_F·y` is a branch of `inp`'s curve continued along the gap;
  - a real `F` with `F′ = Re gFn`;
  - wherever `r` is defined at `(t, y(t))` (`XYDef`), `Re gFn(t) = r(t, y(t))`, **including the zeros of `rDen`** (by
    continuity: both sides are continuous at such a point and agree near it);
  - AC4-RF's jumps.

**How the proofs go.**
- Form 3, the branch: separability of `wⁿ − T` on the gap forces `T ≠ 0` there (`not_separable_X_pow`), so `P, Q ≠ 0`
  (`form3_nonzero`, `T = P·Q^(n−1)` by C7a's b1); `a` is continuous and nonzero on the preconnected gap, positive at
  the sample, so positive throughout. `Q·a^(1/n)` is a continuous real root of `wⁿ = T` (C7a's b3), and AC4-RX's real
  branch through it at the sample equals it on the gap (`rootOn_unique`): `form3_branch`.
- Form 3, the value: at a point where `e` is defined, `toXY_g0_root` with `realExpLog` gives `y = exp((1/n)·log A(t))`
  with `src.f(t, y) = realValAt t e` and the source defined there; `toLvl0_real` and `ratEval_of_eq_div` give
  `A(t) = a(t)` (through any representation `p/q` with `q(t) ≠ 0`, and the reduced one by cross-multiplication), so
  `y = a(t)^(1/n)` and `Q(t)·y = Y(t)`. `fracGC_real` (C7a's `fracGC_eval_def` at a real point, through the lifts of
  `fracGC`'s lists to `ℚ[x]`) gives `src.f(t, y) = Np(Y)/Mp(Y)` with `Mp(Y) ≠ 0`; C7a's `checkSrc3_quot` at the root
  `Y(t)` gives `num(Y)·Mp(Y) = den(t)·Np(Y)`: `form3_value`.
- Forms 1–2: C7a's `monicModel_spec` (2) turns the real branch of `F̃` through `a_F(s)·c` into `y = Re Y/a_F`, and (3)–(4)
  with `rOfXY_value` give the value where `rDen(t) ≠ 0` (`form12_point`); at a zero of `rDen`, `xy_cont` (continuity of
  `r(x, y(x))` and of its definedness at a defined point) and `poly_eventually_ne` give the limit.
- The integral and jump clauses are AC4-RF's (`real_interval_gap`), with `runC7a_sound`; P3-3N is AC4-N's.

**Rule 9c.** The only witness is part 1's separability witness `w`, checked by `checkSep` inside `ac4Gaps`. Everything
else is computed: `p` from `e` (`toXY`), `inp` by `inpOf3` (untrusted body, checked by `checkSrc3`), `(rNum, rDen)` by
`rOfXY` (checked by `checkR`), `(inp, a_F)` by `monicModel` (checked inside it). `c` is quantified (every real root);
`Y`, `y`, `F` are provided by the statements.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| F1 | `a` changes sign inside the gap, so `a^(1/n)` is not the user's reading on all of it | `form3_branch`, `form3_nonzero` |
| F2 | `P` or `Q` vanishes inside the gap | `form3_nonzero`, `not_separable_X_pow` |
| F3 | the branch through the sample is another `n`-th root (a root of unity times `Q·a^(1/n)`) | `form3_branch` |
| F4 | `Q < 0` on the gap, so `Q·a^(1/n)` is negative (the statement must use `Q`, not its absolute value) | `form3_branch` |
| F5 | the radicand's value differs from `a(t)` at a removable singularity where `e` is defined | `toLvl0_real`, `ratEval_of_eq_div`, `aAt_eq` |
| F6 | the user's root is not the principal one (another branch of `log`) | `form3_value`, `eval_realExpLog`, `defined_realExpLog` |
| F7 | `fracGC`'s denominator `Mp` vanishes at a point where the source is defined | `fracGC_real` |
| F8 | `num/den = Np/Mp` holds only on the curve, not at the point read | `form3_value` |
| F9 | the zero derivation on `ℝ` leaks as a global instance | `eval_realExpLog`, `defined_realExpLog` (on the definition realExpLog, a local instance only) |
| F10 | the gap has `p < 0` (outside form 3, the lead's decision §17.1 (1)) | `real_reading_form3`, `notElementary_form3` |
| F11 | `a_F` vanishes inside the gap, so `y = Y/a_F` is undefined | `real_reading_form12` |
| F12 | `rDen` vanishes at a point where `r` is defined | `real_reading_form12`, `xy_cont`, `poly_eventually_ne` |
| F13 | no real root of `F(sample, ·)`: no real reading on the gap (the tool says so) | `real_reading_form12` |
| F14 | `y` is not a root of `F` along the gap, or not continuous | `real_reading_form12`, `form12_point` |
| F15 | no realization: no real branch through the sample (non-vacuity, item 10) | `form3_branch`, `real_reading_form12` |

**Checklist.**
- **Item 2, degenerate settings:**
  - a gap with `p < 0` (`e13`'s third gap, `a(3) = −26`): P3-3's hypothesis fails, as it should (F10);
  - a gap with no real `y` (`x·y² = 1` on `(−∞, 0)`): P3-12's `hc` cannot be met (F13);
  - `a_F = 1` (monic): `haF` is discharged (`path_cub`);
  - `rDen(t) = 0` at a defined point: covered by continuity (F12);
  - `Q` negative: `Y = Q·a^(1/n)` is still the branch (F4).
- **Item 3, honest inputs, and item 5, path coverage:** each example flows through every stage, pinned by `#guard`:
  `e13` (`integral`), `1/√(x³ − x)` (`notElementary`), `x·y` on `y³ = x + 1` (monic), `y/x` on `x·y² = 1`
  (non-monic, `0` a root of `E`). The path theorems `path_e13`, `path_eE1`, `path_cub`, `path_nm` instantiate P3-3,
  P3-3N and P3-12 on them.
- **Item 10, non-vacuity:** the hypotheses are met: `e13`'s gaps at `−3` and `0` have `a > 0` (`#guard`), and the real
  branch exists (`form3_branch`, from AC4-RX).
- **Rule 14:** the statement-check rows (`Test/Adr68Statements.lean`, `scripts/test_adr68_statements.py`) are added at the
  build after sign-off, as for parts 1 and 2.

**Size:** library 709, tests about 170: about 880. AC-4 then stands at about 2,320 of its stop at 3,100.

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "17.9 P3: frozen draft"
--draft Risch/Analytic/Coverage4c.lean`: "failure-site check passed (15 rows, draft Risch/Analytic/Coverage4c.lean)",
exit 0.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/p3/mutants-p3.json --root . --strict-listings` (`mut-p3.out`), **exit 0**.
The draft is the library file (rule 10) with `Test/Adr68P3.lean`; both BASEs are clean (helpers `sorry`'d: 0 errors;
proofs on: 0 errors). The definitions are noncomputable, so there are no `#guard` mutants; all 17 run with proofs on
(rule 8) and are statement or definition mutations, each making its statement false:

| mutant | result |
|---|---|
| P1 aAt with numerator and denominator swapped | caught (proofs on) |
| P2 qAt the numerator | caught (proofs on) |
| P3 evalXY with y^(i+1) | caught (proofs on) |
| P4 realExpLog with log/2 | caught (proofs on) |
| P5 P3-3 without a > 0 at the sample | caught (proofs on) |
| P6 P3-3 branch a^(1/n) without Q | caught (proofs on) |
| P7 P3-3 F' = 2·Re g | caught (proofs on) |
| P8 P3-3 value 2·realValAt | caught (proofs on) |
| P9 P3-3 value without DefinedAt | caught (proofs on) |
| P10 P3-3 jumps in the zero lattice | caught (proofs on) |
| P11 P3-3N without the negation | caught (proofs on) |
| P12 P3-12 without a_F ≠ 0 | caught (proofs on) |
| P13 P3-12 y(sample) = c + 1 | caught (proofs on) |
| P14 P3-12 Y = y (no a_F) | caught (proofs on) |
| P15 P3-12 value without XYDef | caught (proofs on) |
| P16 P3-12 value 2·r | caught (proofs on) |
| P17 P3-12 F(t, y) = 0 dropped to y = 0 | caught (proofs on) |

**Frozen:** `Risch/Analytic/Coverage4c.lean` sha256 `6ab081280b26d85dec926564dd000194b0211c98a2fb61098a8d74106b41fa69` (branch `adr68-ac4`), proofs complete, axioms `propext`,
`Classical.choice`, `Quot.sound` only.

### 17.10 P3 signed off (the lead, 2026-12-19), verbatim

```
Signed off: AC-4 P3 as frozen (Risch/Analytic/Coverage4c.lean, sha256
6ab08128…fa69, ADR 0068 §17.9): D-P3a/q/f/r and P3-3, P3-3N, P3-12. The
local zero-derivation instance is accepted (proof-local, precedent
g0kReal_of); record that in §17.9. Add the statement-check and
lemma-map rows and gate it. When it's on main, tell me, so the front-end
session can add the per-gap reading lines. Report the slow T0 input when
the random test finishes.
```

**The local zero-derivation instance (recorded as asked):** `realExpLog`'s zero derivation on `ℝ` is accepted by the
lead as proof-local, with `g0kReal_of` (ADR 0069 §31, `let _ : Differential ℂ := ⟨0⟩`) as the precedent. It is never a
global `instance`; §17.9's D-P3r and failure site F9 describe it.

### 17.11 P3: build log (2026-12-19; branch `adr68-ac4`)

- **Code:** `Risch/Analytic/Coverage4c.lean` exactly as frozen (sha256 `6ab08128…fa69`, unchanged since §17.9).
- **Statement check (rule 14):** `Test/Adr68Statements.lean` gains the namespace `Adr68CheckAC4P3`: body pins of D-P3a
  `aAt`, D-P3q `qAt`, D-P3f `evalXY` and D-P3r `realExpLog` (its `A`, `P`, `E`, `Lg`), and copies of P3-3, P3-3N and
  P3-12, each with `type_of%` equality and `#same_binders`. `scripts/test_adr68_statements.py` gains 13 rows in its
  established pattern (logic unchanged; reported): the four pins perturbed; P3-3 without `a > 0` at the sample, with
  the branch `a^(1/n)`, with the value `2·realValAt`, and with `g` explicit; P3-3N without the negation; P3-12 without
  `a_F ≠ 0`, with `y(sample) = c + 1`, with `Y = y`, and with `c` explicit. It also gains the P3 path tests of
  `Test/Adr68P3.lean` (4 theorems, 4 `#guard`s) in its path list. Both already run in `ci.yml` and `fullsuite.sh`.
- **Lemma map:** row `RISCH-0068-15`.
- **Checks run on the branch:**
  - `scripts/heavy_run.sh --light python3 scripts/test_adr68_statements.py`: "Adr68Statements negative control passed (2
    positive, 87 negative controls; path-test statement check passed (64 statements and #guards), 8 negative
    controls)", exit 0 (74 → 87 negative controls, 56 → 64 path entries);
  - `python3 scripts/check_lemma_map.py` (full, after `lake build Risch`): "lemma-map check passed (522 proved rows, 24
    superseded rows, 22 headlines checked, 1676 signed-off statements checked (2 exempt), 0 warnings, 4 external names
    checked)";
  - `Test/Adr68P3.lean`: compiles, 55 s; every `#print axioms` is `propext`, `Classical.choice`, `Quot.sound`.

### 17.12 P3-12N: frozen draft (2026-12-20), proofs complete, for sign-off

**The lead (2026-12-20), verbatim:**

```
Meanwhile: the front-end session
reports typed curves (forms 1–2) answered notElementary get no interval
lines, because P3 has no theorem for that case. Draft P3-12N, the
notElementary counterpart of real_reading_form12 (along each real
branch on a gap, no function elementary on the gap is an antiderivative),
frozen with items 7/8, for sign-off.
```

**What was built** (branch `adr68-ac4-p3n`, not merged):
- `Risch/Analytic/Coverage4c.lean` (739, was 709 lines): one new lemma, one new statement, and P3-12's proof split
  in two. **P3-12's statement text is unchanged** (signed off §17.10); only its proof moved, into `form12_branch`.
- `Test/Adr68P3.lean` (+50 lines): two path tests and four `#guard`s.

**Statement (for sign-off).**
- **P3-12N `notElementary_form12` (forms 1–2, `notElementary`):** P3-12's hypotheses with `runC7a inp =
  notElementary` in place of `integral a`: `rOfXY F r = some (rNum, rDen)`, `monicModel F rNum rDen = some (inp, a_F)`,
  a computed gap where `a_F ≠ 0`, and a real root `c` of `F(sample, ·)`. Then P3-12's first four conclusions:
  - a continuous real branch `y` of `F` on the gap with `y(sample) = c` and `F(t, y(t)) = 0`;
  - `Y = a_F·y` is a branch of `inp`'s curve continued along the gap;
  - wherever `r` is defined at `(t, y(t))` (`XYDef`), `Re gFn(t) = r(t, y(t))`, including the zeros of `rDen`;
  - and, in place of P3-12's antiderivative and jumps, P3-3N's conclusion: **no `Fn : ℂ → ℂ` elementary on the gap
    (`ElementaryOn`) has `Fn′ = gFn inp Y` near every point of the gap.**

```lean
theorem notElementary_form12 {F rNum : List PQ} {rDen : PQ} {r : XYExpr} (hr : rOfXY F r = some (rNum, rDen))
    {inp : AlgInput} {aF : PQ} (hm : monicModel F rNum rDen = some (inp, aF)) (ha : runC7a inp = .notElementary)
    {w : SepWit} {E : PQ} {gs : List Gap} (hw : ac4Gaps inp w = some (E, gs)) {g : Gap} (hg : g ∈ gs)
    (haF : ∀ t ∈ g.set E, (toR aF).eval t ≠ 0) {c : ℝ} (hc : evalXY F ((g.sample : ℚ) : ℝ) c = 0) :
    ∃ y : ℝ → ℝ, ContinuousOn y (g.set E) ∧ y ((g.sample : ℚ) : ℝ) = c ∧ (∀ t ∈ g.set E, evalXY F t (y t) = 0) ∧
    ∃ Y : ℂ → ℂ, BranchAlong inp.C (g.set E) Y ∧ (∀ t ∈ g.set E, Y t = (((toR aF).eval t * y t : ℝ) : ℂ)) ∧
      (∀ t ∈ g.set E, XYDef (t : ℝ) (y t) (fun _ => 0) r → (gFn inp Y t).re = r.eval (t : ℝ) (y t) (fun _ => 0)) ∧
      ¬ ∃ Fn : ℂ → ℂ, ElementaryOn (g.set E) Fn ∧
        ∀ t ∈ g.set E, ∀ᶠ z in 𝓝 (t : ℂ), deriv Fn z = gFn inp Y z
```

"Along each real branch": `c` is universally quantified, so the statement holds for the branch through every real root
at the sample. That is every real branch on the gap: the gap is preconnected and the fibre is separable there, so a
real branch is fixed by its value at the sample.

**Helper (proved, not a signed statement):** `form12_branch`: P3-12's branch and value part, which uses no run answer.
Its proof is P3-12's former proof up to the `real_interval_gap` call, unchanged. It also returns `Im Y = 0` on the gap,
which `real_interval_gap` needs. P3-12 is now `form12_branch` plus `real_interval_gap`. P3-12N is `form12_branch`
plus AC4-N's `notElementary_gap`, with `runC7a_sound`, exactly as P3-3N.

**Rule 9c.** As §17.9: the only witness is part 1's separability witness `w` (checked by `checkSep` inside `ac4Gaps`).
`(rNum, rDen)` come from `rOfXY` (checked by `checkR`) and `(inp, a_F)` from `monicModel` (checked inside it). `c` is
quantified. `y`, `Y` are provided by the statement. The negation quantifies over every `Fn`.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| N-F1 | the run answers `notElementary` while some function elementary on the gap is an antiderivative there | `notElementary_form12`, `notElementary_gap`, `runC7a_sound` |
| N-F2 | `a_F` vanishes inside the gap, so `y = Y/a_F` is undefined | `form12_branch`, `notElementary_form12` |
| N-F3 | the branch the claim is about is not `a_F·y` for the user's `y` (another root of the monic model) | `form12_branch`, `form12_point` |
| N-F4 | `rDen` vanishes at a point where `r` is defined, so the integrand is not `r` there | `form12_branch`, `xy_cont`, `poly_eventually_ne` |
| N-F5 | no real root of `F(sample, ·)`: no real reading on the gap (the tool prints no line) | `notElementary_form12` |
| N-F6 | the claim covers one real branch only, not each one through a real root | `notElementary_form12` |
| N-F7 | no realization: no real branch through the sample (non-vacuity, item 10) | `form12_branch`, `real_branch_exists` |
| N-F8 | the split of P3-12's proof changes P3-12's statement | `real_reading_form12`, `form12_branch` |

**Checklist.**
- **Item 2, degenerate settings:**
  - `a_F = 1` (monic): `haF` is discharged (`path_ell`);
  - `a_F = x`, with `0` a root of `E` (non-monic): the gaps avoid `0` (`path_nm3`, `#guard` `E(0) = 0`);
  - a curve where the same `F` gives `integral` for one `r` and `notElementary` for another: `x·y² = x³ + 1` with `1/y`
    (`integral`, `(2/3)·asinh(x^(3/2))`) and with `y/x` (`notElementary`), both pinned by `#guard`. P3-12N's `ha` holds
    only for the second;
  - `rDen(t) = 0` at a defined point: covered by `form12_branch`'s continuity argument (N-F4), as in P3-12.
- **Item 3, honest inputs, and item 5, path coverage:** `1/y` on `y² = x³ − x` (monic, genus 1: `notElementary`, four
  gaps, samples `±5/2`, `±3/8`, each with real `y`) and `1/y` on `x·y² = x⁴ − 1` (non-monic, `Y² = x⁵ − x`:
  `notElementary`, the same samples) flow through `rOfXY`, `monicModel`, `runC7a` and the producer's gaps, pinned by
  `#guard`. The path theorems `path_ell` and `path_nm3` instantiate P3-12N on them: the integrand along the branch is
  `1/y` and no elementary antiderivative exists on the gap.
- **Item 10, non-vacuity:** the hypotheses are met: each example has real roots at its samples (for `y² = x³ − x`,
  `(5/2)³ − 5/2 > 0` and `(−3/8)³ + 3/8 > 0`), and the real branch exists (`form12_branch`, from AC4-RX's
  `real_branch_exists`).
- **Rule 14:** the statement-check rows (`Test/Adr68Statements.lean`: a copy of P3-12N with `type_of%` and
  `#same_binders`; `scripts/test_adr68_statements.py`: perturbations, and the two path tests and four `#guard`s in its
  path list) are added at the build after sign-off, as for §17.11.

**Size:** library +30, tests +50. AC-4 then stands at about 2,400 of its stop at 3,100.

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "17.12 P3-12N: frozen draft"
--draft Risch/Analytic/Coverage4c.lean`: "failure-site check passed (8 rows, draft Risch/Analytic/Coverage4c.lean)", exit 0.

**Tests:** `Test/Adr68P3.lean` compiles (57 s); every `#print axioms`, including P3-12N's and the two new path
tests', is `propext`, `Classical.choice`, `Quot.sound`.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/p3/mutants-p3n.json --root . --strict-listings` (`mut-p3n.out`), **exit
0**. The draft is the library file with `Test/Adr68P3.lean`. All 8 mutants are statement mutations of P3-12N
run with proofs on, each making its statement false:

| mutant | result |
|---|---|
| N1 P3-12N without the negation | caught (proofs on) |
| N2 P3-12N without runC7a = notElementary | caught (proofs on) |
| N3 P3-12N without a_F ≠ 0 | caught (proofs on) |
| N4 P3-12N Y = y (no a_F) | caught (proofs on) |
| N5 P3-12N value 2·r | caught (proofs on) |
| N6 P3-12N y(sample) = c + 1 | caught (proofs on) |
| N7 P3-12N F(t, y) = 0 dropped to y = 0 | caught (proofs on) |
| N8 P3-12N value without XYDef | caught (proofs on) |

Both BASEs are clean (helpers `sorry`'d: 0 errors, 62.1 s; proofs on: 0 errors, 62.8 s). Summary: "8 caught, 0 listed
survivors, 0 unexplained survivors".

**Frozen:** `Risch/Analytic/Coverage4c.lean` sha256 `3709620c2e10cc83b1eb6d6f107e65e85f958f5cded194fe190a59ff5ce4e714` (branch `adr68-ac4-p3n`), proofs complete, axioms
`propext`, `Classical.choice`, `Quot.sound` only.

### 17.13 P3-12N signed off (the lead, 2026-12-20), verbatim; build log

```
Signed off: P3-12N notElementary_form12 as frozen (Coverage4c.lean,
sha256 3709620c…e714, ADR 0068 §17.12), with P3-12's proof refactored
through form12_branch (statement unchanged; confirm via the statement
check). Add the statement-check rows and path entries, gate it, and
tell the front-end session when it's on main so typed curves answered
notElementary get their interval lines.
```

- **Code:** `Risch/Analytic/Coverage4c.lean` exactly as frozen (sha256 `3709620c…e714`); main merged into the branch
  (`f8300f962`, T2-gcd and later; no conflict).
- **P3-12's statement unchanged (confirmed):** `Test/Adr68Statements.lean`'s copy of `real_reading_form12`, unchanged
  since §17.11, still passes its `type_of%` equality and `#same_binders` against the refactored library.
- **Statement check (rule 14):** `Adr68CheckAC4P3` gains a copy of P3-12N with `type_of%` and `#same_binders`.
  `scripts/test_adr68_statements.py` gains 6 rows in its established pattern (logic unchanged; reported): P3-12N
  without the negation, without `runC7a = notElementary`, without `a_F ≠ 0`, with `Y = y`, with the value `2·r`, and
  with `c` explicit. Its path list gains `path_ell`, `path_nm3` and their four `#guard`s. Both already run in `ci.yml`
  and `fullsuite.sh`.
- **Lemma map:** row `RISCH-0068-16`.
- **Checks run on the branch:**
  - `scripts/heavy_run.sh --light python3 scripts/test_adr68_statements.py`: "Adr68Statements negative control passed (2
    positive, 93 negative controls; path-test statement check passed (70 statements and #guards), 8 negative
    controls)", exit 0 (87 → 93, 64 → 70);
  - `python3 scripts/check_lemma_map.py` (full, after `lake build Risch`): "lemma-map check passed (525 proved rows, 24
    superseded rows, 22 headlines checked, 1694 signed-off statements checked (2 exempt), 0 warnings, 4 external names
    checked)";
  - `scripts/ci_local/preflight.sh`: passed.

### 17.14 AC4-MC: interval readings for `integrateMC`, frozen draft (2026-12-20), proofs complete, for sign-off

**The lead (2026-12-20), verbatim:**

```
The class C headline is on main (integrateMC). When convenient, add
AC-4's interval instances for integrateMC (genus ≥ 1 via
integrateMC1), so its answers get the same per-gap readings as the
genus-0 run. Small, via algAnti_along; plan first.
```

```
Plan approved: AC4-MC, AC4-MCN, AC4-MCR in Coverage4d.lean, stop at
300. For the genus ≥ 1 tests, use curves that milestones 3 and 4
refuse (singular plane curves, not superelliptic, not class P), so the
answers really come from integrateMC1; take them from general curves'
C6c-5/C6c-7 probes and #guard that M3 and M4 refuse.
```

**What was built** (branch `adr68-ac4-mc`, not merged):
- `Risch/Analytic/Coverage4d.lean` (72 lines, imported from `Risch.lean`);
- `Test/Adr68MC.lean` (81 lines, 8 s).

The three statements mirror AC4-M and AC4-RM (§17.2, §17.5) with `integrateMC` in place of C7a's three runs. Their
proofs use C6c-7's headline `completeOn_MC`, whose soundness covers all of `integrateMC`'s branches: milestone 3,
milestone 4, `integrateMC0` at genus `0`, and `integrateMC1` at genus `≥ 1`. The helper `integrateMC_holds` states that
soundness in AC-4's form.

**Statements (for sign-off).**
- **AC4-MC `interval_gap_MC`:** from `integrateMC inp = .integral a`, a computed gap, and a root `c` of the fibre at the
  sample: a branch `Y` continued along the gap with `Y(sample) = c`, an `F` with `F′ = gFn inp Y` on the gap, and, for
  every continuous logarithm, `F − algAntiFn` with jumps in `algJumpLattice`. This is AC4-G's `interval_gap`, through
  `algAnti_along`.
- **AC4-MCN `notElementary_gap_MC`:** from `integrateMC inp = .notElementary`, along every branch continued along a
  gap, no function elementary on the gap is an antiderivative. This is AC4-N's `notElementary_gap`.
- **AC4-MCR `real_interval_gap_MC`:** from `integrateMC inp = .integral a` and a real root `c` at the sample: a real
  branch through `c` (`Im Y = 0` on the gap), a real `F` with `F′ = Re gFn` (and `Im gFn = 0`), and, for every
  continuous argument, `F − realAlgFn` with jumps in `realJumpLattice`. This is `real_branch_exists` plus AC4-RF's
  `real_interval_gap`.

**Tests** (C6c-7's probe curve `Cb`: `y³ − y − x² = 0`; genus 1; not milestone 2's class, so not superelliptic; not
K1; not class P):
- `#guard`s show that milestones 3 and 4 refuse both inputs, so `integrateMC`'s answers are `integrateMC1`'s:
  - `y′` (`Ib1`) is answered `integral`;
  - `dx/(3y² − 1)` (`Ib2`, a differential of the first kind) is answered `notElementary`;
  - `genusMC Ib1 = 1`, and `integrateMC0` refuses `Ib1`.
- The producer's gaps have samples `−62/27, 0, 62/27`.
- Path theorems `path_mcr`, `path_mc` and `path_mcn` instantiate the three statements on these inputs.
- **Honest control:** a genus-0 input (`1/(x² + 1)` on `y² = x`) keeps its answer under `integrateMC` and under
  `integrateMC0`.

**Rule 9c.** No new witness. The only witness is part 1's separability witness `w`, checked inside `ac4Gaps`. The run's
answer is the run's own, computed from `inp`. `c`, `Y` and `ℓ` (or `θ`) are quantified.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| MC-F1 | an `integral` answer from `integrateMC1` (genus `≥ 1`) has no per-gap reading | `interval_gap_MC`, `integrateMC_holds` |
| MC-F2 | a `notElementary` answer from `integrateMC1` is read on a gap without its meaning | `notElementary_gap_MC`, `integrateMC_holds` |
| MC-F3 | an answer that `integrateMC` takes from milestone 3 or 4 is not covered (the existing instances name those runs separately) | `integrateMC_holds` |
| MC-F4 | the real reading taken through a complex root | `real_interval_gap_MC` |
| MC-F5 | a refused answer receives a reading | `interval_gap_MC`, `real_interval_gap_MC` |
| MC-F6 | no realization: no real branch through the sample (non-vacuity, item 10) | `real_interval_gap_MC` |

**Checklist.**
- **Item 2, degenerate settings:** a refused input gets no instance (the hypotheses name `integral` or
  `notElementary`). A gap with no real root at the sample has AC4-MCR's hypothesis unmet, while AC4-MC still applies
  through complex roots. `Cb`'s fibre is a real cubic, so every sample has a real root.
- **Items 3 and 5, honest inputs and path coverage:** `Ib1` and `Ib2` flow through `integrateMC` (M3 and M4 refuse,
  `integrateMC1` answers) and the producer's gaps, pinned by `#guard`. The genus-0 control keeps `integrateMC0`'s answer.
- **Item 10, non-vacuity:** the hypotheses are met: `integrateMC Ib1 = integral` (`#guard`), and the gaps and real roots
  at the samples exist.
- **Rule 14:** the statement-check rows (`Test/Adr68Statements.lean`, `scripts/test_adr68_statements.py`) go in at the
  build after sign-off.

**Size:** library 72 and tests 81: 153, against the stop at 300.

`python3 scripts/check_failure_sites.py notes/decisions/0068-analytic-coverage.md --section "17.14 AC4-MC"
--draft Risch/Analytic/Coverage4d.lean`: "failure-site check passed (6 rows, draft Risch/Analytic/Coverage4d.lean)", exit 0.

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/mc/mutants-mc.json --root . --strict-listings` (`mut-mc.out`), **exit
0**. All 6 mutants are statement mutations, run with proofs on:

| mutant | result |
|---|---|
| P1 AC4-MC without integrateMC = integral a | caught (proofs on) |
| P2 AC4-MC with Y(sample) = c + 1 | caught (proofs on) |
| P3 AC4-MCN without the negation | caught (proofs on) |
| P4 AC4-MCN with integral in place of notElementary | caught (proofs on) |
| P5 AC4-MCR with F′ = 2·Re g | caught (proofs on) |
| P6 AC4-MCR jumps in the zero lattice | caught (proofs on) |

Both BASEs are clean (helpers `sorry`'d: 0 errors; proofs on: 0 errors).

**Frozen:** `Risch/Analytic/Coverage4d.lean` sha256 `50ef82d16f6102ed781fd5d390bed627868b4684ccb6380e21f86f582c54a02b` (branch `adr68-ac4-mc`), proofs complete, axioms
`propext`, `Classical.choice`, `Quot.sound` only.

### 17.15 P3-MC: the user's readings for `integrateMC`'s answers, frozen draft (2026-12-21), proofs complete, for sign-off

**The lead (2026-12-21), verbatim:**

```
Order approved: (3) first (draft its statements now; build when main
switches the tool), then (1), then measure (4b) and (2) through the Lean
entry points, building (4b) if substantial and (2) only if the
non-real-coefficient count justifies the trust-base change; (4a) last.
For (4b)'s measurement, count separately how many such inputs the tool
answers at all today, since the integrator's coverage may be the real
limit there. Each stage: frozen draft, items 7/8, stop rule.
```

**What it gives.** P3 (§17.9, §17.12) reads C7a's run `runC7a` back to the user's `y` through C7a's forms. These four
statements do the same for C6c-7's run `integrateMC` (genus `≥ 1` through `integrateMC1`), for use once the tool
switches to it. Hypotheses on the user's input and conclusions are P3's, word for word. Only the run differs, and its
soundness is `integrateMC_holds` (§17.14, from `completeOn_MC`).

**Draft:** `notes/research/analytic-model/adr68/ac4/p3mc/DraftP3MC.lean` (190 lines: 95 for the statements, 95 for the
tests), sha256 `62129b39cad2110c4821f61cc2ef401b9c4c58b60d3d1ac1a1e6588064e81af0`. It type-checks against `main` with no
errors or `sorry`, and its axioms are `propext`, `Classical.choice` and `Quot.sound`. At the build, the statements go in
`Risch/Analytic/Coverage4e.lean`, and the tests go in `Test/Adr68P3MC.lean`.

**Definitions.** None new.

**Statements (for sign-off).** Each one is P3's statement with `runC7a inp` replaced by
`Risch.GC.C6c7.integrateMC inp`:
- **P3-MC3 `real_reading_form3_MC`** (P3-3, form 3, `integral`);
- **P3-MC3N `notElementary_form3_MC`** (P3-3N);
- **P3-MC12 `real_reading_form12_MC`** (P3-12, forms 1–2, `integral`);
- **P3-MC12N `notElementary_form12_MC`** (P3-12N).

**Why the tool switch matters (measured).** On `y³ − y = x²` (§17.14's genus-1 curve `Cb`, given as a form-1 input),
`2x/(3y² − 1)` and `1/(3y² − 1)` are answered `integral` and `notElementary` by `integrateMC`. They are **refused** by
`runC7a`, by milestone 3 and by milestone 4 (`#guard`). So today P3's statements cannot reach these inputs, and
P3-MC's can.

**Tests** (in the draft):
- `#guard`s pin these facts for both inputs: the four runs' answers, `a_F = 1`, and the producer's gap samples
  `−62/27, 0, 62/27`.
- **`path_cb`** (P3-MC12): through every real root at each sample, there is a continuous real `y` with `y³ − y = t²`
  on the gap. The branch is `y`, and there is a real antiderivative `Fn` of `2t/(3y² − 1)` along it, wherever the
  integrand is defined.
- **`path_cbN`** (P3-MC12N): along that branch, no function elementary on the gap is an antiderivative of
  `1/(3y² − 1)`.
- **Form 3:** `integrateMC` and `runC7a` give the same answers on P3's form-3 path inputs. `e13` is answered
  `integral` by both, and `eE1` (`1/√(x³ − x)`) `notElementary` by both (`#eval`, 2026-12-21). So P3-MC3 and P3-MC3N
  reach those inputs exactly as P3's `path_e13` and `path_eE1` do, and they get no separate path test. At the build,
  that agreement becomes a `#guard`.

**Rule 9c.** There is no new witness. The only witness is the separability witness `w`, checked inside `ac4Gaps`. The
answer is the run's own, computed from `inp`, and `inp` is computed from the user's expression by `toXY`/`inpOf3` or
by `rOfXY`/`monicModel`.

**Failure sites (item 7).**

| # | failure site | excluded by |
|---|---|---|
| P3MC-F1 | an `integral` answer from `integrateMC1` (genus `≥ 1`) is read back to the user's `y` without its meaning | `real_reading_form12_MC`, `real_reading_form3_MC` |
| P3MC-F2 | a `notElementary` answer from `integrateMC` is read on a branch that is not the user's `y` | `notElementary_form12_MC`, `notElementary_form3_MC` |
| P3MC-F3 | the integrand along the branch is not the user's expression | `real_reading_form12_MC`, `real_reading_form3_MC`, `path_cb` |
| P3MC-F4 | the branch is not `Q·a^(1/n)` (form 3) or `a_F·y` (forms 1–2) | `real_reading_form3_MC`, `real_reading_form12_MC` |
| P3MC-F5 | the path test does not reach `integrateMC1` (C7a's run answers instead) | `path_cb`, `path_cbN` |
| P3MC-F6 | no realization: no real `y` through the sample (non-vacuity, item 10) | `path_cb`, `real_reading_form12_MC` |

**Mutation table (item 8).** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ac4/p3mc/mutants-p3mc.json --root . --strict-listings` (`mut-p3mc.out`) exits 0.
There are no definitions, so all 6 mutants are statement mutations, run with proofs on. Each one is false:

| mutant | why it is false | result |
|---|---|---|
| Q1 P3-MC3: branch without the factor `Q(t)` | wrong wherever `Q(t) ≠ 1` | caught (proofs on) |
| Q2 P3-MC3: branch `a^(2/n)` | not a root of the curve | caught (proofs on) |
| Q3 P3-MC3N without `a > 0` at the sample | the real `n`-th root then names no branch (form 3 covers `p > 0` only, §17.1 (1)) | caught (proofs on) |
| Q4 P3-MC12 without `c` a root at the sample | `y(sample) = c` with `F(sample, y) = 0` is then impossible | caught (proofs on) |
| Q5 P3-MC12N: an elementary antiderivative exists | contradicts the statement itself, on `path_cbN`'s input | caught (proofs on) |
| Q6 `path_cb` with integrand `t/(3y² − 1)` | half the true integrand, wrong at `t ≠ 0` | caught (proofs on) |

Both BASEs are clean (helpers `sorry`'d: 0 errors; proofs on: 0 errors).

**Checklist.**
- **Item 2, degenerate settings:** a refused answer gets no instance. A gap with no real root at the sample leaves
  `hc` unmet. `a_F` vanishing on the gap is excluded by `haF`, as in P3-12. For form 3, `a ≤ 0` at the sample is
  excluded by `hpos`.
- **Items 3 and 5, honest inputs and path coverage:** both inputs flow through `rOfXY`, `monicModel`, `integrateMC`
  (where `integrateMC1` answers) and the producer's gaps, pinned by `#guard`.
- **Item 10, non-vacuity:** `integrateMC = integral` on `path_cb`'s input (`#guard`). The fibre is a real cubic, so
  every sample has a real root.
- **Rule 14:** the statement-check rows (`Test/Adr68Statements.lean`, `scripts/test_adr68_statements.py`) go in at the
  build, after sign-off.

**Size and stop rule:** 190 lines in the draft. The estimate was 150–350, and the proposed stop is 400 lines,
statement-check rows included.

**When to build:** when main announces that the tool calls `integrateMC` (the lead's order).

**Superseded, not built (the lead, 2026-12-21, option A).** The four P3-MC statements signed off in §17.16
(`real_reading_form3_MC`, `notElementary_form3_MC`, `real_reading_form12_MC`, `notElementary_form12_MC`) are
superseded and are not built. Why: the build-time check (§17.16) found that the tool calls `runC7a`
(`Tool/C7a.lean`), not `integrateMC`, and since C7a's switch (merge 248385607, ADR 0065 §29.15) `runC7a` is
`integrateMC` by definition (`runC7a_eq_integrateMC`, `Risch/C7a/Run.lean`, proved by `unfold` and `rfl`). So P3's
signed statements on `runC7a` (`real_reading_form3`, `notElementary_form3`, `real_reading_form12`,
`notElementary_form12`, §17.10 and §17.12) already read every answer the tool gives, `integrateMC1`'s genus ≥ 1
answers included. No statement is added; lemma-map row RISCH-0068-18 (held for P3-MC) is released unused.

The lead's decision, verbatim:

```
Option A: no new statements. Add path tests showing P3's existing
runC7a statements (real_reading_form3/12, notElementary_form3/12) apply
to the genus-1 inputs rI and rN, using runC7a_eq_integrateMC where
needed, plus the e13 / 1/√(x³−x) agreement #guard. Record in ADR 0068
§17.15 that the signed P3-MC statements are superseded and not built
(why: the tool calls runC7a, which equals integrateMC by definition since
248385607), and the rule-14 entry for rI/rN going from refused to answered.
Release lemma-map row 18 or reuse it for the path tests, your choice.
Then the (4b)/(2) measurements.
```

Instead, `Test/Adr68P3MC.lean` adds:
- `path_cb_runC7a`: P3-12 (`real_reading_form12`) on `2x/(3y² − 1)` over the genus-1 curve `y³ − y = x²`, from
  `runC7a`'s `integral` answer;
- `path_cbN_runC7a`: P3-12N (`notElementary_form12`) on `1/(3y² − 1)` over the same curve, from `runC7a`'s
  `notElementary` answer;
- `#guard`s pinning both answers (milestones 3 and 4 still refuse both, so they are `integrateMC1`'s), and the
  agreement of `runC7a` with `integrateMC` on P3's form-3 entries: `e13` (`integral`, `integral`) and `1/√(x³ − x)`
  (`notElementary`, `notElementary`).

**Rule 14, changed expectations.** In P3-MC's draft tests (`DraftP3MC.lean`, §17.15) `runC7a` refused both genus-1
inputs. On main it answers them:

| input | old `runC7a` answer | new `runC7a` answer | why |
|---|---|---|---|
| `2x/(3y² − 1)` on `y³ − y = x²` (`rI`) | `refused` | `integral` | C7a's switch: `runC7a`'s last step is `integrateMCc` (248385607) |
| `1/(3y² − 1)` on `y³ − y = x²` (`rN`) | `refused` | `notElementary` | the same |

Neither is a flip between `integral` and `notElementary`; `integrateMC`'s answers are unchanged.

### 17.16 P3-MC signed off (the lead, 2026-12-21), verbatim

```
Signed off: P3-MC's four statements as frozen in ADR 0068 §17.15
(adr68-p3mc, 581c6661e), stop at 400 lines. Build after main/[FRONT]
switches the tool to integrateMC (c7a-mc). At build time, confirm the
statements name the function the tool actually calls, and add the e13 /
1/√(x³−x) agreement #guard. The merged-radical readings for C7b come
later, after you and GC agree the sign lemma. Go ahead with drafting
step (1).
```

### 17.17 EP (step (1)): continuity at the computed intervals' endpoints, frozen draft (2026-12-21), for sign-off

**The lead (2026-12-21), verbatim:**

```
Step (1) design approved, without EP-D for the first cut (1,500–2,750
lines, stop at 3,200). checkEnd is a new checker: freeze its statement
and soundness for sign-off before building. EP-F is worth upstreaming
later. I've forwarded the p > 0 point to GC; with today's readings, SR
(ζ = sign q) is the case that matters. Main is adding ∛ as the real cube
root; if it comes with a real odd-root reading, the odd case applies then.
```

**What it gives.** Take a finite endpoint `a` of one of AC-4's computed gaps where the integrand's singularity is
integrable, certified by `checkEnd`. Every antiderivative on the gap then has a one-sided limit at `a`, and every
definite integral from `a` is the difference: `∫_a^t f = F(t) − lim_{a⁺} F`. Example: `∫_{−1}^{1} dx/√(1 − x²)`,
taken from any reading's antiderivative.

**Draft:** `notes/research/analytic-model/adr68/ep/DraftEP.lean` (364 lines), sha256
`a3e52cbdb37c544bb7c1dfd5fb161b7a943000913aa8f6b04f13e068e5a0e49d`.
- It type-checks against `main`.
- The definitions are computable and the 19 `#guard`s pass.
- The statements' proofs are `sorry` (the build's).
- At the build, the definitions and statements go in `Risch/Analytic/Endpoint.lean`, and the tests go in
  `Test/Adr68EP.lean`.

**Definitions (for sign-off; trust base, certificate language):**
- **D-EC1 `EndCert`** (witnesses only):
  - `G = (c₀, …, cₙ)`: an annihilating polynomial of the integrand, `G(x, Z) = Σ cₖ Zᵏ`;
  - `H`: the identity's quotient;
  - `s` and `sE`: `E = s·sE`, with Bézout `su·s + sv·s′ = 1`, so `s` has simple roots;
  - `d`, `q`, `qu`, `qv`: `cₙ = s^d·q`, with `qu·s + qv·q = 1`, so `q(a) ≠ 0`;
  - `jₖ`, `qsₖ`: `cₖ = s^(jₖ)·qsₖ`.
- **D-EC2 `checkEnd inp E c w`** accepts when all of the following hold:
  - `n ≥ 1` and `cₙ ≠ 0`;
  - the identity `Σₖ cₖ·den^(n−k)·num(y)ᵏ − H·curve = 0` in `ℚ[x][y]`, computed by `endLhs` from the input and `G`;
  - `E = s·sE`;
  - the Bézout identity for `s` and `s′`;
  - `s` has a root in the cell: `s(r) = 0` at a point cell, or `s(l)·s(u) < 0` on an open cell (`rootInCell`);
  - `cₙ = s^d·q`, and the Bézout identity for `s` and `q`;
  - the lists have length `n`, and `cₖ = s^(jₖ)·qsₖ` for each `k < n`;
  - the **exponent test** `d < jₖ + (n − k)` for every `k < n` with `cₖ ≠ 0`. This is an integer comparison, so no
    rationals are needed. It is equivalent to `α = maxₖ (d − jₖ)/(n − k) < 1`.
- **Helpers:** `bPow`, `endLhs` and `rootInCell`. They are computed from the input; nothing in them is supplied.

**Statements (for sign-off):**
- **EP-G `limit_left_of_integrable` and EP-G′ `limit_right_of_integrable`:**
  - **Hypotheses:** `F′ = f` on `(a, b)`, and `f` is interval-integrable on every `[a, c]` (EP-G′: every `[c, b]`).
  - **Conclusion:** `F` has a one-sided limit `L`, and `∫_a^c f = F c − L` (EP-G′: `∫_c^b f = L − F c`).
  - Values lie in any complete normed space over ℝ.
- **EP-F `fujiwara`:** `cₙ ≠ 0`, `‖cₖ/cₙ‖ ≤ M^(n−k)` for `k < n`, and `Σ cₖ zᵏ = 0` imply `‖z‖ ≤ 2M`. To be
  upstreamed later (the lead).
- **EP-B `integrable_left_of_bound` and EP-B′ `integrable_right_of_bound`:** `f` is continuous on `(a, b)`, and
  `‖f t‖ ≤ K·(t − a)^(−α)` within `δ` of the endpoint, with `α < 1`. Then `f` is interval-integrable up to the
  endpoint.
- **EP-W `checkEnd_bound` (`checkEnd`'s soundness):**
  - **Hypotheses:** `ac4Gaps inp w = some (E, gs)`, a gap `g ∈ gs` with end cell `c` (`g.lo = some c ∨ g.hi = some c`),
    and `checkEnd inp E c cert = true`.
  - **Conclusion:** there are `δ > 0`, `K` and `α < 1` such that, for **any** `Y` and any `t` in the gap within `δ`
    of `a = cellRoot E c` where `Y t` is a root of the fibre, `‖gFn inp Y t‖ ≤ K·|t − a|^(−α)`.
  - The bound holds at every root pointwise, so no branch is needed.
- **EP-A `endpoint_left_MC` and EP-A′ `endpoint_right_MC`:** AC4-MCR's statement (`integrateMC`'s `integral` answer
  and a real root at the sample) plus `checkEnd` at the gap's end cell. The conclusion is AC4-MCR's real branch and
  real antiderivative `F`, plus a limit `L` of `F` at the endpoint and the definite integral of `Re gFn` from it.
- **EP-U3 `endpoint_left_form3` and EP-U3′ `endpoint_right_form3`** (the user's integrand):
  - **Hypotheses:** a form-3 input (`toXY`, `inpOf3`, `checkSrc3`, `a > 0` at the sample, as P3-3), the user's
    expression defined on the whole gap, `checkEnd` at the end cell, and **any** `F` with `F′ = realValAt · e` on the
    gap.
  - **Conclusion:** `F` has a one-sided limit `L` at the endpoint, and `∫ realValAt · e` from the endpoint is the
    difference.
  - **Why it takes any `F`:** this one statement serves every route's reading. That includes the routed G0 reading
    (A6e-2's `g0_cross_of_hyps`), which handles `√(1 − x²)`, as well as the class runs' P3 readings.

**How the soundness proof will go (EP-W).**
1. **`a` is a simple root of `s`.** `s` has a root in the cell (IVT, or the point itself). It divides `E`, so that
   root is the cell's unique root of `E`, which is `a`. Then `s(a) = 0`, and the Bézout identity gives `s′(a) ≠ 0`,
   so `|s(t)| ≥ m·|t − a|` near `a`.
2. **The leading coefficient.** `q(a) ≠ 0` by Bézout, so near `a`, `|cₙ(t)| ≥ m′·|t − a|^d`. Each `|cₖ(t)|` is at
   most `M″·|t − a|^(jₖ)`.
3. **`G` annihilates the integrand.** On the gap, `den(t) ≠ 0` because `den ∣ E`. The identity evaluated at a root
   `u` of the fibre gives `G(t, num(u)/den(t)) = 0`.
4. **The bound.** EP-F with `M = K′·|t − a|^(−α)` gives the bound, where `α = max(0, maxₖ (d − jₖ)/(n − k)) < 1`.
EP-A and EP-U3 then follow from EP-W, EP-B and EP-G. For EP-U3, the integrand is identified with `Re gFn` along
`form3_branch`'s branch by `form3_value`.

**Tests (in the draft; `#guard`)**, on `y² = 1 − x²`, at `x = 1`, using the producer's computed `E` and the cell
`(0, 3)`:
- **Honest inputs, accepted:**
  - `1/√(1 − x²)` (`G = (1 − x²)Z² − 1`, `α = 1/2`). This is the case where the cruder bound through `|Y|` fails.
  - `√(1 − x²)` (`G = Z² − (1 − x²)`, `α < 0`).
- **Honest refusals**, where the integral diverges, each refused by the exponent test alone (`allButExp` holds):
  - `(1 − x²)^(−3/2)` (`d = 3`, `3 < 0 + 2` fails);
  - `1/(x − 1)` (`d = 1`, `1 < 0 + 1` fails).
- **Forgeries (rule 9b):**

  | # | forgery | refused by |
  |---|---|---|
  | F1 | `G` does not annihilate the integrand | the identity |
  | F2 | `s` vanishes at the other endpoint | `rootInCell` |
  | F3 | `(1 − x²)^(−3/2)` with its multiplicity understated (`d = 1`, the rest moved into `q`, which then vanishes at `1`) | the Bézout check for `s`, `q` |
  | F4 | a trailing zero in `G` | `cₙ ≠ 0` |
  | F5 | `G = 0` | `cₙ ≠ 0` |
  | F6 | a wrong `H` | the identity |
  | F7 | `jₖ` overstated | the divisibility check |
  | F8 | `s` not dividing `E` | `E = s·sE` |
  | F9 | `s` with a double root | the Bézout check for `s`, `s′` |
  | F10 | `1/(x − 1)` with the valid non-minimal annihilator `(x − 1)²Z² − 1` and `s = (x − 1)²` at the point cell `1`, which passes the exponent test in units of `s` | only the Bézout check for `s`, `s′`; every other clause is shown to hold |

  F10 was added after the mutation run's first pass, where E7 survived.

**Rule 9c table.**

| input | kind |
|---|---|
| `inp`, `E`, the gap and its cell | problem data, computed (`toXY`/`inpOf3`/`ac4Gaps` from `e`; `E = D·den`; the Sturm cells) |
| `G`, `H`, `s`, `sE`, `su`, `sv`, `d`, `q`, `qu`, `qv`, `j`, `qs` | witnesses, every one checked; EP-W holds for **any** certificate that `checkEnd` accepts |
| `n`, the identity's left side, `α` | computed by `checkEnd` |
| `F` in EP-U3 | quantified (any antiderivative) |

**Item 2, degenerate settings:**
- **An empty `num`** (integrand `0`): `G = Z` is accepted, and the bound is trivial.
- **`G` of degree 0:** refused (`n ≥ 1`).
- **A non-minimal `G`:** allowed. Soundness does not need minimality (F10's `G` is valid). Only `s` must have simple
  roots, so the exponent is measured in true units of `t − a`.
- **A point cell versus an open cell:** both are covered, and F10 is a point cell.
- **Unbounded gaps:** they have no finite endpoint, and the statements require `g.lo = some c` (or `g.hi`).
- **A double root of `E` at `a`** (here `E = −2(1 − x²)²`): allowed. Only `s` must be squarefree.
- **The endpoint is a pole of `den` only:** the identity carries `den^(n−k)`, so `1/(x − 1)` is refused by the
  exponent test, not accepted.
- **Inputs outside the call-site shape:** EP-W is stated for gaps of `ac4Gaps` only (its `E`), as `cellRoot`'s
  meaning needs.

**Items 3 and 5, honest inputs and path coverage:** the honest certificates pass on the producer's own `E` and cells.
The path test through `toXY`/`inpOf3` for `√(1 − x²)` and `1/√(1 − x²)` (EP-U3) comes at the build, with the proofs.
There are no stand-ins.

**Item 7, failure sites:**

| # | failure site | excluded by |
|---|---|---|
| EP-F1 | a certified endpoint where the integrand is not integrable (a forged or wrong certificate) | `checkEnd_bound`, `integrable_left_of_bound` |
| EP-F2 | `G` does not annihilate the integrand at the run's own roots | `checkEnd_bound` |
| EP-F3 | `s`'s root is not the gap's endpoint | `checkEnd_bound` |
| EP-F4 | the exponent is measured in units of a multiple root (`α` understated) | `checkEnd_bound` |
| EP-F5 | `cₙ` vanishes at `a` to a higher order than certified | `checkEnd_bound` |
| EP-F6 | the limit exists but the integral is not its difference | `limit_left_of_integrable`, `limit_right_of_integrable` |
| EP-F7 | the user's integrand differs from the run's integrand on the gap | `endpoint_left_form3`, `endpoint_right_form3` |
| EP-F8 | no realization: the gap has no real branch or no antiderivative (non-vacuity, item 10) | `endpoint_left_MC`, `endpoint_right_MC` |

**Item 8, mutation:** `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ep/mutants-ep.json --root . --strict-listings` (`mut-ep.out`) exits 0, with 8
caught and 1 argued equivalent.

| mutant | result |
|---|---|
| E1 exponent test dropped | caught (2 `#guard`s) |
| E2 exponent test with `≤` (`α = 1` allowed) | caught |
| E3 no Bézout check for `q` | caught (F3) |
| E4 no root of `s` in the cell | caught (F2) |
| E5 identity not checked | caught (F1) |
| E6 leading coefficient may be zero | **equivalent**: `cₙ = s^d·q` with Bézout for `(s, q)` forces `q ≠ 0`, and Bézout for `(s, s′)` with a root in the cell forces `s ≠ 0`, so `cₙ ≠ 0`. The clause is kept for readability. |
| E7 no Bézout check for `s`, `s′` | caught (F10) |
| E8 `s` need not divide `E` | caught (F8) |
| E9 divisibility of `cₖ` unchecked | caught (F7) |

The statement mutants come at the build, with the proofs (proofs on).

**Item 10, non-vacuity:** the honest certificates show that `checkEnd` accepts real inputs. At the build, a path test
instantiates EP-A on AC4-MC's input `Ib1` (`y′` on `y³ − y = x²`, answered `integral` by `integrateMC`) at a gap
endpoint. That endpoint is a branch point, where `y′` grows like `|t − a|^(−1/2)`.

**Rule 14:** at the build, the statement check rows go in `Test/Adr68Statements.lean` and
`scripts/test_adr68_statements.py`. Those cover D-EC1/D-EC2 pinned by `rfl`, and `∀`-copies of EP-W, EP-A and EP-U3.

**Not in this cut** (the lead's decision): EP-D, the limit of the displayed closed form and its value at `a`. Also
not in this cut: towers (no exact integrability test), and gluing two gaps across `a`. The producer (an untrusted
annihilator by resultant, plus the multiplicities) is part of the build.

**Size:** the draft is 364 lines. The build estimate stays at 1,500–2,750 lines, with the stop at 3,200.

### 17.18 EP signed off (the lead, 2026-12-21), verbatim

```
Signed off: EndCert, checkEnd, and EP-G, EP-F, EP-B, EP-W, EP-A,
EP-U3 as frozen in ADR 0068 §17.17 (adr68-ep, 44bd4437c). Build step (1),
stop at 3,200.
At the build, widen the tests beyond x = 1 on y² = 1 − x²:
- a left endpoint (x = −1) and the mirrored statements;
- a cube root: 1/∛x at 0 (α = 1/3), and a G of degree 3 in Z;
- a case where α is exactly 1 through a higher-degree G, which must be
  refused;
- the Ib1 path test at a branch point, as planned.
```

### 17.19 EP: build log (2026-12-21; branch `adr68-ep`)

**Files.** `Risch/Analytic/Endpoint.lean` (778 lines): the frozen draft with every proof filled in. The frozen-line
check finds all 147 non-blank statement lines of §17.17 unchanged and in order; there is no `sorry`.
`Risch/Analytic/EndpointProducer.lean` (129 lines, untrusted): annihilator by maximal minors (checked), its primitive
part, `s` refined by gcds, Bézout witnesses; `checkEnd` re-checks every certificate it produces.
`Test/Adr68EP.lean` (458 lines). Lines added on the branch: 1,566 (with +151 `Test/Adr68Statements.lean`, +47
`scripts/test_adr68_statements.py`, +2 `Risch.lean`, +1 lemma map), against the stop of 3,200 (estimate 1,500–2,750).

**Axioms.** `checkEnd_bound`, `endpoint_left/right_MC`, `endpoint_left/right_form3` and the four path theorems:
`[propext, Classical.choice, Quot.sound]`.

**Tests widened as the sign-off asked (§17.18).**
- *Left endpoint `x = −1`, mirrored:* `certInvL` (`s = x + 1`, `q = 1 − x`, `qu = qv = 1/2`) accepted, and `√(1 − x²)`
  at `−1`; the mirrored refusals `(1 − x²)^(−3/2)` (`cert32L`) and `1/(x + 1)` (`certPoleL`) fail only the exponent
  test (`allButExp`); each endpoint's certificate is refused at the other, and the `+1` Bézout witness at `−1` is
  refused. The mirrored statements EP-A′ and EP-U3′ are instantiated by the path tests below.
- *Cube root:* `1/∛x = y²/x` on `y³ = x` at `0`: `certCb`, `G = x·Z³ − 1` (degree 3 in `Z`), `d = 1`, `j₀ = 0`, so
  `α = 1/3`, accepted. `x^(−4/3)` (`G = x⁴Z³ − 1`, `d = 4`) is refused by the exponent test only. Forgeries: a degree-2
  `G` that does not annihilate, and `d` understated.
- *`α = 1` through a higher-degree `G`, refused:* `(1 + √x)/x` on `y² = x` at `0`: `certOne`,
  `G = x²Z² − 2xZ + (1 − x)` (degree 2 in `Z`), `d = 2`, `j = [0, 1]`; both terms give `α = 1` and the test fails;
  every other clause holds (`allButExp`); `d` understated to 1 is refused.
- *Ib1 at a branch point:* `path_ep_Ib1_left`, `path_ep_Ib1_right` instantiate EP-A, EP-A′ on `Ib1` (`y′` on
  `y³ − y = x²`) at the middle gap's ends, the roots `±(4/27)^(1/4)` of `27x⁴ − 4`. Pinned by `#guard`s:
  `integrateMC Ib1` is `integral`, the gaps' cells, the sign change of `27x⁴ − 4` in the end cell, the producer's
  certificates pass at all four ends, and its `G` has degree 3 in `Z`. As in AC-4/P3, the run's answers enter as
  hypotheses pinned by `#guard`s.
- *EP-U3 path:* `path_ep_inv_left`, `path_ep_inv_right`: `1/√(1 − x²)` through `toXY`, `inpOf3`, `checkSrc3` and the
  producer's gaps; `#guard info3 eInv` pins the three gaps, `a > 0` only at the middle sample, and both ends certified.
- *Producer:* `prodOk` passes on every finite end for `Iinv`, `Isq`, `Icb`, `Ib1`; its certificates fail for `I32`,
  `Icb4`, `Ione`.
- *New forgery F11 (rule 9b):* the root on the cell's boundary (`.ivl 1 3`, `s(1)·s(3) = 0`), refused; it catches the
  new mutant E10.

**Item 8, mutation at the build** (`mutants-ep-build.json`, draft = `Endpoint.lean` + `EndpointProducer.lean`, tests =
`Test/Adr68EP.lean`): `scripts/heavy_run.sh --light python3 scripts/mutate_common.py
notes/research/analytic-model/adr68/ep/mutants-ep-build.json --root . --strict-listings` (`mut-ep-build.out`), exit 0.
Helpers sorried: 9 caught (E1–E5, E7–E10), E6 equivalent (as §17.17). Proofs on: 7/7 caught (P1 EP-B with `α ≤ 1`,
P2 EP-G without integrability, P3 EP-F with `‖z‖ ≤ M`, P4 EP-W with `α < 0`, P5 EP-A with `L − F t`, P6 EP-A′ with
the limit from outside the gap, P7 EP-U3 with the integrand doubled).

**Item 7, failure sites** against the library: `python3 scripts/check_failure_sites.py
notes/decisions/0068-analytic-coverage.md --section "17.17 …" --draft Risch/Analytic/Endpoint.lean`: 8 rows ok.

**Rule 14 / trust base (rows in the established pattern, reported).** `Test/Adr68Statements.lean` section
`Adr68CheckEP`: `EndCert`, `bPow`, `endLhs`, `rootInCell`, `checkEnd` pinned by `rfl`; `∀`-copies of EP-G/G′, EP-F,
EP-B/B′, EP-W, EP-A/A′, EP-U3/U3′ with `#same_binders`. `scripts/test_adr68_statements.py`: 17 perturbation rows and
21 path entries (4 theorems, 17 `#guard`s); logic unchanged. Run: passed (2 positive, 116 negative controls; 98 path
statements and `#guard`s; 8 path controls). The script is already in `ci.yml` and `fullsuite.sh`.

**Lemma map:** RISCH-0068-19 (RISCH-0068-18 is left for P3-MC, signed off earlier, built later).

## 18. The ℚ(i) transcendental path: frozen draft v1 (2026-12-21), for sign-off

**Scope (the lead, 2026-12-21).** The scope is trigonometric functions meeting exp and log, decided by S2b's generic run
over `ℚ(i) = NF (z² + 1)`. GC's probe (ADR 0065 §28.45) showed that `rischK₀E` with `dyn (rootSystemNF Pi)` decides
`∫ eˣ·sin x` and never answers unknown. This item adds the front end and its transfer theorem, the readings, and a spec
for the tool route.
- **Design:** `~/scratch/qi/design.md`, v2.
- **The lead's decisions:**
  - general arguments;
  - the generator rule, with rebasing (d) in the first build and constants (c) a typed refusal;
  - Q3b (`checkT` on towers) last, with its own sign-off and gate;
  - the notElementary text;
  - the continuous-argument fix, with item 16's winding test;
  - the embedding as a parameter, with the conjugate lemma QI-CJ shared with GC (not valid for `ℚ(√2)`: the
    reading must fix the user's root).
- **Draft:** `notes/research/analytic-model/adr68/qi/Draft.lean` (sha256 prefix `fdf6467639fd1f75`); tests in `Tests.lean` beside it.
  It compiles against main at 3b049cc with `sorry` only in proofs (`cvalκ_σC` is proved), and every `#guard` passes.
- **Where this text lives:** ADR 0068 §18 is a proposal. A new ADR number is the alternative, if the lead prefers it.

### 18.1 Definitions and statements (for sign-off)

**Definitions.**
- **QI-D0:** `Pi`, `KI = NF Pi`, `ιI = NF.gen`, `PE = RunParamsE.dyn (rootSystemNF Pi).toRootFinder`.
- **QI-D1 `InQI`:** the fragment of ADR 0072's `DExpr`. It allows x, rationals, + × − ⁻¹, integer powers, exp, log and
  the six trigonometric functions, with arguments in the fragment.
- **QI-D2 `sinQ`, `cosQ`, `lowerQ`:** the lowering to `ExprK K` over any field with ι. It uses T0's `sinK`/`cosK`
  shapes at any argument.
- **QI-D3 `RebaseW`, `combW`, `basW`, `monoW`, `linW`, `rebase`, `idsW`, `packQ`, `idsZero`:** the rebasing witness.
  - The basis is given as **integer combinations of the listed `exp` arguments** (`bₖ = Σⱼ nₖⱼ·aⱼ`), not as arbitrary
    expressions.
  - Each identity `aⱼ − Σ mₖ·bₖ` is a subterm of the built expression, and its value in the built tower must be `0`.
  - Why the basis is restricted (found while drafting): with an arbitrary basis, a producer could add a new exponent
    such as `log(x − 5)`. The tower check passes, but the reading fails at x = 5, so `rebase_germ` was false.
    Restricted to integer combinations, every new subterm is defined wherever the input is. This is the design's own
    rule (§2(d): the basis elements are ℤ-combinations of existing exponents).
- **QI-D4 `QRefuse`, `QResult`:** the result types.
- **QI-D5 `runQ`:** a provenance body. It fixes the expression the run builds: `k = lowerQ ιI e`, or `packQ (pr k) k`
  when the witness passes.
- **QI-D6 `cvalκ`, `cvalP`, `LprinK`, `KHypsκ`:** AC-1's ℚ(i) reading (`cvalL`, `KHypsK`) with the embedding κ as a
  parameter. AC-1's texts are unchanged; `cvalκ_σC : cvalκ σC L = cvalL L` is proved in the draft.
- **QI-D7 `realFormK`, `RealReadOn`:** A6b's real form, with coefficients in `K` read by κ. Every log term takes a
  continuous argument θU (design v2 §3: the principal `Arg` is never used).

**Statements.**
- **QI-KB `kbridgeκ`:** AC-1's A4-K with κ as a parameter.
- **QI-L1 `lowerQ_isSome`, `lowerQ_none`.**
- **QI-L `lowerQ_real`:** for either embedding (κ ι² = −1), at a real point where the input is defined, the principal
  reading is analytic and equals the real integrand near the point.
- **QI-RB `rebase_germ`:** a passing witness does not change the reading. This holds for any witness (rule 9c).
- **QI-CJ `cvalκ_conj`, `realFormK_conj`:** the conjugate embedding gives the conjugate reading, and the same real form.
- **QI-NEg `runQ_notElementary_germ`; QI-NE `runQ_notElementary_on`:** the headline. On any real set J containing a
  point where the input is defined, no function elementary on J is an antiderivative. No embedding appears.
- **QI-I `runQ_integral_germ`:** AC-3b's `CertGerm` with κ as a parameter.
- **QI-RE `runQ_real_on`:** A6b-R's shape with `RealReadOn`.
- **QI-NV `runQ_khyps_exist`, `runQ_real_nonvacuous`:** non-vacuity (checklist item 10).
- **QI-T `runQ_ne_unknown`, `runQ_ne_invalid`, `runQ_ne_buildFailed`.** The last one is a port of ADR 0008 S5's
  `integrateExpr_ne_failed` to `buildK` over `KI`.
- **QI-R `runQ_refused`:** refusals are typed. Each is either outside the fragment exactly when `InQI` fails, or the
  builder's own report on the expression the run built, checked by `checkReportK`.

### 18.2 Checklist (pre-sign-off items)

**Item 1: rule 9c.**

| Input | Kind |
|---|---|
| `e : DExpr` | problem data (the user's input) |
| `k = lowerQ ιI e` | computed from `e` |
| `pr k : RebaseW` | **witness** (untrusted producer). It is checked: every identity is `0` in the built tower; otherwise the run uses `k`. Every statement holds for any `pr` |
| the built expression (`k` or `packQ (pr k) k`) | computed from `e` and the checked witness. Its subterms are the only cited positions (QI-R) |
| `buildK`'s certificate, `repOfK`'s output | the builder's witness, checked by `repOfK` (ADR 0018 CK) |
| `rischK₀E`'s questions | S2b's (B-S2, B-S7): computed by the run |
| κ, branches `L`, domain `D`, family φ, representatives, θ (readings) | quantified (∀). The tool's instance is ιI ↦ I |

**Item 2: degenerate settings.**
- **Covered by `#guard` tests:**
  - a zero witness;
  - an empty basis (`wBad3`);
  - wrong coordinates (`wBad1`, `wBad4`);
  - a wrong basis (`wBad2`);
  - the zero integrand, `exp 0`, and division by an identically zero expression
    (1/(sin²x + cos²x − 1) → `undefined`);
  - constants needed (`e^{sin²+cos²}` → `expConst`);
  - inputs outside the fragment (π, arctan).
- **Ordinary input with a witness:** `wId` does not change the answer (item 3).
- **Characteristic p:** not applicable; `K` has characteristic 0 by its instance.
- **Zero derivation:** not applicable; the derivation is the tower's.
- **Undefined points:** excluded by the hypothesis `DefinedAt` (QI-L).

**Item 3: honest-input controls.**
- Every refusal exit has an honest neighbour that is answered:
  - expRoot → the same input with `wOK`;
  - `expConst` → `e^{sin x}·cos x`;
  - outside the fragment → `sin(log x)`.
- The notElementary exits sit beside integral inputs of the same shape: e^{sin x} versus e^{sin x}·cos x, and
  sin(eˣ) versus sin(eˣ)·eˣ.

**Item 5: path coverage.** S0 traced the 76 mixed entries plus 16 nested inputs through `buildK` and `rischK₀E` over
`NF Pi`, using the Python producer's lowering as a stand-in for `lowerQ`.
- The 71 entries it lowered: 60 integral, 11 notElementary, 2 `expConst`.
- The rebasing input refused `expRoot` without a witness.
- Item 6 (lead's point 3): the stand-in is recorded here. The 71 are re-run through `lowerQ` in Lean once Q1 exists,
  before any count is quoted.
- The draft's own `#guard`s run `runQ` end to end on 17 inputs.

**Item 7: failure sites.**

| failure site | excluded by |
|---|---|
| the lowering changes the integrand (a sign, a factor, tan without its inverse) | `lowerQ_real` |
| an input outside the fragment is answered | `lowerQ_none`, `runQ_refused` |
| a forged rebasing witness changes the integrand | `rebase_germ` |
| the conjugate embedding gives a different real answer | `realFormK_conj`, `cvalκ_conj` |
| a log term read with the principal `Arg` jumps on the interval | `runQ_real_on` |
| notElementary on an input with an elementary antiderivative | `runQ_notElementary_germ`, `runQ_notElementary_on` |
| an integral certificate that is not an antiderivative | `runQ_integral_germ` |
| an unknown answer | `runQ_ne_unknown` |
| an invalid-tower answer | `runQ_ne_invalid` |
| the builder fails internally | `runQ_ne_buildFailed` |
| a refusal cites a chosen sub-problem | `runQ_refused` |
| no realization exists (item 10) | `runQ_khyps_exist`, `runQ_real_nonvacuous` |
| the κ-generic reading disagrees with AC-1's ℚ(i) texts | `cvalκ_σC`, `kbridgeκ` |

**Item 15: generalizations keep their hypotheses.**
- `kbridgeκ` has `kbridge`'s four hypotheses, bundled as `KHypsκ`; this is `KHypsK`'s bundling.
- `runQ_integral_germ` has `integrateK_germ`'s hypotheses, with the rep and run equations replaced by `runQ`'s.

**Item 16: adversarial instances.**
- **(a) Branches `L`.** The conclusions of QI-KB, QI-I and QI-NEg are about the reading with the same `L`. So a shifted
  branch (`Log + 2πi` on `log x` in `x·sin(log x)`, whose `x^i` becomes `e^{−2π}·x^i`) changes both sides alike. This
  is not TrigG0's mismatch (an arbitrary hypothesis with a principal conclusion).
  - QI-NE and QI-RE use no arbitrary `L`: QI-NE's proof uses the principal branches (QI-NV), and QI-RE uses φ, with its
    own continuous arguments.
- **(b) κ with κ ι = −I.** `sinQ`/`cosQ` are symmetric under ι ↦ −ι, so QI-L's conclusion (the real integrand) is the
  same for both embeddings.
- **(c) Domains.** A domain holding only the required germs (`ExpDomain.ofClosure` of exactly them) meets `KHypsκ`,
  which asks only for membership.
- **(d) Witnesses.** Four forgeries are refused (tests).
  - A witness for a different expression leaves `k` unchanged, because `rebase` rewrites only listed `exp` nodes.
  - Its identities must still be `0`, or the run falls back.
- **(e) Families φ in `RealReadOn`.** These need not be the run's representation; any differential realization will do.
  The conclusion holds because `checkTowerIntegralK_sound_gen` holds for every differential φ with constants read
  by κ.
- **(f) The winding argument (the lead's item 16).** The instance is ∫ dx/(5 + 3cos x).
  - Its log part is −(i/4)·[log(E + 1/3) − log(E + 3)], and E + 1/3 winds around 0.
  - `~/scratch/qi/draft/wind.py` (mpmath, 40 digits) checks two readings at x = 0.3, 2.0, 3.0, 3.3 and 5.0. The
    continuous-branch reading's derivative equals the integrand at every one.
  - The principal-`Arg` reading jumps by −π/2 at x = π (= 2π·Im c for c = −i/4). The continuous one does not jump
    (difference 1e−20).
  - `run (1/(5+3cos x)) == "integral"` is a `#guard`.
  - Mutant: drop `ContArg` for log terms from `RealReadOn`. It is listed for the build's proofs-on table, where
    `runQ_real_on`'s proof must fail without it. With proofs `sorry`'d at the draft, no `#guard` can reach a Prop
    definition (harness rule 8).

**Item 17: section variables.** `scan_omit.py` was run on the draft; its output is below.

**Item 8: mutations.** Spec `notes/research/analytic-model/adr68/qi/mutants.json`; output `mut.out` beside it. Command:
`scripts/heavy_run.sh --light python3 scripts/mutate_common.py <spec> --memory-max 12288`. The run's summary line
reports no unexplained survivors, so the harness exits 0.
- **BASE:** 0 failures, 63.1 s, peak 6,334 MB.
- **Result:** 15 caught, 1 equivalent.
  - **Caught (number of failing `#guard`s):**
    - M1 sinQ minus sign dropped (7);
    - M2 cosQ 1/2 → 1 (6);
    - M3 tan without the inverse (1);
    - M4 `InQI` accepts everything (4);
    - M5 rebase ignores the witness (2);
    - M6 `idsZero` always true (3);
    - M7 `runQ` skips the identity check (3);
    - M9 monomial exponent negated (1);
    - M10 linear combination negated (3);
    - M11 `packQ` never packs (3);
    - M12 log lowered as exp (2);
    - M13 reports become `buildFailed` (7);
    - M14 any identity value accepted (3);
    - M15 sinQ divides by 2 only (6);
    - M16 basis coefficient negated (3).
  - **Equivalent:** M8 (`runQ` does not test `InQI`). `lowerQ` is `none` outside the fragment (QI-L1 `lowerQ_none`),
    so the test fixes only the refusal's path, not its value.
- **For the build's proofs-on table:** item 16(f)'s prop mutant (drop `ContArg` for log terms in `RealReadOn`).

**Items 10, 11, 13, 14.**
- **Item 10:** QI-NV.
- **Item 11:** no routing change in this draft. The tool route is Q4's spec, with a conservativity guard there; T0
  agreement is tested here.
- **Item 13:** not applicable. The route implements no level's questions: it calls S2b's `dyn`, whose `ImplSound` is
  B-S7/E2-S1.
- **Item 14:** the build adds `Test/Adr68qStatements.lean` and its script, to `ci.yml` and `fullsuite.sh` in the same
  merge.

**S0 (design v2), for the record.**
- The 76 mixed entries, with Python's lowering as a stand-in: 60 integral, 11 notElementary, 2 `expConst`, 3 not
  lowered.
- Times in light mode: most inputs under 1 s; the five height-4 entries 34.9–37.9 s, 34–37 s of it in the run. Their
  re-timing under the lock, with the stage named, comes with Q4.

**Size.** 8–10 days without Q3b; +1 for QI-T's `buildK` totality port. Rebasing is in Q1/Q2.

