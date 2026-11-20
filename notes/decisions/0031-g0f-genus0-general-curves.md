# ADR 0031: G0-F, genus-0 general curves by a parametrization certificate

**Status:** **signed off by the lead (2026-11-15) as draft v3.** The build follows §8 (stages
F1–F5, stop triggers T1–T7).
- **History:**
  - draft v1 (`c3cb93e`) was reviewed by a top-level review session
    (`notes/reviews/2026-11-15-adr31.md`): the meaning is sound and pins the branch; one high
    finding (H-1, non-vacuity), two medium (M-1, M-2), seven low;
  - draft v2 (`46e55f5`) applied every finding ("Changes in v2"); the targeted re-review
    (`notes/reviews/2026-11-15-adr31v2.md`) found it ready for sign-off, with four low findings;
  - **v3 applies them** ("Changes in v3"); no definition changed, and S8 gained S4's existence
    (N-4).
- **v2 applied the lead's instructions (2026-11-15)** on every v1 finding: "Changes in v2".
- The lead's answers to v1's open questions are recorded below.
- **Reservation:** 0031, in `notes/decisions/RESERVED.md` on `main` (`c82ad10`, rule 14b).
- **Branch:** `adr31-g0f` (worktree `~/scratch/wt-adr31`, from `main` `5f25812`).
- **Lean draft:** Appendix A (`~/scratch/adr31/Draft.lean`, verbatim). It compiles against
  `main` `5f25812` (Mathlib v4.35.0).
  - The **definitions are complete and computable**.
  - The **statements S1–S10 (with S1b, S8b) are `sorry`**; the controls C1–C3 are proved.
- **Tests:** Appendix B (`Helpers.lean` and `Tests.lean`, verbatim), compiled appended to
  Appendix A.
- **Requested by the lead (2026-11-14):**
  - G0-F first: the parametrization certificate on general genus-0 curves (`checkParamF`:
    `F(X, W) = 0` with `deg X = n`, so `ℚ(X, W) = ℚ(s)`), reducing to rational integration;
  - the source check tying the user's nested-radical expression to `F` and `W` as the central
    design question: "the root-of-unity branch issue that makes Hyp's front end refuse these:
    state exactly how the meaning pins the branch, with statement-level controls in the style of
    ADR 0028's H-1 fix";
  - entry 1833 recorded as out of scope (non-birational);
  - reach measured through the Lean entry points; the full checklist; stop for the lead's review
    brief.
- **Basis:** the spike `spike/gc-integrate` (`G0CHECK.md`, `72427a6`).
  - The 71 genus-0 entries of the nested-radical and mixed-index triage: the existing routes
    answer **0**, through the router (`routeExpr2`; 46 not routable, 25 timeouts).
  - A parametrization certificate reaches 70.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Changes in v2 (the review of v1; the lead's instructions, 2026-11-15)

| finding | change | definition or statement changed? |
|---|---|---|
| **H-1** no non-vacuity | **S10 `exists_g0fRealization`** (every accepted input, every algebraically closed `C` of characteristic 0: a realization exists); failure-site row; stage F2b | **yes**: S10 new |
| **M-1** S8 weak; controls stop at the deck map | D7 factored as **`CertHolds`**; **S8 `holds_reads`** in X-S9's form (the run's answer read along the coordinate map, `ρ`-free); **S8b `holds_forall`** (X-S10's `∀ ρ` half); the reviewer's **C1–C3** proved in Appendix A (`Ctl`), with their `#guard`s; mutant **M26** (source equation removed) required by C2 | **yes**: D7 (factored, same meaning), S8 restated, S8b new |
| **M-2** source trust base | §3.1 reworded ("identical after sympy's parse"); the translation stated as trust base; a Lean-side printer control (`RExpr.toMath`, `srccheck.py`) | no (test helper only) |
| **L-1** S5/S6 plan | `checkTowerIntegral_sound_gen` for a differential hom; no `gen` needed | no (plan) |
| **L-2** answers drop v1's check | `CheckedIC`: answers carry `checkTowerIntegral … = true` | **yes**: D5 |
| **L-3** non-birational misattributed | text and test comment; R6 equivalent | no |
| **L-4** missing honest test | the reviewer's tests (Appendix B §5) | no |
| **L-5** S1 does not give S2 | **S1 = the hom lemma `toL_hom`** over the new **`AW.toL`** (D6), and **S1b `evalAll_realize`** | **yes**: D6 (`AW.toL`), S1 restated, S1b new |
| **L-6** M17 | required by `runG0F_sound` | spec |
| **L-7** example | replaced | no |
| memory (peak 10.3 GB) | producer per entry under `proclimit` (6 GB); T7 | no |

## Changes in v3 (the re-review of v2; the lead's instructions, 2026-11-15)

| finding | change | definition or statement changed? |
|---|---|---|
| **N-1** stale text | Summary items 1, 3, 4 and §3.2(4) corrected; "superseded in v2 by …" notes on the lead's answers 1, 3, 4; T7 reworded; the Lean corpus run put under `proclimit` too | no |
| **N-2** the source equation is implied for answers | stated (§3.2(4), §3.3, §6.8); **M26 equivalent for answers, required only by C2**; **C4 `weak_imp_strong_honest`** (proved) in Appendix A; **C4neg** a must-fail file (Appendix C) | no (a control added) |
| **N-3** the source control's negative control | the flagged branch-combining forgeries are permanent negative controls through the Lean printer, with same-function rewrites as honest controls (`srcctl.json`); 10 sample points, every quadrant | no |
| **N-4** S8 needs S4 for non-vacuity | S8's conclusion includes `∃ ρ, ρ(s) = coord(x, E)` | **yes**: S8 strengthened |

## The lead's answers (2026-11-15), recorded before the review

1. **Node identity is syntactic, for this ADR.** Two radicals share a node only when they are
   written identically: the same `(b, q)`, with `b` compared as written (§3.1, G0F-D1).
   - *Superseded in v2 by §3.1 (review M-2):* "identical **after sympy's parse**" (which orders
     the arguments of `+` and `×`).
   - Normalization (e.g. `√(4x)` and `2·√x`) comes later, with a checked witness in the style of
     ADR 0030's `rootOf`.
2. **Router wiring is a follow-up amendment**, not part of this ADR (§2 "Out"; stage F5 keeps the
   producer, the `Test/` files and the corpus record).
3. **M17 is "required by S7"** (`runG0F_total`), a build-stage debt, not argued equivalent
   (§6.8; `0031-mutants.json`).
   - *Superseded in v2 by §6.8 (review L-6):* required by **`runG0F_sound`**, with S7's lemma as
     the hypothesis.
4. **ADR 0029's constant-field amendment** is signed off (2026-11-15). G0-F does not use it (S3,
   S4 certify each factor's irreducibility over `C(x)` directly). GI1–GI4 will.
   - *Superseded in v2 by §3.2(3) (review L-3):* S3 certifies irreducibility over **`ℚ(x)`**, and
     S4 needs only that; G0-F still does not use the amendment.

## Summary

**What it answers.**
- **Inputs:** integrands built from `x`, rationals, `+ − × ÷`, integer powers and radicals
  `b^{p/q}`, nested to any depth, whose function field has genus 0 with a rational point.
  Examples: `√(1 + √x)`, `x^{5/2}·√(√x − 1)·√(√x + 1)`, `(1 + x)^{1/4}/(1 − x)^{1/4}`,
  `1/((1 + x)^{2/3}·(x² − 1)^{2/3})`.
- **The answer:** always `integral`, with a checked antiderivative. Or `refused`, which claims
  nothing.
- **The reach:** **68 of the 71** genus-0 entries answer `integral` through the draft's entry point `runG0F`, in Lean (§7; v2 re-run). The existing routes answer 0 of them (the spike, through `routeExpr2`).

**How (the central design; §3).**
1. **The source is translated syntactically.** Each power `b^{p/q}` becomes `pow (root i) |p|`
   (inverted if `p < 0`), with node `i = (b, q)`; nothing is combined. A node is shared only by
   identical `(b, q)`, **identical after sympy's parse** (which orders the arguments of `+` and
   `×`). This is the only rewriting, and it is valid for principal branches (§3.1).
2. **The meaning takes no branch.** A realization assigns each node **any** root
   (`rᵢ^{qᵢ} = baseᵢ`), and an answer must hold in **every** realization (G0F-D6, D7).
3. **The checker covers every branch at once.**
   - It computes the integrand `E` in the radical algebra
     `A = ℚ(x)[T₀…T_{k−1}]/(Tᵢ^{qᵢ} − baseᵢ)` (G0F-D2).
   - It checks that the witnessed factors annihilate it: `Π_j F_j(E) = 0` in `A`.
   - It checks each factor with `checkParamF`: `F_j(X_j, W_j) = 0`,
     `coord_j(X_j, W_j) = s`, `deg X_j = deg F_j ≥ 1`.
   - **Consequence:** in every realization, `E` is a root of some `F_j` (S2). That `F_j` is
     irreducible over `ℚ(x)` (S3), and `ρ_j` is pinned (S4).
4. **The meaning reads the branch through the source equation** `ρ(W_j) = E` (ADR 0028 H-1's
   lesson). The antiderivative identity in `L` is the certificate's for the realization's own
   branch (S8).
   - **For answers the equation is implied** (v3, re-review N-2): an answer carries v1's checked
     certificate (`CheckedIC`), and for it `E = certVal(ρ, ic)` already forces `ρ(W) = E` (C4).
     The deck-map risk is excluded twice, by the answer's type and by the equation (defense in
     depth, as ADR 0028).
   - **For a certificate that is not checked** (a raw `CertHolds` clause), the equation is what
     rejects the other branch's antiderivative (C1, C2).
5. **Rational integration.** Each factor's `W_j·X_j′ ∈ ℚ(s)` is integrated by v1's `risch` on
   `Tower.base`, which always answers `integral` (S7).

**Why Hyp's front end refuses these and G0-F does not** (*our reading*):
- **Hyp's rule 1** refuses two radical bases because combining them
  (`√x·√(x+1) → y`, `y² = x(x+1)`) is a branch-dependent rewrite made by the untrusted front
  end, before the statements apply.
- **G0-F makes no such rewrite.** The combination happens inside the checked algebra `A`, and
  the annihilation check covers all branch choices: two classes (`√x·√(4x) = ±2x`) need two
  certified factors (tests §1a, §2).

## 1. Context

- **ADR 0009 (G0-Q):**
  - `checkParam` for one radical `yⁿ = a`: `Yⁿ = a(X)`, `coord(X, Y) = t`, `deg X = n`;
  - its realization `OrigRealization` (`x′ = 1`, `yⁿ = a`, `ρ` with `t ↦ coord(x, y)`);
  - its meaning: `srcVal f = certVal C ρ ic`;
  - `IsParam.realize` and `IsParam.irreducible`.
  - G0-F is G0-Q with `Yⁿ − a` replaced by any `F`, plus nested and several radicals.
- **ADR 0028 H-1:** a meaning without the source equation held for a certificate read on the
  other branch. The fix put `e = ρ(F)` inside `∃ ρ`, with proved statements X-S9/X-S10 and
  statement-level controls.
- **The spike (`spike/gc-integrate`, `G0CHECK.md`):**
  - the 71 genus-0 entries through the router: 0 answered;
  - `checkParamF` prototyped on 70 certificates, all `integral` through v1's `risch`;
  - 1833: no birational parametrization found (degree 8, not 4).

## 2. Scope

**In:**
- integrands in `RExpr` (G0F-D1) with nodes `(base, q)`, `q ≥ 2`, a base using earlier nodes
  only;
- inverses that are exact at level 0 or witnessed in `A`;
- every factor of the integrand's annihilator with a ℚ-rational parametrization;
- constants ℚ.

**Out:**
- **Entry 1833** (`√(−x + √x·√(1+x))/√(1+x)`): the only parametrization found has degree 8, not
  the factor's 4. It is not birational, so `checkParamF` refuses it. An `integral` answer would
  be sound in principle, since `ℚ(s)` is algebraic over `ℚ(x, w)`, but it is outside this ADR.
- **Factors with no ℚ-point** (a conic without a rational point), or with constants beyond ℚ
  (e.g. `√3·x`: `w² − 3x²` is irreducible over ℚ(x) but not over `C(x)`). `checkParamF` cannot
  pass: ℚ is algebraically closed in `ℚ(s)`, so `W/X = ±√3` is not in `ℚ(s)` (review L-3).
  Constants as in ADR 0012/0021 are a follow-up.
- **exp and log generators** (G0-Q's steps). G0-F is radicals only.
- **Routing:** `routeExpr` does not call G0-F. A route after `toXY`'s refusal is a follow-up amendment (the lead, 2026-11-15).
- **`notElementary`:** never answered. Genus 0 is always elementary.

## 3. The branch question (the central design)

### 3.1 What the user wrote, and what the statements speak about

- **The input** is the Rubi integrand, parsed unevaluated (ADR 0009's `parse`).
- **The translation** (untrusted Python) is syntactic: `b^{p/q} ↦ pow (root i) |p|` (or its
  inverse), `i = (b, q)`. Identical `(b, q)` share a node, **identical after sympy's parse**
  (`parse_mathematica` under `evaluate(False)`, which orders the arguments of `+` and `×`; v2,
  review M-2). So `Sqrt[1+x]·Sqrt[x+1]` is one node; `Sqrt[x+x]·Sqrt[2*x]` two.
- **The trust base (v2, review M-2):** the statements speak about the `G0FInput`. That an answer
  is about *Rubi entry N* rests on the text → `RExpr` translation, which is untrusted and
  unchecked in Lean, as ADR 0009's `parse` was.
  - **Its control:** a Lean-side printer (`RExpr.toMath`, a test helper) prints each corpus input
    from the `G0FInput` itself. `srccheck.py` compares it numerically with the Rubi text at six
    complex points (principal branches). A perturbed input is the negative control (§7).
- **Why this is faithful for principal branches:** `b^{p/q} = exp((p/q)·log b) =
  (exp((1/q)·log b))^p`, and identical subterms denote the same function.
  - **Nothing else is rewritten.** In particular, no two radicals are combined.
- **The statements** speak about the translated input. Their meaning (D6, D7) is
  **branch-free**:
  - a realization picks any root for each node;
  - the principal-branch function is one realization;
  - a `refused` answer claims nothing.

### 3.2 How the meaning pins the branch

1. **D6:** `r_i^{q_i} = base_i(x, r_{<i})` and nothing more. So the realizations of `√x·√(4x)`
   include `r₁ = 2r₀` and `r₁ = −2r₀`. The integrand is `2x` in one and `−2x` in the other.
2. **D7:** the answer must hold in every realization (S5 is stated for every `R`). So the
   certificate must cover both: the annihilation `Π F_j(E) = 0` in `A` holds only with both
   `w − 2x` and `w + 2x` (tests §1a; either alone is refused, §2).
3. **In a given realization:**
   - `E` is a root of some `F_j` (S2, via S1: `A` maps to `L`);
   - `F_j` is irreducible over `ℚ(x)` (S3), which is all S4 needs (review L-3);
   - the source equation `ρ(W_j) = E` and `ρ(X_j) = x` determine `ρ` uniquely (S4), as
     `s ↦ coord_j(x, E)` (S8).
   - So **the realization's own values pin `ρ`**, and the antiderivative read in `L` is the
     certificate's along that `ρ`.
4. **Without the source equation** (ADR 0028's v1 shape), the `∃ ρ` is not pinned. (v3,
   re-review N-2: this matters for **raw** certificates only. An answer's certificate is checked,
   and then the `certVal` equation itself forces `ρ(W) = E`: C4.)
   - For `F = w² − x` (`X = s²`, `W = s`), `σ : s ↦ −s` fixes `X` and negates `W`. So `ρ ∘ σ`
     also has `ρσ(X) = x` (Appendix B §3, `ctl_two_rhos`, **proved**).
   - A value whose certificate is the antiderivative of `−W·X′` would then satisfy that meaning
     through `ρ ∘ σ`. With the source equation it cannot: `certVal ρ ic′ = −E ≠ E` (C2, proved; S8).

### 3.3 Controls (Appendix B)

| control | what it shows |
|---|---|
| §1a `#guard`s on `A₁` | `√x·√(4x)` has two branch classes: `(E − 2x)(E + 2x) = 0` in `A`, neither factor `0` |
| §2 "one branch class only" | a certificate for one class is refused (`checkG0F` false) |
| §3 `#guard`s (`subst σ X = X`, `subst σ W = −W`) | the deck transformation exists for `F = w² − x` |
| §3 `ctl_two_rhos` (**proved**) | any `ρ` with `ρ(X) = x` gives `ρ ∘ σ` with the same `X` and `−W`: the `∃ ρ` without the source equation is not pinned |
| **C1 `Ctl.holdsW_forged`** (Appendix A, **proved**; v2, review M-1) | on `3·√x`, D7's clause **without** the source equation holds for the forgery `icN` (`v = −2s³`, the other branch's antiderivative), through `ρ ∘ σ` |
| **C2 `Ctl.holds_forged_false`** (**proved**) | in **every** realization, D7's clause `CertHolds` **rejects** `icN` |
| **C3 `Ctl.holds_honest`** (**proved**) | D7's clause holds for the run's certificate `icH`, given `ρ` with the source equation |
| Appendix B §4 `#guard`s | the run's certificate is `icH`; v1's check accepts `icH` and rejects `icN` (so in v2 `icN` cannot be an answer, L-2) |
| S4, S8, S8b (statements) | with the source equation, `ρ` is unique, `s ↦ coord(x, E)`; the meaning reads the run's certificate (X-S9, X-S10's forms) |
| **C4 `Ctl.weak_imp_strong_honest`** (**proved**; v3, re-review N-2) | with the run's checked certificate `icH`, the clause without the source equation implies `CertHolds`: for answers the equation is implied |
| **C4neg** (Appendix C; must fail) | the same implication for the forgery `icN` does not compile (exit 1): it is false, by C1 and C2 |
| M26 (mutation) | D7 without the source equation breaks C2's proof (required by C2); for answers M26 is equivalent (C4) |

## 4. Definitions for sign-off (Appendix A)

| | definition | meaning |
|---|---|---|
| G0F-D1 | `RExpr`, `Node`, `G0FInput`, `RExpr.refs` | the source (§3.1) |
| G0F-D2 | `AW` and its operations (`const`, `add`, `neg`, `mul`, `gen`, `npow`, `evalPoly`, `isZero`, `toBase?`), `RExpr.evalA`, `qsOf`, `basesOf`, `evalAll` | the radical algebra `A` as nested coefficient lists; the reduction `T_j^{q+m} = base_j·T_j^m`; inverses exact at level 0, else a witness with `u·v = 1` |
| G0F-D3 | `Factor`, `G0FCert` | the witnesses |
| G0F-D4 | `degW`, `checkParamF`, `checkG0F` | the checkers |
| G0F-D5 | `gF`, **`CheckedIC` (v2)**, `RefuseReason`, `G0FResult`, `icOf?`, `ratIntegrals`, `runG0F`, `G0FResult.tag` | the run; **v2 (L-2):** answers carry `checkTowerIntegral … = true` |
| G0F-D6 | `RExpr.evalL`, **`AW.toL` (v2)**, `G0FRealization`, `srcVal`, `Factor.evalAt`, **`Factor.coordAt` (v2)** | realizations: `x′ = 1`, any roots, constants `C`; `AW.toL` reads `A` in `L` (S1, review L-5); `coordAt` is `coord(x, w)` (S8) |
| G0F-D7 | **`CertHolds` (v2)**, `G0FResult.Holds` | the meaning, with the source equation; v2 names one certificate's clause (`CertHolds`) so the controls can test it on raw certificates (review M-1, L-2). The meaning is unchanged |

## 5. Statements for sign-off (Appendix A)

| | name | statement |
|---|---|---|
| S1 | `toL_hom` (**v2**, review L-5) | the evaluation `AW.toL : A → L` is a ring hom on representatives (given the bases read as `rᵢ^{qᵢ}`): `add`, `mul`, constants, generators, `evalPoly`, and `isZero ⇒ 0` |
| S1b | `evalAll_realize` (**v2**) | with well-formed nodes and the evaluation succeeding (all witnesses used), in every realization the bases read as `rᵢ^{qᵢ}` and the integrand as `srcVal` |
| S2 | `annihilated` | a passing certificate: in every realization, `E` is a root of some factor |
| S3 | `checkParamF_irreducible` | a certified factor is irreducible over ℚ(x) |
| S4 | `paramF_pins` | a certified factor and a root `w` in a realization: exactly one `ρ : ℚ(s) → L` with `ρ(X) = x`, `ρ(W) = w` |
| S5 | `runG0F_sound` | every answer holds in every realization, for every producer |
| S6 | `runG0F_hasElementaryIntegral` | an `integral` answer: `HasElementaryIntegral L srcVal` |
| S7 | `runG0F_total` | a passing certificate is never refused |
| S8 | `holds_reads` (**v2**, review M-1: X-S9's form; **v3**, N-4) | for the run's answer: `Holds` ⇒ some answered factor has `F(x, E) = 0`, **some `ρ` with `ρ(s) = coord(x, E)` exists**, and `E = certVal` of **its run certificate** along every such `ρ` (`ρ`-free) |
| S8b | `holds_forall` (**v2**: X-S10's form) | for the run's answer, in every realization: some answered factor has `F(x, E) = 0`, and **every** `ρ` with `ρ(X) = x`, `ρ(W) = E` reads `E` as its certificate's value |
| S9 | `runG0F_integral_eq` | provenance: the answer's certificates are `ratIntegrals c.factors` |
| S10 | `exists_g0fRealization` (**v2**, review H-1) | non-vacuity: every input `checkG0F` accepts has a realization over every algebraically closed `C` of characteristic 0 |

**Proof plans** (*our reading*):
- **S1 (`toL_hom`):** induction on the level. `mul`'s reduction replaces `T_j^{q+m}` by
  `base_j·T_j^m`, which `toL` maps to equal values because `toL(base_j) = r_j^{q_j}` (the
  hypothesis). `val0` reads a `.p` at level 0 as `0`, consistently with every operation (review
  §3). No invariant on list lengths is needed: `toL` reads any representative.
  - *Our guess:* 800–1,500 lines with S1b. The review's advice: typing the levels, or proving
    against `AdjoinRoot`, may make it more regular (a build-stage choice).
- **S1b (`evalAll_realize`):** induction on the nodes, then on `RExpr`, through S1.
  - **Inverses:** a witness with `u·v = 1` in `A` maps to `toL(u)·toL(v) = 1`, so
    `toL(u) = toL(v)⁻¹`. An exact level-0 inverse is `ev(c⁻¹)` with `c ≠ 0`.
- **S2:** S1b, then S1 for the checker's product (`foldl mul`) and `evalPoly`, then a zero product
  in a field (review L-5).
- **S3, S4:** ADR 0009's `IsParam.irreducible` and `IsParam.realize`, with `F` for
  `Yⁿ − a`.
  - `coord` gives `ℚ(X, W) = ℚ(s)` and `deg X = n` gives `[ℚ(s) : ℚ(X)] = n`, so `F` is the
    minimal polynomial of `W`. The same holds over `C(x)`, since `deg X` does not depend on the
    field.
  - Uniqueness: `ρ(s) = coord(x, w)`.
- **S5, S6 (v2, review L-1):** S2 and S4 give the pinned `ρ`; it is a differential hom into
  `Scaled L ρ(X′)` (G0's `Scaled`). **v1's `checkTowerIntegral_sound_gen`**
  (`Risch/Run/S14.lean`, for any differential hom; root sums through `contrib_sound_gen`) then
  gives `ρ(W·X′) = certVal-identity`, hence `E = certVal C ρ ic`, with the check carried by the
  answer (L-2).
  - **Not** ADR 0009's `toRealization`: v1's `Realization` needs `gen : adjoin C (range ρ) = ⊤`,
    which fails for G0F's arbitrary `L`.
  - S6: `hasLF_certVal`, as G0 does (no `gen`).
- **S7:** v1's `risch` on `Tower.base`:
  - it never answers `unknown` (`risch_ne_unknown_of_logTower`);
  - it never answers `invalidTower` (the base tower is regular);
  - it never answers `notElementary`, since every `f ∈ C(x)` has an elementary integral (through
    `integrateRational_sound`) while v1's `notElementary` denies one (soundness on a realization
    from `exists_realization`).
- **S8, S8b:** S4's existence and uniqueness, then S5's identity for the pinned `ρ`. A ring hom out
  of `ℚ(s)` is determined by `ρ(s)`, which gives S8's `ρ`-free form.
- **S9:** unfolding.
- **S10:** adjoin the nodes one at a time to `C(x)` as algebraic elements (`r = 0` for a zero
  base, a root of `T^q − base` otherwise, in a splitting field). The derivation extends uniquely
  (characteristic 0; Mathlib's `Differential (AdjoinRoot p)` for an irreducible factor). The
  constants stay `C`, since `C` is algebraically closed and the extension is algebraic. *Our
  guess:* 300–700 lines.

## 6. The pre-sign-off checklist

### 6.1 Rule 9c table

| input | kind | how it is used |
|---|---|---|
| `nodes`, `f` | **problem data**: the user's integrand, translated syntactically | the run computes `A`, the bases and `E` from them |
| `invs` | witness | each is checked by `u·v = 1` in `A`, with all witnesses used |
| `factors[j].F` | witness | checked by `Π F_j(E) = 0` in `A`; any annihilating factorization is accepted, and every factor must be certified |
| `factors[j].coord`, `.X`, `.W` | witnesses | `checkParamF` |
| `gF fa = W·X′` | **computed by the run from witnesses** | v1's `risch`. *Precedent:* ADR 0009's `gOf = f·D X` with `X` a witness. G0-F answers only `integral`, whose truth is checked (S5), and never `unknown` or `notElementary`, so **no output cites a chosen sub-problem** |

### 6.2 Degenerate settings (each backed by a `#guard`)

| setting | result | test |
|---|---|---|
| characteristic `p` | not applicable (constants ℚ) | — |
| zero derivation | excluded: D6 requires `x′ = 1` | — |
| zero integrand | `F = w`, `X = s`, `W = 0`: `integral` | §1d `I4` |
| constant integrand | `F = w − 3` | §1d `I5` |
| no nodes (`x`) | `F = w − x` | §1d `I6` |
| repeated or trailing-zero coefficients | the same polynomial, accepted | §1d |
| a zero factor (vacuous annihilation) | refused by `deg F ≥ 1`; the vacuity is shown | §2 `fzero`, `fzero2` |
| a constant factor | refused | §2 |
| a reducible factor `w² − x²` with one root's parametrization | refused by `deg X = n` (`F(X, W) = 0` and the coordinate both hold) | §2 `fred` |
| a non-birational parametrization | refused **by the coordinate** (`coord(X, W) = s` puts `s` in `ℚ(X, W)`, which excludes every non-birational map; v2, review L-3). `F(X, W) = 0` holds; `deg X = 8 ≠ 4` too, but given the coordinate `deg X = n` only excludes reducible `F` | §2 `f2nb` |
| degenerate witnesses `X = W = 0`; inverse witness `0` | refused | §2 |
| a node of index `< 2`; a forward reference; an out-of-range node | refused | §2 |
| inverting zero; a non-reduced algebra (`T² = 0`) | refused | §2 |
| a constant radicand (`√4`: two classes `±2`) | needs both linear factors (as §1a) | (S2's case; §1a covers two classes) |
| `√(x²)` (two classes `±x`); one class; the same factor twice | both factors accepted; the others refused (v2, review L-4) | §5 `J2` |
| an exact inverse at level ≥ 1 (`√x/x`) | accepted (v2, review L-4; mutant R8) | §5 `J1` |
| a zero-divisor inverse (`1/(√1 − 1)`), two candidate witnesses | refused | §5 `J3` |
| a sign-flipped honest parametrization; the coordinate of the other sign | accepted; refused | §5 `J4` |

### 6.2b Statement-level controls (v2, review M-1)

The meaning (D7) is a `Prop`, so no `#guard` reads it. Its controls are proved theorems on a
concrete problem (`3·√x`, Appendix A `Ctl`), with their data `#guard`ed (Appendix B §4):
- **C1 `holdsW_forged`:** the clause **without** the source equation holds for the forgery `icN`
  (the other branch's antiderivative), through `ρ ∘ σ`;
- **C2 `holds_forged_false`:** D7's clause rejects `icN` in **every** realization;
- **C3 `holds_honest`:** D7's clause holds for the run's `icH`;
- **M26** (§6.8): removing the source equation from D7 breaks C2's proof;
- **C4 `weak_imp_strong_honest`** (v3): for the checked certificate the equation is implied;
  **C4neg**, its negative control, must fail to compile (exit 1).

The reviewer's negative controls on these (`Neg1`–`Neg3`, each exit 1) are recorded in the review
note; `Neg2` (a `#guard` that v1 accepts `icN`) is the substantive one, and §4's
`!checkTowerIntegral … icN` is its permanent form.

### 6.3 Honest-input controls

Every refusal exit has an honest input that passes:
- the annihilation: §1a with both classes;
- the parametrization: `fp`, `fm`, `f2`, `fSq`;
- the inverse witness: `E3` (producer output);
- node well-formedness: `I2`;
- the run: `integral` on §1a–§1d.

### 6.4 No unstated signatures

Every stage has a stated lemma: S1, S1b, S2–S8, S8b, S9, S10 (F2b: S10).

### 6.5 Path coverage

`runG0F` has four exits:
- `noCertificate` and `certificateRejected`: tests;
- `rationalNotIntegral`: excluded by S7;
- `integral`: S5, S6 and S8.

The end-to-end path tests are the corpus run (§7): 68 corpus entries end to end, through `runG0F`.

### 6.6 Stand-ins

None. The certificates come from the producer, and the integrals from v1's `risch`.

### 6.7 Failure-site table

| failure site | excluded by |
|---|---|
| no realization exists (every statement would hold vacuously; v2, review H-1) | `exists_g0fRealization` |
| a branch class with no certified factor | `annihilated`, `evalAll_realize`, `toL_hom` |
| a reducible factor (two classes merged) | `checkParamF_irreducible`, `paramF_pins` |
| a non-birational parametrization | `paramF_pins` |
| the certificate read on another branch (ADR 0028 H-1) | `holds_reads`, `holds_forall`, `paramF_pins`, `holds_forged_false` |
| a wrong inverse witness, or inverting zero | `evalAll_realize`, `toL_hom` |
| v1 not answering `integral` on a factor | `runG0F_total` |
| an answer not from the run's computation | `runG0F_integral_eq` |
| an `integral` answer that is not elementary | `runG0F_hasElementaryIntegral`, `runG0F_sound` |

`python3 scripts/check_failure_sites.py <ADR> --section "Failure-site table" --draft Draft.lean`:
`failure-site check passed (9 rows, draft Draft.lean)`, exit 0. **Negative control (v2):** the H-1 row with `exists_g0fRealization` renamed to `exists_g0fRealizationX` gives `FAIL … undeclared: exists_g0fRealizationX`, exit 1.

### 6.8 Mutation table

**The command:** `python3 scripts/mutate_common.py ~/scratch/adr31/mutants.json --root .`
(`~/scratch/wt-adr31`, `main` `5f25812`; the spec is `0031-mutants.json`). **Exit 0.** v2's spec
merges the reviewer's nine mutants (R1–R9) and adds M26.

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 node index q ≥ 2 dropped: 1 #guard failures, 0 other errors -> caught
M2 base refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: a base that names node j ≥ i is evaluated at level i, where `root j` fails (`if i < j`), so basesOf returns none and checkG0F is false; the conjunct is defensive (the tests' forward-reference forgery is refused either way))
M3 integrand refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the integrand is evaluated at level k = #nodes, where `root i` with i ≥ k fails, so checkG0F is false; defensive)
M4 nonempty factors dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the empty product is AW.one k, which is never zero (isZero of the constant 1 is false), so the annihilation conjunct already refuses an empty factor list; defensive)
M5 leftover witnesses accepted: 2 #guard failures, 0 other errors -> caught
M6 annihilation dropped: 5 #guard failures, 0 other errors -> caught
M7 all factors -> any: 2 #guard failures, 0 other errors -> caught
M8 deg F ≥ 1 dropped: 2 #guard failures, 0 other errors -> caught
M9 F(X, W) = 0 dropped: 1 #guard failures, 0 other errors -> caught
M10 coordinate dropped: 2 #guard failures, 0 other errors -> caught
M11 deg X = n dropped: 1 #guard failures, 0 other errors -> caught
M12 degW counts trailing zeros: 1 #guard failures, 0 other errors -> caught
M13 inverse of a zero base allowed: 1 #guard failures, 0 other errors -> caught
M14 witness not checked: 1 #guard failures, 0 other errors -> caught
M15 root bound i ≤ j: 0 #guard failures, 0 other errors -> survives (equivalent: `root i` with i = j at level j would read node j inside its own base or the integrand at level #nodes; the refs conjuncts (base.refs ≤ i, f.refs ≤ k) refuse both before evaluation. Defense in depth with M2/M3: each pair member alone suffices)
M16 reduction drops the base: 14 #guard failures, 0 other errors -> caught
M17 unreachable rational branch answers integral: 0 #guard failures, 0 other errors -> survives (required by runG0F_sound: S7's lemma: v1's risch on Tower.base answers integral on every W·X′, so the rationalNotIntegral branch is unreachable; under the mutant (that branch answering integral with no certificates) S5 would fail there, since Holds needs a certificate in the list (review L-6; build-stage debt))
M18 isZero level 0 always true: 8 #guard failures, 0 other errors -> caught
M19 toBase? ignores higher coefficients: 2 #guard failures, 0 other errors -> caught
M20 gen at the wrong variable: 14 #guard failures, 0 other errors -> caught
M21 neg is identity: 1 #guard failures, 0 other errors -> caught
M22 evalPoly drops the constant term: 6 #guard failures, 0 other errors -> caught
M23 pow k ignores k: 3 #guard failures, 0 other errors -> caught
M24 inverse at level 0 not inverted: 2 #guard failures, 0 other errors -> caught
M25 checkG0F true on failed evaluation: 9 #guard failures, 0 other errors -> caught
R1 reduction exponent off by one: 14 #guard failures, 0 other errors -> caught
R2 reduction uses q+1: 14 #guard failures, 0 other errors -> caught
R3 witness not consumed: 2 #guard failures, 0 other errors -> caught
R4 base evaluated one level up: 14 #guard failures, 0 other errors -> caught
R5 deg X <= n: 1 #guard failures, 0 other errors -> caught
R6 deg X >= n: 0 #guard failures, 0 other errors -> survives (equivalent: `coord(X, W) = s` puts s in ℚ(X, W), so with F(X, W) = 0, deg X = [ℚ(s):ℚ(X)] ≤ deg F always; `n ≤ deg X` is therefore `deg X = n` (review L-3))
R7 annihilation at level k-1: 5 #guard failures, 0 other errors -> caught
R8 toBase? reads coefficient 1: 1 #guard failures, 0 other errors -> caught
R9 product starts at zero: 5 #guard failures, 0 other errors -> caught
M26 D7 source equation removed: 0 #guard failures, 5 other errors -> survives (required by holds_forged_false: D7's source equation ρ(W) = E: without it, C2 (`holds_forged_false`) is false, since C1 (`holdsW_forged`) shows the clause holds for the raw forgery icN through ρ ∘ σ (review M-1; ADR 0028's M25 precedent). Checked: the mutant breaks C2's proof. For answers (checked certificates) the equation is implied, so M26 is equivalent there (C4; re-review N-2))
summary: 28 caught, 5 equivalent, 2 required by a statement, 0 unexplained survivors []
```

**Mutation run 1 had 7 unexplained survivors** (M8, M9, M14, M21, M23, M24, plus M15). Each
became a test or an argued equivalence:
- **M8:** `fzero2`, a zero factor with a constant `X`, isolates `deg F ≥ 1`.
- **M9:** `foff`, a parametrization off the curve with the right coordinate and degree.
- **M14:** the bogus witness `0`, which would let `F = w` certify `1/√(1 + √x)`.
- **M21, M23, M24:** honest tests with `neg`, `pow` and a level-0 inverse.
- **Argued equivalent:**
  - **M2, M3, M15:** the `refs` conjuncts and `evalA`'s `i < j` bound duplicate each other
    (defense in depth). **Each is sound only with its partner present** (review §5): dropping M2
    and M15 together is unsound, since a base `root k` at level `k` would read as `0`, so `A` would
    claim `T_k^q = 0` where a realization has `r_k = 1`;
  - **M4:** the empty product is `1`;
  - **R6** (`n ≤ deg X`, v2, review L-3): the coordinate gives `deg X ≤ n` always.
- **The reviewer's R1–R9:** seven were caught in the review. **R8** (`toBase?` reads coefficient
  1) is now caught by the honest `√x/x` test (review L-4). **R6** is argued equivalent.
- **Required by a statement:**
  - **M17** (v2, review L-6: required by **`runG0F_sound`**, not S7). The mutant answers
    `integral` with no certificates on the unreachable `rationalNotIntegral` branch. S7 stays true
    under it; S5 would fail there, since `Holds` needs a certificate in the list. **Build-stage
    debt:** prove S7's lemma, and check that S5's proof uses it for this branch.
  - **M26** (v2, review M-1: D7's source equation removed) is required by **C2
    (`holds_forged_false`) only**. The run shows C2's proof fails under the mutant (3 errors), so
    this debt is already discharged. **For answers M26 is equivalent** (v3, re-review N-2): an
    answer's certificate is checked, and then the `certVal` equation forces `ρ(W) = E` (C4). No
    statement about answers requires the equation; it is kept as defense in depth.

### 6.9 Corpus reach, through the Lean entry point

See §7.

## 7. Corpus reach

**The measurement** (`reach.py`, `Reach.lean`, `srccheck.py`):
- for each of the 71 genus-0 entries, the producer (`g0f_producer.py`) writes the input and the
  certificate, **in a child process under `proclimit` (600 s, 6 GB; v2)**, with its peak memory
  recorded;
- `lake env lean` on the draft plus one `#eval` per entry prints `runG0F`'s tag, `checkG0F`, and
  the input as Lean holds it (`RExpr.toMath`);
- **the source control (v2, review M-2):** `srccheck.py` compares each printed input numerically
  with the Rubi text at **ten** complex points, in every quadrant (principal branches, mpmath, 30
  digits; v3, re-review N-3).
- **The source control's controls (v3, re-review N-3; `srcctl.json`),** printed through Lean like
  every entry:
  - **must be flagged** (branch-combining forgeries, and one perturbation): `√(x(1+x))` against
    `Sqrt[x]*Sqrt[1+x]`; `√(x² − 1)` against `Sqrt[x-1]*Sqrt[x+1]`; `(x(1+x))^{1/3}` against
    `x^(1/3)*(1+x)^(1/3)`; 1833 with its inner `√x·√(1+x)` combined; `x` against `Sqrt[x^2]`;
    3670 with its constant `1` changed to `2`;
  - **must agree** (the same function off the cuts): `((1+x)/(1−x))^{1/4}`, `√(1/x)`,
    `√(1 − x²)`, `2x` and `((x−1)/(x+1))^{1/3}` against their written forms.
- **The Lean corpus run is capped too** (v3, T7): `lake env lean Reach.lean` under `proclimit`
  (1,800 s, 6 GB).

| outcome | entries |
|---|---|
| `integral` through `runG0F` (`checkG0F` true) | **68** |
| producer stopped by the memory cap (6 GB, after 381 s): 3982 | 1 |
| producer timeout (600 s, peak about 1 GB): 1714 | 1 |
| producer refuses: 1833 (no birational parametrization; out of scope) | 1 |

- **Every one of the 68 has a single factor:** the branch classes of these entries collapse into one irreducible `F`. The certificate paths are: binomial `F` (ADR 0009's class) 27; `F` linear in `x` 13; the front end's substitution, then a factor 28.
- **The source control (v3):** `srccheck.py` gives `agree: 68; disagree: []`, and all 11 controls as expected: the 6 that must be flagged (`FORGE1`–`FORGE5`, `NEG3670`) and the 5 that must agree (`SAME1`–`SAME5`). Exit 0.
- **Memory (review §4):** the review measured a 10.3 GB peak. Under the cap, 3982 is the entry that reaches it: it is stopped at 6,145 MB. Every produced entry peaks under 200 MB (largest 191 MB). The producer's total time is 1,282 s.
- **3982 was certified in the spike** (`G0CHECK.md`, by a different producer), so its refusal here is the producer's cost, not reach.
- **The Lean run (v3: under `proclimit`, 1,800 s, 6 GB):** 29.2 s, peak 4.6 GB for `lake` and `lean` together, exit 0. The per-entry record is `reach_producer.json` (with time and peak memory), and the output `Reach.out`.

**Before this ADR,** the spike ran the same 71 through the router on `main` `11c4c43`
(`routeExpr2` with every producer): 0 answered.

## 8. Stages, estimates and stop triggers (*our guesses*)

| stage | content | Lean lines |
|---|---|---|
| F1 | D1–D7 in `Risch/G0F/`; S1 (the algebra hom) and S2 | 900–1,800 |
| F2 | S3, S4 (`IsParam` generalized) | 400–900 |
| **F2b (v2, review H-1)** | **S10 `exists_g0fRealization`** (non-vacuity) | **300–700** |
| F3 | S5, S6, S8, S8b, S9 (through `checkTowerIntegral_sound_gen`; review L-1) | 500–1,000 |
| F4 | S7 (v1 on `Tower.base` is total and always `integral`) | 200–500 |
| F5 | the producer in `scripts/`, the tests in `Test/`, the corpus results file (the route in `routeExpr` is a follow-up amendment) | Lean 200–600; Python 500–900 |

- **Total:** 2,500–5,500 Lean lines (v1: 2,100–4,700; v2 adds F2b and S8b). The spike's
  800–1,800 did not count S1, the algebra's soundness.
- **Stop triggers:**
  - T1: a forgery passes a checker;
  - T2: S1 over 1,800 lines;
  - T3: a `Test/` file over 300 s or 6 GB;
  - T4: reach through `runG0F` below 60 of 71 (v2: the routed measurement belongs to the routing
    amendment; review §5);
  - T5: a definition change needed after sign-off;
  - T6: the producer failing on more than 5 corpus entries other than 1833;
  - **T7 (v2, review §4; v3, re-review N-1):** a producer run without a per-process memory cap,
    or one exceeding 6 GB without being stopped. The producer runs per entry under `proclimit`
    (600 s, 6 GB); since v3 the Lean corpus run does too (1,800 s, 6 GB; it peaks at 4.6 GB, `lake` and `lean` together).

## 9. Open questions for the lead

1. **Node sharing:** answered (syntactic; see "The lead's answers").
2. **Routing:** answered (a follow-up amendment).
3. **1714's producer.** It is a timeout in sympy's conic parametrization on a degree-16
   radicand, not a refusal by the checker. 3982 is the same. Both belong to F5's producer work.

## Build record (2026-11-15)

Built on branch `adr31-build` under §8's stages; no definition changed (T5 not triggered).
D1–D7 are in `Risch/G0F/Defs.lean` verbatim, and every statement S1–S10 is proved on the
standard axioms and checked verbatim by `Test/Adr31Statements.lean` (its negative control,
`scripts/test_adr31_statements.py`: 2 positive and 18 negative controls, C4neg refused).

| stage | where | Lean lines | notes |
|---|---|---|---|
| F1 | `Defs.lean`, `Hom.lean`, `Eval.lean` | 977 | S1 is `Hom.lean`, 328 lines (T2: 1,800) |
| F2 | `Param.lean` | 342 | `IsParamF`, generalizing ADR 0009's `IsParam` |
| F2b | `Exists.lean` | 148 | splitting fields of `Y^q − base`, node by node; ADR 0030's `constants_of_algebraic` |
| F3 | `Sound.lean` | 299 | through `checkTowerIntegral_sound_gen` |
| F4 | `Total.lean` | 69 | NLM's `hasLF_psiX` rules out `notElementary` |
| F5 | `Print.lean`; `scripts/g0f_producer.py`, `g0f_produce_one.py`, `run_g0fcorpus.py`, `test_run_g0fcorpus.py` | 33 | Python 869 |

- **Total:** 1,868 Lean lines, under §8's 2,500–5,500.
- **Reach (T4), through the repository's `runG0F`:** 68 of 71 `integral`; not produced: 1833
  (out of scope, non-birational), 1714 (producer timeout, 600 s), 3982 (producer memory cap,
  6 GB). Producer failures other than 1833: 2 (T6: 5). Every answered input agrees with its
  Rubi text at the ten points, and the 11 source controls behave as expected
  (`corpus/G0F_RESULTS.md`, `corpus/g0f_results.json`; the runner stops on any difference).
- **Memory (T7):** every producer run and the Lean corpus run are under `proclimit` (600 s /
  1,800 s, 6 GB). The Lean corpus run took 26.7 s, peak 4,634 MB (`lake` and `lean`).
- **Tests (T3: 300 s, 6 GB),** measured under the gate lock with `proclimit`, peak of `lake` and
  `lean` together: `Test/G0FCorpus.lean` 27.4 s, 4,595 MB; `Test/G0FChecks.lean` 3.0 s, 4,568 MB;
  `Test/G0FControls.lean` 2.5 s, 4,614 MB; `Test/Adr31Statements.lean` 2.3 s, 4,565 MB.
- **The runner's own controls** (rule 9): `scripts/test_run_g0fcorpus.py`, 2 honest runs pass
  and 5 forged fixtures are refused (a text moved off its source line, a missing source file,
  a forgery declared agreeing, a rewrite declared differing, a producer outcome outside the
  table). `Test/G0FCorpus.lean`'s Lean-level negative controls (CLAUDE.md checklist item 12,
  on main since this build began) are forgeries near an honest certificate: one field of every
  factor perturbed (`F`'s constant coefficient, `X`, `W`, the coordinate map), the inverse
  witnesses kept, so the refusal comes from the factor checks; plus a `noCertificate` path
  test. A first version also used the empty factor list and another entry's certificate,
  which item 12 counts as vacuous; they were replaced. Each control was shown to fail when
  flipped to expect `integral`.
- **Not done in this build (proposed to the lead):** a `fullsuite.sh` step for
  `scripts/test_adr31_statements.py` and one for `scripts/test_run_g0fcorpus.py`. Both are
  trust-base changes, so they wait for sign-off (as ADR 0029's `adbe631`).
- **Unchanged follow-ups:** the router wiring (a routing amendment); radical normalization
  with a checked witness (the lead's answer 1).

## Appendix A: the draft (`Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0031 draft v3: G0-F, genus-0 general curves by a parametrization certificate

**Signed off by the lead (2026-11-15) as draft v3.** Definitions (computable) and statements (`sorry`);
the statement-level controls C1–C4 at the end are proved (the reviews' controls).

* **G0F-D1** `RExpr`, `Node`, `G0FInput`: the user's integrand, translated syntactically
  (`b^{p/q} ↦ pow (root i) p`, node `i = (b, q)`; no combining of radicals).
* **G0F-D2** `AL`, the radical algebra `A = ℚ(x)[T₀,…,T_{k−1}]/(Tᵢ^{qᵢ} − baseᵢ)` as nested
  lists (level `j + 1` = polynomials in `T_j` of degree `< q_j` over level `j`), its operations,
  and `RExpr.evalA` (inverses: exact at level 0, else a witness `u` with `u·e = 1`).
* **G0F-D3** `Factor`, `G0FCert`: the witnesses (inverse witnesses; for each factor `F_j`, its
  coordinate `coord_j` and parametrization `X_j`, `W_j`).
* **G0F-D4** `checkParamF`, `checkG0F`: `Π_j F_j(E) = 0` in `A`, and for every `j`,
  `F_j(X_j, W_j) = 0`, `coord_j(X_j, W_j) = t`, `deg X_j = deg F_j ≥ 1`.
* **G0F-D5** `G0FResult`, `runG0F`: the run; each factor's `W_j·X_j′` by v1's `risch` on
  `Tower.base` (rational integration).
* **G0F-D6** `G0FRealization`, `RExpr.evalL`: what the input means in a differential field `L`:
  `x′ = 1`, and **each node takes any root** (`rᵢ^{qᵢ} = baseᵢ`, no branch chosen).
* **G0F-D7** `G0FResult.Holds`: the meaning, with **the source equation** `ρ(W_j) = E`.
-/

set_option linter.unusedSectionVars false

namespace Risch.G0F

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## G0F-D1: the source -/

/-- **G0F-D1.** An integrand in `x` and radical nodes. `root i` is node `i`'s value; a power
`b^{p/q}` is written `pow (root i) p` (or `inv (pow (root i) (-p))`) with node `i = (b, q)`. -/
inductive RExpr where
  | x
  | rat (q : ℚ)
  | add (a b : RExpr)
  | neg (a : RExpr)
  | mul (a b : RExpr)
  | inv (a : RExpr)
  | pow (a : RExpr) (k : ℕ)
  | root (i : ℕ)
  deriving Repr, Inhabited

/-- **G0F-D1.** A radical node: a value `r` with `r^q = base`; `base` may use earlier nodes. -/
structure Node where
  base : RExpr
  q : ℕ
  deriving Repr, Inhabited

/-- **G0F-D1.** The problem: the nodes, in order, and the integrand. All of it is the user's
input as translated syntactically (no witness). -/
structure G0FInput where
  nodes : List Node
  f : RExpr
  deriving Repr, Inhabited

/-- The largest node index an expression uses, plus one (`0`: none). -/
def RExpr.refs : RExpr → ℕ
  | .x | .rat _ => 0
  | .add a b | .mul a b => max a.refs b.refs
  | .neg a | .inv a | .pow a _ => a.refs
  | .root i => i + 1

/-! ## G0F-D2: the radical algebra -/

/-- **G0F-D2.** An element of the radical algebra, read at a level `j` (passed separately):
level 0 is `c a`, `a ∈ ℚ(x)` (`Lvl 0`); level `j + 1` is `p cs`, a polynomial in `T_j` (the
coefficient list, ascending) over level `j`. A `c a` read at a higher level is the constant `a`. -/
inductive AW where
  | c (a : Lvl 0)
  | p (cs : List AW)
  deriving Inhabited

namespace AW

/-- The constant `a` at level `j`. -/
def const : ℕ → Lvl 0 → AW
  | 0, a => .c a
  | j + 1, a => .p [const j a]

def zero (j : ℕ) : AW := const j 0
def one (j : ℕ) : AW := const j 1

/-- The coefficient list of an element read at level `j + 1`. -/
def coeffs (j : ℕ) : AW → List AW
  | .c a => [const j a]
  | .p cs => cs

/-- The level-0 value of an element read at level 0. -/
def val0 : AW → Lvl 0
  | .c a => a
  | .p _ => 0

def add : ℕ → AW → AW → AW
  | 0, a, b => .c (a.val0 + b.val0)
  | j + 1, a, b =>
    let u := a.coeffs j
    let v := b.coeffs j
    .p ((List.range (max u.length v.length)).map fun i => add j (u.getD i (zero j)) (v.getD i (zero j)))

def neg : ℕ → AW → AW
  | 0, a => .c (-a.val0)
  | j + 1, a => .p ((a.coeffs j).map (neg j))

def isZero : ℕ → AW → Bool
  | 0, a => decide (a.val0 = 0)
  | j + 1, a => (a.coeffs j).all (isZero j)

/-- The level-0 value, if every coefficient of a positive power of every `T` is zero. -/
def toBase? : ℕ → AW → Option (Lvl 0)
  | 0, a => some a.val0
  | j + 1, a =>
    let u := a.coeffs j
    if (u.drop 1).all (isZero j) then toBase? j (u.getD 0 (zero j)) else none

/-- **Multiplication** at level `j`, given the indices `qs k` and the bases `bs.getD k` (node
`k`'s base, read at level `k`). After the plain product, `T_j^{q+m}` is replaced by
`base_j·T_j^m`, from the top down. -/
def mul (qs : ℕ → ℕ) (bs : List AW) : ℕ → AW → AW → AW
  | 0, a, b => .c (a.val0 * b.val0)
  | j + 1, a, b =>
    let u := a.coeffs j
    let v := b.coeffs j
    let q := qs j
    let base := bs.getD j (zero j)
    let prod : List AW := (List.range (u.length + v.length - 1)).map fun k =>
      ((List.range (k + 1)).map fun i => mul qs bs j (u.getD i (zero j)) (v.getD (k - i) (zero j))).foldl
        (add j) (zero j)
    let red := (List.range prod.length).foldl (fun (w : List AW) _ =>
      if w.length ≤ q then w else
        let d := w.length - 1
        let c := w.getD d (zero j)
        let w' := w.take d
        (List.range (max w'.length (d - q + 1))).map fun i =>
          if i = d - q then add j (w'.getD i (zero j)) (mul qs bs j c base) else w'.getD i (zero j)) prod
    .p red

/-- `T_i` at level `j` (`i < j`; else `0`). -/
def gen : ℕ → ℕ → AW
  | 0, _ => .c 0
  | j + 1, i => if i = j then .p [zero j, one j] else .p [gen j i]

/-- `e^k`. -/
def npow (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) (e : AW) (k : ℕ) : AW :=
  (List.range k).foldl (fun acc _ => mul qs bs j acc e) (one j)

/-- `Σ cᵢ eⁱ` (Horner), `cᵢ ∈ ℚ(x)`. -/
def evalPoly (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) (cs : List (Lvl 0)) (e : AW) : AW :=
  cs.foldr (fun c acc => add j (const j c) (mul qs bs j acc e)) (zero j)

end AW

/-- **G0F-D2.** The value of an expression at level `j`, consuming inverse witnesses (in
evaluation order). An inverse is exact when the value is in level 0 (and nonzero); otherwise the
next witness `u` must satisfy `u·v = 1`. `none` on a failed inverse or a node `≥ j`. -/
def RExpr.evalA (qs : ℕ → ℕ) (bs : List AW) (j : ℕ) : RExpr → StateT (List AW) Option AW
  | .x => pure (AW.const j (Lvl.x 0))
  | .rat q => pure (AW.const j (q : Lvl 0))
  | .add a b => do pure (AW.add j (← a.evalA qs bs j) (← b.evalA qs bs j))
  | .neg a => do pure (AW.neg j (← a.evalA qs bs j))
  | .mul a b => do pure (AW.mul qs bs j (← a.evalA qs bs j) (← b.evalA qs bs j))
  | .pow a k => do pure (AW.npow qs bs j (← a.evalA qs bs j) k)
  | .root i => if i < j then pure (AW.gen j i) else failure
  | .inv a => do
    let v ← a.evalA qs bs j
    match AW.toBase? j v with
    | some c => if c = 0 then failure else pure (AW.const j c⁻¹)
    | none => do
      match (← get) with
      | [] => failure
      | u :: rest =>
        set rest
        if AW.isZero j (AW.add j (AW.mul qs bs j u v) (AW.const j (-1))) then pure u
        else failure

/-- The node indices. -/
def qsOf (nodes : List Node) : ℕ → ℕ := fun i => (nodes.getD i default).q

/-- **G0F-D2.** The bases, node by node: node `k`'s base at level `k` (with the bases before it),
consuming inverse witnesses; `none` if one fails. -/
def basesOf (nodes : List Node) : StateT (List AW) Option (List AW) :=
  (List.range nodes.length).foldlM (fun bs k => do
    let b ← (nodes.getD k default).base.evalA (qsOf nodes) bs k
    pure (bs ++ [b])) []

/-- **G0F-D2.** The bases, then the integrand at the top level `k = #nodes`. -/
def evalAll (inp : G0FInput) : StateT (List AW) Option (List AW × AW) := do
  let bs ← basesOf inp.nodes
  let e ← inp.f.evalA (qsOf inp.nodes) bs inp.nodes.length
  pure (bs, e)

/-! ## G0F-D3: the witnesses -/

/-- **G0F-D3.** One factor `F(x, w) = Σ cᵢ(x) wⁱ` with its parametrization `x = X(s)`,
`w = W(s)` and coordinate `s = Σ coordᵢ(x) wⁱ`. -/
structure Factor where
  F : List (Lvl 0)
  coord : List (Lvl 0)
  X : Lvl 0
  W : Lvl 0

/-- **G0F-D3.** The certificate: inverse witnesses (bases first, then the integrand, in
evaluation order) and the factors. Every field is a witness; nothing here is problem data. -/
structure G0FCert where
  invs : List AW
  factors : List Factor

/-! ## G0F-D4: the checkers -/

/-- `natDegree` of a coefficient list (its last nonzero entry). -/
def degW (F : List (Lvl 0)) : ℕ := (F.length - 1 - ((F.reverse.takeWhile (· = 0)).length))

/-- **G0F-D4.** The parametrization check (ADR 0009's `checkParam` with `Yⁿ = a(X)` replaced by
`F(X, W) = 0`): `F(X, W) = 0`, `coord(X, W) = s`, `deg X = deg_w F ≥ 1`. -/
def checkParamF (fa : Factor) : Bool :=
  let n := degW fa.F
  decide (1 ≤ n) &&
  decide (((fa.F.zipIdx.map fun p => subst fa.X p.1 * fa.W ^ p.2).sum) = 0) &&
  decide (evalCoord fa.coord fa.X fa.W = Lvl.x 0) &&
  decide (degX fa.X = n)

/-- **G0F-D4.** The certificate checker: nodes well formed (`q ≥ 2`, the base uses only earlier
nodes), the bases and the integrand evaluate in `A` (all inverse witnesses used), the factors'
product annihilates the integrand in `A`, and every factor passes `checkParamF`. -/
def checkG0F (inp : G0FInput) (c : G0FCert) : Bool :=
  let k := inp.nodes.length
  let qs := qsOf inp.nodes
  (List.range k).all (fun i => decide (2 ≤ qs i) && decide ((inp.nodes.getD i default).base.refs ≤ i)) &&
  decide (inp.f.refs ≤ k) && !c.factors.isEmpty &&
  match (evalAll inp).run c.invs with
  | some ((bs, e), []) =>
    AW.isZero k ((c.factors.map fun fa => AW.evalPoly qs bs k fa.F e).foldl (AW.mul qs bs k) (AW.one k)) &&
    c.factors.all checkParamF
  | _ => false

/-! ## G0F-D5: the run -/

/-- **G0F-D5.** Why the run refused: no certificate, a rejected one, or (never, S7) a factor whose
rational integral v1 did not answer `integral`. -/
inductive RefuseReason where
  | noCertificate
  | certificateRejected
  | rationalNotIntegral
  deriving DecidableEq, Repr

/-- **G0F-D5.** A factor's rational integrand `W·X′` (in `s`; `Tower.base`'s derivation is
`d/ds`). -/
def gF (fa : Factor) : Lvl 0 := fa.W * Tower.base.D fa.X

/-- **G0F-D5 (v2, review L-2).** A v1 certificate for `W·X′` **with its check**: answers carry
`checkTowerIntegral … = true`, as G0's answers carry v1's `RischResult`. -/
abbrev CheckedIC (fa : Factor) :=
  {ic : TowerIntegralCert Tower.base (gF fa) // checkTowerIntegral Tower.base (gF fa) ic = true}

/-- **G0F-D5.** The answer: `integral`, with each factor's checked v1 certificate. -/
inductive G0FResult (inp : G0FInput) where
  | integral (c : G0FCert) (hc : checkG0F inp c = true) (ics : List (Σ fa : Factor, CheckedIC fa))
  | refused (why : RefuseReason)

/-- The checked certificate of an `integral` answer. -/
def icOf? {n : ℕ} {T : Tower n} {g : Lvl n} :
    RischResult T g → Option {ic : TowerIntegralCert T g // checkTowerIntegral T g ic = true}
  | .integral ic h => some ⟨ic, h⟩
  | _ => none

/-- The checked integral certificates of the factors' `W·X′` (v1's `risch` on `Tower.base`). -/
def ratIntegrals (fas : List Factor) : Option (List (Σ fa : Factor, CheckedIC fa)) :=
  fas.mapM fun fa => ((icOf? (risch Tower.base (gF fa))).map fun ic =>
    (⟨fa, ic⟩ : Σ fa : Factor, CheckedIC fa))

/-- **G0F-D5.** The run, for any (untrusted) producer. -/
def runG0F (prod : G0FInput → Option G0FCert) (inp : G0FInput) : G0FResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hc : checkG0F inp c = true then
      match ratIntegrals c.factors with
      | some ics => .integral c hc ics
      | none => .refused .rationalNotIntegral
    else .refused .certificateRejected

def G0FResult.tag {inp : G0FInput} : G0FResult inp → String
  | .integral .. => "integral"
  | .refused .noCertificate => "refused:noCertificate"
  | .refused .certificateRejected => "refused:certificateRejected"
  | .refused .rationalNotIntegral => "refused:rationalNotIntegral"

/-! ## G0F-D6: realizations (what the input means) -/

universe u

/-- **G0F-D6.** The value of an expression in a field, given `x` and the node values `r`. The
inverse is the field inverse (`checkG0F` excludes inverting zero: an inverse is exact and nonzero
at level 0, or has a witness `u·v = 1` in `A`). -/
def RExpr.evalL {L : Type u} [Field L] (x : L) (r : ℕ → L) : RExpr → L
  | .x => x
  | .rat q => (q : L)
  | .add a b => a.evalL x r + b.evalL x r
  | .neg a => -a.evalL x r
  | .mul a b => a.evalL x r * b.evalL x r
  | .inv a => (a.evalL x r)⁻¹
  | .pow a k => a.evalL x r ^ k
  | .root i => r i

/-- **G0F-D6 (v2, review L-5).** An element of `A` read in a field `L`: level 0 through `ev`,
level `j + 1` as `Σᵢ cᵢ·r_j^i`. (The evaluation `A → L` of S1.) -/
def AW.toL {L : Type u} [Field L] (ev : Lvl 0 →+* L) (r : ℕ → L) : ℕ → AW → L
  | 0, a => ev a.val0
  | j + 1, a => ((a.coeffs j).zipIdx.map fun p => AW.toL ev r j p.1 * r j ^ p.2).sum

/-- **G0F-D6. A realization**, over the constants `C`: `ℚ(x) ⊆ L` with `x′ = 1`, and a value
`rᵢ` for every node with `rᵢ^{qᵢ} = baseᵢ` (evaluated in `x` and the earlier values). **No branch
is chosen:** any root is a realization. Constants are `C`. -/
structure G0FRealization (inp : G0FInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  x_deriv : (ev (Lvl.x 0))′ = 1
  r : ℕ → L
  rad : ∀ i < inp.nodes.length,
    r i ^ (inp.nodes.getD i default).q = (inp.nodes.getD i default).base.evalL (ev (Lvl.x 0)) r
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The integrand's value in a realization. -/
def G0FRealization.srcVal {inp : G0FInput} (R : G0FRealization inp C L) : L :=
  inp.f.evalL (R.ev (Lvl.x 0)) R.r

/-- `F(x, w)` in `L`, with `F`'s coefficients read by `ev`. -/
def Factor.evalAt (fa : Factor) (ev : Lvl 0 →+* L) (w : L) : L :=
  (fa.F.zipIdx.map fun p => ev p.1 * w ^ p.2).sum

/-- `coord(x, w)` in `L`: the coordinate map's value at `s`. -/
def Factor.coordAt (fa : Factor) (ev : Lvl 0 →+* L) (w : L) : L :=
  (fa.coord.zipIdx.map fun p => ev p.1 * w ^ p.2).sum

/-! ## G0F-D7: the meaning -/

/-- **G0F-D7 (v2: one certificate's clause, named).** In `R`, the factor `fa` with the v1
certificate `ic` reads the integrand: `F(x, E) = 0`, and some `ρ : ℚ(s) → L` has `ρ(X) = x` and
**`ρ(W) = E` (the source equation)**, along which `E` is the certificate's value (`certVal`). -/
def CertHolds {inp : G0FInput} (R : G0FRealization inp C L) (fa : Factor)
    (ic : TowerIntegralCert Tower.base (gF fa)) : Prop :=
  fa.evalAt R.ev R.srcVal = 0 ∧
    ∃ ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = R.srcVal ∧ R.srcVal = certVal C ρ ic

/-- **G0F-D7. What an answer means** in a realization `R`: `integral` — some answered factor's
clause holds; `refused` — nothing. -/
def G0FResult.Holds {inp : G0FInput} (R : G0FRealization inp C L) : G0FResult inp → Prop
  | .integral _ _ ics => ∃ p ∈ ics, CertHolds R p.1 p.2.1
  | .refused _ => True

/-! ## Statements (for sign-off; `sorry`) -/

/-- **S1 (v2, review L-5: the hom lemma).** If the bases read in `L` are the node values' powers
(`toL(baseᵢ) = rᵢ^{qᵢ}` for `i < j`), the evaluation `A → L` at level `j` is a ring hom on
representatives: it respects `add`, `mul`, constants, the generators and `evalPoly`, and sends
every representative that `isZero` accepts to `0`. -/
theorem toL_hom (ev : Lvl 0 →+* L) (r : ℕ → L) (qs : ℕ → ℕ) (bs : List AW) (j : ℕ)
    (hq : ∀ i < j, 1 ≤ qs i)
    (hb : ∀ i < j, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qs i) :
    (∀ a b, AW.toL ev r j (AW.add j a b) = AW.toL ev r j a + AW.toL ev r j b) ∧
    (∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b) ∧
    (∀ c, AW.toL ev r j (AW.const j c) = ev c) ∧
    (∀ i < j, AW.toL ev r j (AW.gen j i) = r i) ∧
    (∀ cs e, AW.toL ev r j (AW.evalPoly qs bs j cs e) =
      (cs.zipIdx.map fun p => ev p.1 * AW.toL ev r j e ^ p.2).sum) ∧
    (∀ a, AW.isZero j a = true → AW.toL ev r j a = 0) := by
  sorry

/-- **S1b (the evaluation reads the realization).** With well-formed nodes and the bases and the
integrand evaluating in `A` (all witnesses used), in every realization the bases read as
`rᵢ^{qᵢ}` and the integrand as `srcVal`. -/
theorem evalAll_realize {inp : G0FInput} {invs : List AW} {bs : List AW} {e : AW}
    (h : (evalAll inp).run invs = some ((bs, e), []))
    (hwf : (List.range inp.nodes.length).all (fun i => decide (2 ≤ qsOf inp.nodes i) &&
      decide ((inp.nodes.getD i default).base.refs ≤ i)) = true)
    (R : G0FRealization inp C L) :
    (∀ i < inp.nodes.length, AW.toL R.ev R.r i (bs.getD i (AW.zero i)) =
      R.r i ^ qsOf inp.nodes i) ∧
    AW.toL R.ev R.r inp.nodes.length e = R.srcVal := by
  sorry

/-- **S2 (every branch lands on a certified factor).** A passing certificate: in every
realization, the integrand's value is a root of one of the factors. (From S1 and S1b.) -/
theorem annihilated {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (R : G0FRealization inp C L) : ∃ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 := by
  sorry

/-- **S3 (a certified factor is irreducible).** `checkParamF` ⇒ `F` irreducible over `ℚ(x)`
(ADR 0009's G1b with `F` for `Yⁿ − a`). S4 needs only this (review L-3). -/
theorem checkParamF_irreducible {fa : Factor} (h : checkParamF fa = true) :
    Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *
      Polynomial.X ^ p.2).sum : Polynomial (RatFunc ℚ)) := by
  sorry

/-- **S4 (the source equation pins `ρ`).** For a certified factor and any root `w` of `F(x, ·)`
in a realization, exactly one ring hom `ρ : ℚ(s) → L` has `ρ(X) = x` and `ρ(W) = w`; it sends
`s ↦ coord(x, w)`. (ADR 0009's `IsParam.realize` and `checkParam_unique`, with `F`.) -/
theorem paramF_pins {inp : G0FInput} {fa : Factor} (h : checkParamF fa = true)
    (R : G0FRealization inp C L) (w : L) (hw : fa.evalAt R.ev w = 0) :
    ∃! ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = w := by
  sorry

/-- **S5 (soundness).** Every answer holds in every realization, for every producer. -/
theorem runG0F_sound (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) : (runG0F prod inp).Holds R := by
  sorry

/-- **S6 (an `integral` answer is elementary).** -/
theorem runG0F_hasElementaryIntegral (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) {c : G0FCert} {hc : checkG0F inp c = true}
    {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) :
    HasElementaryIntegral L R.srcVal := by
  sorry

/-- **S7 (totality).** A passing certificate is never refused: v1's `risch` answers `integral` on
every `W·X′` (rational integration on `Tower.base`). -/
theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) (c : G0FCert)
    (hp : prod inp = some c) (hc : checkG0F inp c = true) :
    ∃ ics, runG0F prod inp = .integral c hc ics := by
  sorry

/-- **S8 (v2, review M-1: ADR 0028 X-S9's form; the meaning reads the run's certificate).** If an
answer of the run holds in `R`, then for some answered factor `F(x, E) = 0`, the coordinate map
exists (`∃ ρ, ρ(s) = coord(x, E)`; v3, re-review N-4), and `E` is that factor's **run**
certificate's value along it: a `ρ`-free reading, never another branch's. -/
theorem holds_reads (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L)
    (h : (runG0F prod inp).Holds R) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      (∃ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal) ∧
      ∀ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal →
        R.srcVal = certVal C ρ p.2.1 := by
  sorry

/-- **S8b (v2, review M-1: ADR 0028 X-S10's form; the `∀ ρ` half).** For an answer of the run, in
every realization, some answered factor has `F(x, E) = 0`, and **every** `ρ` with the source
equation reads `E` as its certificate's value. -/
theorem holds_forall (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      ∀ ρ : Lvl 0 →+* L, ρ p.1.X = R.ev (Lvl.x 0) → ρ p.1.W = R.srcVal →
        R.srcVal = certVal C ρ p.2.1 := by
  sorry

/-- **S9 (provenance).** The answer's certificates are v1's on the factors' `W·X′`, in order:
`runG0F`'s `integral` carries exactly `ratIntegrals c.factors`. -/
theorem runG0F_integral_eq (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics} (he : runG0F prod inp = .integral c hc ics) :
    prod inp = some c ∧ ratIntegrals c.factors = some ics := by
  sorry

/-- **S10 (v2, review H-1: non-vacuity).** For every input that `checkG0F` accepts (with some
certificate) and every algebraically closed `C` of characteristic 0, a realization exists. (The
nodes adjoined one at a time as algebraic elements over `C(x)`, `r = 0` for a zero base; the
derivation extends uniquely; the constants stay `C`.) -/
theorem exists_g0fRealization {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (G0FRealization inp C L) := by
  sorry

/-! ## Statement-level controls (proved; checklist 2b; the v1 review's C1–C3, adapted to v2)

Problem `3·√x`: node `(x, 2)`, `f = 3·root 0`. One factor `F = w² − 9x`, `X = s²`, `W = 3s`,
`coord = s = w/3`. The run's v1 certificate for `W·X′ = 6s²` is `v = 2s³` (`icH`; `#guard`ed in
Appendix B §4). The forgery `icN` is `v = −2s³`, the antiderivative read on the other branch
(`σ : s ↦ −s`); v1's check rejects it, so in v2 it cannot be an answer (L-2), and the controls are
stated on the meaning's clause `CertHolds`. -/

namespace Ctl

abbrev xx : Lvl 0 := Lvl.x 0
def I7 : G0FInput := ⟨[⟨.x, 2⟩], .mul (.rat 3) (.root 0)⟩
def fa : Factor := ⟨[-9 * xx, 0, 1], [0, 1/3], xx ^ 2, 3 * xx⟩
def C7 : G0FCert := ⟨[], [fa]⟩
def icH : TowerIntegralCert Tower.base (gF fa) := ⟨xx ^ 3 + xx ^ 3, [], []⟩
def icN : TowerIntegralCert Tower.base (gF fa) := ⟨-(xx ^ 3 + xx ^ 3), [], []⟩
def sg : Lvl 0 := -xx

/-- D7's clause without the source equation `ρ(W) = E` (ADR 0028 v1's shape). -/
def CertHoldsW {inp : G0FInput} (R : G0FRealization inp C L) (fa : Factor)
    (ic : TowerIntegralCert Tower.base (gF fa)) : Prop :=
  fa.evalAt R.ev R.srcVal = 0 ∧
    ∃ ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ R.srcVal = certVal C ρ ic

/-- `2·a·a′ = 1` from `a² = x`, `x′ = 1`. -/
lemma two_a_da (a xL : L) (h : a ^ 2 = xL) (hd : xL′ = 1) : 2 * a * a′ = 1 := by
  rw [← hd, ← h, Derivation.leibniz_pow]
  simp [nsmul_eq_mul, smul_eq_mul]
  ring

lemma certVal_v (ρ : Lvl 0 →+* L) (ic : TowerIntegralCert Tower.base (gF fa))
    (hl : ic.logs = []) (hr : ic.roots = []) : certVal C ρ ic = (ρ ic.v)′ := by
  simp [certVal, hl, hr]

lemma certVal_H (R : G0FRealization I7 C L) (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) :
    certVal C ρ icH = 3 * ρ xx := by
  have h2 := two_a_da (ρ xx) _ (by rw [← map_pow]; exact hX) R.x_deriv
  rw [certVal_v ρ icH rfl rfl]
  simp only [icH, map_add, map_pow, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (3 * ρ xx) * h2

lemma certVal_N (R : G0FRealization I7 C L) (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) :
    certVal C ρ icN = -(3 * ρ xx) := by
  have h2 := two_a_da (ρ xx) _ (by rw [← map_pow]; exact hX) R.x_deriv
  rw [certVal_v ρ icN rfl rfl]
  simp only [icN, map_neg, map_add, map_pow, Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  linear_combination (-(3 * ρ xx)) * h2

/-- **C1 (the forgery satisfies the weaker meaning).** Given any `ρ` reading `x` and `E` (S4
gives one), the clause without the source equation holds for `icN`, through `ρ ∘ σ`. -/
theorem holdsW_forged (R : G0FRealization I7 C L)
    (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) (hW : ρ (3 * xx) = R.srcVal)
    (hd : 1 ≤ degX sg) (hsX : subst sg (xx ^ 2) = xx ^ 2) (hsx : subst sg xx = -xx) :
    CertHoldsW R fa icN := by
  refine ⟨?_, ρ.comp (substHom sg hd), ?_, ?_⟩
  · have ha : (ρ xx) ^ 2 = R.ev xx := by rw [← map_pow]; exact hX
    rw [← hW]
    simp [Factor.evalAt, fa, List.zipIdx, map_ofNat]
    rw [← ha]; ring
  · show ρ (subst sg (xx ^ 2)) = _
    rw [hsX, hX]
  · rw [certVal_N R _ (by show ρ (subst sg (xx ^ 2)) = _; rw [hsX, hX])]
    show R.srcVal = -(3 * ρ (subst sg xx))
    rw [hsx, map_neg, ← hW, map_mul, map_ofNat]; ring

/-- **C2 (D7 rejects the forgery).** In every realization of `3·√x`, D7's clause fails for
`icN`: the source equation forces `ρ(s) = E/3`, and then `certVal = −E ≠ E`. -/
theorem holds_forged_false (R : G0FRealization I7 C L) : ¬ CertHolds R fa icN := by
  have : CharZero L := charZero_of_injective_algebraMap (R := C) (algebraMap C L).injective
  rintro ⟨-, ρ, hX, hW, hE⟩
  have hX' : ρ (xx ^ 2) = R.ev xx := hX
  rw [certVal_N R ρ hX'] at hE
  have hW' : ρ (3 * xx) = R.srcVal := hW
  rw [map_mul] at hW'
  have h3 : (ρ 3 : L) = 3 := map_ofNat ρ 3
  rw [h3] at hW'
  have h0 : ρ xx = 0 := by
    have : (6 : L) * ρ xx = 0 := by linear_combination hE + hW'
    rcases mul_eq_zero.mp this with h | h
    · norm_num at h
    · exact h
  have : R.ev xx = 0 := by rw [← hX', map_pow, h0]; ring
  have hd := R.x_deriv
  rw [show R.ev (Lvl.x 0) = R.ev xx from rfl, this, map_zero] at hd
  exact zero_ne_one hd

/-- **C3 (D7 accepts the run's certificate)**, given a `ρ` with the source equation. -/
theorem holds_honest (R : G0FRealization I7 C L)
    (ρ : Lvl 0 →+* L) (hX : ρ (xx ^ 2) = R.ev xx) (hW : ρ (3 * xx) = R.srcVal) :
    CertHolds R fa icH := by
  refine ⟨?_, ρ, hX, hW, ?_⟩
  · have ha : (ρ xx) ^ 2 = R.ev xx := by rw [← map_pow]; exact hX
    rw [← hW]
    simp [Factor.evalAt, fa, List.zipIdx, map_ofNat]
    rw [← ha]; ring
  · rw [certVal_H R ρ hX, ← hW, map_mul, map_ofNat]

/-- **C4 (the re-review's; v3, N-2).** With the run's (checked) certificate, the clause without
the source equation already implies `CertHolds`: `E = certVal(ρ, icH)` forces `ρ(W) = E`. So for
answers the source equation is implied (defense in depth with `CheckedIC`); its negative control,
the same implication for the forgery `icN` (`C4neg`, Appendix C), does not compile. -/
theorem weak_imp_strong_honest (R : G0FRealization I7 C L) (h : CertHoldsW R fa icH) :
    CertHolds R fa icH := by
  obtain ⟨hF, ρ, hX, hE⟩ := h
  refine ⟨hF, ρ, hX, ?_, hE⟩
  have hX' : ρ (xx ^ 2) = R.ev xx := hX
  rw [hE, certVal_H R ρ hX']
  show ρ (3 * xx) = _
  rw [map_mul, map_ofNat]

end Ctl

end Risch.G0F
```

## Appendix B: the tests (`Helpers.lean` then `Tests.lean`, verbatim; compiled appended to Appendix A)

```lean

/-! Test helpers (ADR 0009's generated-test header: `tl`, `th`, `qq`, `tag`). -/

open Risch Risch.Run Risch.G0 Risch.G0F

/-- `t` (level 0's variable) at level `k`. -/
abbrev tl (k : ℕ) : Lvl k := from0 k (Lvl.x 0)
/-- The generator `θ_j` at level `k` (0 if `j ≥ k`; never used so). -/
def th (k j : ℕ) : Lvl k := (genAt k j).getD 0
/-- A rational constant at level `k`. -/
abbrev qq (k : ℕ) (a : ℚ) : Lvl k := (a : Lvl k)

def tag : {i : G0Input} → G0Result i → String
  | _, .refused .noCertificate => "refused:noCertificate"
  | _, .refused .certificateRejected => "refused:certificateRejected"
  | _, .refused .sourceMismatch => "refused:sourceMismatch"
  | _, .answer _ _ _ (.integral ..) => "integral"
  | _, .answer _ _ _ .notElementary => "notElementary"
  | _, .answer _ _ _ (.unknown (.parametricLogDeriv qs _)) => s!"unknown {qs.length}"
  | _, .answer _ _ _ (.unknown _) => "unknown other"
  | _, .answer _ _ _ (.invalidTower _) => "invalidTower"



/-- (Test helper, v2, review M-2; not for sign-off.) The input as Mathematica text, each node
expanded as `(base)^(1/q)`: printed by Lean from the `G0FInput` the statements speak about, and
compared numerically with the Rubi text by `srccheck.py` (principal branches). `fuel` bounds the
node expansion. -/
def Risch.G0F.RExpr.toMathF (nodes : List Risch.G0F.Node) (k : ℕ) : Risch.G0F.RExpr → String
  | .x => "x"
  | .rat q => s!"({q.num}/{q.den})"
  | .add a b => s!"({toMathF nodes k a} + {toMathF nodes k b})"
  | .neg a => s!"(-({toMathF nodes k a}))"
  | .mul a b => s!"({toMathF nodes k a} * {toMathF nodes k b})"
  | .inv a => s!"(1/({toMathF nodes k a}))"
  | .pow a n => s!"(({toMathF nodes k a})^{n})"
  | .root i =>
    match k with
    | 0 => "Indeterminate"
    | k' + 1 => s!"(({toMathF nodes k' (nodes.getD i default).base})^(1/{(nodes.getD i default).q}))"
termination_by e => (k, sizeOf e)

/-- The printer with fuel `#nodes + 1` (a base names only earlier nodes). -/
def Risch.G0F.RExpr.toMath (e : Risch.G0F.RExpr) (nodes : List Risch.G0F.Node) : String :=
  e.toMathF nodes (nodes.length + 1)

/-! # ADR 0031 draft v2, Appendix B: tests (compiled appended to Appendix A)

Certificate data are untrusted producer output (`g0f_producer.py`) or written by hand. Only
`#guard`s count for the mutation harness. -/

namespace Risch.G0F.Tests
open Risch Risch.Run Risch.G0 Risch.G0F

abbrev xx : Lvl 0 := Lvl.x 0

/-! ## 1. Honest inputs -/

-- (a) `√x·√(4x)`: two branch classes (`w = ±2x`); both factors certified
def I1 : G0FInput := ⟨[⟨.x, 2⟩, ⟨.mul (.rat 4) .x, 2⟩], .mul (.root 0) (.root 1)⟩
def fp : Factor := ⟨[-2 * xx, 1], [xx], xx, 2 * xx⟩
def fm : Factor := ⟨[2 * xx, 1], [xx], xx, -2 * xx⟩
def C1 : G0FCert := ⟨[], [fp, fm]⟩
#guard checkParamF fp
#guard checkParamF fm
#guard checkG0F I1 C1
#guard (runG0F (fun _ => some C1) I1).tag == "integral"
-- the two classes are real: in `A`, `(E − 2x)·(E + 2x) = 0` but neither factor is `0`
def A1 : Option (List AW × AW) := ((evalAll I1).run []).map (·.1)
#guard match A1 with
  | some (bs, e) => !AW.isZero 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fp.F e) &&
      !AW.isZero 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fm.F e) &&
      AW.isZero 2 (AW.mul (qsOf I1.nodes) bs 2 (AW.evalPoly (qsOf I1.nodes) bs 2 fp.F e)
        (AW.evalPoly (qsOf I1.nodes) bs 2 fm.F e))
  | none => false

-- (b) `√(1 + √x)` (nested): one class, `F = w⁴ − 2w² + 1 − x`, `x = (s² − 1)²`, `w = s`
def I2 : G0FInput := ⟨[⟨.x, 2⟩, ⟨.add (.rat 1) (.root 0), 2⟩], .root 1⟩
def f2 : Factor := ⟨[1 - xx, 0, -2, 0, 1], [0, 1], (xx ^ 2 - 1) ^ 2, xx⟩
def C2 : G0FCert := ⟨[], [f2]⟩
#guard checkParamF f2
#guard checkG0F I2 C2
#guard (runG0F (fun _ => some C2) I2).tag == "integral"

-- (c) `1/√(1 + √x)`: an inverse that needs a witness, `T₁⁻¹ = T₁·(1 − T₀)/(1 − x)`
def u3 : AW := .p [.p [.c 0, .c 0], .p [.c (1 / (1 - xx)), .c (-1 / (1 - xx))]]
-- (producer output for `1/Sqrt[1 + Sqrt[x]]`)
def E3I : G0FInput := ⟨[⟨.x, 2⟩, ⟨(.add (.rat (1 : ℚ)) (.root 0)), 2⟩], (.mul (.rat (1 : ℚ)) (.inv (.root 1)))⟩
def E3C : G0FCert := ⟨[(.p [(.p [(.c ((qq 0 (0)))), (.c ((qq 0 (0))))]), (.p [(.c (((qq 0 (-1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))))), (.c (((qq 0 (1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1)))))])])], [⟨[((qq 0 (-1))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))), (qq 0 (0)), ((qq 0 (2))) / ((qq 0 (1) * (tl 0)) + (qq 0 (-1))), (qq 0 (0)), (qq 0 (1))], [(qq 0 (0)), (qq 0 (1)), (qq 0 (0)), (qq 0 (0))], ((qq 0 (1) * (tl 0) ^ 4) + (qq 0 (-2) * (tl 0) ^ 2) + (qq 0 (1))) / ((qq 0 (1) * (tl 0) ^ 4)), (qq 0 (1) * (tl 0))⟩]⟩
#guard checkG0F E3I E3C
#guard (runG0F (fun _ => some E3C) E3I).tag == "integral"

-- (d) degenerate integrands: `0`, a constant, `x` (no nodes): `F = w − c(x)`, `X = s`, `W = c(s)`
def I4 : G0FInput := ⟨[], .rat 0⟩
def f4 : Factor := ⟨[0, 1], [xx], xx, 0⟩
#guard checkG0F I4 ⟨[], [f4]⟩
#guard (runG0F (fun _ => some ⟨[], [f4]⟩) I4).tag == "integral"
def I5 : G0FInput := ⟨[], .rat 3⟩
#guard checkG0F I5 ⟨[], [⟨[-3, 1], [xx], xx, 3⟩]⟩
def I6 : G0FInput := ⟨[], .x⟩
#guard checkG0F I6 ⟨[], [⟨[-xx, 1], [xx], xx, xx⟩]⟩

-- `neg`, `pow` and an inverse in level 0
#guard checkG0F ⟨[], .neg .x⟩ ⟨[], [⟨[xx, 1], [xx], xx, -xx⟩]⟩
#guard checkG0F ⟨[], .pow .x 2⟩ ⟨[], [⟨[-xx ^ 2, 1], [xx], xx, xx ^ 2⟩]⟩
#guard checkG0F ⟨[], .inv .x⟩ ⟨[], [⟨[-1 / xx, 1], [xx], xx, 1 / xx⟩]⟩
#guard checkG0F ⟨[⟨.x, 2⟩], .pow (.root 0) 3⟩ ⟨[], [⟨[-xx ^ 3, 0, 1], [0, 1 / xx], xx ^ 2, xx ^ 3⟩]⟩

-- trailing zero coefficients are the same polynomial (honest; `degW` ignores them)
#guard checkG0F I1 ⟨[], [⟨[-2 * xx, 1, 0, 0], [xx], xx, 2 * xx⟩, fm]⟩

/-! ## 2. Forgeries (rule 9b) and negative controls (rule 9) -/

-- one branch class only: the product does not annihilate `E` in `A`
#guard !checkG0F I1 ⟨[], [fp]⟩
#guard !checkG0F I1 ⟨[], [fm]⟩
-- no factor at all (the empty product is `1`)
#guard !checkG0F I1 ⟨[], []⟩
-- a zero factor makes the product `0` (annihilation vacuous): refused by `deg F ≥ 1`
def fzero : Factor := ⟨[0], [xx], xx, 0⟩
#guard !checkG0F I1 ⟨[], [fp, fzero]⟩
#guard match A1 with
  | some (bs, e) => AW.isZero 2 ((([fp, fzero].map fun fa => AW.evalPoly (qsOf I1.nodes) bs 2 fa.F e)).foldl
      (AW.mul (qsOf I1.nodes) bs 2) (AW.one 2))
  | none => false
-- a nonzero constant factor: `deg F = 0`
#guard !checkParamF ⟨[1], [xx], xx, 0⟩
-- a reducible factor `w² − x²` with the parametrization of one root (`X = s`, `W = s`):
-- `F(X, W) = 0` and the coordinate hold, `deg X = 1 ≠ 2` refuses it
def fred : Factor := ⟨[-xx ^ 2, 0, 1], [xx, 0], xx, xx⟩
#guard !checkParamF fred
#guard ((fred.F.zipIdx.map fun p => subst fred.X p.1 * fred.W ^ p.2).sum) = 0
#guard evalCoord fred.coord fred.X fred.W = Lvl.x 0
-- a non-birational parametrization of `f2` (`s ↦ s²`): `F(X, W) = 0` holds; refused by the
-- coordinate (`coord = w` gives `s²`, not `s`; review L-3), and `deg X = 8 ≠ 4` as well
def f2nb : Factor := ⟨f2.F, [0, 1], (xx ^ 4 - 1) ^ 2, xx ^ 2⟩
#guard !checkParamF f2nb
#guard ((f2nb.F.zipIdx.map fun p => subst f2nb.X p.1 * f2nb.W ^ p.2).sum) = 0
-- a wrong coordinate (`s ↦ 2s`)
#guard !checkParamF ⟨f2.F, [0, 2], f2.X, f2.W⟩
-- another curve's parametrization
#guard !checkParamF ⟨f2.F, fp.coord, fp.X, fp.W⟩
-- a degenerate parametrization `X = W = 0`
#guard !checkParamF ⟨f2.F, [0, 1], 0, 0⟩
-- inverse witnesses: perturbed, missing, extra
#guard !checkG0F E3I ⟨[.p [.p [.c 0, .c 0], .p [.c (2 / (1 - xx)), .c (-1 / (1 - xx))]]], E3C.factors⟩
#guard !checkG0F E3I ⟨E3C.invs ++ [u3], E3C.factors⟩
#guard !checkG0F E3I ⟨[], E3C.factors⟩
#guard !checkG0F I2 ⟨[u3], [f2]⟩
-- nodes: index `q < 2`; a base that uses a later node; an out-of-range node in the integrand
#guard !checkG0F ⟨[⟨.x, 1⟩], .root 0⟩ ⟨[], [⟨[-xx, 1], [xx], xx, xx⟩]⟩
#guard !checkG0F ⟨[⟨.root 1, 2⟩, ⟨.x, 2⟩], .root 1⟩ ⟨[], [f2]⟩
#guard !checkG0F ⟨[⟨.x, 2⟩], .root 1⟩ ⟨[], [f2]⟩
-- inverting zero
#guard !checkG0F ⟨[], .inv (.rat 0)⟩ ⟨[], [f4]⟩
-- a non-reduced algebra (`T² = 0`): no witness inverts `T`
#guard !checkG0F ⟨[⟨.rat 0, 2⟩], .inv (.root 0)⟩ ⟨[.p [.c 0, .c 1]], [f4]⟩

-- (mutation run 1) forgeries isolating single conjuncts
-- a zero factor with a constant `X` passes everything but `deg F ≥ 1` (M8)
def fzero2 : Factor := ⟨[0], [0, 1], 0, xx⟩
#guard !checkParamF fzero2
#guard ((fzero2.F.zipIdx.map fun p => subst fzero2.X p.1 * fzero2.W ^ p.2).sum) = 0 &&
  evalCoord fzero2.coord fzero2.X fzero2.W = Lvl.x 0 && degX fzero2.X = degW fzero2.F
#guard !checkG0F I1 ⟨[], [fp, fzero2]⟩
-- a parametrization off the curve with the right coordinate and degree (M9)
def foff : Factor := ⟨[-2 * xx, 1], [xx], xx, 3 * xx⟩
#guard !checkParamF foff
#guard evalCoord foff.coord foff.X foff.W = Lvl.x 0 && degX foff.X = degW foff.F
-- a bogus inverse witness (`0`) turns `1/√(1 + √x)` into `0`, which `F = w` would certify (M14)
#guard !checkG0F E3I ⟨[.c 0], [f4]⟩
#guard checkParamF f4

-- the run's refusals
#guard (runG0F (fun _ => none) I1).tag == "refused:noCertificate"
#guard (runG0F (fun _ => some ⟨[], [fp]⟩) I1).tag == "refused:certificateRejected"

/-! ## 3. Statement-level control (ADR 0028 H-1's lesson): the source equation pins `ρ`

For `F = w² − x` (`√x`), `X = s²`, `W = s`, the deck map `σ : s ↦ −s` fixes `X` and negates `W`.
Without the source equation `ρ(W) = E`, the meaning's `∃ ρ` admits `ρ ∘ σ` as well as `ρ`, so it
would hold for a certificate read on the other branch; with it, `ρ` is unique (S4, S8). -/

def fSq : Factor := ⟨[-xx, 0, 1], [0, 1], xx ^ 2, xx⟩
def sig : Lvl 0 := -Lvl.x 0
#guard checkParamF fSq
#guard subst sig fSq.X = fSq.X
#guard subst sig fSq.W = -fSq.W
#guard 1 ≤ degX sig

/-- **Control.** Any `ρ` with `ρ(X) = x` gives a second one, `ρ ∘ σ`, with the same `X`-value and
the opposite `W`-value: the `∃ ρ` of a meaning without the source equation is not pinned. -/
theorem ctl_two_rhos {L : Type} [Field L] (ρ : Lvl 0 →+* L) (hd : 1 ≤ degX sig)
    (hX : subst sig fSq.X = fSq.X) (hW : subst sig fSq.W = -fSq.W) :
    (ρ.comp (substHom sig hd)) fSq.X = ρ fSq.X ∧ (ρ.comp (substHom sig hd)) fSq.W = -ρ fSq.W := by
  refine ⟨?_, ?_⟩
  · rw [RingHom.comp_apply, substHom_apply, hX]
  · rw [RingHom.comp_apply, substHom_apply, hW, map_neg]

/-! ## 4. The statement-level controls' data (v2; the v1 review's C1–C3, Appendix A `Ctl`) -/

#guard checkParamF Ctl.fa
#guard checkG0F Ctl.I7 Ctl.C7
#guard (runG0F (fun _ => some Ctl.C7) Ctl.I7).tag == "integral"
-- the run's certificate is `icH` (v1's `risch` on `W·X′`)
#guard match ratIntegrals [Ctl.fa] with
  | some [p] => decide (p.2.1.v = Ctl.icH.v) && p.2.1.logs.isEmpty && p.2.1.roots.isEmpty
  | _ => false
-- v1's check accepts `icH` and rejects the forgery `icN` (so `icN` is never an answer, L-2)
#guard checkTowerIntegral Tower.base (gF Ctl.fa) Ctl.icH
#guard !checkTowerIntegral Tower.base (gF Ctl.fa) Ctl.icN
-- the deck map `σ : s ↦ −s` (C1's hypotheses)
#guard subst Ctl.sg (Ctl.xx ^ 2) = Ctl.xx ^ 2
#guard subst Ctl.sg Ctl.xx = -Ctl.xx
#guard 1 ≤ degX Ctl.sg

/-! ## 5. The v1 review's extra tests (L-4; its `ctl/Extra.lean`) -/

-- honest: an exact inverse at level 1 (`√x / x`), the path mutant R8 breaks
def J1 : G0FInput := ⟨[⟨.x, 2⟩], .mul (.root 0) (.inv .x)⟩
def g1 : Factor := ⟨[-1 / xx, 0, 1], [0, 1], 1 / xx ^ 2, xx⟩
#guard checkParamF g1
#guard checkG0F J1 ⟨[], [g1]⟩
-- honest: `√(x²)`, two classes `±x`; one class, or the same factor twice, refused
def J2 : G0FInput := ⟨[⟨.pow .x 2, 2⟩], .root 0⟩
def hp : Factor := ⟨[-xx, 1], [xx], xx, xx⟩
def hm : Factor := ⟨[xx, 1], [xx], xx, -xx⟩
#guard checkG0F J2 ⟨[], [hp, hm]⟩
#guard !checkG0F J2 ⟨[], [hp]⟩
#guard !checkG0F J2 ⟨[], [hp, hp]⟩
-- forgery: inverting a zero divisor (`1/(√1 − 1)`; zero in the realization `r = 1`)
def J3 : G0FInput := ⟨[⟨.rat 1, 2⟩], .inv (.add (.root 0) (.rat (-1)))⟩
#guard !checkG0F J3 ⟨[.p [.c (1/2), .c (1/2)]], [⟨[0, 1], [xx], xx, 0⟩]⟩
#guard !checkG0F J3 ⟨[.p [.c (-1/2), .c (1/2)]], [⟨[0, 1], [xx], xx, 0⟩]⟩
-- honest: a sign-flipped parametrization of the right class (`W = −s`, `coord = −w`)
def J4 : G0FInput := ⟨[⟨.x, 2⟩], .root 0⟩
#guard checkG0F J4 ⟨[], [⟨[-xx, 0, 1], [0, -1], xx ^ 2, -xx⟩]⟩
-- forgery: the right `F`, the coordinate of the other sign (`coord = −w` with `W = s`)
#guard !checkG0F J4 ⟨[], [⟨[-xx, 0, 1], [0, -1], xx ^ 2, xx⟩]⟩

end Risch.G0F.Tests
```

## Appendix C: commands

All from `~/scratch/wt-adr31` (`main` `5f25812`, built with `lake build`, exit 0), except where noted.

- Draft and tests (v3): `cat Draft.lean Helpers.lean Tests.lean > All.lean` plus `#print axioms` of C1–C4; `lake env lean All.lean`. No errors; the only warnings are the statements' `sorry`; C1–C4 on `[propext, Classical.choice, Quot.sound]`. 4.4 s, 3.9 GB (`/usr/bin/time`).
- C4neg (v3, re-review N-2): `cat Draft.lean C4neg.lean > C4negAll.lean; lake env lean C4negAll.lean` must fail: **exit 1** (`unsolved goals` in `weak_imp_strong_forged`).
- Mutation: `python3 scripts/mutate_common.py ~/scratch/adr31/mutants.json --root .`, exit 0 (§6.8).
- Failure sites: `python3 scripts/check_failure_sites.py <this ADR> --section "Failure-site table" --draft ~/scratch/adr31/Draft.lean --root .`, exit 0.
- Reach (v2): `~/venvs/risch/bin/python -I reach.py` (in `~/scratch/adr31`; each entry in a child process, `produce_one.py`, under `scripts/proclimit.py` at 600 s and 6 GB; the producer imports ADR 0009's front end from `~/scratch/wt-g0meas`, `main` `11c4c43`), then `~/venvs/risch/bin/python -I lean_capped.py ~/scratch/adr31/Reach.lean` (`lake env lean` under `proclimit`, 1,800 s, 6 GB; v3, T7), exit 0 (`CAPPED ok 29.2 4641 0`: 29.2 s, peak 4,641 MB for the process tree), then `~/venvs/risch/bin/python -I srccheck.py Reach.out` (10 points; the controls in `srcctl.json`), exit 0.
- Review provenance: `python3 ~/scratch/adr31/prov31.py <reviewer transcript>` (v1's review note) and `prov31v2.py` (the re-review's).
- Producer self-test: `~/venvs/risch/bin/python -I g0f_producer.py --selftest`.

## Mutation spec re-targeted at the library (2026-11-20)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: `0031-mutants.json` now
names the merged code instead of the scratch draft (`~/scratch/adr31/Draft.lean`), whose `import
Risch` redeclared it.

- **Draft:** 6 files, in dependency order: `Risch/G0F/` `Defs`, `Hom`, `Eval`, `Param`, `Sound`,
  then `Test/G0FControls.lean`.
  - All 35 mutant patterns are in `Defs`.
  - `Sound` declares `runG0F_sound`, which M17 is `required` by.
  - `Test/G0FControls.lean` is Appendix A's `Ctl` section, which was part of the scratch draft. It
    declares `holds_forged_false`, which M26 is `required` by (rule 7 needs it declared in the
    draft), and carries the 9 `Ctl.*` guards.
- **Tests:** `Test/G0FChecks.lean`. Together with `G0FControls` it holds exactly the scratch tests'
  73 `#guard`s.
- **Narrowed imports:** both files' `import Risch` is now `import Risch.G0F.Sound`, a draft file, so
  the harness drops the import.
  - **Equivalence checks:** each file shows the same messages and the same constants (40 and 25)
    with the same hashes. Peak memory went from 4493 to 3271 MB and from 4532 to 3308 MB.
  - **Negative controls:** `I1`'s coefficient changed in one file, and `I7`'s in the other: each
    reports the two versions not equivalent.
- **R4's pattern** now includes the line before it, `(fun bs k => do`, so it matches only
  `basesOf`'s body in `Defs`. The mutation itself is unchanged.
  - Without that line, the pattern also occurs in `Eval`, in the statement of `basesOf_realize`
    and in a proof.
  - Rule 12 keeps statements, so it would match twice: a harness error.
- **Rule 12** sorries 47 proofs in the executable phase. It keeps the equation-style ones and lists
  them.
- **Result:** this run used main's harness (e2727aa7), at nice 19, in 2 min. It matches the table
  recorded at sign-off mutant for mutant: 28 caught, 5 equivalent, 2 required, exit 0, with no
  unexplained survivors, timeouts, or stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0031-mutants.json --strict-listings
proofs sorried (rule 12): 47; kept: ['levFrom_eq_sum (equations)', 'toL_const (equations)', 'toL_add (equations)', 'toL_neg (equations)', 'toL_isZero (equations)', 'toL_gen (equations)', 'toL_foldl_add (equations)', 'red_loop (equations)', 'toL_mul (equations)', 'toL_toBase (equations)', 'toL_foldl_mul (equations)', 'basesOf_realize (equations)', 'polyFrom_coeff (equations)', 'ratIntegrals_mem (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.5 s)
M1 node index q ≥ 2 dropped: 1 #guard failures, 0 other errors -> caught
M2 base refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: a base that names node j ≥ i is evaluated at level i, where `root j` fails (`if i < j`), so basesOf returns none and checkG0F is false; the conjunct is defensive (the tests' forward-reference forgery is refused either way))
M3 integrand refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the integrand is evaluated at level k = #nodes, where `root i` with i ≥ k fails, so checkG0F is false; defensive)
M4 nonempty factors dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the empty product is AW.one k, which is never zero (isZero of the constant 1 is false), so the annihilation conjunct already refuses an empty factor list; defensive)
M5 leftover witnesses accepted: 2 #guard failures, 0 other errors -> caught
M6 annihilation dropped: 5 #guard failures, 0 other errors -> caught
M7 all factors -> any: 2 #guard failures, 0 other errors -> caught
M8 deg F ≥ 1 dropped: 2 #guard failures, 0 other errors -> caught
M9 F(X, W) = 0 dropped: 1 #guard failures, 0 other errors -> caught
M10 coordinate dropped: 2 #guard failures, 0 other errors -> caught
M11 deg X = n dropped: 1 #guard failures, 0 other errors -> caught
M12 degW counts trailing zeros: 1 #guard failures, 0 other errors -> caught
M13 inverse of a zero base allowed: 1 #guard failures, 0 other errors -> caught
M14 witness not checked: 1 #guard failures, 0 other errors -> caught
M15 root bound i ≤ j: 0 #guard failures, 0 other errors -> survives (equivalent: `root i` with i = j at level j would read node j inside its own base or the integrand at level #nodes; the refs conjuncts (base.refs ≤ i, f.refs ≤ k) refuse both before evaluation. Defense in depth with M2/M3: each pair member alone suffices)
M16 reduction drops the base: 14 #guard failures, 1 other errors -> caught
M17 unreachable rational branch answers integral: 0 #guard failures, 0 other errors -> survives (required by runG0F_sound: S7's lemma: v1's risch on Tower.base answers integral on every W·X′, so the rationalNotIntegral branch is unreachable; under the mutant (that branch answering integral with no certificates) S5 would fail there, since Holds needs a certificate in the list (review L-6; build-stage debt))
M18 isZero level 0 always true: 8 #guard failures, 1 other errors -> caught
M19 toBase? ignores higher coefficients: 2 #guard failures, 1 other errors -> caught
M20 gen at the wrong variable: 14 #guard failures, 1 other errors -> caught
M21 neg is identity: 1 #guard failures, 1 other errors -> caught
M22 evalPoly drops the constant term: 6 #guard failures, 0 other errors -> caught
M23 pow k ignores k: 3 #guard failures, 0 other errors -> caught
M24 inverse at level 0 not inverted: 2 #guard failures, 0 other errors -> caught
M25 checkG0F true on failed evaluation: 9 #guard failures, 0 other errors -> caught
R1 reduction exponent off by one: 14 #guard failures, 1 other errors -> caught
R2 reduction uses q+1: 14 #guard failures, 1 other errors -> caught
R3 witness not consumed: 2 #guard failures, 0 other errors -> caught
R4 base evaluated one level up: 14 #guard failures, 0 other errors -> caught
R5 deg X <= n: 1 #guard failures, 0 other errors -> caught
R6 deg X >= n: 0 #guard failures, 0 other errors -> survives (equivalent: `coord(X, W) = s` puts s in ℚ(X, W), so with F(X, W) = 0, deg X = [ℚ(s):ℚ(X)] ≤ deg F always; `n ≤ deg X` is therefore `deg X = n` (review L-3))
R7 annihilation at level k-1: 5 #guard failures, 0 other errors -> caught
R8 toBase? reads coefficient 1: 1 #guard failures, 1 other errors -> caught
R9 product starts at zero: 5 #guard failures, 0 other errors -> caught
M26 D7 source equation removed: 0 #guard failures, 0 other errors -> survives (required by holds_forged_false: D7's source equation ρ(W) = E: without it, C2 (`holds_forged_false`) is false, since C1 (`holdsW_forged`) shows the clause holds for the raw forgery icN through ρ ∘ σ (review M-1; ADR 0028's M25 precedent). Checked: the mutant breaks C2's proof. For answers (checked certificates) the equation is implied, so M26 is equivalent there (C4; re-review N-2))
summary: 28 caught, 5 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
