# ADR 0031: G0-F, genus-0 general curves by a parametrization certificate

**Status:** draft v1, under the lead's review (2026-11-15). **Not signed off.** The lead's answers to v1's open questions are recorded below (no definition or statement changed).
- **Reservation:** 0031, in `notes/decisions/RESERVED.md` on `main` (`c82ad10`, rule 14b).
- **Branch:** `adr31-g0f` (worktree `~/scratch/wt-adr31`, from `main` `5f25812`).
- **Lean draft:** Appendix A (`~/scratch/adr31/Draft.lean`, verbatim). It compiles against
  `main` `5f25812` (Mathlib v4.35.0).
  - The **definitions are complete and computable**.
  - The **statements S1–S9 are `sorry`**.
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

## The lead's answers (2026-11-15), recorded before the review

1. **Node identity is syntactic, for this ADR.** Two radicals share a node only when they are
   written identically: the same `(b, q)`, with `b` compared as written (§3.1, G0F-D1).
   - Normalization (e.g. `√(4x)` and `2·√x`) comes later, with a checked witness in the style of
     ADR 0030's `rootOf`.
2. **Router wiring is a follow-up amendment**, not part of this ADR (§2 "Out"; stage F5 keeps the
   producer, the `Test/` files and the corpus record).
3. **M17 is "required by S7"** (`runG0F_total`), a build-stage debt, not argued equivalent
   (§6.8; `0031-mutants.json`).
4. **ADR 0029's constant-field amendment** is signed off (2026-11-15). G0-F does not use it (S3,
   S4 certify each factor's irreducibility over `C(x)` directly). GI1–GI4 will.

## Summary

**What it answers.**
- **Inputs:** integrands built from `x`, rationals, `+ − × ÷`, integer powers and radicals
  `b^{p/q}`, nested to any depth, whose function field has genus 0 with a rational point.
  Examples: `√(1 + √x)`, `x^{5/2}·√(√x − 1)·√(√x + 1)`, `(1 + x)^{1/4}/(1 − x)^{1/4}`,
  `1/(√x·(1 + √x + x)^{7/2})`.
- **The answer:** always `integral`, with a checked antiderivative. Or `refused`, which claims
  nothing.
- **The reach:** **68 of the 71** genus-0 entries answer `integral` through the draft's entry point `runG0F`, in Lean (§7). The existing routes answer 0 of them (the spike, through `routeExpr2`).

**How (the central design; §3).**
1. **The source is translated syntactically.** Each power `b^{p/q}` becomes `pow (root i) |p|`
   (inverted if `p < 0`), with node `i = (b, q)`; nothing is combined. A node is shared only by
   identical `(b, q)` as written. This is the only rewriting, and it is valid for principal
   branches (§3.1).
2. **The meaning takes no branch.** A realization assigns each node **any** root
   (`rᵢ^{qᵢ} = baseᵢ`), and an answer must hold in **every** realization (G0F-D6, D7).
3. **The checker covers every branch at once.**
   - It computes the integrand `E` in the radical algebra
     `A = ℚ(x)[T₀…T_{k−1}]/(Tᵢ^{qᵢ} − baseᵢ)` (G0F-D2).
   - It checks that the witnessed factors annihilate it: `Π_j F_j(E) = 0` in `A`.
   - It checks each factor with `checkParamF`: `F_j(X_j, W_j) = 0`,
     `coord_j(X_j, W_j) = s`, `deg X_j = deg F_j ≥ 1`.
   - **Consequence:** in every realization, `E` is a root of some `F_j` (S2). That `F_j` is
     irreducible over `C(x)`, and `ρ_j` is pinned (S3, S4).
4. **The meaning reads the branch through the source equation** `ρ(W_j) = E` (ADR 0028 H-1's
   lesson). The antiderivative identity in `L` is the certificate's for the realization's own
   branch (S8). Without that equation, `ρ ∘ σ` for a deck transformation `σ` would also satisfy
   the meaning (the control in Appendix B §3).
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
  (e.g. `√3·x`: `w² − 3x²` is irreducible over ℚ(x) but not over `C(x)`; `checkParamF` cannot
  pass, by S3 and S4). Constants as in ADR 0012/0021 are a follow-up.
- **exp and log generators** (G0-Q's steps). G0-F is radicals only.
- **Routing:** `routeExpr` does not call G0-F. A route after `toXY`'s refusal is a follow-up amendment (the lead, 2026-11-15).
- **`notElementary`:** never answered. Genus 0 is always elementary.

## 3. The branch question (the central design)

### 3.1 What the user wrote, and what the statements speak about

- **The input** is the Rubi integrand, parsed unevaluated (ADR 0009's `parse`).
- **The translation** (untrusted Python) is syntactic: `b^{p/q} ↦ pow (root i) |p|` (or its
  inverse), `i = (b, q)`. Identical `(b, q)`, compared as written, share a node.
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
   - `F_j` is irreducible over `C(x)` (S3, S4);
   - the source equation `ρ(W_j) = E` and `ρ(X_j) = x` determine `ρ` uniquely (S4), as
     `s ↦ coord_j(x, E)` (S8).
   - So **the realization's own values pin `ρ`**, and the antiderivative read in `L` is the
     certificate's along that `ρ`.
4. **Without the source equation** (ADR 0028's v1 shape), the `∃ ρ` is not pinned.
   - For `F = w² − x` (`X = s²`, `W = s`), `σ : s ↦ −s` fixes `X` and negates `W`. So `ρ ∘ σ`
     also has `ρσ(X) = x` (Appendix B §3, `ctl_two_rhos`, **proved**).
   - A value whose certificate is the antiderivative of `−W·X′` would then satisfy that meaning
     through `ρ ∘ σ`. With the source equation it cannot: `certVal ρ ic′ = −E ≠ E` (S8).

### 3.3 Controls (Appendix B)

| control | what it shows |
|---|---|
| §1a `#guard`s on `A₁` | `√x·√(4x)` has two branch classes: `(E − 2x)(E + 2x) = 0` in `A`, neither factor `0` |
| §2 "one branch class only" | a certificate for one class is refused (`checkG0F` false) |
| §3 `#guard`s (`subst σ X = X`, `subst σ W = −W`) | the deck transformation exists for `F = w² − x` |
| §3 `ctl_two_rhos` (**proved**) | any `ρ` with `ρ(X) = x` gives `ρ ∘ σ` with the same `X` and `−W`: the `∃ ρ` without the source equation is not pinned |
| S4, S8 (statements) | with the source equation, `ρ` is unique and is `s ↦ coord(x, E)` |

## 4. Definitions for sign-off (Appendix A)

| | definition | meaning |
|---|---|---|
| G0F-D1 | `RExpr`, `Node`, `G0FInput`, `RExpr.refs` | the source (§3.1) |
| G0F-D2 | `AW` and its operations (`const`, `add`, `neg`, `mul`, `gen`, `npow`, `evalPoly`, `isZero`, `toBase?`), `RExpr.evalA`, `qsOf`, `basesOf`, `evalAll` | the radical algebra `A` as nested coefficient lists; the reduction `T_j^{q+m} = base_j·T_j^m`; inverses exact at level 0, else a witness with `u·v = 1` |
| G0F-D3 | `Factor`, `G0FCert` | the witnesses |
| G0F-D4 | `degW`, `checkParamF`, `checkG0F` | the checkers |
| G0F-D5 | `gF`, `RefuseReason`, `G0FResult`, `icOf?`, `ratIntegrals`, `runG0F`, `G0FResult.tag` | the run |
| G0F-D6 | `RExpr.evalL`, `G0FRealization`, `srcVal`, `Factor.evalAt` | realizations: `x′ = 1`, any roots, constants `C` |
| G0F-D7 | `G0FResult.Holds` | the meaning, with the source equation |

## 5. Statements for sign-off (Appendix A)

| | name | statement |
|---|---|---|
| S1 | `evalA_realize` | a polynomial relation over ℚ(x) that holds for `E` in `A` holds for `srcVal` in every realization |
| S2 | `annihilated` | a passing certificate: in every realization, `E` is a root of some factor |
| S3 | `checkParamF_irreducible` | a certified factor is irreducible over ℚ(x) |
| S4 | `paramF_pins` | a certified factor and a root `w` in a realization: exactly one `ρ : ℚ(s) → L` with `ρ(X) = x`, `ρ(W) = w` |
| S5 | `runG0F_sound` | every answer holds in every realization, for every producer |
| S6 | `runG0F_hasElementaryIntegral` | an `integral` answer: `HasElementaryIntegral L srcVal` |
| S7 | `runG0F_total` | a passing certificate is never refused |
| S8 | `holds_reads` | if `integral` holds through `ρ`, then `ρ(s) = coord(x, E)` (H-1) |
| S9 | `runG0F_integral_eq` | provenance: the answer's certificates are `ratIntegrals c.factors` |

**Proof plans** (*our reading*):
- **S1:** the evaluation `A → L` (`T_i ↦ r_i`, `ℚ(x) ↦ ev`) is a ring hom on representatives.
  - **Two invariants:** coefficient lists of length `≤ q_j` after `mul`'s reduction, and
    `evalA`'s soundness for each constructor.
  - **Inverses:** a witness with `u·v = 1` in `A` maps to `φ(u)·φ(v) = 1`, so `φ(u) = φ(v)⁻¹`.
  - The main new proof: *our guess* is 800–1,500 lines.
- **S2:** S1 with `cs` = the product's coefficients, then a zero product in a field.
- **S3, S4:** ADR 0009's `IsParam.irreducible` and `IsParam.realize`, with `F` for
  `Yⁿ − a`.
  - `coord` gives `ℚ(X, W) = ℚ(s)` and `deg X = n` gives `[ℚ(s) : ℚ(X)] = n`, so `F` is the
    minimal polynomial of `W`. The same holds over `C(x)`, since `deg X` does not depend on the
    field.
  - Uniqueness: `ρ(s) = coord(x, w)`.
- **S5, S6:** ADR 0009's `integral_identity` and `rischG0_hasElementaryIntegral`, through S2,
  S4 and v1's `risch_sound` on `Tower.base`. The scaling by `X′` is G0's `Scaled` machinery.
- **S7:** v1's `risch` on `Tower.base`:
  - it never answers `unknown` (`risch_ne_unknown_of_logTower`);
  - it never answers `invalidTower` (the base tower is regular);
  - it never answers `notElementary`, since a rational function has an elementary integral
    (soundness on a realization from `exists_realization`).
- **S8:** S4's uniqueness. **S9:** unfolding.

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
| a non-birational parametrization | refused (`deg X = 8 ≠ 4`; `F(X, W) = 0` holds) | §2 `f2nb` |
| degenerate witnesses `X = W = 0`; inverse witness `0` | refused | §2 |
| a node of index `< 2`; a forward reference; an out-of-range node | refused | §2 |
| inverting zero; a non-reduced algebra (`T² = 0`) | refused | §2 |
| a constant radicand (`√4`: two classes `±2`) | needs both linear factors (as §1a) | (S2's case; §1a covers two classes) |

### 6.3 Honest-input controls

Every refusal exit has an honest input that passes:
- the annihilation: §1a with both classes;
- the parametrization: `fp`, `fm`, `f2`, `fSq`;
- the inverse witness: `E3` (producer output);
- node well-formedness: `I2`;
- the run: `integral` on §1a–§1d.

### 6.4 No unstated signatures

Every stage has a stated lemma: S1–S9.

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
| a branch class with no certified factor | `annihilated`, `evalA_realize` |
| a reducible factor (two classes merged) | `checkParamF_irreducible`, `paramF_pins` |
| a non-birational parametrization | `paramF_pins` |
| the certificate read on another branch (ADR 0028 H-1) | `holds_reads`, `paramF_pins` |
| a wrong inverse witness, or inverting zero | `evalA_realize` |
| v1 not answering `integral` on a factor | `runG0F_total` |
| an answer not from the run's computation | `runG0F_integral_eq` |
| an `integral` answer that is not elementary | `runG0F_hasElementaryIntegral`, `runG0F_sound` |

`python3 scripts/check_failure_sites.py <ADR> --section "Failure-site table" --draft Draft.lean`:
`failure-site check passed (8 rows, draft Draft.lean)`, exit 0. **The tool's own negative controls** are `scripts/test_check_failure_sites.py` (not re-run here).

### 6.8 Mutation table

**The command:** `python3 scripts/mutate_common.py ~/scratch/adr31/mutants.json --root .`
(`~/scratch/wt-adr31`, `main` `5f25812`). **Exit 0.**

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 node index q ≥ 2 dropped: 1 #guard failures, 0 other errors -> caught
M2 base refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: a base that names node j ≥ i is evaluated at level i, where `root j` fails (`if i < j`), so basesOf returns none and checkG0F is false; the conjunct is defensive (the tests' forward-reference forgery is refused either way))
M3 integrand refs check dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the integrand is evaluated at level k = #nodes, where `root i` with i ≥ k fails, so checkG0F is false; defensive)
M4 nonempty factors dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the empty product is AW.one k, which is never zero (isZero of the constant 1 is false), so the annihilation conjunct already refuses an empty factor list; defensive)
M5 leftover witnesses accepted: 2 #guard failures, 0 other errors -> caught
M6 annihilation dropped: 3 #guard failures, 0 other errors -> caught
M7 all factors -> any: 2 #guard failures, 0 other errors -> caught
M8 deg F ≥ 1 dropped: 2 #guard failures, 0 other errors -> caught
M9 F(X, W) = 0 dropped: 1 #guard failures, 0 other errors -> caught
M10 coordinate dropped: 1 #guard failures, 0 other errors -> caught
M11 deg X = n dropped: 1 #guard failures, 0 other errors -> caught
M12 degW counts trailing zeros: 1 #guard failures, 0 other errors -> caught
M13 inverse of a zero base allowed: 1 #guard failures, 0 other errors -> caught
M14 witness not checked: 1 #guard failures, 0 other errors -> caught
M15 root bound i ≤ j: 0 #guard failures, 0 other errors -> survives (equivalent: `root i` with i = j at level j would read node j inside its own base or the integrand at level #nodes; the refs conjuncts (base.refs ≤ i, f.refs ≤ k) refuse both before evaluation. Defense in depth with M2/M3: each pair member alone suffices)
M16 reduction drops the base: 9 #guard failures, 0 other errors -> caught
M17 unreachable rational branch answers integral: 0 #guard failures, 0 other errors -> survives (required by runG0F_total: S7: v1's risch on Tower.base answers integral on every W·X′, so ratIntegrals never returns none and the rationalNotIntegral branch is unreachable. The mutant (that branch answering integral with no certificates) is harmless only through S7: were the branch reachable, S5 (runG0F_sound) would fail there, since Holds needs a certificate in the list. Build-stage debt (lead, 2026-11-15): prove S7, and check that S5's proof uses it for this branch)
M18 isZero level 0 always true: 6 #guard failures, 0 other errors -> caught
M19 toBase? ignores higher coefficients: 2 #guard failures, 0 other errors -> caught
M20 gen at the wrong variable: 9 #guard failures, 0 other errors -> caught
M21 neg is identity: 1 #guard failures, 0 other errors -> caught
M22 evalPoly drops the constant term: 4 #guard failures, 0 other errors -> caught
M23 pow k ignores k: 2 #guard failures, 0 other errors -> caught
M24 inverse at level 0 not inverted: 1 #guard failures, 0 other errors -> caught
M25 checkG0F true on failed evaluation: 7 #guard failures, 0 other errors -> caught
summary: 20 caught, 4 equivalent, 1 required by a statement, 0 unexplained survivors []
```

**Mutation run 1 had 7 unexplained survivors** (M8, M9, M14, M21, M23, M24, plus M15). Each
became a test or an argued equivalence:
- **M8:** `fzero2`, a zero factor with a constant `X`, isolates `deg F ≥ 1`.
- **M9:** `foff`, a parametrization off the curve with the right coordinate and degree.
- **M14:** the bogus witness `0`, which would let `F = w` certify `1/√(1 + √x)`.
- **M21, M23, M24:** honest tests with `neg`, `pow` and a level-0 inverse.
- **Argued equivalent:**
  - **M2, M3, M15:** the `refs` conjuncts and `evalA`'s `i < j` bound duplicate each other
    (defense in depth);
  - **M4:** the empty product is `1`.
- **Required by a statement (the lead, 2026-11-15):** **M17**, the unreachable
  `rationalNotIntegral` branch, is required by S7 (`runG0F_total`).
  - The mutant (that branch answering `integral` with no certificates) is harmless only through
    S7: were the branch reachable, S5 would fail there.
  - **Build-stage debt:** prove S7, and check that S5's proof uses it for this branch.

### 6.9 Corpus reach, through the Lean entry point

See §7.

## 7. Corpus reach

**The measurement** (`reach.py`, `Reach.lean`):
- for each of the 71 genus-0 entries, the producer (`g0f_producer.py`) writes the input and the
  certificate;
- `lake env lean` on the draft plus one `#eval` per entry prints `runG0F`'s tag and `checkG0F`.

| outcome | entries |
|---|---|
| `integral` through `runG0F` (`checkG0F` true) | **68** |
| producer timeout (600 s; sympy's parametrization): 1714, 3982 | 2 |
| producer refuses: 1833 (no birational parametrization; out of scope) | 1 |

- **Every one of the 68 has a single factor:** the branch classes of these entries collapse into one irreducible `F`. The certificate paths are: binomial `F` (ADR 0009's class) 27; `F` linear in `x` 13; the front end's substitution, then a factor 28.
- **3982 was certified in the spike** (`G0CHECK.md`, by a different producer). Its timeout here is the producer's speed, not reach.
- **The Lean run:** `lake env lean Reach.lean`, 27.4 s, 3.9 GB, exit 0. The per-entry record is `reach_producer.json`, and the output `Reach.out`.

**Before this ADR,** the spike ran the same 71 through the router on `main` `11c4c43`
(`routeExpr2` with every producer): 0 answered.

## 8. Stages, estimates and stop triggers (*our guesses*)

| stage | content | Lean lines |
|---|---|---|
| F1 | D1–D7 in `Risch/G0F/`; S1 (the algebra hom) and S2 | 900–1,800 |
| F2 | S3, S4 (`IsParam` generalized) | 400–900 |
| F3 | S5, S6, S8, S9 (with G0's realization machinery) | 400–900 |
| F4 | S7 (v1 on `Tower.base` is total and always `integral`) | 200–500 |
| F5 | the producer in `scripts/`, the tests in `Test/`, the corpus results file (the route in `routeExpr` is a follow-up amendment) | Lean 200–600; Python 500–900 |

- **Total:** 2,100–4,700 Lean lines. The spike's 800–1,800 did not count S1, the algebra's
  soundness.
- **Stop triggers:**
  - T1: a forgery passes a checker;
  - T2: S1 over 1,800 lines;
  - T3: a `Test/` file over 300 s or 6 GB;
  - T4: reach through the routed entry point below 60 of 71;
  - T5: a definition change needed after sign-off;
  - T6: the producer failing on more than 5 corpus entries other than 1833.

## 9. Open questions for the lead

1. **Node sharing:** answered (syntactic; see "The lead's answers").
2. **Routing:** answered (a follow-up amendment).
3. **1714's producer.** It is a timeout in sympy's conic parametrization on a degree-16
   radicand, not a refusal by the checker. 3982 is the same. Both belong to F5's producer work.

## Appendix A: the draft (`Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0031 draft v1: G0-F, genus-0 general curves by a parametrization certificate

**Draft for review; not signed off.** Definitions (computable) and statements (`sorry`).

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

/-- **G0F-D5.** Why the run refused: no certificate, a rejected one, or (never, S5) a factor whose
rational integral v1 did not answer `integral`. -/
inductive RefuseReason where
  | noCertificate
  | certificateRejected
  | rationalNotIntegral
  deriving DecidableEq, Repr

/-- **G0F-D5.** A factor's rational integrand `W·X′` (in `s`; `Tower.base`'s derivation is
`d/ds`). -/
def gF (fa : Factor) : Lvl 0 := fa.W * Tower.base.D fa.X

/-- **G0F-D5.** The answer: `integral`, with each factor's v1 certificate for `W_j·X_j′`. -/
inductive G0FResult (inp : G0FInput) where
  | integral (c : G0FCert) (hc : checkG0F inp c = true)
      (ics : List (Σ fa : Factor, TowerIntegralCert Tower.base (gF fa)))
  | refused (why : RefuseReason)

/-- The certificate of an `integral` answer. -/
def icOf? {n : ℕ} {T : Tower n} {g : Lvl n} : RischResult T g → Option (TowerIntegralCert T g)
  | .integral ic _ => some ic
  | _ => none

/-- The integral certificates of the factors' `W·X′` (v1's `risch` on `Tower.base`). -/
def ratIntegrals (fas : List Factor) :
    Option (List (Σ fa : Factor, TowerIntegralCert Tower.base (gF fa))) :=
  fas.mapM fun fa => ((icOf? (risch Tower.base (gF fa))).map fun ic =>
    (⟨fa, ic⟩ : Σ fa : Factor, TowerIntegralCert Tower.base (gF fa)))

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

/-! ## G0F-D7: the meaning -/

/-- **G0F-D7. What an answer means**, in a realization `R`:
* **`integral`:** for some factor `F_j` (with its v1 certificate `ic_j` for `W_j·X_j′`) that the
  integrand's value `E` satisfies, `F_j(x, E) = 0`, there is a ring hom `ρ : ℚ(s) → L` with
  `ρ(X_j) = x` and **`ρ(W_j) = E` (the source equation)**, and `E` is the certificate's value
  along `ρ` (v1's `certVal`, as ADR 0009's D6).
* **`refused`:** nothing. -/
def G0FResult.Holds {inp : G0FInput} (R : G0FRealization inp C L) : G0FResult inp → Prop
  | .integral _ _ ics => ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      ∃ ρ : Lvl 0 →+* L, ρ p.1.X = R.ev (Lvl.x 0) ∧ ρ p.1.W = R.srcVal ∧ R.srcVal = certVal C ρ p.2
  | .refused _ => True

/-! ## Statements (for sign-off; `sorry`) -/

/-- **S1 (the algebra is the realizations' common ground).** With the bases and the integrand
evaluating in `A` (all witnesses used), every realization's values satisfy every polynomial
relation that holds in `A`: for any `cs : List (Lvl 0)` with `Σ cᵢ eⁱ = 0` in `A`,
`Σ ev(cᵢ) Eⁱ = 0` in `L`. (Proof: the evaluation `A → L`, `T_i ↦ rᵢ`, is a ring hom on the
reduced representatives, and the witnesses' `u·v = 1` makes inverses agree.) -/
theorem evalA_realize (inp : G0FInput) (c : G0FCert) (bs : List AW) (e : AW)
    (h : (evalAll inp).run c.invs = some ((bs, e), []))
    (hwf : (List.range inp.nodes.length).all (fun i => decide (2 ≤ qsOf inp.nodes i) &&
      decide ((inp.nodes.getD i default).base.refs ≤ i)) = true)
    (cs : List (Lvl 0))
    (hz : AW.isZero inp.nodes.length (AW.evalPoly (qsOf inp.nodes) bs inp.nodes.length cs e) = true)
    (R : G0FRealization inp C L) :
    (cs.zipIdx.map fun p => R.ev p.1 * R.srcVal ^ p.2).sum = 0 := by
  sorry

/-- **S2 (every branch lands on a certified factor).** A passing certificate: in every
realization, the integrand's value is a root of one of the factors. -/
theorem annihilated {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (R : G0FRealization inp C L) : ∃ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 := by
  sorry

/-- **S3 (a certified factor is irreducible).** `checkParamF` ⇒ `F` irreducible over `ℚ(x)`
(ADR 0009's G1b with `F` for `Yⁿ − a`). The geometric content (over `C(x)`, any root) is S4. -/
theorem checkParamF_irreducible {fa : Factor} (h : checkParamF fa = true) :
    Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *
      Polynomial.X ^ p.2).sum : Polynomial (RatFunc ℚ)) := by
  sorry

/-- **S4 (the source equation pins `ρ`).** For a certified factor and any root `w` of `F(x, ·)`
in a realization, exactly one ring hom `ρ : ℚ(s) → L` has `ρ(X) = x` and `ρ(W) = w`; it is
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
    {ics : List (Σ fa : Factor, TowerIntegralCert Tower.base (gF fa))}
    (he : runG0F prod inp = .integral c hc ics) :
    HasElementaryIntegral L R.srcVal := by
  sorry

/-- **S7 (totality).** A passing certificate is never refused: v1's `risch` answers `integral` on
every `W·X′` (rational integration on `Tower.base`). -/
theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) (c : G0FCert)
    (hp : prod inp = some c) (hc : checkG0F inp c = true) :
    ∃ ics, runG0F prod inp = .integral c hc ics := by
  sorry

/-- **S8 (the meaning reads the certificate; ADR 0028's H-1 lesson).** If `integral` holds in
`R` through a factor `fa` and `ρ`, then `ρ` is the coordinate map `s ↦ coord(x, E)`: the
identity read is the certificate's for `R`'s own branch, never another branch's. -/
theorem holds_reads {inp : G0FInput} {c : G0FCert} {hc : checkG0F inp c = true}
    {ics : List (Σ fa : Factor, TowerIntegralCert Tower.base (gF fa))}
    (R : G0FRealization inp C L) (p : Σ fa : Factor, TowerIntegralCert Tower.base (gF fa))
    (hp : p ∈ ics) (hcF : checkParamF p.1 = true) (ρ : Lvl 0 →+* L)
    (hX : ρ p.1.X = R.ev (Lvl.x 0)) (hW : ρ p.1.W = R.srcVal) :
    ρ (Lvl.x 0) = (p.1.coord.zipIdx.map fun q => R.ev q.1 * R.srcVal ^ q.2).sum := by
  sorry

/-- **S9 (provenance).** The answer's certificates are v1's on the factors' `W·X′`, in order:
`runG0F`'s `integral` carries exactly `ratIntegrals c.factors`. -/
theorem runG0F_integral_eq (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics} (he : runG0F prod inp = .integral c hc ics) :
    prod inp = some c ∧ ratIntegrals c.factors = some ics := by
  sorry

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



/-! # ADR 0031 draft v1, Appendix B: tests (compiled appended to Appendix A)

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
-- a non-birational parametrization of `f2` (`s ↦ s²`): `F(X, W) = 0`, `deg X = 8 ≠ 4`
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

end Risch.G0F.Tests
```

## Appendix C: commands

All from `~/scratch/wt-adr31` (`main` `5f25812`, built with `lake build`, exit 0), except where noted.

- Draft and tests: `cat Draft.lean Helpers.lean Tests.lean > All.lean; lake env lean All.lean`. No errors; the only warnings are the statements' `sorry`. 3.8 s, 3.9 GB (`/usr/bin/time`).
- Mutation: `python3 scripts/mutate_common.py ~/scratch/adr31/mutants.json --root .`, exit 0 (§6.8).
- Failure sites: `python3 scripts/check_failure_sites.py <this ADR> --section "Failure-site table" --draft ~/scratch/adr31/Draft.lean --root .`, exit 0.
- Reach: `~/venvs/risch/bin/python -I reach.py` (in `~/scratch/adr31`; the producer imports ADR 0009's front end from `~/scratch/wt-g0meas`, `main` `11c4c43`), then `lake env lean ~/scratch/adr31/Reach.lean`, exit 0 (27.4 s, 3.9 GB).
- Producer self-test: `~/venvs/risch/bin/python -I g0f_producer.py --selftest`.
