# ADR 0022: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)

**Status:** **Signed off (lead, 2026-11-12) as draft v5.** Per the lead's instruction after the
brief re-check of v4 ("if no statement changed, record ADR 0022 as signed off"): v4 → v5 changes
only S5′'s docstring (re-check N-1) and adds a fifth control (N-2); no definition or statement
changed (`diff` of the drafts below). Branch
`adr22-trig-descent`.
- **History:**
  - v1 was the lead's review brief.
  - v2 followed the lead's answers (2026-11-11).
  - v3 follows the independent review of v2 (`notes/reviews/2026-11-12-adr22.md`, of
    `e453931`), as the lead resolved it (2026-11-12; "Review of draft v2" below).
  - v4 follows the targeted re-review of v3 (`notes/reviews/2026-11-12-adr22-v3.md`, of
    `cee5b8a`), as the lead resolved it ("Review of draft v3" below).
  - v5 follows the brief re-check of v4 (`notes/reviews/2026-11-12-adr22-v4.md`, of `f867e64`):
    "N-H1 is resolved … nothing that prevents sign-off", with two nits fixed ("Review of draft
    v4" below).
- **Files:** draft `~/scratch/adr22/Draft.lean` (Appendix A); tests `~/scratch/adr22/Tests.lean`
  (Appendix B, with the reviewer's guards); statement-level controls `~/scratch/adr22/Ctrl.lean`
  (Appendix C); mutants `notes/decisions/0022-mutants.json` (Appendix D).
- Follows the mixed-case spike (`~/scratch/spike-mixed/REPORT.md`, 2026-11-11). Its first target,
  T1, was approved in principle by the lead.
- The number: 0021 is taken on `origin/adr21-biquadratic`, and 0022 is free on `main` and every
  open branch (`git ls-tree`, `git grep "ADR 0022"`, 2026-11-11).
- Cites:
  - ADR 0008: `Expr`, `ExpLog`, definedness, `ExprResult.Holds`;
  - ADR 0009: `Scaled` (D7) and the scaling lemma G2;
  - ADR 0010: the substitution route this extends;
  - ADR 0012 M1: `LvlK`, `QF`, `substK`;
  - ADR 0014/0017: `routeExpr2`, `Routed2.Holds`, N5/N5′, decision 7's `L`-level claim;
  - ADR 0018: trig as exp over ℚ(i), `ExprK`, K14.

## Summary

- **The class.** An exp/log expression `e` over ℚ(i), in ADR 0018's form for trig
  (`sin(qx) = (e^{iqx} − e^{−iqx})/(2i)`), with these properties:
  - every exponential is `exp(i·r·x)`, `r ∈ ℚ`;
  - there is at most one radicand `A`, with radical nodes `exp(c·log A)`, `c ∈ ℚ \ ℤ`;
  - **`x` appears nowhere else** (`x`-free after substitution);
  - inverses are of one-`γ` normal forms only (lead: accepted).
- **The descent.**
  - Choose `q`, an exponent dividing all the others, and put `u = e^{iqx}`.
  - Normalize `e = Σ c_j(u)·A^{γ_j}`.
  - Change generator: `t = −i(u − 1)/(u + 1) = tan(qx/2)`, a Möbius map over ℚ(i), with
    `t′ = (q/2)(1 + t²)`.
  - Fold in `1/t′` and check realness.
  - The result is an ordinary ℚ expression `e_t` with `e = t′·e_t(t)`, routed by `routeExpr2`
    (ADR 0017).
- **The meaning (v3, review H-1):**
  - **`integral`:** `routeExpr2`'s answer on `e_t` read with **its own meaning** in the scaled
    structure `Scaled L w`, `w = (t′)⁻¹` (`trueReads`). That is the entry point's
    certificate-reading meaning, per realization in a `D̃`-stable subfield. For the `direct` base
    route it is ADR 0008's meaning of `e_t`'s own answer. **v4 (N-H1):** ADR 0014's base `g0`/`sub`
    `integral` answers are read in subfields (`g0Reads`/`subReads`), as ADR 0017's `g0kReads`.
    ADR 0014's own reading asks for a realization of the whole field, which cannot exist in
    `Scaled L w`.
  - **`notElementary`:** the `L`-level claim (decision 7).
  - **Corollary (S5′):** `HasElementaryIntegralAnyConstants L`.
- **What is new:**
  - the front end `toTrig` (computed from `e`, rule 9c);
  - the transfer S2;
  - the reading of `routeExpr2`'s answers back on `e` (S4, S5);
  - `ExpLog.scale` (T8).
  - No Bronstein 1990 and no new structure theorem.
- **Reach:**
  - The spike's untrusted count is about **108** entries in the class, of which the Python
    producers reach **86** (78 `integral`, 8 `notElementary` = Rubi's 8 Elliptic entries).
  - The reviewer ran the Lean `toTrig`: it accepts **104 of 107**, and the numeric S2 check gives
    0 disagreements.
- **Estimate:** 4 stages, caps 2 + 4 + 5 + 3 = 14 days; 1,800–3,400 Lean lines plus 300–600
  Python.

## Context

- **ADR 0010** handles one radical over one first step `θ₀ = e^{qx}` (`q ∈ ℚ`) or `log x`, with
  `x` allowed in the integrand (stored as a v1 step). Here `q` is imaginary and the integrand is
  `x`-free, so `x` need not be stored. The problem becomes purely algebraic in `t`, which is
  exactly what ADR 0014/0017's router hands to the algebraic entry points.
- **ADR 0018** gives trig `integral` answers by certificate over K-towers. It has no radicals and
  no `notElementary`.
- **Why the Möbius map:** in `u` the radicand and coefficients have ℚ(i) coefficients. In `t` they
  are over ℚ whenever the integrand is real, so the ℚ entry points apply unchanged.

## Definitions for sign-off (Lean text: Appendix A)

| | name | what |
|---|---|---|
| T1 | `linK`, `trigNode?`, `radNodeK?` | linear forms `a·x + b`; trig nodes `exp(i·r·x)`; radical nodes `exp(c·log A)` with `c ∈ ℚ \ ℤ` |
| T2 | `trigRs`, `chooseQ` | the trig exponents; `q` = the first least-`|r|` exponent dividing every exponent |
| T3 | `Term`, `addTerm`, `addSum`, `mulSum`, `nf`, `radicandK` | the normal form `Σ c(u)·A^γ`; refuses `x` outside trig nodes, other `exp`/`log`, a second radicand, the inverse of a multi-`γ` sum, a non-multiple of `q` |
| T4 | `mobU`, `toT`, `invTp`, `realPoly`, `realQ` | `u = (1 + it)/(1 − it)`; `c ↦ c(u(t))` (`substK`); `1/t′`; realness on the reduced form |
| T5 | `polyExpr`, `lvlExpr`, `TrigProblem`, `etOf`, `toTrig` | the problem `(q, a_t, terms, e_t)`, all computed from `e` |
| T6 | `TrigRouted`, `routeTrig`, `verdict` | the run: no route, or `routeExpr2` on `e_t` |
| T7 | `tOf`, `uOf`, `wOf`, `g0Reads`, `subReads`, `trueReads`, `TrigRouted.Holds` | `t`, `u = S.E(σ(iq)X)`, `w = (t′)⁻¹`; the meaning (above). **v3:** the `integral` case reads the routed answer `r₂` itself (review H-1). **v4:** through `trueReads`: `g0Reads`/`subReads` (realizations in `D̃`-stable subfields, as `g0kReads`) for ADR 0014's base `g0`/`sub` `integral` answers, and `Routed2.Holds` for every other case (re-review N-H1). ADR 0014's `Routed.Holds` is not changed |
| T8 | `ExpLog.scale` | `S` read in `Scaled L w` (the same `A`, `P`, `E`, `Lg` through `of`/`val`). The axioms are invariant under scaling, and `deriv_E` is proved in the draft. **New in v3** |

## Statements for sign-off (Appendix A)

| | name | statement |
|---|---|---|
| S1 | `routeTrig_eq` | provenance: the verdict is `routeExpr2`'s on the computed `e_t` |
| S2 | `toTrig_sound` | **the transfer**, in any `ExpLog` structure (`X′ = 1`, `σ` constant; **no hypothesis on the constants**, review N-1): `i·q·X ∈ S.A`; with `u = uOf`, `t = tOf σ u`: `u ≠ 0`, `u + 1 ≠ 0`, `t′ = (q/2)(1 + t²) ≠ 0`, `e_t` defined at `t`, `e = t′·e_t(t)` |
| S3 | `routeTrig_sound` | every answer holds (T7), under ADR 0008's hypotheses for `e` |
| S4 | `routeTrig_notElementary` | `notElementary` on `e_t` ⇒ no elementary integral of `e` over `L` |
| S5 | `routeTrig_integral` | `integral` on `e_t` ⇒ `trueReads C (S.scale w) t (routeExpr2 pr pr2 e_t)`: the routed answer's own meaning in `Scaled L w` (**v4:** in subfields for the base `g0`/`sub`) |
| S5′ | `routeTrig_hasElementaryIntegral` | the corollary: `HasElementaryIntegralAnyConstants L (e)` (as N5′, then G2) |
| S6 | `routeTrig_no_flip` | no `true`/`false` pair on one `e` when a model exists |

**Proof plan.**
- **S2.**
  - **Evaluation:** `nf`'s sum evaluates to `e`. Each trig node is `u^{r/q}` by `E_add` on
    `S.A`, and `σ(iq)X ∈ S.A` because `chooseQ` returns some node's own `r`. The radical nodes
    give `A^γ`, with `γ·Lg A` an integer combination of the nodes' arguments.
  - **The Möbius map:** `u = (1 + it)/(1 − it)` for `t = tOf σ u`. `u + 1 ≠ 0` because
    `u′ = σ(iq)·u ≠ 0` while `(−1)′ = 0`, and `t′ = 2qu/(u + 1)² = (q/2)(1 + t²)`.
  - **Definedness of `e_t`:** its `log` argument has `A`'s value. Its denominators are nonzero at
    `t` because **`t′ ≠ 0` makes `t` transcendental over ℚ** (the minimal-polynomial argument,
    review N-1; no closedness).
  - **Realness:** `realQ c = some g → ofQ g = c`.
- **S4** (review L-3, the three gaps named):
  - **(a) The `x`-free field** is `F = C(t, values of e_t's subterms)`. It contains `Lg A`, and is
    `D`-stable since `(Lg A)′ = A′/A`.
  - **(b) A restricted `ExpLog` on `F`:** `A_F = {a ∈ S.A ∩ F : S.E a ∈ F}`,
    `P_F = {p ∈ S.P ∩ F : S.Lg p ∈ F}`. It is a local `letI`, like ADR 0017's
    `restrictDifferential`, not a global instance. With the scaled derivation, `F` is a model of
    `e_t` (`routeExpr2_sound`'s hypotheses).
  - **(c) `L` over `F`:** `L` is elementary over `F` through `iq·X` (a logarithm,
    `(iqX)′ = u′/u`, `X ∈ F(iqX)`) and radicals. **`ElementaryTower` transitivity is new library
    work** (none in `Risch/`).
  - Then: `notElementary` over `F` (scaled) gives none over `F` under `D` (G2), and none over `L`
    (transitivity).
- **S5** (review H-1; re-review N-H1):
  - **The ∃ part** of each entry point's meaning (a realization in a `D̃`-stable subfield of
    `Scaled L w`) comes from the `x`-free model `F̃` (S4's construction, read in `Scaled L w`).
    For ADR 0014's base `g0`/`sub` this is why v4 reads them in subfields: a realization of the
    *whole* `Scaled L w` (ADR 0014's `OrigRealization.gen`) cannot exist there. The realized
    tower has transcendence degree at most 2 over `C`, while `Scaled L w ⊇ C(X, u, Lg A)` has 3
    (re-review N-H1).
  - **The ∀ part** (every `D̃`-stable `K ⊆ Scaled L w` with a realization whose source is
    `e_t(t)`) comes from the entry points' **per-realization** soundness, with no `hgen`, as ADR
    0017's N5 proves it. For the base `g0`/`sub` that is G3/J3s, both F3 predicates.
  - **The base route** (`.base`, e.g. the rational `e_t` of `eC`) keeps ADR 0008's meaning of
    `e_t`'s own answer, which is correct for rational integrands (`eC_identity`).
- **S5′** (as ADR 0017's N5′; re-check N-1): the entry point's F3 identity in the realization's
  subfield `K` (G3 for G0, J3s for Sub, the other entry points' own) is a Liouville identity
  (`hlf`). It holds in `Scaled L w`, because `K` is a differential subfield. H8
  (`hasElementaryIntegral_of_liouville`) there gives `HasElementaryIntegral (Scaled L w)`, and G2
  brings it back to `L`. An elementary integral over `K` does not lift to `Scaled L w` directly;
  the identity does.
- **S6** follows from S3 in a model, as ADR 0017's N8.

## Rule 9c table (checklist item 1)

| input | kind | where from |
|---|---|---|
| `e` | problem | the user |
| `q`, `A`, the normal form, `a_t`, `terms`, `e_t` | problem data | **computed from `e`** by `toTrig` (T2–T5) |
| `pr`, `pr2` | witnesses (untrusted producers) | as ADR 0014/0017; they see only problems `routeExpr2` computes from `e_t` |

## Pre-sign-off checklist (CLAUDE.md), run on draft v3

1. **Rule 9c:** the table above.
2. **Degenerate settings**, each with a guard (Appendix B):
   - no trig node, `√2`: `none`;
   - `q = 0` cannot occur;
   - radicand `0`, `√0·sin x`: `none` (and the mutant M19 that would accept it is caught);
   - no radical: `a_t = 1` (`eC`);
   - zero coefficients are dropped;
   - the inverse of a multi-`γ` sum: `none`;
   - no common divisor among the exponents: `none`;
   - characteristic `p` and the zero derivation are excluded by S2's hypotheses;
   - `u = −1` and `t′ = 0` are excluded in S2's conclusion.
3. **Honest-input controls:** `cos³x·√(sin x)`, `1/√(1 + sin² 2x)`, `tan x·√(cos x)`,
   `1/√(cos x)`, `(√(sin x))⁻³` pass. The reviewer's numeric probe gives `e = t′·e_t(t)` on 27
   adversarial inputs and on all 104 accepted corpus entries, with 0 disagreements.
4. **No unstated signatures:** every definition is covered by S1–S6 and S5′.
5. **Path coverage:** `routeTrig` is `toTrig` and then `routeExpr2`, whose routes are stated.
   - **Not yet:** the end-to-end path test through a producer is stage S4 (recorded; the review
     agrees).
   - **Meanwhile:** the routed `e_t` is read back by ADR 0014's own readers (`toLvl0`, `toXY`;
     review M-1).
6. **Stand-ins:** none in the draft.
7. **Failure-site table:** below. `check_failure_sites.py` passes (Appendix D).

**Statement-level controls** (Appendix C, `Ctrl.lean`; all five depend only on `propext`,
`Classical.choice` and `Quot.sound`):
- **The dispatch (v5, re-check N-2):** `trueReads_base_g0` (`rfl`) shows the base G0 `integral`
  case of `trueReads` is `g0Reads`, so a change to `trueReads`' match that loses this case fails.
- **What v2's meaning was** (local copies of v2's `LiouvilleId` and `Holds`):
  - `holdsV2_iff_of_verdict`: v2 read only the verdict;
  - `liouvilleIdV2_of_deriv`: v2's `LiouvilleId` held for every derivative;
  - `eC_identity`: it held for `eC` in every structure, whatever the run did.
- **What v3/v4's meaning is:** `holds_routed_true` shows the `true` half of T7 is exactly
  `trueReads` of the routed answer `r₂` in the scaled structure. It is a definitional unfolding:
  it records the shape and does not exercise the meaning (re-review N-L1). v2's
  `holds_iff_of_verdict` has no v3/v4 counterpart: the reviewer's restatement leaves
  `Routed2.Holds … r₂ ↔ … r₂′` unsolved, so the meaning depends on `r₂`.
- **The control that discriminates** (a forged certificate on an integrable input makes the
  statement false) applies through the reads, as ADR 0017's review L-2 machine-checked on each
  route (`~/scratch/review-adr17/ctrl.log`). **The four-route forgery table for the scaled reading
  waits for the formal model** (L-1; re-review N-L1).

### Failure-site table

| failure site | effect | excluded by |
|---|---|---|
| `x` outside a trig node read as `u` | a wrong problem in `t` | `toTrig_sound`, `nf` |
| a trig exponent that is not a multiple of `q` | a non-integer power of `u` | `toTrig_sound`; `chooseQ`, `nf` |
| a second radicand, or a `log` outside a radical | a wrong normal form | `toTrig_sound`; `nf` |
| a non-real radicand or coefficient in `t` | a ℚ expression that is not `e`'s | `toTrig_sound`; `realQ` |
| `u = −1` or `t′ = 0` (the Möbius map's pole) | division by zero | `toTrig_sound` |
| `e_t` undefined where `e` is defined | a routed answer about nothing | `toTrig_sound` |
| `e_t`'s text differs from the computed terms (review M-1) | a routed problem that is not `e`'s | `toTrig_sound`; guarded by the reads-back (`toLvl0`, `toXY`) |
| an `integral` meaning that reads no certificate (review H-1) | a statement true whatever the run checked | `routeTrig_integral` (T7 restated); the control holds_routed_true (Appendix C, a definitional unfolding); ADR 0017's controls on the reads (its review L-2, `notes/reviews/2026-11-10-adr17.md`, `~/scratch/review-adr17/ctrl.log`); the four-route forgery table for the scaled reading waits for the formal model (L-1; re-review N-L1) |
| a meaning that asks for a realization generating the whole scaled field (re-review N-H1) | `integral` statements false on G0-routed inputs | `routeTrig_integral`, `g0Reads`, `subReads`, `trueReads` |
| `notElementary` true only on the `x`-free part | an `L`-level overclaim | `routeTrig_notElementary` |
| `integral` true only on the `x`-free part | an `L`-level overclaim | `routeTrig_hasElementaryIntegral` |
| a producer-chosen sub-problem (rule 9c) | a cited question not from `e` | `routeTrig_eq` |
| two runs disagree | a flip | `routeTrig_no_flip` |

### Mutants (Appendix D)

27 mutants (`notes/decisions/0022-mutants.json`: the 20 of v1/v2, plus the reviewer's P1–P7), run
with main's `scripts/mutate_common.py` (which includes `dd50074`):
- **24 caught, 3 equivalent with reasons (M4, M5, M7), 0 unexplained survivors.**
- **M19 is caught, not equivalent** (review L-2): it would accept `√0·sin x`, and the `√0` guard
  catches it.
- **M5's reason corrected:** all candidates have the same `|q|`, and the strict comparison never
  replaces the first. The output is identical; there is no sign flip.
- **Confirmed on v2:** main's harness (`dd50074` is on main) prints **17 caught, 3 equivalent**
  for v2's spec, as the review said, where the pre-fix harness printed "16 caught, 4 equivalent".

## Corpus impact

- **From the spike:** 108 Rubi trig entries are in the class; `hyp_reach.json` holds 107. Today's
  Python producers reach 86:
  - stage 2a: 30 `integral`, 8 `notElementary`;
  - 2b-1: 6;
  - 2b-2: 37;
  - G0: 5.

  The 8 `notElementary` are exactly Rubi's 8 Elliptic entries. The reviewer recounts 86 exactly,
  and all 107 ids resolve to their Rubi lines with matching integrands and answer kinds.
- **Through the Lean `toTrig`** (the reviewer's translation): **104 of 107 accepted.** All go to
  `toXY` with `n = 2`, with 0 numeric disagreements. The 3 refused are the spike's 3 "another
  radical" entries.
- **The routed answers** depend on producers and are measured in stage S4. ADR 0018's generator's
  spelling may differ (stop trigger 4).
- **Not covered:**
  - genuinely mixed entries, where `x` is beside or inside the radicand (30);
  - a bottom radical with trig above (27);
  - several radicals (11);
  - collapsing radicals and perfect powers (50).

## Non-vacuity: deferred (lead's answer 2; review L-1)

- **Tried:** ADR 0018's formal model, K14 `towerModelK` (K20 is its corollary). It gives an
  `ExpLog` structure on `LvlK ℚ(i) n` for an expression whose tower ADR 0018's builder certifies.
- **Corrected (review L-1):** ADR 0018's builder rejects radicals. It answers `report` on `eA`,
  `eB`, `eD'` and `√(cos x)`, and certifies only `eC`, which has no radical. So **K14 covers only
  the no-radical members** of the class, and **no corpus entry** (every one has a genuine
  radical).
- **The complex model** (ADR 0008's `ExpLog` docstring) is unavailable for much of the class:
  - The real model cannot host `ExprK ℚ(i)`: it needs `i ∈ L`.
  - In the complex model, `e^{iqx}` is defined only at `z₀ ∈ iℝ`, where `sin(qz₀) ∉ P`. So
    `√(sin qx)` is never defined there.
  - For **57 of the 104** accepted corpus entries, the radicand `a_t(i·s)` is never real and
    positive for `s ∈ (−1, 1)`. For those, S3–S6's hypotheses are unsatisfiable in the documented
    complex model.
  - This is **not** a contradiction in `ExpLog`'s axioms. A formal model `C(u, y, ℓ)` (with
    `A = ℤ·iqX + ℤ·ℓ/2`, `P = u^ℤ·y^ℤ`) is consistent.
- **So the eventual witness must be formal, over `AlgebraicClosure ℚ`,** as ADR 0017's N7. Until
  it exists, S6's `hmod` cannot be discharged for any radical `e`, and S3–S5 are unfalsified on
  the class (stop trigger 8).
- **Deferred explicitly,** as ADR 0017 did for HypB/HypK.

## Stages, caps, stop triggers

| stage | content | size | cap |
|---|---|---|---|
| S1 | T1–T8 verbatim in `Risch/Trig/Defs.lean`; Appendix B as `Test/TrigChecks.lean`; Appendix C's controls; S1; the statement check `Test/Adr22Statements.lean` with its negative control | 300–600 | 2 days |
| S2 | S2: `nf`'s evaluation, the Möbius identity, `t′`, realness, definedness (transcendence from `t′ ≠ 0`) | 600–1,200 | 4 days |
| S3 | S4, S5, S5′, S3, S6, in this order: the `x`-free field with the restricted `ExpLog` (L-3 a, b); `L` elementary over `F` with `ElementaryTower` transitivity (L-3 c); the scaled model; G2; the ∃/∀ parts of each route's meaning | 600–1,200 | **5 days** (review L-3) |
| S4 | the corpus: ADR 0018's trig generator, producers on `e_t`, the run, `Test/` files under the caps, the end-to-end path test (**including one G0 entry**, e.g. `sec x·√(sec x + tan x)`; re-review N-H1), README, build log | 300–600 Lean + 300–600 Python | 3 days |

**Stop and report:**
1. S2's transfer needs more than the normal form, the Möbius identity and the chain rule.
2. **(v3; v4)** The ∀ part of the restated T7 needs more than the entry points' per-realization
   soundness, or some route's meaning has no realization in a `D̃`-stable subfield of
   `Scaled L w`. (For ADR 0014's base `g0`/`sub` this fired deterministically in v3; v4 reads
   them in subfields.)
3. Any routed answer differs from the entry point's own (a flip), or from Rubi's answer kind.
4. Reach through the Lean entry points falls below 60.
5. `x`-freeness or realness cannot be stated from `e` alone.
6. A stage exceeds its cap.
7. Any signed-off statement or definition has to change.
8. **(v3, L-1)** The formal model for one radical over `e^{iqx}` needs more than ADR 0017 N7's
   construction.
9. **(v3, L-3)** `ElementaryTower` transitivity, or the restricted `ExpLog` on `F`, needs a
   definition requiring sign-off (e.g. a global `Differential` instance).

## Risks

- **R1 (S5; v3).** The meaning is now the routed answer's own (H-1), so nothing is transferred
  upward as an identity.
  - **The ∃ part** needs the `x`-free model read inside `Scaled L w`.
  - **The ∀ part** is reuse of each entry point's per-realization soundness (as N5).
  - The risk is stop trigger 2.
- **R2 (S4, the model on a subfield).** A restricted `ExpLog` and the scaled derivation on `F`,
  as local `letI`s (L-3 b). A global `Differential` instance would need sign-off (stop trigger
  9).
- **R3 (reach).** The spike's 86 come from Python producers. The Lean front end accepts 104 of
  107 (reviewer), and the routed answers are measured in S4 (stop trigger 4).
- **R4 (non-vacuity).** No model of a radical member exists yet (L-1; stop trigger 8).

## Lead's answers (2026-11-11)

1. **S5 at the `L` level, with `integral` meaning the certificate identity.** Superseded in v3 by
   the lead's resolution of review H-1: the meaning is the routed answer's own, read in the scaled
   structure, with S5′ as the `L`-level corollary.
2. **Non-vacuity:** try ADR 0018's K20; if not cheap, defer explicitly. Deferred; K14's coverage
   is corrected above.
3. **The inverse rule** (inverses of multi-`γ` sums refused): accepted.

## Review of draft v2 (`notes/reviews/2026-11-12-adr22.md`; lead's resolution, 2026-11-12)

| finding | change in v3 |
|---|---|
| **H-1** T7's `integral` meaning read no certificate | T7's `integral` case is `Routed2.Holds C (S.scale w) t r₂` of the routed answer; new T8 `ExpLog.scale`; S5 restated; S5′ is the `AnyConstants` corollary. Every "as F3" / "certificate identity" claim that did not hold is removed, and `LiouvilleId` is gone. Failure-site row; the controls (Appendix C); R1 rewritten |
| **M-1** `e_t` barely tested; P6 unsound | the reviewer's four guards (Appendix B, "read back"); P1–P7 in the spec, all caught; failure-site row for `e_t` |
| **L-1** K14 covers no radical member | the K14 bullet corrected; the complex-model observation recorded; stop trigger 8 |
| **L-2** M19 caught; M5's reason; counts | M19 removed from `equivalent`; M5's reason corrected; `dd50074` confirmed on main, where it prints 17/3 on v2's spec and 24/3 on v3's |
| **L-3** three gaps | named in S4's plan (a–c); S3's cap 5 days, size 600–1,200; stop trigger 9 |
| **N-1** S2 assumes more | `IsAlgClosed C`, `hC` and `hconst` dropped from S2 (no `C` at all); transcendence from `t′ ≠ 0` |
| **N-2** text | `eB`'s comment; failure-site row 1 names only `nf`, `toTrig_sound` |

## Review of draft v3 (`notes/reviews/2026-11-12-adr22-v3.md`; lead's resolution, 2026-11-12)

| finding | change in v4 |
|---|---|
| **N-H1** the base `g0`/`sub` `integral` meaning has no realization in `Scaled L w`, so S5 is false on G0-routed inputs | T7's `true` half reads through `trueReads`: `g0Reads`/`subReads` (realizations in `D̃`-stable subfields, as ADR 0017's `g0kReads`; the ∀ part per realization, G3/J3s) for ADR 0014's base `g0`/`sub` `integral` answers, and `Routed2.Holds` for every other case. ADR 0014's `Routed.Holds` is not changed. S5 is restated to match, and S5′'s plan goes through the `x`-free model. Added the failure-site row, a guard that the spike's G0 entry `sec x·√(sec x + tan x)` routes `g0`, and one G0 entry in S4's path test. Stop trigger 2 is reworded |
| **N-L1** `holds_routed_true` is a definitional unfolding | recorded as such; the "reads no certificate" row also cites ADR 0017's controls (its review L-2); the four-route forgery table for the scaled reading waits for the formal model (L-1) |

## Review of draft v4 (`notes/reviews/2026-11-12-adr22-v4.md`; lead, 2026-11-12)

| finding | change in v5 |
|---|---|
| **N-H1** | resolved (the re-check: "nothing that prevents sign-off") |
| **N-1** S5′'s plan skipped a step | spelled out, in S5′'s docstring and the proof plan: the F3 identity in `K` is a Liouville identity; it holds in `Scaled L w` (a differential superfield); H8 there; then G2 |
| **N-2** no check of the meaning's dispatch | the reviewer's `rfl` check (`d/Route.lean`) is the fifth control, `trueReads_base_g0` (Appendix C) |

## Sign-off record (lead, 2026-11-12)

- **The lead's instruction** (after the brief re-check of v4): "Fix N-1 … and N-2 … Re-run the
  checklist. If no statement changed, record ADR 0022 as signed off, merge it (docs-only, under
  the lock), and start building: S1 onwards through gate_merge.sh, batching at milestones, with
  the signed-off stop triggers."
- **No statement changed:** `diff` of the drafts v4 → v5 shows only the header and S5′'s
  docstring.
- **The checklist re-run on v5:**
  - compiles with exactly 7 `sorry` statements;
  - 45 `#guard`s pass;
  - 5 controls on the standard axioms;
  - 24 caught / 3 equivalent / 0 unexplained survivors;
  - the failure-site check passes on 13 rows (Appendix D).
- **Signed off:** definitions T1–T8 and statements S1–S6 and S5′ as in Appendix A (v5); stages
  S1–S4 with their caps; stop triggers 1–9.

## Build log

### Milestone S1–S2, 2026-11-12/13, branch `adr22-build`

- **S1, done.**
  - `Risch/Trig/Defs.lean`: T1–T8, verbatim from Appendix A (v5), imported from `Risch.lean`.
  - `Risch/Trig/Run.lean`: S1 `routeTrig_eq`, proved by unfolding the dependent `match`.
- **S2, done.** It was proved by a sub-agent on its own branch, `adr22-s2` (`4d0c254`..`c6b6a20`),
  and re-checked here:
  - the statement and docstring are byte-identical to Appendix A;
  - no `sorry`; `lake build` green;
  - `toTrig_sound` and `routeTrig_eq` depend only on `propext`, `Classical.choice` and
    `Quot.sound` (`#print axioms`).
  - **Files:** `Risch/Trig/Transfer.lean` (115 lines) and `Risch/Trig/TransferLemmas.lean` (966
    lines), 1,081 in all. That is within the estimate of 600–1,200 and well inside the 4-day cap.
  - **Proof routes beyond the plan** (no definition or statement changed):
    - one transcendence lemma, from a nonzero derivative, covers `u` and `t`;
    - the evaluation homs go through `RatFunc.liftRingHom` and `toRK`;
    - the Möbius step reads the numerator and denominator directly, without `substHomK`;
    - realness is used as `realQ c = some g ⇒ g(t) = c(t)`;
    - `nf`'s soundness carries one extra invariant, that the exponents within a sum are
      distinct (`addTerm` merges only the first match).
- **The statement check** `Test/Adr22Statements.lean` holds S1 and S2, verbatim, with
  `type_of%` (`rfl`, pinned at universe `u` for S2) and `#same_binders`.
  - Its negative control `scripts/test_adr22_statements.py` passes with 2 positive and 8
    negative controls: S1's hypothesis, provenance and binder kind; S2's `hσ`, `hX`, `t′ ≠ 0`,
    the factor `t′`, and `hp`'s binder kind.
  - It runs in `fullsuite.sh` (one step line, as ADR 0023's; signed off by the lead,
    2026-11-13).
- **Tests**, each alone under the lock (`lake env lean`):

  | file | time | peak |
  |---|---|---|
  | `Test/TrigChecks.lean` (Appendix B, 45 `#guard`s) | 2.64 s | 3.62 GB |
  | `Test/TrigControls.lean` (Appendix C, 5 controls, standard axioms) | 2.38 s | 3.64 GB |
  | `Test/Adr22Statements.lean` | 2.08 s | 3.62 GB |

  All are under 120 s and under the 6,144 MB cap.
- **Lemma map:** RISCH-157 (S1) and RISCH-158 (S2), renumbered at merge time because main took
  RISCH-156 (ADR 0023 J5b). The full `check_lemma_map.py` passes.
- **No stop trigger fired.**

### Stage S3, 2026-11-13 (batched into the same milestone)

- **S3, S4, S5, S5′ and S6 are proved,** by a sub-agent on its own branch `adr22-s3`
  (`ecc7844`..`5a894a6`), and re-checked here:
  - no `sorry`; `lake build` green;
  - each of the five depends only on `propext`, `Classical.choice` and `Quot.sound`;
  - no new `instance`: the only one in `Risch/Trig/` is the signed-off `Fact` for ℚ(i).
  - **Files** (1,343 lines): `Scale.lean`, `Model.lean`, `Tower.lean`, `Descent.lean`,
    `Lift.lean`, `Reads.lean`, `Sound.lean`, against the cap's 600–1,200 lines (stop trigger 6
    is about time; this was well inside the 5 days).
- **Proof routes** (no definition or statement changed):
  - **The model lives inside `Scaled L w`,** as the values field of `e_t` at `t` (`valField`,
    D-stable, L-3 a). There is a restricted `ExpLog`, `restrictExpLog`, used through local
    `let`s of `restrictDifferential` (L-3 b; no global `Differential` instance, so stop trigger
    9 does not apply).
  - **The tower `θ₀ = σ(iq)·X`, then `X`, then `e`'s subterm values** makes `L` elementary over
    it (`towerOverValField`, L-3 c). No new `ElementaryTower` transitivity was needed: ADR 0014's
    `anyConstants_of_tower` (`Risch/Route/BridgeHyp.lean`) applies.
  - **`routeExpr2_trueReads`** covers all 8 verdict-`true` cases (direct, base g0, base sub, base
    hyp, g0k, hypB, hypK, sq):
    - the ∃ part from N5 on the values-field model (for base g0/sub the realization lies in `F`
      itself; for the others it is carried along `K.map F.val`, `Lift.lean`);
    - the ∀ part from each entry point's per-realization soundness, as ADR 0017's N5.
- **S5 and S5′ do not use `hgen`** (`routeExpr2_trueReads` works in any model). The signed-off
  statements keep it, with `linter.unusedVariables` silenced before those two declarations.
  Dropping it would strengthen them; that is the lead's call, not done here.
- **Found by the statement check:** the five statements' text was verbatim, but `Sound.lean`
  declared `{C} [Field C] [Algebra C L]` and later `[IsAlgClosed C] [CharZero C]`. That gives a
  different instance order from Appendix A's `{C} [Field C] [IsAlgClosed C] [CharZero C]
  [Algebra C L]`, and the `type_of%` comparison failed. It is fixed in `e6b612f`: the
  statements' `variable` line now exactly as in Appendix A.
- **The statement check** `Test/Adr22Statements.lean` now holds all seven statements (S1–S6,
  S5′). Its control passes with 2 positive and 14 negative controls; the 6 new ones are:
  - S4 with the opposite verdict;
  - S5 read by v3's whole-field `Routed2.Holds` (N-H1);
  - S5′ with the same constants;
  - S3 with its conclusion dropped;
  - S6's `hmod` without definedness;
  - S6 with `e` implicit.
- **Lemma map:** RISCH-159 (S3–S6, S5′). The full `check_lemma_map.py` passes.
- **S6 can still not be applied to a radical member** (no model: R4, stop trigger 8, deferred
  non-vacuity). Unchanged by this stage.
- **No stop trigger fired.**

### Stage S4, 2026-11-13, branch `adr22-s4`: stopped at stop trigger 4, then finished on the 5 G0 entries

- **Built:** `scripts/run_trig_route_corpus.py` (the run, the record, `--write-tests`,
  `--time-tests`, a Python selftest of 16 controls, passing) and `corpus/route_trig_entries.json`
  (the spike's 107 entries, each checked against its line in `sources/rubi-trig/`). Each integrand
  is written as `ExprK ℚ(i)` in ADR 0018's spelling (`scripts/trig_frontend.py`; rational powers as
  `exp(c·log b)`). `toTrig` and `toXY` run in Lean, the producers (`scripts/route_producers.py`) run
  on `toXY e_t`'s problem, and `routeTrig pr pr2 e` runs in Lean.
- **Result** (`corpus/ROUTE_TRIG_RESULTS.md`): **5 of 107 answered**, all `base g0 integral` (the
  spike's 5 G0 entries, including `sec x·√(sec x + tan x)`). **No flip** (stop trigger 3).
  - 3 losses: `toTrig` refuses the spike's 3 "another radical" entries, as the review found.
  - 99 losses: `base direct report`. That includes all 8 Elliptic entries.
- **Cause:** all 104 entries that `toTrig` accepts route `toXY` `g0` with `n = 2`, and their
  radicand `a_t` is a rational function of `t`, never a polynomial (`sin x = 2t/(1 + t²)`).
  - Hyp's `checkCurve` needs a polynomial of degree ≥ 3, and HypB, HypK and their producers inherit
    that requirement.
  - G0 accepts a rational radicand, but only with a squarefree part of degree ≤ 2.
  - The spike's 86 came from reducing `a_t` to its squarefree polynomial part `P` before calling the
    producers. Neither `toTrig` (T5) nor `toXY` (ADR 0014 F3) does that.
- **Stop trigger 4 fired (5 < 60).** The stage stopped there (`e434dea`) for the lead's decision.
  Any fix changes a signed-off definition (T5's `e_t`, or ADR 0014's `toXY`), or adds a new
  normalizing step or entry point, so stop trigger 7 applies.
- **The lead's decision (2026-11-13):** option (b), radicand normalization (`Y = y·D`), goes to a
  separate ADR, later. Meanwhile S4 is finished on the 5 G0 entries, **with reach recorded as 5**
  (of 107), and S1–S4 merge as a milestone. No definition or statement changed; nothing in `Risch/`
  changed in S4.
- **`Test/RouteTrig01.lean`** (generated by `--write-tests`): the 5 answered entries, one `#guard`
  each on the routed tag `base g0 integral` (4.7.7 Trig functions.m:1336, 1427, 1688, 1691, 1692).
  The generator now prefixes each entry's namespace with `E`, since a Lean name cannot start with a
  digit (the first generated file did not compile).
- **`Test/TrigPath.lean`**, the end-to-end path test (13 `#guard`s), on real entries:
  - **G0:** 4.7.7:1688 `sec x·√(sec x + tan x)` with the G0 producer's stored parts and
    certificate (`scripts/route_producers.py`, written as the runner writes them; re-run on
    2026-11-13, identical). The guards check each stage in turn: `toTrig` gives `q = 1` and one
    radical term with `γ = 1/2`; `toXY e_t` routes `g0` with `n = 2`; G0's own answer on that
    problem is `integral`; `routeTrig` answers `base g0 integral`, verdict `some true`.
  - **Report:** 4.2.7:205 `1/√(1 + cos² x)` (Rubi: Elliptic). `toTrig` and `toXY` (`g0`, `n = 2`)
    succeed, and every producer refuses, so `routeTrig` answers `base direct report`, verdict `none`.
  - **Refused:** 4.1.2.1:160 `1/(√(1 + sin x)·√(sin x))` (two radicands): `toTrig` is `none`, and
    `routeTrig` answers `noRoute`.
- **Times**, each file alone under the gate lock (`--time-tests`, `lake env lean`):

  | file | time | peak |
  |---|---|---|
  | `Test/RouteTrig01.lean` (5 `#guard`s) | 4.7 s | 4,335 MB |
  | `Test/TrigPath.lean` (13 `#guard`s) | 3.0 s | 4,323 MB |

  Both are well under 120 s and under the 6,144 MB cap, so neither needs a BUDGET entry.
- **Negative controls (rule 9)**, as copies in `~/scratch/adr22-s4-scratch/`, not committed; each
  compiled with `lake env lean` under the lock:
  - (a) `RouteTrig01_flipped.lean`: entry 1688's expectation flipped to `base g0 notElementary`.
    Exit 1: `error: Expression tagT (routeTrig pr pr2 eK) == "base g0 notElementary" did not
    evaluate to true`.
  - (b) Forged G0 offers for 1688 in copies of `Test/TrigPath.lean`. Each exits 1, and the guards
    on G0's own answer, on the tag and on the verdict all fail:
    - `TrigPath_b1_stored.lean`: the stored integrand perturbed (leading coefficient 2 → 3). G0's
      own answer is `refused:sourceMismatch`, and `routeTrig` answers `base direct report`.
    - `TrigPath_b2_param.lean`: the parametrization's `X(t)` perturbed (`−2t/(t² + 1)` →
      `−3t/(t² + 1)`). The answers are `refused:certificateRejected` and `base direct report`.
    - `TrigPath_b3_zero.lean` (degenerate witness, rule 9b): the parametrization `⟨0, 0⟩`. The
      answers are `refused:certificateRejected` and `base direct report`.
  - Honest control: the unmodified files compile with exit 0.
- **README:** a paragraph after ADR 0017's "More radicals from expressions" bullet says what ADR
  0022 adds, with reach today 5 of 107 and the rest waiting for radicand normalization.

## Appendix A: the Lean draft v5 (`~/scratch/adr22/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0022 draft v5: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)

Definitions T1–T8 and statements S1–S6 (with S5′) for sign-off (v3: the review's findings; v4: the re-review's N-H1). Statements are `sorry` (the draft compiles);
nothing here is in `Risch/`.

The class: an exp/log expression `e` over `ℚ(i)` (ADR 0018's form for trigonometric integrands:
`sin(qx) = (e^{iqx} − e^{−iqx})/(2i)`) whose exponentials are all `exp(i·r·x)` (`r ∈ ℚ`), with
one radicand `A` (radical nodes `exp(c·log A)`, `c ∈ ℚ`), and **no `x` outside the exponents**.
With `u = e^{iqx}` and `t = −i(u − 1)/(u + 1)` (so `t = tan(qx/2)`, `u = (1 + it)/(1 − it)`),
`t′ = (q/2)(1 + t²)` and `e = t′ · e_t(t)` for an expression `e_t` over `ℚ` in `t`: the routed
problem of ADR 0014/0017 (`routeExpr2`), whose answers transfer back (S3–S5).
-/

namespace Risch.Trig

open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route
open scoped Differential

universe u

/-- `ℚ(i)`. -/
abbrev QI := QF (-1)
instance : Fact (¬ IsSquare (-1 : ℚ)) := QF.fact_not_isSquare (by decide +kernel)
/-- `i`. -/
def ι : QI := QF.ω (-1)

/-! ## T1: linear forms and trig nodes -/

/-- **T1.** `a·x + b` for an `ExprK ℚ(i)` built from `x`, constants, `+`, `−`, `·` by a constant,
and the inverse of a constant; `none` otherwise. -/
def linK : ExprK QI → Option (QI × QI)
  | .x => some (1, 0)
  | .cst c => some (0, c)
  | .add a b => do let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b; pure (a₁ + a₂, b₁ + b₂)
  | .neg a => do let (a₁, b₁) ← linK a; pure (-a₁, -b₁)
  | .mul a b => do
      let (a₁, b₁) ← linK a; let (a₂, b₂) ← linK b
      if a₁ = 0 then pure (b₁ * a₂, b₁ * b₂)
      else if a₂ = 0 then pure (a₁ * b₂, b₁ * b₂) else none
  | .inv a => do let (a₁, b₁) ← linK a; if a₁ = 0 ∧ b₁ ≠ 0 then pure (0, b₁⁻¹) else none
  | _ => none

/-- **T1.** A trig node `exp(i·r·x)`, `r ∈ ℚ`, `r ≠ 0`: its `r`. -/
def trigNode? : ExprK QI → Option ℚ
  | .exp a => do
      let (c, b) ← linK a
      if b = 0 ∧ c.re = 0 ∧ c.im ≠ 0 then pure c.im else none
  | _ => none

/-- **T1.** A radical node `exp(c·log A)`, `c ∈ ℚ \ ℤ`: `(c, A)`. -/
def radNodeK? : ExprK QI → Option (ℚ × ExprK QI)
  | .exp (.mul (.cst c) (.log a)) | .exp (.mul (.log a) (.cst c)) =>
      if c.im = 0 ∧ c.re.den ≠ 1 then some (c.re, a) else none
  | _ => none

/-! ## T2: the generator `u = e^{iqx}` -/

/-- **T2.** The trig exponents `r` of `e` (subterms order, with repetitions). -/
def trigRs (e : ExprK QI) : List ℚ := e.subterms.filterMap trigNode?

/-- **T2.** `q`: the first `r` (in `trigRs` order) of least `|r|` that divides every `r`
(`r/q ∈ ℤ`); `none` if there is none. `u = e^{iqx}` is then a node's value or its inverse. -/
def chooseQ (rs : List ℚ) : Option ℚ :=
  let cands := rs.filter fun q => rs.all fun r => (r / q).den = 1
  cands.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) none

/-! ## T3: the normal form `Σ c(u)·A^γ` -/

/-- **T3.** A term `c(u)·A^γ` (`c ∈ ℚ(i)(u)`, `u` read as `LvlK.x 0`, `γ ∈ ℚ`). -/
abbrev Term := ℚ × LvlK QI 0

/-- Add a term to a sum (merging equal `γ`; zero coefficients dropped). -/
def addTerm (s : List Term) (t : Term) : List Term :=
  match s.find? (·.1 = t.1) with
  | some p => (s.filter (·.1 ≠ t.1) ++ [(t.1, p.2 + t.2)]).filter (·.2 ≠ 0)
  | none => if t.2 = 0 then s else s ++ [t]

def addSum (s t : List Term) : List Term := t.foldl addTerm s

def mulSum (s t : List Term) : List Term :=
  s.foldl (fun acc a => t.foldl (fun acc b => addTerm acc (a.1 + b.1, a.2 * b.2)) acc) []

/-- **T3.** The normal form of `e` given `q` and the radicand `A` (`none` if `e` leaves the class:
`x` outside a trig node, another `exp`/`log`, a second radicand, a non-monomial inverse, or a
trig exponent not a multiple of `q`). -/
def nf (q : ℚ) (A : ExprK QI) : ExprK QI → Option (List Term)
  | e@(.exp _) =>
      match trigNode? e, radNodeK? e with
      | some r, _ => if (r / q).den = 1 then some [(0, LvlK.x 0 ^ (r / q).num)] else none
      | none, some (c, a) => if a = A then some [(c, 1)] else none
      | none, none => none
  | .x => none
  | .log _ => none
  | .cst c => some (if c = 0 then [] else [(0, LvlK.const c)])
  | .add a b => do pure (addSum (← nf q A a) (← nf q A b))
  | .mul a b => do pure (mulSum (← nf q A a) (← nf q A b))
  | .neg a => do pure ((← nf q A a).map fun t => (t.1, -t.2))
  | .inv a => do
      match ← nf q A a with
      | [(γ, c)] => if c = 0 then none else pure [(-γ, c⁻¹)]
      | _ => none
  | .zpow a k => do
      let s ← nf q A a
      if 0 ≤ k then pure ((List.range k.toNat).foldl (fun acc _ => mulSum acc s) [(0, 1)])
      else match s with
        | [(γ, c)] => if c = 0 then none else pure [(γ * k, c ^ k)]
        | _ => none

/-- **T3.** The radicand of `e`: the `A` of its first radical node (all must share it). -/
def radicandK (e : ExprK QI) : Option (ExprK QI) :=
  (e.subterms.filterMap radNodeK?).head?.map (·.2)

/-! ## T4: the Möbius change of generator and the realness check -/

/-- **T4.** `u = (1 + i·t)/(1 − i·t)` in `ℚ(i)(t)` (`t` read as `LvlK.x 0`). -/
def mobU : LvlK QI 0 := (1 + LvlK.const ι * LvlK.x 0) / (1 - LvlK.const ι * LvlK.x 0)

/-- **T4.** `c(u) ↦ c(u(t))`. -/
def toT (c : LvlK QI 0) : LvlK QI 0 := substK mobU c

/-- **T4.** `1/t′ = 2/(q·(1 + t²))`. -/
def invTp (q : ℚ) : LvlK QI 0 := LvlK.const ((2 / q : ℚ) : QI) / (1 + LvlK.x 0 ^ 2)

/-- A polynomial over `ℚ(i)` with all coefficients real, as one over `ℚ`. -/
def realPoly (p : Poly QI) : Option (Poly ℚ) :=
  let cs := (List.range (p.natDegree + 1)).map p.coeff
  if cs.all (·.im = 0) then some (CompPoly.CPolynomial.ofArray (cs.map (·.re)).toArray) else none

/-- **T4. Realness:** `c ∈ ℚ(i)(t)` with real coefficients in its reduced form (monic coprime
denominator: canonical, so `c ∈ ℚ(t)` iff this succeeds), as an element of `ℚ(t)`. -/
def realQ (c : LvlK QI 0) : Option (Lvl 0) := do
  let n ← realPoly (show Frac QI from c).1.num
  let d ← realPoly (show Frac QI from c).1.den
  pure (n.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0) / d.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0))

/-! ## T5: the problem in `t` -/

/-- A polynomial over `ℚ` as an `Expr` in `x` (Horner). -/
def polyExpr (p : Poly ℚ) : Expr :=
  (List.range (p.natDegree + 1)).reverse.foldl
    (fun acc i => .add (.mul acc .x) (.rat (p.coeff i))) (.rat 0)

/-- An element of `ℚ(t)` as an `Expr` (`num/den`). -/
def lvlExpr (g : Lvl 0) : Expr :=
  .mul (polyExpr (show Frac ℚ from g).1.num) (.inv (polyExpr (show Frac ℚ from g).1.den))

/-- **T5.** The problem `toTrig` computes from `e`. Problem data only (rule 9c). -/
structure TrigProblem where
  q : ℚ
  /-- the radicand in `t`, over `ℚ` -/
  aT : Lvl 0
  /-- the terms `(γ, c_t)`: `c_t = c(u(t))/t′ ∈ ℚ(t)` -/
  terms : List (ℚ × Lvl 0)
  /-- the routed expression `e_t = Σ c_t·exp(γ·log aT)` (`γ = 0`: `c_t` alone) -/
  et : Expr

/-- **T5.** `e_t` from the terms. -/
def etOf (aT : Lvl 0) (terms : List (ℚ × Lvl 0)) : Expr :=
  terms.foldl (fun acc p => .add acc
    (if p.1 = 0 then lvlExpr p.2
     else .mul (lvlExpr p.2) (.exp (.mul (.rat p.1) (.log (lvlExpr aT)))))) (.rat 0)

/-- **T5. `toTrig`:** the problem of `e`, or `none`. Computed from `e` (rule 9c): `q` (T2), the
radicand `A` (T3; `1` if there is none), the normal form, the Möbius change and the scaling
`1/t′` (T4), and realness of the radicand and of every coefficient. -/
def toTrig (e : ExprK QI) : Option TrigProblem := do
  let q ← chooseQ (trigRs e)
  let A := (radicandK e).getD (.cst 1)
  let s ← nf q A e
  let aK ← match radicandK e with
    | some a => match ← nf q A a with
        | [(0, c)] => pure c
        | _ => none
    | none => pure 1
  let aT ← realQ (toT aK)
  let terms ← s.mapM fun p => do pure (p.1, ← realQ (toT p.2 * invTp q))
  pure ⟨q, aT, terms, etOf aT terms⟩

/-! ## T6: the run -/

/-- **T6.** The trig route's answer: no problem, or `routeExpr2`'s answer on `e_t`. -/
inductive TrigRouted (e : ExprK QI) where
  | noRoute
  | routed (p : TrigProblem) (hp : toTrig e = some p) (r : Routed2 p.et)

/-- **T6. The run.** -/
def routeTrig (pr : Producers) (pr2 : Producers2) (e : ExprK QI) : TrigRouted e :=
  match h : toTrig e with
  | none => .noRoute
  | some p => .routed p h (routeExpr2 pr pr2 p.et)

/-- **T6.** The verdict: `routeExpr2`'s on `e_t`. -/
def TrigRouted.verdict {e : ExprK QI} : TrigRouted e → Option Bool
  | .noRoute => none
  | .routed _ _ r => r.verdict

/-! ## T7, T8: meaning -/

variable {L : Type u} [Field L] [Differential L]

/-- **T7.** The point `t = −i(u − 1)/(u + 1)` of `u` (`i` read by `σ`). -/
def tOf (σ : QI →+* L) (u : L) : L := -(σ ι) * (u - 1) / (u + 1)

/-- **T7.** `u = e^{iqx}`: the value `S.E(σ(i·q)·X)` (defined by S2). -/
def uOf (σ : QI →+* L) (S : ExpLog L) (X : L) (q : ℚ) : L := S.E (σ (ι * (q : QI)) * X)

/-- **T7.** The scale `w = (t′)⁻¹`, so that `t′ = 1` under `w·D` (`Scaled L w`, ADR 0009 D7). -/
def wOf (σ : QI →+* L) (S : ExpLog L) (X : L) (q : ℚ) : L := ((tOf σ (uOf σ S X q))′)⁻¹

/-- **T8.** `S` read in `Scaled L w`: the same `A`, `P`, `E`, `Lg` through `Scaled.of`/`val`.
`ExpLog`'s axioms are invariant under scaling the derivation (`(E a)′ = a′·E a` scales on both
sides). -/
def _root_.Risch.Build.ExpLog.scale (S : ExpLog L) (w : L) : ExpLog (Scaled L w) where
  A := S.A.comap (Scaled.ringEquiv w).toRingHom.toAddMonoidHom
  P := {p | p.val ∈ S.P}
  E := fun a => Scaled.of (S.E a.val)
  Lg := fun p => Scaled.of (S.Lg p.val)
  P_ne_zero := fun p hp h => S.P_ne_zero _ hp (by rw [h]; rfl)
  E_mem := fun a ha => S.E_mem _ ha
  Lg_mem := fun p hp => S.Lg_mem _ hp
  E_add := fun a ha b hb => Scaled.val_injective w (S.E_add _ ha _ hb)
  E_Lg := fun p hp => Scaled.val_injective w (S.E_Lg _ hp)
  Lg_E := fun a ha => Scaled.val_injective w (S.Lg_E _ ha)
  deriv_E := fun a ha => Scaled.val_injective w (by
    change w * (S.E a.val)′ = w * a.val′ * S.E a.val
    rw [S.deriv_E a.val ha, mul_assoc])

/-- **T7 (v4, re-review N-H1).** A G0 `integral` answer read in `L'`: realizations live in
`D`-stable subfields `K ⊆ L'`, as ADR 0017's `g0kReads` (ADR 0014's `Routed.Holds` asks for an
`OrigRealization` of the whole field, whose `gen` cannot hold in the scaled `L`). -/
def g0Reads {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C] [CharZero C]
    [Algebra C L']
    (inp : G0Input) (r : G0Result inp) (v : L') : Prop :=
  (∃ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : OrigRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v) ∧
  ∀ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : OrigRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v → r.Holds R

/-- **T7 (v4).** A Sub `integral` answer read in `L'`, as `g0Reads`. -/
def subReads {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C] [CharZero C]
    [Algebra C L']
    (inp : Sub.SubInput) (r : Sub.SubResult inp) (v : L') : Prop :=
  (∃ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : Sub.SubRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v) ∧
  ∀ (K : IntermediateField C L') (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : Sub.SubRealization inp C K, ((R.srcVal inp.src.f : K) : L') = v → r.Holds R

/-- **T7 (v4).** The `true` reading of a routed answer on `e_t` in `L'` at `t'`: ADR 0014's base
`g0`/`sub` `integral` answers through `g0Reads`/`subReads` (subfields); every other case through
ADR 0017's `Routed2.Holds` (whose `hyp`, `g0k`, `hypB`, `hypK`, `sq` readings already use
subfields, and whose `direct` reading is ADR 0008's). -/
def trueReads {et : Expr} {L' : Type u} [Field L'] [Differential L'] (C : Type u) [Field C]
    [IsAlgClosed C] [CharZero C] [Algebra C L'] (S' : ExpLog L') (t' : L') : Routed2 et → Prop
  | .base (.g0 p h₁ h₂ s r) =>
      match r with
      | .answer c hc hs (.integral a b) =>
          g0Reads C (p.toG0 s) (.answer c hc hs (.integral a b)) (et.eval S' t')
      | r' => Routed2.Holds C S' t' (.base (.g0 p h₁ h₂ s r'))
  | .base (.sub p k h₁ h₂ s r) =>
      match r with
      | .answer c hc hs (.integral a b) =>
          subReads C (p.toSub k s) (.answer c hc hs (.integral a b)) (et.eval S' t')
      | r' => Routed2.Holds C S' t' (.base (.sub p k h₁ h₂ s r'))
  | r₂ => Routed2.Holds C S' t' r₂

/-- **T7. What an answer means** in `S` at `X`, constants through `σ` (review H-1; lead,
2026-11-12; v4: re-review N-H1):
- `true`: **the routed answer's own meaning**, read in the scaled structure `Scaled L w`
  (`w = (t′)⁻¹`, `S.scale w`, at `t`) by `trueReads`: the entry points' certificate-reading
  meanings, per realization in `D`-stable subfields (`g0Reads`/`subReads` for ADR 0014's base
  routes, `Routed2.Holds` otherwise); ADR 0008's meaning of `e_t`'s own answer for `direct`.
- `false`: the `L`-level claim (ADR 0017's decision 7), no elementary integral over `L`. -/
def TrigRouted.Holds {e : ExprK QI} (C : Type u) [Field C] [IsAlgClosed C] [CharZero C]
    [Algebra C L] (σ : QI →+* L) (S : ExpLog L) (X : L) : TrigRouted e → Prop
  | .noRoute => True
  | .routed p _ r₂ =>
      (r₂.verdict = some true →
        trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₂) ∧
      (r₂.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-! ## Statements -/

/-- **S1 (provenance).** `routeTrig`'s answer is `routeExpr2`'s on the computed `e_t`. -/
theorem routeTrig_eq (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) : (routeTrig pr pr2 e).verdict = (routeExpr2 pr pr2 p.et).verdict := by
  sorry

/-- **S2 (the transfer: the front end's meaning).** In any `ExpLog` structure where `e` is defined
(`X′ = 1`, `σ` landing in the constants; no hypothesis on the constants, review N-1): with
`u = uOf σ S X q` (defined) and `t = tOf σ u`, we have `u ∉ {0, −1}`, `t′ = (q/2)(1 + t²) ≠ 0`,
`e_t` is defined at `t`, and `e = t′·e_t(t)`. -/
theorem toTrig_sound (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1) (e : ExprK QI)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p) :
    σ (ι * (p.q : QI)) * X ∈ S.A ∧
    let u := uOf σ S X p.q
    let t := tOf σ u
    u ≠ 0 ∧ u + 1 ≠ 0 ∧ t′ = ((p.q / 2 : ℚ) : L) * (1 + t ^ 2) ∧ t′ ≠ 0 ∧
    p.et.Defined S t ∧ e.eval σ S X = t′ * p.et.eval S t := by
  sorry

variable {C : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L]

/-- **S3 (soundness).** Every answer of the trig route holds, under ADR 0008's hypotheses for
`e` over `ℚ(i)` (`L` generated by `x` and the values of `e`'s subterms). -/
theorem routeTrig_sound (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) : (routeTrig pr pr2 e).Holds C σ S X := by
  sorry

/-- **S4 (`notElementary` transfers).** If `routeExpr2` answers `notElementary` on `e_t`, `e` has
no elementary integral over `L`. *Plan (review L-3):* the `x`-free part
`F = C(t, values of e_t's subterms)` (it contains `Lg A`) is `D`-stable; with a restricted
`ExpLog` (a local `letI`) and the scaled derivation it is a model of `e_t`; `L` is elementary over
`F` through `iq·X` (a logarithm: `(iqX)′ = u′/u`) and radicals; G2 and `ElementaryTower`
transitivity (new library work) give the `L`-level claim. The `false` half of S3. -/
theorem routeTrig_notElementary (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some false) :
    ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  sorry

/-- **S5 (`integral` transfers).** If `routeExpr2` answers `integral` on `e_t`, its own meaning
(`trueReads`: the entry point's certificate-reading meaning per realization in a `D`-stable
subfield, or ADR 0008's for `direct`) holds in the scaled structure `Scaled L w` at `t`. *Plan: the ∃ part from the `x`-free
model (S4's construction), the ∀ part by the entry points' per-realization soundness, as ADR
0017's N5 (risk R1).* The `true` half of S3. -/
theorem routeTrig_integral (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (p : TrigProblem) (hp : toTrig e = some p)
    (h : (routeExpr2 pr pr2 p.et).verdict = some true) :
    trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q)))
      (routeExpr2 pr pr2 p.et) := by
  sorry

/-- **S5′.** The corollary: an elementary integral over `L`, any constants. *Plan (as ADR 0017's
N5′; re-check N-1):* the entry point's F3 identity in the realization's subfield `K` is a
Liouville identity; it holds in `Scaled L w` (`K` a differential subfield); H8
(`hasElementaryIntegral_of_liouville`) there; then G2 back to `L`. -/
theorem routeTrig_hasElementaryIntegral (pr : Producers) (pr2 : Producers2)
    (e : ExprK QI) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (σ : QI →+* L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤)
    (hdef : e.Defined σ S X) (h : (routeTrig pr pr2 e).verdict = some true) :
    HasElementaryIntegralAnyConstants L (e.eval σ S X) := by
  sorry

/-- **S6 (no flip).** Two runs with possibly different producers never answer `true` and `false`
on the same `e`, when a structure satisfying S3's hypotheses exists. -/
theorem routeTrig_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) (e : ExprK QI)
    (hmod : ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L)
      (σ : QI →+* L) (S : ExpLog L) (X : L),
      (∀ c : C, (algebraMap C L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) ∧
      (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
      IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X}) = ⊤ ∧
      e.Defined σ S X) :
    ¬ ((routeTrig pr pr2 e).verdict = some true ∧ (routeTrig pr' pr2' e).verdict = some false) := by
  sorry

end Risch.Trig
```

## Appendix B: the tests v5 (`~/scratch/adr22/Tests.lean`, verbatim)

```lean
/-! # ADR 0022 draft v5: tests (Appendix B; appended to the draft) -/

namespace Risch.Trig.Tests
open Risch Risch.Build Risch.M2I Risch.G0 Risch.G0K Risch.Route Risch.Trig

abbrev E := ExprK QI
def X : E := .x
def I : E := .cst ι
def q (r : ℚ) : E := .cst (r : QI)
def dv (a b : E) : E := .mul a (.inv b)
def sub (a b : E) : E := .add a (.neg b)
/-- `e^{irx}` as ADR 0018's corpus writes it. -/
def ex (r : ℚ) : E := if r = 1 then .exp (.mul I X) else .exp (.mul I (.mul (q r) X))
def exn (r : ℚ) : E := .exp (.neg (.mul I (.mul (q r) X)))
def sinE (r : ℚ) : E := dv (sub (ex r) (exn r)) (.mul (q 2) I)
def cosE (r : ℚ) : E := dv (.add (ex r) (exn r)) (q 2)
/-- `√a` and `a^c` as ADR 0008's sugar: `exp(c·log a)`. -/
def rpow (a : E) (c : ℚ) : E := .exp (.mul (q c) (.log a))
def sqrtE (a : E) : E := rpow a (1/2)

def tt : Lvl 0 := Lvl.x 0
def kind (o : Option TrigProblem) : String :=
  match o with | none => "none" | some p => s!"q={p.q} terms={p.terms.length}"

/-! ## Positive: the class -/

-- 4.1.0:398-style: `cos³x·√(sin x)`: q = 1, radicand sin x = 2t/(1+t²), one term with γ = 1/2
def eA : E := .mul (.zpow (cosE 1) 3) (sqrtE (sinE 1))
#guard (toTrig eA).map (·.q) == some 1
#guard (toTrig eA).map (·.aT) == some (2 * tt / (1 + tt ^ 2))
#guard (toTrig eA).map (·.terms.map (·.1)) == some [1/2]
-- the coefficient is cos³·(1/t′) = ((1−t²)/(1+t²))³ · 2/(1+t²)
#guard (toTrig eA).map (·.terms.map (·.2)) ==
  some [((1 - tt ^ 2) / (1 + tt ^ 2)) ^ 3 * (2 / (1 + tt ^ 2))]

-- `1/√(1 + sin²(2x))`: `sinE 2` has both `e^{2ix}` and `e^{−2ix}`; `q` is the first least-`|r|`
-- exponent in `subterms` order (review N-2)
def eB : E := .inv (sqrtE (.add (q 1) (.zpow (sinE 2) 2)))
#guard (toTrig eB).isSome
#guard (toTrig eB).map (·.terms.map (·.1)) == some [-1/2]

-- `sin(2x)·cos(x)` (no radical): q = 1 divides 2
def eC : E := .mul (sinE 2) (cosE 1)
#guard (toTrig eC).map (·.q) == some 1
#guard (toTrig eC).map (·.terms.map (·.1)) == some [0]

-- `tan x · √(cos x)`: `cos x = (u + 1/u)/2` is one term (γ = 0), so its inverse is in the class
def eD : E := .mul (dv (sinE 1) (cosE 1)) (sqrtE (cosE 1))
#guard (toTrig eD).map (·.terms.map (·.1)) == some [1/2]
-- `1/√(cos x)` (an inverse of one term) is in the class
def eD' : E := .inv (sqrtE (cosE 1))
#guard (toTrig eD').isSome
-- `1/(1 + √(sin x))`: the inverse of a sum with two different `γ` is refused
#guard (toTrig (.inv (.add (q 1) (sqrtE (sinE 1))))).isNone

/-! ## Negative: leaving the class -/

-- `x` outside a trig node (also where reading `x` as `u` would be real: `(x + 1/x)·cos x`)
#guard (toTrig (.mul X (sinE 1))).isNone
#guard (toTrig (.mul (.add X (.inv X)) (cosE 1))).isNone
-- exponents with no common divisor among them (2 and 3)
#guard (toTrig (.mul (sinE 2) (cosE 3))).isNone
-- a real exponential
#guard (toTrig (.mul (sinE 1) (.exp X))).isNone
-- two radicands
#guard (toTrig (.mul (sqrtE (sinE 1)) (sqrtE (cosE 1)))).isNone
-- a non-real radicand in `t`: `√(e^{ix})` (u = (1+it)/(1−it) is not over ℚ)
#guard (toTrig (sqrtE (ex 1))).isNone
-- a non-real coefficient: `i·sin x`
#guard (toTrig (.mul I (sinE 1))).isNone
-- a zero radicand: `√0 · sin x` (its normal form is the empty sum, not one term)
#guard (toTrig (.mul (sqrtE (q 0)) (sinE 1))).isNone
-- no trig node at all
#guard (toTrig (sqrtE (q 2))).isNone
-- a `log` outside a radical node
#guard (toTrig (.mul (sinE 1) (.log (cosE 1)))).isNone

/-! ## Node recognition -/

-- `exp(i·x + 1)` is not a trig node (an offset); `exp((1 + i)·x)` is not (a real part)
#guard trigNode? (.exp (.add (.mul I X) (q 1))) == none
#guard trigNode? (.exp (.mul (.add (q 1) I) X)) == none
#guard trigNode? (ex 3) == some 3
#guard trigNode? (exn 2) == some (-2)
-- a radical node needs a rational, non-integer exponent
#guard (radNodeK? (rpow (sinE 1) 2)).isNone
#guard (radNodeK? (.exp (.mul (.cst (((1/2 : ℚ) : QI) + ι * ((1/2 : ℚ) : QI))) (.log (sinE 1))))).isNone
-- `exp(i·x·x)` is not a trig node (the exponent is not linear in `x`)
#guard trigNode? (.exp (.mul I (.mul X X))) == none
#guard trigNode? (.exp (.mul I (.add (.mul X X) X))) == none
#guard (radNodeK? (sqrtE (sinE 1))).map (·.1) == some (1/2)
-- `(√(sin x))⁻³ = sin^{−3/2}`: γ = −3/2
#guard (toTrig (.zpow (sqrtE (sinE 1)) (-3))).map (·.terms.map (·.1)) == some [-3/2]
-- `e_t` keeps one radical node for `cos³x·√(sin x)`
#guard (toTrig eA).map (fun p => (p.et.subterms.filter fun s => s matches .exp _).length) == some 1

/-! ## The routed `e_t` read back (review M-1, the reviewer's guards) -/

-- `e_t`'s rational part reads back as the computed term (polyExpr, lvlExpr, etOf's γ = 0 branch)
#guard (toTrig eC).map (fun p => toLvl0 (some tt) (fun _ => none) p.et == p.terms.head?.map (·.2)) == some true
#guard (toTrig eC).map (fun p => (toLvl0 (some tt) (fun _ => none) p.et).isSome) == some true
-- `e_t`'s radical is the computed radicand, with `n = 2` (etOf's radical branch, lvlExpr of `aT`)
#guard (toTrig eA).map (fun p => (toXY p.et).map (fun xy => (xy.n, xy.a))) == some (some (2, 2 * tt / (1 + tt ^ 2)))
-- a negated offset is not a trig node: `exp(−(i·x + 1) + (−1)) = e^{−ix}·e^{−2}`
#guard trigNode? (.exp (.add (.neg (.add (.mul I X) (q 1))) (q (-1)))) == none

-- re-review N-H1: the spike's G0 entry `sec x·√(sec x + tan x)` goes to ADR 0014's route `g0`
-- (whose `integral` meaning T7 reads through `g0Reads`, in subfields)
def eG : E := .mul (.inv (cosE 1)) (sqrtE (.add (.inv (cosE 1)) (dv (sinE 1) (cosE 1))))
#guard (toTrig eG).map (fun p => (toXY p.et).map (·.kind)) == some (some .g0)
#guard (toTrig eG).map (fun p => (toXY p.et).map (·.n)) == some (some 2)

/-! ## The Möbius change and the scaling -/

-- `u(t) = (1 + it)/(1 − it)`; `u(0) = 1`
#guard toT (LvlK.x 0) == mobU
-- `1/t′ · t′ = 1`: `invTp q · (q/2)(1 + t²) = 1`
#guard invTp 3 * (LvlK.const ((3/2 : ℚ) : QI) * (1 + LvlK.x 0 ^ 2)) == 1
-- realness: `sin x` in `t` is real, `u` is not
#guard (realQ (toT ((LvlK.x 0 - (LvlK.x 0)⁻¹) / (LvlK.const (2 * ι))))).isSome
#guard (realQ (toT (LvlK.x 0))).isNone
-- realness is on the reduced form: `(it)/(i)` is `t`
#guard realQ (LvlK.const ι * LvlK.x 0 / LvlK.const ι) == some tt

/-! ## The route -/

def none₂ : Producers2 := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none⟩
def none₃ : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
-- no problem: no route, no verdict
#guard (routeTrig none₃ none₂ (.mul X (sinE 1))).verdict == none
-- with no producers the routed `e_t` gives ADR 0008's own answer on it, or the report
#guard (toTrig eC).isSome

end Risch.Trig.Tests
```

## Appendix C: statement-level controls (`~/scratch/adr22/Ctrl.lean`, verbatim; compiled after A and B)

```lean

/-! # Statement-level controls (review H-1; `~/scratch/review-adr22/d/Ctrl.lean`, adapted to v3)

v2's `integral` meaning (`LiouvilleId`, read off the verdict alone) is kept here, as local
copies, to record why it was replaced: it read no certificate (`holdsV2_iff_of_verdict`), holds
for every derivative (`liouvilleIdV2_of_deriv`), and holds for `eC` in every structure
(`eC_identity`). v3/v4's T7 reads the routed answer itself (`holds_routed_true`). -/
namespace Risch.Trig.ReviewCtrl
open Risch Risch.Build Risch.Route Risch.Trig Risch.M2I Risch.G0
open scoped Differential
universe u
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- v2's `LiouvilleId` (a local copy; not in v3). -/
def LiouvilleIdV2 (f : L) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → L) (_ : ∀ i, (c i)′ = 0) (u : ι → L) (v : L),
    f = ∑ i, c i * Differential.logDeriv (u i) + v′

/-- v2's `TrigRouted.Holds` (a local copy; not in v3). -/
def HoldsV2 {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L) (r : TrigRouted e) : Prop :=
  (r.verdict = some true → LiouvilleIdV2 (e.eval σ S X)) ∧
  (r.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))

/-- v2 read only the verdict: two runs with the same verdict (any certificates, any route) had
the same meaning (the review's `holds_iff_of_verdict`). -/
theorem holdsV2_iff_of_verdict {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L)
    (r r' : TrigRouted e) (h : r.verdict = r'.verdict) :
    HoldsV2 σ S X r ↔ HoldsV2 σ S X r' := by
  simp only [HoldsV2, h]

/-- v2's `LiouvilleId` held for every derivative, with no logs (the review's
`liouvilleId_of_deriv`). -/
theorem liouvilleIdV2_of_deriv (v : L) : LiouvilleIdV2 (v′) :=
  ⟨Empty, inferInstance, fun _ => 0, fun i => i.elim, fun _ => 1, v, by simp⟩

/-- The no-radical subclass (`eC = sin 2x·cos x`): with `u′ = i·u` (`i² = −1`, `i′ = 0`),
`e(u) = v(u)′` for `v = −(u³ + u⁻³)/12 − (u + u⁻¹)/4`, so T7's `true` meaning holds for `eC`
in every structure, whatever the run did (Amendment F3's vacuity). -/
theorem eC_identity [CharZero L] (i u : L) (hi : i ^ 2 = -1) (hi' : i′ = 0) (hu : u ≠ 0) (hu' : u′ = i * u) :
    ((u ^ 2 - (u⁻¹) ^ 2) / (2 * i)) * ((u + u⁻¹) / 2) =
      (-(u ^ 3 + (u⁻¹) ^ 3) / 12 - (u + u⁻¹) / 4)′ := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have hinv : (u⁻¹)′ = -i * u⁻¹ := by
    have h1 : (u * u⁻¹)′ = 0 := by rw [mul_inv_cancel₀ hu]; exact Derivation.map_one_eq_zero _
    rw [Derivation.leibniz, hu', smul_eq_mul, smul_eq_mul] at h1
    field_simp at h1 ⊢
    linear_combination h1
  have h2 : (2 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 2
    simpa using this
  have h12 : (12 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 12
    simpa using this
  have h4 : (4 : L)′ = 0 := by
    have := (Differential.deriv : Derivation ℤ L L).map_natCast 4
    simpa using this
  have h12i : ((12 : L)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, h12]; simp
  have h4i : ((4 : L)⁻¹)′ = 0 := by rw [Derivation.leibniz_inv, h4]; simp
  have hu3 : (u ^ 3)′ = 3 * u ^ 2 * (i * u) := by
    rw [Derivation.leibniz_pow, hu', smul_eq_mul]; push_cast; ring
  have hw3 : ((u⁻¹) ^ 3)′ = 3 * (u⁻¹) ^ 2 * (-i * u⁻¹) := by
    rw [Derivation.leibniz_pow, hinv, smul_eq_mul]; push_cast; ring
  have hv : (-(u ^ 3 + (u⁻¹) ^ 3) / 12 - (u + u⁻¹) / 4)′ =
      -(3 * u ^ 2 * (i * u) + 3 * (u⁻¹) ^ 2 * (-i * u⁻¹)) / 12 - (i * u + -i * u⁻¹) / 4 := by
    simp only [div_eq_mul_inv, Derivation.map_sub, Derivation.leibniz, Derivation.map_neg,
      Derivation.map_add, hu3, hw3, hu', hinv, h12i, h4i, smul_eq_mul]
    ring
  rw [hv]
  field_simp
  linear_combination (48 * (u ^ 6 + u ^ 4 - u ^ 2 - 1) : L) * hi
/-- **v3/v4:** a routed answer's `true` half is exactly `trueReads` of the routed answer `r₂` itself,
in the scaled structure: the meaning reads `r₂` (its route, its certificate), not only the verdict.
A definitional unfolding (re-review N-L1): it records the shape; the discriminating controls are
ADR 0017's (its review L-2), and the four-route forgery table for the scaled reading waits for
the formal model (L-1). -/
theorem holds_routed_true {e : ExprK QI} (σ : QI →+* L) (S : ExpLog L) (X : L)
    (p : TrigProblem) (hp : toTrig e = some p) (r₂ : Routed2 p.et) :
    (TrigRouted.routed p hp r₂).Holds C σ S X ↔
      ((r₂.verdict = some true →
        trueReads C (S.scale (wOf σ S X p.q)) (Scaled.of (tOf σ (uOf σ S X p.q))) r₂) ∧
       (r₂.verdict = some false → ¬ HasElementaryIntegralAnyConstants L (e.eval σ S X))) :=
  Iff.rfl

/-- **The dispatch** (re-check N-2; the reviewer's `d/Route.lean`): the base G0 `integral` case of
`trueReads` is `g0Reads`, not ADR 0014's whole-field `Routed.Holds`. A change to `trueReads`'
match that loses this case fails here. -/
theorem trueReads_base_g0 {et : Expr} (S' : ExpLog L) (t' : L) (p : XYProblem) (h₁ h₂)
    (s : G0Stored) (c hc hs a b) :
    trueReads C S' t' (.base (.g0 p h₁ h₂ s (.answer c hc hs (.integral a b))) : Routed2 et) =
      g0Reads C (p.toG0 s) (.answer c hc hs (.integral a b)) (et.eval S' t') := rfl

end Risch.Trig.ReviewCtrl
#print axioms Risch.Trig.ReviewCtrl.trueReads_base_g0
#print axioms Risch.Trig.ReviewCtrl.eC_identity
#print axioms Risch.Trig.ReviewCtrl.holdsV2_iff_of_verdict
#print axioms Risch.Trig.ReviewCtrl.liouvilleIdV2_of_deriv
#print axioms Risch.Trig.ReviewCtrl.holds_routed_true
```

## Appendix D: commands and outputs (draft v5)

Drafts v4 → v5 (`diff Draft_v4.lean Draft.lean`): only the header and S5′'s docstring.

```
4c4
< # ADR 0022 draft v4: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)
---
> # ADR 0022 draft v5: trig descent (one radical over `sin`/`cos`/`tan` of `q·x`)
354,355c354,357
< /-- **S5′.** The corollary: an elementary integral over `L`, any constants (as ADR 0017's N5′:
< the meaning's realization lies in `Scaled L w`; then G2 back to `L`). -/
---
> /-- **S5′.** The corollary: an elementary integral over `L`, any constants. *Plan (as ADR 0017's
> N5′; re-check N-1):* the entry point's F3 identity in the realization's subfield `K` is a
> Liouville identity; it holds in `Scaled L w` (`K` a differential subfield); H8
> (`hasElementaryIntegral_of_liouville`) there; then G2 back to `L`. -/
```

Draft, tests and controls compiled together: exit 0. The only warnings are the seven `sorry` statements; all 45 `#guard`s pass. The controls' axioms:

```
'Risch.Trig.ReviewCtrl.trueReads_base_g0' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Trig.ReviewCtrl.eC_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Trig.ReviewCtrl.holdsV2_iff_of_verdict' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Trig.ReviewCtrl.liouvilleIdV2_of_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.Trig.ReviewCtrl.holds_routed_true' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`python3 scripts/mutate_common.py notes/decisions/0022-mutants.json` (main's harness) on v5 (exit 0):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 trigNode?: offset allowed: 2 #guard failures, 0 other errors -> caught
M2 trigNode?: real part allowed: 1 #guard failures, 0 other errors -> caught
M3 radNodeK?: integer exponent allowed: 1 #guard failures, 0 other errors -> caught
M3b radNodeK?: complex exponent allowed: 1 #guard failures, 0 other errors -> caught
M4 chooseQ: no divisibility filter: 0 #guard failures, 0 other errors -> survives (equivalent: nf refuses a trig exponent that is not a multiple of q, so a q that does not divide every r gives none either way)
M5 chooseQ: largest |r|: 0 #guard failures, 0 other errors -> survives (equivalent: all candidates have the same |q| (any two divide each other), and the mutant's strict |p| < |q| never replaces the first candidate: the output is identical, no sign flip (review L-2))
M6 nf: x allowed: 1 #guard failures, 0 other errors -> caught
M7 nf: no multiple-of-q check: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent, so the check in nf never fails)
M8 nf: second radicand allowed: 1 #guard failures, 0 other errors -> caught
M9 nf: log allowed: 1 #guard failures, 0 other errors -> caught
M10 nf: negative power keeps γ: 1 #guard failures, 0 other errors -> caught
M11 nf: inverse keeps γ: 1 #guard failures, 0 other errors -> caught
M12 realPoly: no realness check: 3 #guard failures, 0 other errors -> caught
M13 mobU: conjugate: 2 #guard failures, 0 other errors -> caught
M14 invTp: 1/q: 2 #guard failures, 0 other errors -> caught
M15 toTrig: radicand without the Möbius change: 10 #guard failures, 0 other errors -> caught
M16 toTrig: coefficients unscaled: 1 #guard failures, 0 other errors -> caught
M17 etOf: radical factor dropped: 4 #guard failures, 0 other errors -> caught
M18 linK: mul of two non-constants accepted: 1 #guard failures, 0 other errors -> caught
M19 cst 0 kept as a term: 1 #guard failures, 0 other errors -> caught
P1 polyExpr: coefficients reversed: 2 #guard failures, 0 other errors -> caught
P2 lvlExpr: num/den swapped: 2 #guard failures, 0 other errors -> caught
P3 etOf: exponent doubled: 3 #guard failures, 0 other errors -> caught
P4 etOf: radicand replaced by the coefficient: 1 #guard failures, 0 other errors -> caught
P5 etOf: gamma=0 term dropped: 1 #guard failures, 0 other errors -> caught
P6 linK: neg keeps the offset: 1 #guard failures, 0 other errors -> caught
P7 realQ: denominator not checked (read as num): 4 #guard failures, 0 other errors -> caught
summary: 24 caught, 3 equivalent, 0 required by a statement, 0 unexplained survivors []
```

`check_failure_sites.py` on v5:

```
ok   row `x` outside a trig node read as `u`: toTrig_sound, nf
ok   row a trig exponent that is not a multiple of `q`: toTrig_sound, chooseQ, nf
ok   row a second radicand, or a `log` outside a radical: toTrig_sound, nf
ok   row a non-real radicand or coefficient in `t`: toTrig_sound, realQ
ok   row `u = −1` or `t′ = 0` (the Möbius map's pole): toTrig_sound
ok   row `e_t` undefined where `e` is defined: toTrig_sound
ok   row `e_t`'s text differs from the computed terms (review M-1): toTrig_sound, toLvl0, toXY
ok   row an `integral` meaning that reads no certificate (review H-1): routeTrig_integral
ok   row a meaning that asks for a realization generating the whole scaled field (re-review N-H1): routeTrig_integral, g0Reads, subReads, trueReads
ok   row `notElementary` true only on the `x`-free part: routeTrig_notElementary
ok   row `integral` true only on the `x`-free part: routeTrig_hasElementaryIntegral
ok   row a producer-chosen sub-problem (rule 9c): routeTrig_eq
ok   row two runs disagree: routeTrig_no_flip
failure-site check passed (13 rows, draft /home/claude/scratch/adr22/Draft.lean)
exit 0
```

## Mutation spec re-targeted at the library (2026-11-18)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rule 10: the spec `notes/decisions/0022-mutants.json` now names the
merged code instead of the scratch draft, whose `import Risch` redeclared it. Draft: `Risch/Trig/Defs.lean` (all 27 mutant patterns occur there exactly once, unchanged). Tests: `Test/TrigChecks.lean` (it holds all 45 guards of the scratch `Tests.lean`), its import narrowed from `Risch` to `Risch.Trig.Defs` in the same change (Lean output identical: same 25 constants and hashes, same messages). Result as recorded at sign-off: 24 caught, the same 3 equivalent (M4, M5, M7), exit 0, no stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0022-mutants.json --strict-listings
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 trigNode?: offset allowed: 2 #guard failures, 0 other errors -> caught
M2 trigNode?: real part allowed: 1 #guard failures, 0 other errors -> caught
M3 radNodeK?: integer exponent allowed: 1 #guard failures, 0 other errors -> caught
M3b radNodeK?: complex exponent allowed: 1 #guard failures, 0 other errors -> caught
M4 chooseQ: no divisibility filter: 0 #guard failures, 0 other errors -> survives (equivalent: nf refuses a trig exponent that is not a multiple of q, so a q that does not divide every r gives none either way)
M5 chooseQ: largest |r|: 0 #guard failures, 0 other errors -> survives (equivalent: all candidates have the same |q| (any two divide each other), and the mutant's strict |p| < |q| never replaces the first candidate: the output is identical, no sign flip (review L-2))
M6 nf: x allowed: 1 #guard failures, 0 other errors -> caught
M7 nf: no multiple-of-q check: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent, so the check in nf never fails)
M8 nf: second radicand allowed: 1 #guard failures, 0 other errors -> caught
M9 nf: log allowed: 1 #guard failures, 0 other errors -> caught
M10 nf: negative power keeps γ: 1 #guard failures, 0 other errors -> caught
M11 nf: inverse keeps γ: 1 #guard failures, 0 other errors -> caught
M12 realPoly: no realness check: 3 #guard failures, 0 other errors -> caught
M13 mobU: conjugate: 2 #guard failures, 0 other errors -> caught
M14 invTp: 1/q: 2 #guard failures, 0 other errors -> caught
M15 toTrig: radicand without the Möbius change: 10 #guard failures, 0 other errors -> caught
M16 toTrig: coefficients unscaled: 1 #guard failures, 0 other errors -> caught
M17 etOf: radical factor dropped: 4 #guard failures, 0 other errors -> caught
M18 linK: mul of two non-constants accepted: 1 #guard failures, 0 other errors -> caught
M19 cst 0 kept as a term: 1 #guard failures, 0 other errors -> caught
P1 polyExpr: coefficients reversed: 2 #guard failures, 0 other errors -> caught
P2 lvlExpr: num/den swapped: 2 #guard failures, 0 other errors -> caught
P3 etOf: exponent doubled: 3 #guard failures, 0 other errors -> caught
P4 etOf: radicand replaced by the coefficient: 1 #guard failures, 0 other errors -> caught
P5 etOf: gamma=0 term dropped: 1 #guard failures, 0 other errors -> caught
P6 linK: neg keeps the offset: 1 #guard failures, 0 other errors -> caught
P7 realQ: denominator not checked (read as num): 4 #guard failures, 0 other errors -> caught
summary: 24 caught, 3 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
exit 0
```

## Amendment T2-gcd: the generator's q is the gcd of the multiples (signed off 2026-12-19)

**The bug** (the lead, 2026-12-19): `∫ sin(2x)·cos(3x) dx` was refused, though its answer is cos(x)/2 − cos(5x)/10 + C.
T2's `chooseQ` took, as `q`, the first input multiple of least `|r|` that divides every multiple. For {2, 3} none does,
so `toTrig` returned `none`. Same cause: `cos(x/2)·cos(x/3)`, `sin(4x)·cos(6x)`, and ADR 0028's NLM (X5 uses this
`chooseQ` on `thetaRs`).

**The change (T2-gcd).** `chooseQ rs = some (s·g)`: `g` the gcd of the `|r|` (`ratGcd`: the gcd of the cross numerators
over the product of the denominators), `s` the sign of the first `r` of least `|r|` (`leastAbs`, the old tie rule);
`none` when `rs = []` or `g = 0`. The sign rule makes the new `chooseQ` agree with the old one wherever the old one
answered on lists without `0` (S-T2c), so every input answered today keeps its `q`, its `u = e^{iqx}`, its problem in
`t` and its printed form; only inputs refused today change.

**Signed-off statements** (the lead, 2026-12-19: draft v0 as drafted, then S-T2c with `h0`):
- **S-T2a `chooseQ_spec`** (replaces the signed spec's `q ∈ rs`): `chooseQ rs = some q → q ≠ 0 ∧ q ∈
  AddSubgroup.closure {r | r ∈ rs} ∧ ∀ r ∈ rs, (r / q).den = 1`.
- **S-T2b `sigma_mul_mem_of_closure`**: if `σ(ι·r)·X ∈ S.A` for every `r ∈ rs`, then `σ(ι·q)·X ∈ S.A` for every `q`
  in the closure (`S.A` is an `AddSubgroup`, ADR 0008's `ExpLog`); **NLM's twin `ratCast_mul_mem_of_closure`** with
  `r ↦ r·X`. So `e^{iqx}` is reached as an integer combination of the nodes' exponents.
- **S-T2c `chooseQ_eq_old`** (conservativity), with **`h0 : ∀ r ∈ rs, r ≠ 0`**: `chooseQOld rs = some q → chooseQ rs =
  some q`. `chooseQOld` (the old body) lives in a test file only.
- No other statement changes: `toTrig`, `nf`, the Möbius map, ADR 0022's S1–S6 and ADR 0028's statements keep their
  text; only proofs that read `q ∈ rs` change.

**Why `h0`** (the numerical check before freezing, the zero-multipliers row): in Lean `r / 0 = 0`, so the old body counts
`0` as dividing everything and returns `some 0` on any list containing `0` (`chooseQOld [0, 2] = some 0`), where the new
body returns `2` (S-T2a needs `q ≠ 0`). Over 3,258 lists of one to three elements, S-T2c without `h0` failed on 351, all
containing `0`, and on none without `0`; S-T2a held on all 3,258. `trigRs` (`trigNode?_spec`) and `thetaRs` (ADR 0028
N-2) never contain `0`. A negative control in the tests shows the statement without `h0` is false (`[0, 2]`).

**Frozen Lean text:** `~/scratch/trig-gcd/frozen-v1/DraftT2gcd.lean`, sha256
`a8a4bfc9e376ffd24e517723cf8250b159b72c02ca85bae679e43959edf9e25b` (type-checked against `main` with only `sorry`
warnings; its 13 `#guard`s pass, among them the zero case and the two mutant controls).

**Build** (the lead): re-proofs where `q ∈ rs` is read (`Risch/Trig/Transfer.lean`, `Risch/Analytic/TrigRouted.lean`,
`Risch/NLM/{Side,SoundNE,Realize}.lean`); the neighbour tests; the rule-14 scan of the trig and NLM corpora through the
Lean entry points; checklist items 2, 8 (mutants M4, M5, M7 re-targeted, plus "least |r|" and "no sign",
`--strict-listings`) and 11; stop at 700 lines; gate after Preview.2.

### T2-gcd build record (2026-12-20, branch `adr22-t2gcd`)

**Code** (`aab7a8137`, `b988dc4c6`): `Risch/Trig/Defs.lean` (`ratGcd`, `leastAbs`, the new `chooseQ`),
`Risch/Trig/TransferLemmas.lean` (S-T2a `chooseQ_spec`, S-T2b `sigma_mul_mem_of_closure`, its twin
`ratCast_mul_mem_of_closure`, and helpers), re-proofs in `Risch/Trig/Transfer.lean`, `Risch/Analytic/TrigRouted.lean`,
`Risch/NLM/{Side,SoundNE,Realize}.lean`. No `sorry`; no other statement changed. Size: 586 Lean lines added, 44 deleted
(184 of the added in `Risch/`), against the stop at 700.

**Frozen text kept:** the definitions (`ratGcd`, `leastAbs`, `chooseQ`, `chooseQOld`, bodies included) and the four
statements, whitespace-normalized, are identical to the frozen draft (sha256 `a8a4bfc9…f9e25b`, re-hashed before
comparing; script `~/scratch/trig-gcd/cmp_frozen.py`).

**Tests.**
- `Test/Adr22T2gcd.lean`: S-T2c `chooseQ_eq_old` proved with `h0`; the negative control (the statement without `h0` is
  false, at `[0, 2]`: `chooseQOld [0, 2] = some 0`, `chooseQ [0, 2] = some 2`); the frozen draft's guards; item 2's
  degenerate rows (`[]`, `[0]`, `[0, 0]`, one element, repeated, a zero beside nonzeros, mixed signs, denominators).
- `Test/Adr22Statements.lean`: the bodies of `ratGcd`, `leastAbs`, `chooseQ` pinned by `rfl` against copies of the
  frozen text; S-T2a, S-T2b and its twin pinned by type and binders. `scripts/test_adr22_statements.py`: 9 rows added in
  its established pattern, logic unchanged (no sign; answering on `g = 0`; the tie rule; a wrong `ratGcd`; S-T2a with the
  old `q ∈ rs`; S-T2a without `q ≠ 0`; S-T2b without `h`; the twin over a larger set; S-T2b with `q` explicit): 2
  positive and 23 negative controls pass.
- `Test/TrigChecks.lean`: the `chooseQ` guards (they catch the mutants below).
- `Test/Adr70TrigGcd.lean` (the tool, the neighbours): `sin(2x)·cos(3x)` and its spellings, `cos(x/2)·cos(x/3)`,
  `sin(4x)·cos(6x)`, `sin(2x)·cos(−3x)` (the sign rule), S-T2c's unchanged `sin(x)·sin(2x)` and `sin(2x)²·cos(x)`; each
  expected form checked by hand with the product-to-sum identities.

**Rule 14: one changed expectation, no integral↔notElementary flip.** `Test/TrigChecks.lean`'s guard "exponents with no
common divisor among them (2 and 3)": old `(toTrig (.mul (sinE 2) (cosE 3))).isNone`, new `… .map (·.q) == some 1`.
Why: T2-gcd answers exactly this case (the lead's bug).

**Rule-14 scan, through the Lean entry points** (checklist item 9), the branch against the committed records:
- `route_trig_entries.json` (107): 0 changes of verdict, raw answer or issue. (The runner's 6,144 MB cap no longer fits
  its whole-`Risch` probe file, peak 6,151 MB, also on `main`; run with the cap raised to 12,288 MB from outside the
  script. Its exit 1 is the recorded STOP reach, 5 of 107, unchanged since ADR 0022.)
- `trig26_entries.json` (26): 26 of 26 integral, controls 3 of 3, as recorded.
- `run_g0x_corpus.py` (NLM): 16 answered (10 integral, 6 notElementary), 244 refused, all as ADR 0028's table.
- The trig2, bq and ADR 0018 corpora go through `integrateK` (`Risch/M2I/Run.lean`), whose 220 transitive `Risch`
  imports include no `Risch/Trig`, `Risch/NLM` or `Risch/Analytic` module: unaffected by construction, not run.
- The tool (`certirisch --json`, 426 inputs: the 320-entry CLI corpus, the 100-entry textbook benchmark, the neighbours),
  the branch against `main` with the same `Tool/Conditions.lean` fix: 3 verdict changes, all new answers
  (`notAnswered` → `integral`: `sin(2x)·cos(3x)`, `cos(x/2)·cos(x/3)`, `sin(4x)·cos(6x)`), and 1 other change
  (`sin(−2x)·cos(3x)`: refused before, now proved elementary but not printed). No change on any corpus input.

**Item 8, mutation table** (`notes/decisions/0022-mutants.json` re-targeted: M4 and M5's old patterns are gone with the
old body, so M4 is now "no gcd, g the largest |r|" and M5 "leastAbs reversed"; M20 "least |r|" and M21 "no sign" added;
M7's equivalence argument restated through S-T2a):

```
$ python3 scripts/mutate_common.py notes/decisions/0022-mutants.json --strict-listings
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.6 s, peak 4124 MB)
M4 chooseQ (T2-gcd): no gcd, g the largest |r|: 13 #guard failures, 0 other errors -> caught
M5 chooseQ (T2-gcd): sign of the largest |r| (leastAbs reversed): 3 #guard failures, 0 other errors -> caught
M7 nf: no multiple-of-q check: 0 #guard failures, 0 other errors -> survives (equivalent: chooseQ only returns a q dividing every exponent (S-T2a: ∀ r ∈ rs, (r / q).den = 1), so the check in nf never fails)
M20 chooseQ (T2-gcd): least |r| (q = m, no gcd): 6 #guard failures, 0 other errors -> caught
M21 chooseQ (T2-gcd): no sign: 2 #guard failures, 0 other errors -> caught
summary: 28 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], …
exit 0
```
(the other 24 rows as before, all caught; full log `~/scratch/trig-gcd/mutate.log`).

**Item 11, routing conservativity:** S-T2c (the new `chooseQ` agrees with the old one wherever the old one answered, on
lists without 0, which `trigRs` and `thetaRs` never contain), and the tool guards on answers given through the producers
today (`sin(x)·sin(2x)`, `sin(2x)²·cos(x)` in `Test/Adr70TrigGcd.lean`), unchanged.

**Found, not changed here:**
- **q < 0 is not printed.** When the least `|r|` is negative (`sin(−x)·cos(2x)`, `sin(−2x)·cos(4x)`, before T2-gcd too),
  the run proves the integral elementary but the display cannot print it ("cannot print it yet"). T2-gcd adds
  `sin(−2x)·cos(3x)` to that set. Pinned as today in `Test/Adr70TrigGcd.lean`; a display fix is a separate change.
- **The where-check was exponential** (`Tool/Conditions.lean`'s `alwaysPos`/`nonneg`): `sin(2x)·cos(3x)` took 65 s
  with T2-gcd alone, past the tool's 60 s default. Fixed on branch `tool-pos-linear` (`posNonneg`, the same values in
  one pass; `Test/Adr70PosLinear.lean`), merged into this branch: every neighbour now takes about 0.1 s.
