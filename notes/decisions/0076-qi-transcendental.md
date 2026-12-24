# ADR 0076: the ℚ(i) transcendental path

- **Status:** draft v1 signed off by the lead (2026-12-21); build next, on branch `adr68-qi` (`~/scratch/wt-qi`).
- **Origin:** GC's probe (ADR 0065 §28.45); the design is `notes/research/analytic-model/adr68/qi/design.md` (v2).
- **Move:** §1 is ADR 0068 §18, carried over unchanged. The only changes are its heading numbers: §18 is §1, §18.1
  is §1.1, §18.2 is §1.2.

## 1. Frozen draft v1 (2026-12-21), for sign-off (moved unchanged from ADR 0068 §18)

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

### 1.1 Definitions and statements (for sign-off)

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

### 1.2 Checklist (pre-sign-off items)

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

## 2. Signed off (the lead, 2026-12-21), verbatim

> 1. Signed off: the §18 draft v1 (adr68-qi, 5358263da), QI-D0–D7 and the
>    statements as frozen. Build order: prove first the ones most likely to
>    be false as stated (rebase_germ, the real reading on intervals, the
>    builder-never-fails statement). If any needs a change, stop and report
>    before building on it.
> 2. Move it to a new ADR: reserve the next free number, carry the text over
>    unchanged, and leave a one-line pointer in ADR 0068 §18. Give it its
>    own statement file and script from the start.
> 3. The draft has no line count. Send an estimate per stage (Q1, Q2, Q3a)
>    and a stop at about 1.3 times it, before Q1's first commit.
> 4. The proofs-on mutant that drops the continuity condition is required at
>    the build, not optional.
> 5. Conservativity: the route runs only on inputs that no current route
>    answers. Pin the current routes' answers on T0's sets and on the exp/log
>    inputs.
> 6. Send GC the file and name of QI-CJ (through me) once it's proved.

The ADR number is reserved in `RESERVED.md` (merge 7fa89b731).

## 3. Build plan (2026-12-22)

**Size estimate per stage** (Lean lines, library and tests; the stop is about 1.3 times the estimate):

| Stage | Content | Estimate | Stop |
|---|---|---|---|
| Q1 | QI-D0–D2, D6; `kbridgeκ`, `lowerQ_isSome`/`_none`, `lowerQ_real`, `cvalκ_conj`, `realFormK_conj`; tests | 900 | 1,170 |
| Q2 | QI-D3–D5, D7; `rebase_germ`, `runQ_*` (NEg, NE, I, RE, NV, T, R) with the builder-totality port; statement file; tests | 2,950 | 3,850 |
| Q3a | `RealForm.ofTower` in Tool (untrusted), shared with main's plan A; tests | 700 | 910 |
| Total | | 4,550 | 5,930 |

Q3b and Q4 are not in this table: Q3b has its own sign-off, and Q4 is a spec.

**The largest pieces in Q2:**
- the builder-totality port (ℚ's `Risch/Build/Totality.lean` is 556 lines): about 450;
- `rebase_germ`: about 350;
- `runQ_real_on` (generalizing A6b's `realForm_hasDerivAt_at`): about 350;
- `runQ_khyps_exist` (a domain exists at real points): about 350.

**Order (the lead, item 1).** The statements most likely to be false as stated are proved first, in scratch:
`rebase_germ`, `runQ_real_on`, `runQ_ne_buildFailed`. If any needs a change, stop and report before building on it.

**Statement check:** `Test/Adr76Statements.lean` and `scripts/test_adr76_statements.py`, from Q1's first commit. They
join `ci.yml` and `fullsuite.sh` at the first merge (the lead, item 2). §1.2's item 14 names `Test/Adr68qStatements.lean`;
this supersedes it.

**The build's proofs-on table** includes, as **required** (the lead, item 4), the mutant that drops `ContArg` for log
terms from `RealReadOn`.

**Conservativity (the lead, item 5).** The route runs only on inputs that no current route answers. Before the tool
route (Q4), the current routes' answers are pinned on T0's sets and on the exp/log inputs.

**QI-CJ:** once proved, its file and name go to GC through the lead (item 6).

## 4. The three risk-first statements (2026-12-22), and the rebasing revision (v2), for sign-off

**Settled (proved in scratch; axioms `propext`, `Classical.choice`, `Quot.sound`).**
- **The real reading on intervals.** `realFormK_hasDerivAt` (`~/scratch/qi/proofs/RealOn.lean`, 205 lines) holds
  for any certificate `checkTowerIntegralK` accepts, with `RealReadOn`.
  - It is A6b's local step, generalized. Log terms with coefficients in `K` are handled like root-sum terms: a local
    logarithm whose imaginary part differs from the continuous argument θU by a constant (`ArgRep`, keyed by the
    argument and valid for every coefficient).
  - `runQ_real_on` follows directly. **QI-RE is true as frozen.**
- **The builder never fails.** `buildK_total` (`~/scratch/qi/tot/`, 613 lines) states: `buildK` never answers
  `failed`, and every representation it builds passes `repOfK`. It holds over any `ConstCoords` field.
  - It ports ADR 0008 S5 (`go_spec`, `decide_good`, `repOf_of_walk`) and `Risch/Build/Order.lean`'s order lemmas.
    Report checks are left out; QI-R needs them, and they come with Q2.
  - The K-specific steps are `constOfK_cst` (a constant of a regular tower is found), `spanQK_spec`,
    `stepCheckK_spec` and `regularB_iffK`.
  - `runQ_ne_buildFailed` follows. **QI-T's third statement is true as frozen.**
- **`rebase_germ` was false as frozen** (stopped and reported):
  - The listed arguments could be any expression. A producer could list `1/(x − 5)` or `log(x − 5)`; the tower check
    passes, but the built expression is undefined at 5.
  - The first fix I proposed checked the identities in `k + 0·Σ identities`. The lead found it wrong: `k` is what the
    builder refuses with `expRoot` when rebasing is needed. Checked: `buildK (k + 0·Σ ids)` on eˣ·sin(x/2)·sin(x/3)
    with the honest witness gives `expRoot`; the identities alone build.

**The revision (v2), as the lead set it (2026-12-22).**
- **QI-D3 v2.**
  - `coordsIn w k`: every listed argument is the argument of an `exp` node of `k`.
  - `chkQ w := Σ identities`: the identities alone, without `k`.
  - `idsZero w c o`: each identity's value is checked to be `0` **separately**, so nonzero ones cannot cancel in the
    sum.
  - `packQ` is removed.
- **QI-D5 v2 (`runQ`).** With a witness that lists arguments, the run uses `rebase w k` only if all of these hold:
  `coordsIn` holds, `chkQ w` builds, and every identity is `0` there. Otherwise it uses `k`.
  - If the listed arguments themselves need rebasing (nested exponentials), the builder refuses `chkQ w`, and the
    run falls back to `k` and its typed refusal.
- **QI-RB v2 (`rebase_germ`).** New hypotheses: `coordsIn w k = true`, `repOfK (chkQ w) rc = .ok o`, and
  `idsZero w (chkQ w) o = true`. The conclusion is about `rebase w k`.
  - With `coordsIn`, every identity is built from subterms of `k`. So its hypotheses at z₀ come from `k`'s, and the
    tower of `chkQ` is realized at z₀ before any rebased expression is used. The proof is not circular.
- **QI-R v2.** The cited expression is `k` or `rebase (pr k) k`.

**Tests (v2), all passing.**
- **Required (the lead):** the honest witness makes eˣ·sin(x/2)·sin(x/3) answer integral **through the rebased
  path**. The `#guard` checks that the run built `rebase wOK k`.
- **Checks on the honest witness:** `chkQ wOK` builds with every identity `0`, and `coordsIn wOK k` holds.
- **Forgeries:**
  - `wBad1`: wrong coordinates;
  - `wBad2`: wrong basis;
  - `wBad3`: empty basis;
  - `wBad4`: one sign wrong;
  - `wBad5`: a listed argument `1/(x − 5)` that is not an `exp` argument (`coordsIn` refuses it);
  - `wBad7`: a listed argument whose identity holds but that is not an `exp` argument (`coordsIn` alone refuses it);
  - `wBad6`: identities that cancel in a sum, −b + b + b − b, but are nonzero separately.

  Each falls back to `expRoot`.
- **Nested:** listing `sin(x/2)·sin(x/3)`, the argument of `exp(sin(x/2)·sin(x/3))`, makes `chkQ` refused by the
  builder, and the run falls back to `expRoot`. Listing the inner arguments instead (the honest witness) rebases
  and answers.
- **Monomial check:** `e^{ι·x/2} − (e^{ι·x/2 − ι·x/3})³` rebases to `0`.

**Mutation table (v2).** Spec `notes/research/analytic-model/adr68/qi/mutants.json`; output `mut-v2.out`. Light mode, `--memory-max 12288`.
- **BASE:** 0 failures, 89.0 s.
- **Result:** 18 caught, 1 equivalent (M8, as in v1); exit 0.
  - **New mutants:**
    - M11 `coordsIn` always true (2 `#guard`s fail);
    - M17 `chkQ` contains `k`, **the lead's required mutant** (3 fail, among them the rebased-path guard);
    - M18 only the sum of the identities is checked (3 fail; `wBad6` among them);
    - M19 `runQ` ignores `coordsIn` (1 fails; `wBad7`).

**Draft v2:** `notes/research/analytic-model/adr68/qi/Draft.lean`, sha256 prefix `401094af92b1ad62`. The scratch proofs of the two settled statements are copied
to `notes/research/analytic-model/adr68/qi/scratch-proofs/`.

## 5. `rebase_germ` v2 proved; a worked instance of the real reading (2026-12-22)

**v2 approved (the lead, 2026-12-22):** QI-D3, QI-D5, QI-RB and QI-R as in §4 (4987e702b).

**`rebase_germ` v2: proved in scratch, no further change needed.**
- The proof is `~/scratch/qi/proofs/{KB,RB1–RB4}.lean`. It closes **a verbatim copy of the signed statement**
  (`rebase_germ_signed`); axioms `propext`, `Classical.choice`, `Quot.sound`. `kbridgeκ` (QI-KB) is proved the same
  way (`kbridgeκ_signed`), without `CharZero`.
- **Route.** The argument is made at the level of `ExprK.eval` in `D`'s own exp/log structure, where `log` is read by
  `D.Lg` and so does not depend on how the expression is written. Branches indexed by the expression's syntax made
  the log case circular: two log arguments can rebase to the same expression.
  1. `kbridgeκ`, per subterm: every subterm of `k` is defined in `D`'s structure, with its value the germ of its
     reading.
  2. `coordsIn`: every listed argument is an `exp` argument of `k`, so its value is in `D.A`, and every basis element
     (an integer combination of listed arguments) is in `D.A`. `chkQ w` is defined, because it adds only `+`, `·`,
     `−` and constants.
  3. `repOfK_sound` on `chkQ w`: every identity's tower value is `0`, so `aⱼ = Σ mₖ·bₖ` holds in `D`'s structure.
  4. `rebase_eval`: rebasing preserves definedness and the value. A replaced `exp aⱼ` becomes
     `∏ exp(bₖ)^{mₖ} = exp(Σ mₖ·bₖ)` (`evQ_mf`).
  5. `rebase_nz`: the rebased expression's inverted arguments are nonzero at z₀, through any analytic representative.
  6. `khyps_of_each`: from 4 and 5, the **canonical** branches `Lc`, an analytic representative of `D.Lg` of the
     value, meet `KHypsκ` for `rebase w k`, with the same germ as `k`.

**Worked instance 1 (the lead's request): ∫ eˣ·sin x, J = ℝ.** The run's certificate (`runQ` in Lean) has tower
height 2, **no log terms and no root sums**, and `v ≠ 0`.
- The tower is ℚ(i)(x)(t₁, t₂), with t₁′ = t₁ (eˣ) and t₂′ = ι·t₂ (e^{ix}). The top value is
  t₁·(t₂ − t₂⁻¹)/(2ι). A certificate of this shape has v = t₁·(−(1+ι)/4·t₂ − (1−ι)/4·t₂⁻¹), and v′ is the top value
  (checked by hand).
- Each `RealReadOn` hypothesis is met as follows:

| Hypothesis | Discharged by |
|---|---|
| φ_s, for every s ∈ ℝ: x ↦ germ of z, t₁ ↦ germ of e^z, t₂ ↦ germ of e^{iz}, constants a + bι ↦ a + bi (κ: ι ↦ I) | A differential ring hom on the tower's field. The derivative laws hold for the generators, and e^z and e^{iz} are algebraically independent over ℂ(z), because z and iz are ℚ-linearly independent modulo constants (the structure theorem the builder checks). This is the realization `repOfK_sound` gives at s |
| the top is represented by F(t) = eᵗ·sin t | φ_s(top) is the germ of e^z·(e^{iz} − e^{−iz})/(2i) = e^z·sin z, analytic, equal to eᵗ·sin t on ℝ |
| v is represented by V(t) = eᵗ·(sin t − cos t)/2 | φ_s(v) is the germ of e^z·(−(1+i)/4·e^{iz} − (1−i)/4·e^{−iz}) = e^z·(sin z − cos z)/2 |
| log terms (representatives, nonzero, `ContArg`) | none (vacuous) |
| root-sum terms | none (vacuous) |

  The conclusion is d/dt[eᵗ(sin t − cos t)/2] = eᵗ·sin t on ℝ.

**Worked instance 2: ∫ dx/(5 + 3cos x) (item 16's winding test), J = ℝ.** This one exercises the argument
hypotheses. The run's certificate has tower height 1 (E = e^{ix}), **v = 0**, no log terms, and **one root sum** with
`R` of degree 2. Its roots are α = ∓i/4, and its terms are S(−i/4) = E + 1/3 and S(i/4) = E + 3.

| Hypothesis | Discharged by |
|---|---|
| φ_s: x ↦ z, E ↦ e^{iz}, κ: ι ↦ I | as above |
| top represented by 1/(5 + 3cos t) | e^{iz}-form of 2e^{iz}/(3e^{2iz} + 10e^{iz} + 3), equal to 1/(5 + 3 cos t) on ℝ |
| V = 0 | v = 0 |
| S(−i/4) represented by eⁱᵗ + 1/3, **nonzero on ℝ** | \|eⁱᵗ\| = 1 ≠ 1/3 |
| its **continuous argument** (Im α ≠ 0) | θ₁(t) = t − arctan(sin t/(3 + cos t)). Since eⁱᵗ + 1/3 = eⁱᵗ·(1 + e^{−it}/3), whose second factor has real part ≥ 2/3, θ₁ is continuous on ℝ. It winds once per period, where the principal Arg would jump at t = π (§1.2 item 16(f)) |
| S(i/4) represented by eⁱᵗ + 3, nonzero; its continuous argument | θ₂(t) = arctan(sin t/(3 + cos t)) (real part ≥ 2) |

  The conclusion: the real form, Re α·log|S| − Im α·θ summed over the two roots, is (θ₁ − θ₂)/4 =
  t/4 − (1/2)·arctan(sin t/(3 + cos t)). Its derivative is 1/(5 + 3cos t) on all of ℝ, with no jump.

**In Lean:** both instances become tests at Q2's build, as concrete cases of QI-NV's `runQ_real_nonvacuous`. They use
the realization from `repOfK_sound` and the explicit θ's above. The certificate shapes above were read from `runQ`'s
answers in Lean; the hand formulas are checked by the derivative computations shown.

## 6. Q1 built (2026-12-22)

**Files** (branch `adr68-qi`): every definition is the signed text of the frozen draft v2, copied verbatim.
- `Risch/Analytic/QI/Reading.lean`: QI-D6 (`cvalκ`, `cvalP`, `LprinK`, `KHypsκ`), the bridge `cvalκ_σC`, **QI-KB
  `kbridgeκ`** (the scratch proof of §5, without `CharZero`), and **QI-CJ `cvalκ_conj`**.
- `Risch/Analytic/QI/Lower.lean`: QI-D0 (`mi`, `Pi`, `KI`, `ιI`, `PE`), QI-D1 `InQI`, QI-D2 (`sinQ`, `cosQ`,
  `lowerQ`), **QI-L1 `lowerQ_isSome`, `lowerQ_none`** and **QI-L `lowerQ_real`** (the transfer).
- `Risch/Analytic/QI/RealFormK.lean`: QI-D7 (`realFormK`, `RealReadOn`) and **QI-CJ `realFormK_conj`**. QI-D7 is
  here, not in Q2 as §3's table had it, because `realFormK_conj` (a Q1 statement) is about `realFormK`.
- `Test/Adr76Lower.lean` (tests), `Test/Adr76Statements.lean` and `scripts/test_adr76_statements.py` (the statement
  check).

**All seven Q1 statements are proved**; axioms `propext`, `Classical.choice`, `Quot.sound`.
- **`lowerQ_real`** is by induction on the input, with the point fixed. Each step composes an outer function analytic
  at the real value (`comp_real`); the steps that need the input's definedness are `⁻¹`, negative powers, `log`
  (positivity near the point, from continuity), `tan`, `cot`, `sec` and `csc`. `sinQ` and `cosQ` read as `sin` and
  `cos` for **either** embedding (`cvalP_sinQ`, `cvalP_cosQ`), since `κ ι² = −1` forces `κ ι = ±I` (`kappa_iota`).
- **`realFormK_conj`**: the roots read by the conjugate embedding are the conjugates of the roots (`rootsCK_conj`), and
  each term is invariant.
- **One binder added to match the signed text:** in the draft, `cvalκ_conj` sat in a section with `[CharZero K]`, so the
  signed statement has that (unused) instance; the library's statement has it too, so that the statement check
  compares it with the signed text exactly.

**Tests** (`Test/Adr76Lower.lean`):
- the draft's `InQI`/`lowerQ` guards and T0-agree over `QI`, with a control (sin ≠ cos);
- **both embeddings**: `sinQ` reads as `sin` and `cosQ` as `cos` under `σC` and under its conjugate `σC'`
  (`σC' ι = −I`, and `σC ι ≠ σC' ι`, so these are two tests);
- non-vacuity: `sinQ` and `cosQ` read differently at 0;
- the hypothesis `κ ι² = −1` is needed: over `ℚ` with `ι = 1`, `sinQ` reads as `sinh` (`sinQ_one`), which is not
  `sin` at 1 (`sinQ_one_ne`).

**The S0 entries rerun through Lean's `lowerQ` (the lead's point 3; item 6's stand-in removed).** Harness
`notes/research/analytic-model/adr68/qi/s1/` (untrusted, measure only): the tool's parser (`Tool.Syntax.parse`), a
syntax-only transcription to `DExpr` (no rewriting), the library's `InQI`/`lowerQ`, and the draft's `runQ` (Q2 is not
in the library yet) with no witness. Light mode, one input at a time, 290 s each.
- **The 76 mixed entries: 73 lowered: 60 `integral`, 11 `notElementary`, 2 `expConst`; 3 not lowered** (2 `sqrt`,
  1 `π`; outside `InQI`). Every answer is the same as S0's.
- **Correction:** §1.2 and the S0 paragraph say "the 71 entries it lowered". S0's own results have 73 (60 + 11 + 2 =
  73, and 76 − 3 = 73); "71" was an arithmetic slip in the text. The count to quote is 73.
- **S0's 16 extra inputs:** 14 answer as in S0. `x:rebase2` (sin(x/2)·sin(x/3)) is `expRoot` in both. `x:rebase3`
  (e^{x/2}·e^{x/3}·cos x) is `expRoot` here but `integral` in S0: the Python lowering merged the two exponentials,
  `lowerQ` keeps them as written, so the builder needs a rebasing witness. It becomes a rebasing test at Q2.
- **Times:** the five height-4 entries (3.5:605–609) take 32.0–35.0 s; everything else is under 3 s.

## 7. Q2 built, except QI-NV and QI-NE: stopped for a decision (2026-12-22)

**Proved in the library** (axioms `propext`, `Classical.choice`, `Quot.sound`; commits 7c0e2bb8f, 1ed177638,
b964d9814):
- **QI-RB** `rebase_germ` (§5's proof), **QI-T** (`runQ_ne_unknown`, `runQ_ne_invalid`, `runQ_ne_buildFailed`),
  **QI-RE** `runQ_real_on`, **QI-I** `runQ_integral_germ`, **QI-NEg** `runQ_notElementary_germ`, **QI-R**
  `runQ_refused`.
- Proof infrastructure:
  - `Risch/BuildK/Totality.lean`: ADR 0008 S5 over `K`, now with the report half (`ReportCheckedK`,
    `checkReportK_of_checked`, `buildK_report_ok`);
  - `Risch/Analytic/QI/RealOn.lean`: `realFormK_hasDerivAt`, §4's proof;
  - `runQ_ran` and `runQ_khyps`: an answer that ran was run on `k`, or on `rebase (pr k) k` with the witness checked,
    and `KHypsκ` carries over.
- **Statement check:** 15 statements and QI-D0–D7 pinned. `scripts/test_adr76_statements.py`: 2 positive and 24 negative
  controls (among them the lead's M17 and M18 as definition perturbations), path check 6 + 2; passed.
- **Tests:** `Test/Adr76Run.lean` runs the draft's guards against the library's `runQ`, including the required
  rebased-path guard. It adds S1's `x:rebase3`: `expRoot` without a witness, `integral` with one.

**Not proved: QI-NV `runQ_khyps_exist`, and so QI-NE `runQ_notElementary_on` and `runQ_real_nonvacuous`.**
- **The obstacle.** `KHypsκ` puts every `exp` argument's germ into one `ExpDomain`. Its `A` is an additive group on which
  `exp` is injective, so the ℤ-span of the arguments must contain no `2πin`, `n ≠ 0`.
- **Why it should hold on runs that answered.** A constant in that span is a constant of the run's regular tower,
  because the builder refuses any constant outside `ℚ(i)` (`expConst`). So it lies in `ℚ + ℚi`, and `π` is
  irrational.
- **Why the planned proof does not work (the circularity, as found).** Found on 2026-12-22, when starting
  `runQ_khyps_exist`'s proof at Q2's build. To show that the span avoids `2πiℤ ∖ 0`, the arguments' germs must be
  read as elements of a realization of the run's regular tower, where the regularity check applies. The only such
  realization is `repOfK_sound`'s in `M s` with `D.toExpLog`, reached through `kbridgeκ`. Both take `KHypsκ κ k s L D`
  as a hypothesis, and that already names the domain `D` being built. So the proof assumes what it is meant to
  construct.
- **A3b's way round (`cS r`, `Risch/Analytic/Complex.lean`) covers only part of the fragment.** A germ is in its
  domain when its imaginary part on the reals is analytic on `[0, r]` with a rational value at 0.
  - Covered: linear arguments, e^{sin x}, eˣ·sin x, 1/(5 + 3cos x).
  - Not covered: sin(log x) (`log` is singular at 0), and arguments whose value at every rational point is
    irrational.
- **§3's 350-line estimate assumed the domain was routine. It is not.**

**Options (the lead's decision):**
1. **(a) Add a hypothesis** to QI-NV, QI-NE and `runQ_real_nonvacuous`: the arguments' imaginary parts are
   admissible in A3b's sense (or a domain exists). This changes three signed statements, and QI-NE no longer covers
   sin(log x)-type inputs.
2. **(b) An analytic structure argument along the builder's walk.** Extend a domain and a realization one visited
   subterm at a time. At each `exp` or `log` step, use the step's regularity check (`spanQK`) to show the new germ
   adds no `2πiℤ` constant. Estimated at over 1,000 lines; it needs a germ-level Rosenlicht step (a new
   generator's germ is transcendental over the earlier ones).
3. **(c) A formal exp/log structure on the tower's own field**, with a transfer to germs. Size not estimated.

**The lead's count (2026-12-22): which inputs meet A3b's condition.**
- **The condition, on this fragment.** At a real point `s` where the input is defined, the germs `KHypsκ` puts in
  the domain are:
  - the user's `exp` arguments and the principal logs of its `log` arguments (`DefinedAt` asks for a positive
    argument); both are real on the reals, so their imaginary part is 0;
  - `±ι·a` for each trigonometric argument `a` (`sinQ`, `cosQ`), whose imaginary part is `±a`.

  So `cS s` holds them all exactly when every trigonometric argument `a`, as a real function, is the restriction near
  `s` of a function real-analytic on a neighbourhood of `[0, s]` whose value at 0 is rational. Equivalently, `a`
  continues analytically along the real segment to 0 and lands on a rational there. This is checked for both
  embeddings: the conjugate embedding only changes the sign.
- **T0's class: all of it, at every point, by construction.** Every argument is `r·x` with `r ∈ ℚ` (`T0Expr`,
  `argK`).
- **The 73 lowered mixed entries (S1).**
  - The method: `notes/research/analytic-model/adr68/qi/adm.py`, using sympy on the tool strings. It passes an argument that is a polynomial
    with rational coefficients, and prints every other argument for hand classification (19 entries).
  - This is a count for a decision, not a reach claim measured through Lean (checklist item 9).

  | Answer | Entries | Meet the condition (at every defined point) | Fail (at every defined point) |
  |---|---|---|---|
  | integral | 60 | 54 | 6 |
  | notElementary | 11 | 11 | 0 |
  | expConst (refused) | 2 | 1 | 1 |

  - **The 11 notElementary entries:** every trigonometric argument is a polynomial in `x` over `ℚ`.
  - **Integral entries passed by hand (12):** the arguments `e^{±x}`, `e^{±2x}` and `e^x − 1`. They are entire,
    with values 1, 1 and 0 at 0.
  - **The 6 failing integral entries:**
    - `4.7.5:209` cos(log(3x + 6)): analytic on `[0, s]` for every `s > −2`, but its value at 0 is `log 6 ∉ ℚ`;
    - `4.7.7:69` 1/(x(sin(log x) + 1)), `4.7.7:1668` sin²(log x)cos²(log x)/x and `3.5:282` sin²(log x)/x: `log x`
      is singular at 0;
    - `4.7.7:1767` (…)·sin(x⁵ log x) + 10x⁹cos(x⁵ log x) and `3.5:531` log x·sin(x log x) + sin(x log x):
      `x⁵ log x` and `x log x` are not analytic at 0.
  - **The failing refusal:** `4.7.6:159` (e^{3x−1}·sin(e^{3x−1} + 1)·cos(e^{3x−1}); value `e⁻¹ (+1) ∉ ℚ` at 0). It is
    refused (`expConst`), so QI-NV is not about it.
- **S0's 16 extra inputs.** Two fail, `x:sinlog` sin(log x) and `x:xi` x·sin(log x), both integral and both with
  `log x` as the argument. Every other extra passes, including the six notElementary extras (`e^{sin x}`,
  sin(eˣ), log(sin x), sin(sin x), eˣ·sin(x²), log(sin x)·e^{sin x}·cos x).
- **Reading.**
  - **Every failure is an integral answer;** no notElementary answer in either set fails. So under (a), QI-NE's
    interval form keeps every notElementary answer in these sets. What (a) loses is QI-NV's non-vacuity for 6 of 60
    integral answers (and 2 extras): QI-I and QI-RE still hold, but no realization is proved to exist for them.
  - **The `log 6` failure is an artifact of anchoring the domain at 0, not a real obstacle:** the span of
    {i·log(3x+6)} has no `2πin` constant. Neither is `log x`.
  - **Option (b)** would cover all eight failures.

**Measured again in Lean.** A Lean test `AdmQ`, run on the tool parser's `DExpr` for all 92 S1 inputs, rejects
exactly the entries named above: 6 integral and 1 expConst among the mixed, and `x:sinlog` and `x:xi` among the
extras. It agrees with the hand classification on every input.
- The run: `notes/research/analytic-model/adr68/qi/s1/AdmRun.lean`, output `adm.out` beside it, run with
  `lake env lean --run`.
- One gap was found and fixed first: `x/2` parses as `x·2⁻¹`, so `val0` now accepts inverses of nonzero rationals.

**Option (a), proposed (not signed; the three signed statements above are unchanged until the lead approves).**
The draft is `notes/research/analytic-model/adr68/qi/s1/QIAdm.lean`: it compiles, its 16 `#guard`s pass, and the
three statements are `sorry`.
- **QI-D8 `val0`, `AdmQ` (new definitions).**
  - `val0` decides, by syntax only, a rational value at 0 for an argument that is entire on ℝ. It accepts `x`,
    rationals, inverses of nonzero rationals, `+ × −`, nonnegative powers, and `exp`, `sin` and `cos` of
    arguments whose value at 0 is 0.
  - `AdmQ e` holds when every trigonometric argument of `e` has such a value.
  - It is a sufficient test: sin(tan x) is admissible near 0, and `AdmQ` rejects it (a guard).
  - Guards:
    - rejected: cos(log(3x+6)), sin(log x), sin(x log x), sin(e^{3x−1}), sin(sin(x+1)), sin(1/(x+1)), 0⁻¹;
    - accepted: sin(x+1), eˣ·sin(eˣ), sec(eˣ−1), sin(sin x), log(sin x)·e^{sin x}, 1/(5+3cos x), eˣ·sin(x²),
      sin(x/2).
- **The three statements as signed, each with one added hypothesis `(hadm : AdmQ e = true)`:** QI-NV
  `runQ_khyps_exist`, QI-NE `runQ_notElementary_on`, and QI-NV `runQ_real_nonvacuous`.
- **How it is proved.**
  - The domain is A3b's `Ac s`. It is injective by `Ec_injOn`, so it gives an `ExpDomain`.
  - A new lemma is needed: `AdmQ e` and `lowerQ ιI e = some k` put every exp-argument germ and every principal-log
    germ of `k` into `Cset s`, at every `s` where `e` is defined.
  - Estimate: about 600 lines for the three statements and that lemma. Q2 would then be about 2,980 of its 3,850
    stop.
- **The tool (Q4's spec).**
  - A notElementary answer prints the interval form only when `AdmQ e` holds, and otherwise only what QI-NEg proves
    (the germ form).
  - For an integral answer with `AdmQ e` false, QI-I and QI-RE still hold. Only `runQ_real_nonvacuous`'s
    non-vacuity is missing.
- **(b) afterwards:** its own follow-up stage, sized then, restoring the signed statements without `hadm`.

The rest of Q2 goes on: the mutation table (with the required proofs-on `ContArg` mutant) and the M2-I cross-checks.

**The 59 M2-I cross-checks (design item 5).** On the 59 mixed entries where ADR 0018's M2-I accepted a produced
antiderivative (`~/scratch/adr68/m4b/m2i/lean.out`: 59 `integral`), S1's `runQ` (§6, the signed v2 text, identical to
the library's) answers `integral` on all 59. None is `notElementary` against a checked antiderivative, and none is
refused.

**Mutation table (Q2, the library).**
- **Run:** spec `notes/research/analytic-model/adr68/qi/mutants-q2.json`, output `mut-q2.out` beside it. The draft is
  the list of 8 library files (harness rule 10), and the tests are `Test/Adr76Lower.lean` and `Test/Adr76Run.lean`.
  Command: `scripts/heavy_run.sh --light python3 scripts/mutate_common.py <spec> --root . --memory-max 12288
  --strict-listings`; **exit 0**.
- **BASE:** 0 failures, 242.4 s, peak 6,373 MB (over half the cap; the harness warns).
- **Result: 18 caught, 1 equivalent** (M8, as in v1/v2). Among the caught are the lead's required M17 (`chkQ`
  contains `k`; 4 `#guard`s fail, among them the rebased-path guard) and M18 (only the sum checked; 3).
- **Proofs-on, 2 caught:**
  - **P1 (the lead's required mutant):** `RealReadOn` without `ContArg` for log terms. `realFormK_hasDerivAt`'s proof
    fails where it takes the `ContArg` hypothesis apart (checked separately).
  - **P2:** the same for root-sum terms.
  - As harness rule 8 says, proof breakage is weaker evidence than a `#guard`. That the condition is needed
    mathematically is item 16(f)'s winding check.

## 8. Option (a) signed and built; Q2 closed (2026-12-22)

**Signed (the lead, 2026-12-22).** Two changes, as in `notes/research/analytic-model/adr68/qi/s1/QIAdm.lean`:
- QI-D8 (`val0`, `AdmQ`);
- `hadm : AdmQ e = true` added to `runQ_khyps_exist`, `runQ_notElementary_on` and `runQ_real_nonvacuous`.

The library texts match that draft verbatim (diffed). §1's statements without `hadm` remain the target of option (b).

**Q4's wording rule (the lead), for both kinds of answer:**
- **notElementary:** the interval form (QI-NE) only when `AdmQ e` holds; otherwise only QI-NEg's germ form.
- **integral:** the interval reading (QI-RE) only when `AdmQ e` holds. Without it, QI-RE's conditions may never be
  met. Otherwise only what QI-I proves.

**Option (b) is a follow-up stage, sized when it starts.** It would build the domain along the builder's walk (§7).
It restores the signed statements without `hadm`, which covers the eight S1 inputs `AdmQ` rejects.

**Proved** (axioms `propext`, `Classical.choice`, `Quot.sound`; `lake build Risch` passes):
- **`Risch/Analytic/QI/Adm.lean`** (379 lines):
  - QI-D8;
  - `val0_spec`: an argument with a `val0` is real-analytic everywhere, with that value at 0;
  - `acDom s`: A3b's `Ac s` as an `ExpDomain`, injective by `Ec_injOn`;
  - `lower_good`: by induction, every subterm of an admissible lowered input meets `KHypsκ`'s condition at every
    real point where the input is defined;
  - **QI-NV `runQ_khyps_exist`** (domain `acDom s`, principal branches);
  - **QI-NE `runQ_notElementary_on`.** It needs one embedding of ℚ(i) into ℂ: `ιI_mul_ιI` (by the kernel) and
    `emb_nonempty` (`card_emb`).
- **`Risch/Analytic/QI/RealNV.lean`** (301 lines):
  - **The domain moves with the point** (`cset_eventually`, `khyps_eventually`). The analytic continuation of an
    admissible imaginary part to `[0, r]` also covers `[0, s]` for `s` near `r`. So one branch choice `L'`, the
    rebased run's included, meets `KHypsκ` with `acDom s` on a whole neighbourhood of `r`. This removes the
    circularity of §7 for admissible inputs.
  - **Coherence over K** (`coherent_of_gensK`, `run_gensK`, from ParamFront's `GenInvS`): every tower element is
    read coherently along that neighbourhood.
  - Then AC-3c's generic layer, and a continuous argument of every log term on an interval to the right of `r`.
  - **QI-NV `runQ_real_nonvacuous`.**
- **One change outside QI:** `exclSet_discrete_genK` and `cross_reps_exist_genK` (`Risch/Analytic/Coverage3c.lean`)
  lose their `RealK κ'` hypothesis.
  - Neither proof used it: it was only passed on.
  - Both are helpers, not signed statements. The signed `realForm_cross_K` is unchanged; it still takes `hκ'` for
    `realForm_hasDerivAt_gen_onK`.
  - ℚ(i)'s κ is not real, so QI needs the helpers without it.

**Statement check.**
- `Test/Adr76Statements.lean` now pins QI-D8 case by case and copies 18 statements.
- `scripts/test_adr76_statements.py` gains 8 rows in its established pattern; its logic is unchanged:
  - the three statements without `hadm`, and QI-NE with `hadm` implicit;
  - `AdmQ` not checking a sin argument;
  - `val0` reading log as 0 (this admits sin(log x));
  - `val0` accepting exp of a nonzero value;
  - `val0` inverting 0.
- **Result:** passed, 2 positive and 32 negative controls, plus the path check with its 2 controls.

**Tests: `Test/Adr76Adm.lean`** (29 s).
- QI-D8's 16 sanity guards.
- Q4's wording rule as the test helper `claimQ`; Q4's tool route must implement it.
- Each of the six inadmissible integral entries (`4.7.5:209`, `4.7.7:69`, `4.7.7:1668`, `4.7.7:1767`, `3.5:282`,
  `3.5:531`) runs to `integral` and gets the weaker wording, `germInt`.
- Controls:
  - x·eˣ·sin x gets the interval wording (`intervalInt`);
  - eˣ·sin(x²) gets `intervalNE`;
  - the inadmissible notElementary input sin(x·log x) gets the germ wording (`germNE`).
- A copy with one wording guard flipped fails at that guard.

**Size.** The Q2 additions for (a) are about 870 Lean lines: library 680, statement file 96, tests 97. Q2 is then
about 3,250 of its 3,850 stop.

**Mutation table (QI-D8).**
- **Run:** spec `notes/research/analytic-model/adr68/qi/mutants-q2a.json`, output `mut-q2a.out` beside it. The draft
  is `Risch/Analytic/QI/Adm.lean`, its 13 proved helpers are `sorry`'d, and the test is `Test/Adr76Adm.lean`.
  Command: `scripts/heavy_run.sh --light python3 scripts/mutate_common.py <spec> --root . --memory-max 12288
  --strict-listings`; **exit 0**.
- **BASE:** 0 failures, 19.2 s, peak 6,213 MB (over half the cap; the harness warns, as for Q2's table).
- **Result: 7 caught, 0 equivalent.** Each is caught by `#guard` failures, the count in parentheses:
  - A1 `val0` reads log as 0 (11);
  - A2 `AdmQ` does not check trigonometric arguments (16);
  - A3 exp of any value (1);
  - A4 sin of any value (1);
  - A5 inverts 0 (1);
  - A6 inverts any argument (2);
  - A7 `AdmQ` accepts everything (6).

## 9. Q4: the tool route, spec (draft, 2026-12-22; for the lead)

Q4 is a spec, not a statement: the route's readings are the signed QI statements, and the tool is untrusted. Who
builds the wiring is the lead's call (Tool wiring has gone to main so far); this section is what it must do.

**9.1 Where the route sits (conservativity, the lead's item 5).**
- Today a trigonometric input goes through `trigOutcome` (`Tool/Run.lean`). Mixed inputs like eˣ·sin x reach one of
  its two `unsupported` exits: `Trig.lowerK`'s error (outside T0's class) or `routeTrig3`'s `.noRoute`.
- **The route runs only at those two exits**, and only when the input is in `InQI` and has a trigonometric node.
  Every input any current route answers (`integral`, `notElementary`, `refused`, `needsInput`) keeps its outcome
  byte for byte. Pure exp/log inputs never reach it.
- The input reaches `runQ` as ADR 0072's `DExpr`. Tool has no `Src → DExpr` converter yet; one is needed (untrusted,
  pinned by tests on the 92 S1 inputs: its `DExpr` lowers to the same `ExprK` as S1's).
- Producer: `pr` is the rebasing producer (untrusted; every statement holds for any `pr`). The embedding is
  `ιI ↦ I` (QI-D6's tool instance).

**9.2 What each answer says (the lead's wording rule, §8; the test helper `claimQ` in `Test/Adr76Adm.lean`).**
- **notElementary, `AdmQ e`:** the interval form (QI-NE), with §1's notElementary text (the design's §4 proposal,
  as decided): "No elementary formula has this derivative: proved, not a failed search. This includes formulas
  with sin, cos, tan, their inverses and complex constants such as i." The sentence on how the proof writes sin x
  goes under `--details`.
- **notElementary, not `AdmQ e`:** only QI-NEg's germ form: "near each point where it is defined, no elementary
  function has this derivative".
- **integral, `AdmQ e`:** the display (9.3), and the interval reading (QI-RE): it is an antiderivative on every open
  interval where the integrand is defined and the logarithms' arguments are nonzero. QI-NV says such intervals
  exist.
- **integral, not `AdmQ e`:** only what QI-I proves: "an elementary antiderivative exists near each point where the
  integrand is defined". No interval claim, because QI-RE's conditions may never be met (§7).
- **Refusals (QI-R):** `notInFragment` never reaches the tool (the route runs only on `InQI` inputs). `report r` is
  worded from the report's kind as ADR 0018's reports are today (e.g. `expConst`: "needs the constant e^c"; `expRoot`:
  "needs a common root of exponentials"). `buildFailed` cannot occur (QI-T) and is shown as an internal error if it
  ever does.
- **Never:** `unknown` and `invalidTower` (QI-T).

**9.3 The display (Q3a).**
- `RealForm.ofTower` on the run's tower, the certificate's `v` and logs, and `conjQI`'s ℚ(i) data for `KI`. It
  returns a `DForm`, printed by main's single printer.
- **Checking:** ADR 0074's `checkT` where its encoding covers the display (one circular generator: trig in x, no
  exp/log); otherwise DispCheck numerically, said so in the output, until Q3b.
- **Fallback:** when `ofTower` refuses (`Refuse`: root sums, a degree ≥ 2 factor over E, a mixed exponential) or the
  check fails, the answer stays `integral` (the verdict is the run's). It is worded honestly as proved but not
  printed in real form, like `trigOutcome`'s `notShown` today, and the proved complex form goes under `--details`.
- **Measurement (the lead, 2026-12-22):** once adr68-qi is on main, count over `runQ`'s outputs and T0's inputs how
  many answers hit `circDeg2`, with examples. If it's common, a jump-free method becomes its own item.

**9.4 Tests the wiring must bring (the pre-sign-off checklist).**
- **Item 11, conservativity:** the current outcomes are pinned before the wiring and unchanged after it:
  - on T0's sets ({2, 3} seed 7 and {1/2, 1/3} seed 12345 at depth 2; {2, 3} seed 99 at depth 3);
  - on the parity set's exp/log inputs;
  - with at least one guard where the router answers through a producer (`routeTrig3` with `routedProducers`).
- **Route reach:** the 73 lowered S1 entries through the tool, verdicts equal to `runQ`'s (§6); the six inadmissible
  integral entries print the germ wording, and x·eˣ·sin x, eˣ·sin(x²) and sin(x·log x) are controls for the other
  three wordings.
- **Display:** 1/(5 + 3 cos x) prints x/4 − ½·arctan(sin x/(3 + cos x)) and passes `checkT`; eˣ·sin x passes
  DispCheck.
- **Timing:** the five height-4 entries (34.9–37.9 s in light mode, §1) are re-timed under the lock with the stage
  named, as §1 requires. The tool's existing per-run limit applies, and an entry that exceeds it gets the tool's
  time-limit wording, not a verdict.

**9.5 Size.** Wiring and converter about 250 lines, tests about 200; the measurement script is outside Lean.
Q3b (`checkT` on towers) is separate, with its own sign-off.

## 10. Q3a and Q4 built (2026-12-22)

**Q3a (`RealForm.ofTower`, branch `adr76-q3a`, merged into this branch).** It returns a `DForm`, never text. Tests
are in `Test/Adr76RealForm.lean`:
- the four single-E classics are judged by ADR 0074's `checkT`, with three `checkT` negative controls;
- two-generator and non-trig cases are checked numerically;
- three refusals are pinned with honest controls.

Refusals are typed (`Refuse`). Factors of degree ≥ 2 over a circular generator stay refused (`circDeg2`; the lead,
2026-12-22); measuring how often that happens waits until this ADR's Q1+Q2 are on main. Root sums wait for plan B. Tool
has no printer of its own: the debug format lives in the test file.

**Q4 (§9), as built** (the lead, 2026-12-22: I build it, stop 600 lines).
- **Files:**
  - `Tool/QIRoute.lean`: the route, the wording rule, the display check and the fallback;
  - `Tool/ToDExpr.lean`: the single `Src → DExpr` converter `ofSrc`, which main reuses, and `toText`;
  - `Tool/Run.lean`: 16 lines (an import, `qiOutcome`, and the call at `trigOutcome`'s two `unsupported` exits). Main
    approves this diff through the lead.
- **Size:** 418 Lean lines plus the 16 in `Run.lean`, of the 600-line stop.
- **Departures from §9 (the lead's decisions, 2026-12-22):**
  - `toText` is kept, **marked temporary**: a stopgap ASCII renderer, because Q4 needs text to show until main's single
    `DForm` printer exists. The parser reads it back (round trip), and main's printer replaces it.
  - **A deliberate difference from §9.3, accepted by the lead.** "Proved, not printed in real form" follows the tool's
    existing convention (`trigOutcome`'s `notShown`): verdict `unsupported`, reason "integral, not printed". §9.3 said
    the verdict stays `integral`. The text says it is proved, and the proved ℚ(i) form is under `--details`.
  - No rebasing producer is wired (`noRebase`): inputs that need one get the builder's typed `expRoot` report, worded
    as such. Every signed statement holds for any producer.
- **Tests (`Test/Adr76Tool.lean`):**
  - the readings name library theorems;
  - the converter is checked, including its round trip up to Q3a's normal form, with a control;
  - inputs answered by `routeTrig3` (1/(5 + 3 cos x) through its producers, sin²x, tan x) keep their route, and
    exp/log inputs never reach the route;
  - the four wordings: the six inadmissible S1 entries get the germ form, with x·eˣ·sin x, eˣ·sin(x²) and sin(x·log x)
    as controls;
  - the display notes and a refusal.

  A copy with one wording guard flipped fails at that guard.
- **Re-timing (§1; under the lock, the after binary, `~/scratch/qi/q4/retime.out`):**
  - 3.5:605 took 38.6 s, 3.5:609 37.6 s, 3.5:606 37.1 s, 3.5:607 36.4 s and 3.5:608 36.4 s;
  - each answers `notElementary` through `runQ`, as S1 did, so there is no flip;
  - the stage is the run: S1's own 32.0–35.0 s is `runQ`; the tool adds 3–4 s;
  - 61–64% of the tool's 60 s limit.

  The lead, 2026-12-22: time these five in the browser too once the web build exists; if they exceed the page's 60 s,
  that is a later speed item (where `runQ` spends its time on height-4 towers).
- **Conservativity (checklist item 11; `notes/research/analytic-model/adr68/qi/q4/conserv.py`, a correctness run with
  no lock).** Inputs: main's dump of T0's sets (`~/scratch/plans/planB/t0.txt`, from plan A's measurement) plus the
  parity set, 1,006 distinct. The tool before Q4 (main plus Q3a, `Run.lean` unchanged) was compared with the tool after
  it, at 60 s per run:
  - 1,002 identical;
  - 2 newly answered by `runQ`, both unanswered before: x·sin x and eˣ·sin x;
  - 2 differing by the time limit only, both `routeTrig3` inputs, identical at 300 s on both binaries (same verdict,
    route and antiderivative);
  - **0 other differences.**
- **Changed test expectations (rule 14; none is an integral ↔ notElementary flip).** x·sin x was the tests' example of
  a trig input outside scope. It is answered now (old: notAnswered, unsupported; new: integral, route `runQ`):
  - `Test/Adr70U1.lean` (2 guards and 1 list) and `Test/Adr70U4.lean` (2 guards): `sqrt(x)*sin(x)`, outside `InQI`
    and unsupported with the same reason, stands in, and x·sin x is pinned as answered;
  - `Test/Adr70U4.lean`: sin²x's ASCII form x/2 − (1/4)·sin(2x), whose integral was refused (x outside sin), is
    answered now (old notAnswered, new integral via `runQ`).
- **Gate (the lead, 2026-12-22):** once main approves the `Run.lean` hunk and adds its scope-text commit to this
  branch, `adr76-q4` gates in `adr68-qi`'s place (Q1–Q4 together).
- **For main (fact):** `Explain.trigScope`'s text ("sin, cos, … of a rational multiple of x") now understates what
  the tool takes, since inputs like x·sin x and eˣ·sin x are answered by `runQ`.
- **Q3a additions after the first build (2026-12-22):**
  - **Root sums with roots in ℚ(i).** `runQ`'s certificates keep log parts as root sums even when every root lies
    in ℚ(i) (1/(5 + 3 cos x), tan x). Such a root sum, with all roots simple and in the constants (`ConjK.roots`; for
    ℚ(i) by `factorNF`), is shown as its log terms α·log S(α). Other root sums are refused (`Refuse.rootSum`, plan B).
    This is within §3's design: only roots outside ℚ(i) go to plan B.
  - **A normal-form bug, caught by the checks.** Constant factors were dropped inside every log, but that is valid
    only for a whole log term of the antiderivative. cos(log(3x + 6)) became cos(log(x + 2)), and
    sin x·log(½ − ½cos 2x) lost a ½. The display checks rejected both, so nothing wrong was shown. Fixed (`simpTop`),
    with regression guards and controls in `Test/Adr76RealForm.lean`.
- **The degree ≥ 2 measurement (the lead's request; `notes/research/analytic-model/adr68/qi/q3m/`, compiled
  harness, correctness run, no lock).** Each input goes through the tool's converter, `runQ` (no rebasing producer,
  as in the tool) and `ofTower`, and the display is checked as the tool checks it.
  - **S1's 92 inputs:**
    - 55 displays: 54 checked numerically, 1 by `checkT`;
    - 17 notElementary, 4 refused by the builder, 3 outside `InQI`;
    - **2 refused for a degree ≥ 2 factor over E:** log(cos x)·sec²x and log(sin x)·csc²x;
    - 11 displays failed the check. All 11 are trig functions of eˣ (sin(eˣ), tan(e^{−2x}), …), and their displays
      are right (e.g. −cos(eˣ), 1/cos(eˣ)): DispCheck's central differences cannot follow the fast oscillation where
      eˣ is large. They fall back to "proved, not printed". DispCheck is main's code; the fact goes to main.
  - **T0's sets (main's dump, 876 distinct inputs; in the tool these go to `routeTrig3`, not `runQ`):**
    - 498 displays: 288 by `checkT`, 210 numerically;
    - **0 refused for a degree ≥ 2 factor**;
    - 14 refused for root sums with roots outside ℚ(i) (plan B);
    - 364 refused by the builder, without a rebasing producer: mixed multiples such as sin 2x·cos 3x need a common
      root of the exponentials (`expRoot`).
  - **Conclusion:** degree ≥ 2 factors over E are rare: 2 of 92 S1 inputs and none of T0's 512 `runQ` answers. Both
    S1 cases are a log of a trig function times its derivative's square. The lead's rule asked for a jump-free
    design only if the case is common, so none is brought.
- **Wording fixes before the gate (the lead, 2026-12-22; main makes the `toResult` side).**
  - **One status line per answer.** The route's notes are named (`QIRoute.noteCheckT`, `QIRoute.noteNumeric`), and
    main lists them in `proofLines`, so the generic "this display rewrites it algebraically" line is not added as
    well.
  - **A `checkT` pass** is worded "Proved as printed" and sets `checked` (JSON's `rechecked`). "Checked numerically"
    appears only when DispCheck alone ran.
  - **The logarithms' clause** in the interval wording appears only when the answer has logarithms (logs or root sums
    in the certificate). x·sin x has none.
- **Which answers pass `checkT` through the tool: none (the lead's item 4).** `checkT`'s encoding (ADR 0074 D-3)
  takes only rational functions of trig of rational multiples of x: no x outside trig, no exp, no log, no non-linear
  trig argument. In the tool, every input that reaches `runQ` has one of these, because `routeTrig3` answers the pure
  trig inputs first (T0-S). Main's three, eˣ·sin x, x·sin x and cos(log x), do go through the ℚ(i) route in the
  tool and print its wording; none passes `checkT`, because they contain exp, x outside trig, and log respectively.
  (Correction: I first said main's three were the trig classics and never reached `runQ`. That was wrong; I had
  guessed which three.) Q3a's four `checkT` passes were direct calls of `ofTower` on classics that the tool sends to
  `routeTrig3`. In the measurement, S1's only `checkT` pass is
  1/(5 + 3 cos x), also `routeTrig3`'s in the tool. The route keeps the `checkT` path (it is right, and covered by
  `Test/Adr76Tool.lean` through `route?` directly). Through the tool, `checkT` will judge `runQ`'s displays only with
  Q3b (`checkT` on towers). **Q3b is the next item after Q4 gates** (the lead, 2026-12-22): design and statements
  first, for sign-off.

## 11. Q3b: the display check on the built towers (design and statements, for sign-off; 2026-12-22)

**Why.** ADR 0074's `checkT` encodes a display only in `ℚ(i)(E)`, `E = e^{iqx}`: no x outside a trig function, no
exp, no log, no non-linear trig argument. Every answer the ℚ(i) route gives through the tool has one of these, so none
can be proved as printed today (§10). Q3b gives them a checker.

**Design.** `checkQ` is a **new checker beside `checkT`**, not an edit to it. `checkT`, D-5T and D-S3T stay as signed.
It reuses the run's own machinery instead of a new encoding:
1. Form the difference: the display's derivative (`derivD`, ADR 0074 D-1) minus the integrand.
2. Lower it to `ExprK ℚ(i)` with QI-D2's `lowerQ`, and require it admissible (QI-D8's `AdmQ`).
3. Accept when a tower representation of it, checked by `repOfK` (ADR 0018), has value `0`.

The representation's certificate is a witness, produced by `buildK` in the tool (untrusted). So is the order of the
difference's two parts. The builder meets generators in order and refuses a later generator that is a root of an
earlier one (`e^{iu}` after `e^{2iu}`), so either order can be the one that builds. S1 has one display of each kind.

**Draft:** `notes/research/analytic-model/adr68/qi/q3b/DraftQ3b.lean` (sha256 prefix `2f761676bb9ca148`), tests in
`TestsQ3b.lean` beside it. It compiles against `adr76-q4` with `sorry` only in the statement's proof, and every
`#guard` passes.

**Definitions (for sign-off).**

```lean
/-- **Q3b-D1.** The difference, in the order the witness chooses (`intFirst`: the integrand first). -/
def diffQ (d : DForm) (fD : DExpr) (intFirst : Bool) : DExpr :=
  if intFirst then .add (.neg fD) (derivD d.main) else .add (derivD d.main) (.neg fD)

/-- **Q3b-W.** The witness: the order, and the builder's certificate for the difference in that order. -/
structure CheckQW where
  intFirst : Bool
  rc : RepCertK

/-- **Q3b-D2.** No root sums, the difference admissible, its lowering exists, and the certificate represents it with
value `0`. -/
def checkQ (d : DForm) (fD : DExpr) (w : CheckQW) : Bool :=
  d.sums.isEmpty && AdmQ (diffQ d fD w.intFirst) &&
    match lowerQ ιI (diffQ d fD w.intFirst) with
    | none => false
    | some k =>
      match repOfK k w.rc with
      | .ok o => decide (o.top = 0)
      | .error _ => false
```

**Statement (for sign-off).** Q3b-S is D-S3T's reading, for `checkQ`, for any witness:

```lean
theorem checkQ_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {w : CheckQW} (h : checkQ d fD w = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I
```

**Proof plan** (every link is a library theorem, at each `t ∈ I`):
1. `conds_defined` and `derivD_conds` (ADR 0074) give `DefinedAt` of the difference.
2. `lower_good` and `khyps_of_good` (option (a), using `AdmQ`) give `KHypsκ` at `t` with the principal branches.
3. `kbridgeκ` and `repOfK_sound` give φ(o.top) = mk(reading), so `o.top = 0` makes the reading's germ 0.
4. `cvalκ_LprinK` and `lowerQ_real` make the reading the real difference near `t`.
5. `derivD_hasDerivAt` (D-S1) finishes.

Two small lemmas are new:
- `admQ_inQI`: `AdmQ` implies `InQI`;
- `val_env`: the value of a parameter-free formula does not depend on `env`. `InQI` excludes parameters, so
  `lowerQ_real`'s `fun _ => 0` meets the statement's `env`.

**Trust-base implications.**
- **New signed text:** Q3b-D1, Q3b-W, Q3b-D2 and Q3b-S, in a new file `Risch/Display/Tower.lean`. It imports
  `Risch.Display.Core` and `Risch.Analytic.QI.Adm`, a new edge: Display now depends on the QI stack.
- **Signed text it depends on, unchanged:** D-1 `derivD` and D-2 `defCond` (ADR 0074), QI-D2 `lowerQ` and QI-D8
  `AdmQ` (this ADR), and `repOfK` (ADR 0018 CK).
- **Statement check:** `Test/Adr76Statements.lean` pins Q3b-D1, Q3b-W and Q3b-D2 by their equations and copies Q3b-S
  in ∀-form. `scripts/test_adr76_statements.py` gets rows in its established pattern (to be reported). The script is
  already in `ci.yml` and `fullsuite.sh`.
- **Option (a)'s limit carries over.** `checkQ` requires `AdmQ`, so a display whose difference is not admissible
  (a log of x, which has no value at 0) can only be checked numerically, as today. If option (b) is built later and
  restores the statements without `hadm`, dropping `AdmQ` from `checkQ` would be a change to signed text, with its
  own sign-off.
- **The integrand.** Q3b-S is about `fD`. In the tool, `fD` comes from the untrusted converter `ToDExpr.ofSrc`, and
  `runQ`'s own verdict is already about the same `fD` (Q4). Its meaning as the user's input rests on "Read as" being
  printed from it. That printing is main's single printer, with a round-trip test (ADR 0074's note on `fD`, as for
  `checkT`).
- **The tool** (untrusted wiring, after sign-off and Q4's merge): try `checkT`, then `checkQ` with the producer's
  witness (both orders tried). Either pass is worded "proved as printed" with `checked` set; otherwise DispCheck
  numerically, as today.

**Checklist.**
- **Item 1, rule 9c:** `d` is the claim (untrusted, judged). `fD` is problem data, the user's integrand.
  `w.intFirst` and `w.rc` are witnesses: `rc` is checked by `repOfK`, and the order does not change the value.
  Nothing else is supplied.
- **Item 2, degenerate settings (tests):**
  - a forged witness (the empty certificate) is refused in both orders;
  - a sign flipped is refused;
  - the dropped linear term (the principal-argument form) is refused;
  - outside the fragment (π) is refused;
  - an honest but inadmissible display (cos(log x)'s antiderivative) is refused;
  - root sums: no `#guard` can build one (`RootSum.A` is noncomputable), so the test is pinned by the proof (mutant B1).
- **Item 3, honest controls:**
  - beside the inadmissible refusal, x·cos(x + 1) is admissible and accepted;
  - eˣ·sin x, x·sin x and sin(eˣ)·eˣ are accepted (sin(eˣ)·eˣ is a case DispCheck cannot follow);
  - so are 1/(5 + 3 cos x) with its arctan, and arctan(eˣ);
  - beside the order refusal, the other order is accepted (log(½ − ½cos 2x)·cos x).
- **Item 7, failure sites:**

| failure site | excluded by |
|---|---|
| a display that is not an antiderivative is accepted | `checkQ_antiderivOn` |
| a forged certificate makes a nonzero difference look zero | `repOfK_sound` (inside Q3b-S's proof) |
| the lowering changes the difference | `lowerQ_real` |
| a branch or domain mismatch at the point (logs, exponents) | `lower_good`, `khyps_of_good` (with `AdmQ`) |
| root sums ignored | the `d.sums.isEmpty` test (Q3b-D2), required by Q3b-S |
| a point where the display or the integrand is undefined | Q3b-S's `hI` (`defCond`) |
| an inadmissible difference | `AdmQ` in Q3b-D2 |
| a builder refusal read as a pass | `repOfK`'s `.error` → `false` |

- **Item 8, mutations** (`mutants-q3b.json`, output `mut-q3b.out` beside the draft; `scripts/mutate_common.py … --root .
  --memory-max 12288`; **exit 0**): 6 caught, 2 equivalent.
  - **Caught (failing `#guard`s):**
    - B2 no `AdmQ` (1);
    - B3 any representation accepted (2);
    - B4 a failed representation accepted (3);
    - B6 the difference's sign (10);
    - B7 the display instead of its derivative (9);
    - B8 the order witness ignored (2).
  - **Equivalent:**
    - B1, no root-sums test: no `#guard` builds a root sum (as ADR 0074's M17), and the test is required by Q3b-S's
      proof;
    - B5, outside the fragment accepted: unreachable after `AdmQ` (`admQ_inQI`, then QI-L1 `lowerQ_isSome`).
  - BASE peaks at 6.4 GB, over half the 12 GB cap.
- **Item 9, reach through the Lean definition** (the draft's `checkQ` in `notes/research/analytic-model/adr68/qi/q3m`;
  compiled; correctness run):
  - S1: **58 of the 66 displays** `ofTower` builds for `runQ`'s integral answers pass, 57 with the integrand first and
    1 with the display first. The 8 that do not are exactly the inadmissible ones (a log of x or of 3x + 6).
  - The 11 trig-of-eˣ displays that DispCheck cannot follow all pass.
  - T0's sets: 498 of 498.
- **Item 10, non-vacuity:** at the build, eˣ·sin x on all of ℝ (its display has no conditions; `checkQ` true by
  `#guard`, and by `decide +kernel` if the kernel can run `repOfK` on it; otherwise the statement is applied to the
  `#guard`ed instance in a test).
- **Size:** definitions about 30 lines, proof about 200, tests about 120, statement check about 40, tool wiring about
  30: **about 420, stop 550.**

**Signed off (the lead, 2026-12-22):** Q3b, ADR 0076 §11 at f292263a1: `diffQ`, `CheckQW`, `checkQ` and Q3b-S
(`checkQ_antiderivOn`), in the new `Risch/Display/Tower.lean`. The conditions:
1. Prove Q3b-S first; stop if it needs a change.
2. Where both checkers apply (T0's sets), `checkT` and `checkQ` agree on every display, as a permanent test.
3. No import cycle with main's display work; record the edge.
4. "Proved as printed" only when `checkQ` (or `checkT`) accepted, read from the outcome's own field; the 8
   inadmissible answers keep "checked numerically".
5. Statement-check pins and rows in the existing pattern, with the script's time reported.

Build after Q4 merges; stop at 550.

**Before the build (2026-12-22):**
- **Condition 1: Q3b-S is proved as signed** in scratch (`notes/research/analytic-model/adr68/qi/q3b/Q3bProof.lean`).
  It depends on `propext`, `Classical.choice` and `Quot.sound` only, and needs no change. The proof follows §11's
  plan, with the three helpers `admQ_inQI`, `val_env` and `defAt_env`.
- **Condition 3: the import edge** `Risch.Display.Tower → Risch.Analytic.QI.Adm` (plus `Risch.BuildK.Rep` and
  `Risch.Analytic.RealForm`). That import closure, 2,011 modules, contains no `Risch.Display` module. The only importer
  of `Risch.Display.Core` today is `Risch/Display/Radical.lean`. Main's display branches touch neither `Risch/Display`
  nor the QI files, and main's printer is Tool code, which `Risch` never imports. So there is no cycle.
- **Condition 2: agreement, measured through both checkers' Lean definitions** (q3m, `q3mt.jsonl`). "Both apply"
  means `checkT`'s encoding covers both the display's derivative and the integrand.
  - **T0's sets:** both apply on 288 of the 498 displays, and both accept all 288. The other 210 contain x outside a
    trig function, a linear term the normal form puts into a fraction (tan²(3x) gives
    (3x·cos 3x − sin 3x)/(−3 cos 3x)), which `checkT`'s encoding refuses by design; `checkQ` accepts all 210.
  - **S1:** both apply on 1 display, and both accept it.
  - **Disagreements where both apply: 0.**
  - The permanent test (at the build) runs this comparison on a fixed sample of T0's sets in Lean, with the full count
    by the harness.
- **A display item for Q3a (readability, not correctness):** the normal form folds a linear term into a fraction
  (−x + tan(3x)/3 printed as one quotient). Splitting the polynomial part out would read better, and would also let
  `checkT` judge those 210.

## 12. Q3b built; Q3a's polynomial-part rule (2026-12-22)

**Q3a, the polynomial part kept separate** (the lead, 2026-12-22: −x + tan(3x)/3, not one quotient). In
`Tool/RealForm.lean`, at level 0 and at a real generator the polynomial quotient is printed apart from the proper
fraction (`pdivmod`). At a circular generator with a denominator not a power of t, the Laurent part of the quotient is
printed apart from the rest, which keeps the old `Q`-multiplier path (`circFrac`). Before and after (q3m, the tool's
converter):

| Input | Before | After |
|---|---|---|
| tan²(3x) | `(-1/3)*(3*cos(3*x)*x - sin(3*x))/cos(3*x)` | `-x + (1/3)*sin(3*x)/cos(3*x)` |
| −cot²(3x) | `(1/3)*(cos(3*x) + 3*sin(3*x)*x)/sin(3*x)` | `x + (1/3)*cos(3*x)/sin(3*x)` |
| tan²(3x) + sec(3x) | `(-1/3)*(3*cos(3*x)*x - sin(3*x))/cos(3*x) - (1/6)*log(1 - sin(3*x)) + (1/6)*log(1 + sin(3*x))` | `-x + (1/3)*sin(3*x)/cos(3*x) - (1/6)*log(1 - sin(3*x)) + (1/6)*log(1 + sin(3*x))` |

**Agreement rerun** (q3m against the library's `checkQ`, `q3mt3.jsonl`; 968 inputs, 1 min 50 s; compared with
`q3mt.jsonl` by `~/scratch/qi/q3b/cmp.py`):
- **T0's sets:** both checkers apply on **311** of the 498 displays (was 288) and both accept all 311. Of the 210
  that `checkT` could not judge, **23 now can**, all accepted.
- **Correction to §11:** it said all 210 had x outside a trig function. Only those 23 did. The other **187** have
  trig arguments that are fractional multiples of x (x/2, x/3) in the input itself, which `checkT`'s encoding does not
  cover whatever the display; `checkQ` accepts all 187.
- **S1:** unchanged (1 where both apply, both accept; 58 of 66 pass `checkQ`, the 8 inadmissible do not).
- **Disagreements where both apply: 0.** No verdict changed; the only display-class changes are those 23
  (numeric → `checkT`).

**Q3b built, as signed** (`Risch/Display/Tower.lean`, imported from `Risch.lean`):
- **Condition 1:** Q3b-S (`checkQ_antiderivOn`) builds in the library with the §11 proof unchanged.
- **Condition 2, the permanent test:** `Test/Adr76Display.lean` compares `checkT` and `checkQ` on a fixed sample
  (honest displays accepted by both; wrong ones refused by both); the harness count is the agreement above.
- **Condition 3:** the edge as recorded in §11; the merge with main (d8f575039) builds.
- **Condition 4, the tool** (`Tool/QIRoute.lean`): the display is tried with `checkT`, then with `checkQ` and the
  untrusted producer `wQ` (the builder's certificate in each order, the first that `checkQ` accepts). `checked`
  (JSON `rechecked`) and the "Proved as printed" line are set from that outcome only, with `checkedBy` `checkT` or
  `checkQ`. Otherwise DispCheck, worded "checked numerically" as before: the 8 inadmissible answers fail `checkQ`'s
  `AdmQ` and stay numeric.
- **Condition 5:** `Test/Adr76Statements.lean` pins `diffQ` (both orders), `CheckQW` (constructor and eta) and
  `checkQ` (its body), and copies Q3b-S. `scripts/test_adr76_statements.py` gains 6 rows in the established pattern
  (logic unchanged): Q3b-S without the integrand's conditions (genuinely false: `checkQ` accepts the display 0 for
  (x−1)·(x−1)⁻¹ − 1, which reads −1 at 1; tested in `Test/Adr76Display.lean`), h implicit, `diffQ` without the minus,
  `checkQ` without the root-sum guard, without `AdmQ`, and accepting any represented value. Run: **passed, 2
  positive, 38 negative controls, 144 s.**
- **Non-vacuity:** eˣ·sin x on all of ℝ: `Test/Adr76Display.lean` applies Q3b-S with `I = Set.univ`, the conditions
  discharged by `simp` and `checkQ` by `native_decide` (in Test only).
- **Mutation table** (`mutants-q3b-built.json` on the library file and the test file;
  `python3 scripts/mutate_common.py mutants-q3b-built.json --root .`): 6 caught (B2–B4, B6–B8), 2 equivalent (B1,
  B5, as in §11), 0 unexplained survivors, exit 0; BASE 12.2 s, peak 6.6 GB.
- **Lemma map:** RISCH-0076-3.
- **Changed test expectations (rule 14; no integral/notElementary flip):** `Test/Adr76Tool.lean`, eˣ·sin x: before,
  "checked numerically" (`noteNumeric`, `checked` false); now "Proved as printed" (`noteCheckT`, `checked` true,
  `checkedBy` `checkQ`), because `checkQ` accepts its display (condition 4). x·sin x likewise. New guards: the
  inadmissible answers among the six germ-only inputs that have a display keep `noteNumeric` and `checked` false.
- **Tests run before the gate:** all 57 Test files that import Tool plus `Test/Adr76Display.lean`, each with
  `lake env lean`: 58 of 58 pass after the change above (`Adr76Tool` failed only on its two eˣ·sin x guards before it).

## 13. arctan as input (signed 2026-12-23; built)

**Signed (the lead, 2026-12-23):** `InQI`, `lowerQ` with `atanQ ι b = (ι/2)·(log(1 − ιb) − log(1 + ιb))`, `val0`
(`val0 (.arctan a) = if val0 a = some 0 then some 0 else none`), the display rule, the scope (`arctan`, `atan`; `tan⁻¹`
is main's parser, requested through the lead), the 650-line stop, and, after the check below,
**`AdmQ (.arctan a) := AdmQ a && val0 a == some 0`**. The proposal's `AdmQ (.arctan a) := AdmQ a` was not signed.

**Why `AdmQ` needs `val0 a = some 0` (the paper argument; machine-checked for `arctan(x + 1)`).**
- `KHypsκ.hlogA` puts every log's germ in `D.A`, and A3b's `acDom s` has `D.A = Ac s = Cset s`: the germ's imaginary
  part near `s` must agree with some `u` with `ImAdm s u`, i.e. analytic on `[0, s]` with **`u 0` rational**.
- `arctan(x + 1)` lowers to `log(1 ∓ ι(x + 1))`, whose imaginary part on the reals is `∓arctan(t + 1)`, analytic on
  all of ℝ. By the identity theorem (`ImAdm.eq_at_zero`) any such `u` equals it on `[0, s]`, so `u 0 = ∓π/4`; any
  other branch adds `2πk`. Irrational in every case, so the germ is not in `Cset s`, and `lower_good` fails.
  `arctan(eˣ)` likewise (`π/4` at `0`).
- With `val0 a = some 0`, `a` reads as a real-analytic `A` on ℝ with `A 0 = 0`, and `u t = Im log(1 + c·A t)`
  (`c = ±i`) is analytic on ℝ with `u 0 = Im log 1 = 0` (`good_log_one_add`).
- **Machine-checked:** `Test/Adr76Arctan.lean`, `arctan_x_add_one_not_good`: for either embedding,
  `log(1 − ι(x + 1))` fails `GoodSub` at `0` (its germ is not in `Cset 0`; `Im log(1 ∓ i) = ∓π/4`, `irrational_pi`).

**The helper change, approved first (the lead, 2026-12-23).** `GoodSub`'s log case asked for a positive real argument
near `s` (only real logs meet it); it now asks what `khyps_of_good` needs: the argument analytic and in the slit plane
at `s`, and the principal log's germ in `Cset s`. `GoodSub`, `khyps_of_good`, `lower_good` are unsigned helpers; no
signed text changed. Committed alone (8bc2c975c) and checked alone before any arctan code: `Test/Adr76*.lean` 7 of 7,
`test_adr76_statements.py` passed (38 negative controls, 153 s).

**Built** (`Risch/Analytic/QI/Lower.lean`, `Adm.lean`; standard axioms):
- `cvalP_atanQ`; `atan_log_eq` (`(c/2)·(log(1 − cy) − log(1 + cy)) = arctan y` for `c = ±i`, from Mathlib's
  `Complex.arctan`, `Complex.ofReal_arctan`, the quotient split by `log_mul`/`log_inv`); `lowerQ_real`'s arctan case;
  `lowerQ_isSome`/`lowerQ_none`.
- `analyticAt_arctan` is Mathlib's `Real.contDiff_arctan` at `n = ω` with `ContDiffAt.analyticAt` (not missing from
  Mathlib, only unnamed: `notes/mathlib-feedback.md` §3 item 11); `val0_spec`'s case.
- `good_log_one_add`, `lower_good`'s arctan case. The statements of QI-NV, QI-NE, Q3b-S are unchanged and now cover
  arctan inputs.

**Mathlib names #checked before the draft:** `Complex.arctan`, `Complex.ofReal_arctan`, `Complex.log_mul`,
`Complex.log_inv`, `Complex.arg_inv`, `Complex.abs_arg_lt_pi_div_two_iff`, `Complex.mem_slitPlane_iff`,
`analyticAt_clog`, `AnalyticAt.clog`, `Complex.log_conj`, `Real.hasDerivAt_arctan`. Not in Mathlib:
`Complex.log_div`, `Complex.mem_slitPlane_of_pos_re`.

**The tool.**
- `Tool/Syntax.lean`: `arctan` and `atan` go the trig way (to `trigOutcome` and its ℚ(i) fallback); they leave
  `notYetInputNames`. One line in main's file, reported to main through the lead.
- `Tool/QIRoute.lean`: `hasTrig` includes `arctan`. Refusal texts (the lead's): `expRoot` with arctan inside sin or
  cos: "arctan inside sin or cos gives a square root here (cos(arctan x) = 1/√(1 + x²)), which this route does not
  take yet."; `logConst` with arctan of a number: "arctan of a number (arctan(1) = π/4) is a constant this route does
  not take yet, as for π." Other reports keep their texts. exp(arctan x) is **not** refused: the run answers
  notElementary (pinned).
- **The display rule, per generator** (`Tool/RealForm.lean`, untrusted; the lead's general form after the check on
  log(1 + x²)·arctan x): a log generator `log(1 + σιw)` with `w` real (`Re = 1`) becomes `½·log(1 + w²) + σι·arctan w`.
  `log(1 + w²)` is reused when it is an earlier generator (`Sub.one`); otherwise it is taken with the next generator,
  either `log(1 − σιw)` (`Sub.pair`) or `log(1 + w²)` itself (`Sub.pairB`). The sign `σ` makes `w`'s display lead
  without a minus. Other complex logs keep `complexLog`.

**Probes (the CLI on the branch):**
- log(1 + x²)·arctan x (generators {log(1 + x²), log(1 − ix)}: `Sub.one`) and arctan x·log(1 + x²) (the conjugate
  pair): both print `(−1/4)·log(1 + x²)² − (2x − log(1 + x²)·x)·arctan(x) + arctan(x)² + log|1 + x²|`, proved as
  printed. Before the per-generator rule the first was "cannot print it in real form".
- arctan x·arctan(2x): generators two conjugate pairs (height 4); the run does not finish in 300 s (3.4 GB), so the
  display is not reached. A 1,500 s run's result is recorded below.
- Proved as printed: arctan x, x·arctan x, arctan(2x)·x, arctan(x)/(1 + x²) (`(1/2)·arctan(x)²`), arctan(x)²/(1 + x²),
  sin(4·arctan x), (arctan x − x·arctan x)/(1 − x + x² − x³), eˣ·(log(1 + x²) − 2(1 + x)·arctan x).
- **Lose the interval form under the `val0` condition (option (b) would lift this):** arctan(x + 1) and
  e^{3x}·arctan(eˣ): integral, the germ wording, "checked numerically" (`checkQ` needs `AdmQ`). Of the probe set, these
  two; of the Bee's 8 arctan entries, one (e^{3x}·arctan(eˣ)).
- Refused, worded as above: cos(arctan x), sin(arctan x), arctan(1)·x. arctan(0)·x answers 0.

**Statement check:** `Test/Adr76Statements.lean` pins arctan's cases of `InQI`, `lowerQ`, `val0`, `AdmQ` (the old pins
said `false`/`none`) and `atanQ`'s body. `scripts/test_adr76_statements.py` gains 5 rows (logic unchanged): `atanQ`
with `−ι/2`, `atanQ` without its second log, `AdmQ` without the `val0` condition, `val0` giving arctan `1`, `InQI`
refusing arctan. Run: **passed, 2 positive, 43 negative controls, 156 s.**

**After the build (2026-12-23):**
- **Mutation table** (`notes/research/analytic-model/adr68/qi/arctan/mutants-arctan.json`; draft list `Lower`,
  `Rebase`, `Run`, `Route`, `Adm`, test `Test/Adr76Arctan.lean`): A1 `AdmQ` without the `val0` condition (3 guards),
  A2 `atanQ` with `−ι/2`, A3 `atanQ` without its second log, A4 `val0` giving arctan `1`, A5 `InQI` refusing arctan,
  A6 `lowerQ` not lowering arctan, A7 `val0` accepting any value: **7 caught, 0 equivalent, exit 0**; BASE 17.1 s,
  6.4 GB.
- **Tests:** `Test/Adr76ArctanTool.lean` and `Test/Adr76ArctanTool2.lean` (split into parts 2–4 at §15, the lead, 2026-12-23; the tool; one run per input, 92 s and
  159 s), `Test/Adr76Arctan.lean` (with `admQ_needs_val0`: admitting arctan(x + 1) would contradict `lower_good`).
  One file of 251 s (84% of the 300 s limit) was split in two.
- **One log form (the lead):** Q3a's `logAbsD` prints `log u` instead of `log|u|` when `u` is provably positive by a
  sound syntactic check (`posD`: positive rationals, `exp`, sums and products with even powers). log(1 + x²)·arctan x
  now shows only `log(1 + x²)`. The rule is Q3a's (the displays it builds); other routes keep their own forms.
- **Memory by the 60 s limit, natively** (the lead's Preview.4 question): arctan x + arctan(2x) 851 MB, arctan x ·
  arctan(2x) 815 MB, both unanswered at 60 s. Under the 2 GB line. (At 300 s the product reached 3.4 GB; at 1,500 s,
  22 GB.)
- **Read-back gain** (the 2026-12-21 scan's 160 printed answers, fed to the branch binary; `rb.py`): of the 84 that did
  not read back, **20 now do** (16 answered: 10 integral, 6 notElementary; 2 refused by the builder; 2 at the time
  limit). Of the 64 that still do not: 41 contain `|…|`, 9 a constant root (√2, √3, √6), 6 `arcsin`, and the rest
  parameters, a root sum `Σ`, a square root, or arctan(x²), whose own answer needs the roots of x⁴ + 1 (not in ℚ(i);
  plan B's constants).
- **Speed item:** arctan x·arctan(2x) and arctan x + arctan(2x) (two conjugate pairs, height 4) do not finish in
  280–1,500 s, so the two-pair display is not reached end to end (`checkQ` checks it when it is).
- **Changed test expectations (rule 14; no integral/notElementary flip: refused or outside the fragment → answered):**
  - `Test/Adr70ReadAsInput.lean`: "arctan(x)", "atan(x)" were refused plainly as "not yet"; now `integral`. The rest of
    the list (tan⁻¹, sin⁻¹, |x|, π, ⌊x⌋, …) is unchanged.
  - `Test/Adr70Variable.lean`: arctan(x) was `unsupported` with `Explain.notYetInput "arctan"`; now `integral`. The
    guard moves to acos(x), still refused plainly.
  - `Test/Adr76Lower.lean`, `Test/Adr76Run.lean`: `InQI (.arctan X)` was `false`, now `true`; `runQ` on arctan x was
    `notInFragment`, now `integral`. arcsin takes the old guards' place.
- **All Test files importing Tool, plus `Test/Adr76*.lean`** (67 files; every test that reaches the changed modules
  other than through the root `Risch` import is among them): 67 of 67 pass after the changes above, on the branch
  merged with main (981a8d50c).
- **Conservativity (checklist item 11; `q4/conserv.py`, correctness run, no lock):** the tool on main (d49a6bc) against
  the branch merged with main (981a8d50c), on Q4's 1,006 inputs (T0's sets and the parity set; none contains arctan),
  60 s per run: **1,006 identical, 0 differences** (22 min). The per-generator display rule and the positivity rule
  change no existing answer.

## 14. The tool's rebasing producer (2026-12-23)

**Why (FRONT's finding, the lead's instruction).** `route?` passed `noRebase` to `runQ`, so the tool never rebased:
eˣ·sin(x/2)·sin(x/3) and Bee 12 were refused with `expRoot`. The lead: a general producer, by lattice rather than by
direction. It is untrusted; QI-D3's check (v2) validates every witness, and a failed check runs on the input itself,
so **no signed text changes** (QI-D3–D5 and every statement hold for any producer).

**`latticeRebase`** (`Tool/QIRoute.lean`):
- each `exp` argument of the lowered input is written as a ℚ(i)-linear form over its non-constant parts (closed
  constant subexpressions folded: the parser writes `x/2` as `x·2⁻¹`), and each coefficient split into `(re, im)`
  (`ℚ(i)`'s coordinates): coordinates over `{t, ιt}` for every part `t`, scaled to integers;
- the Hermite normal form of that integer matrix by unimodular row operations, tracking `U` (`B = U·A`) and `V = U⁻¹`
  (`A = V·B`); the first `r` rows of `B` are a basis of the ℤ-lattice the arguments span;
- the witness: `basis` row `k` is `Uₖ` (each base `bₖ = Σⱼ Uₖⱼ·aⱼ`, an integer combination of the input's arguments,
  as QI-D3 requires), and each argument's `coords` are `Vⱼ` (`aⱼ = Σₖ Vⱼₖ·bₖ`);
- **a witness only when some basis vector is not `±` an argument** (otherwise the builder takes its bases among the
  input's exponentials, as today), and none when the arguments are ℚ-independent. For one direction this is the gcd
  of the coefficients (the case the lead's first design described).

**Rule 9c:** the witness (`coords`, `basis`) is a witness; the identities it implies are computed from the input and
the witness and checked in a tower the builder builds from them (`chkQ`, `idsZero`); `coordsIn` makes every listed
argument an `exp` argument of the input. Nothing problem-derived is supplied.

**Tests** (`Test/Adr76Rebase.lean`):
- eˣ·sin(x/2)·sin(x/3): `expRoot` without the producer; with it, the witness checks (base `ιx/6 = −ιx/2 + 2·(ιx/3)`)
  and the run answers `integral`; through the tool, answered and proved as printed (`checkQ`).
- **Forgeries:** the honest witness with one exponent off by one (near it: same arguments, same basis) fails the
  check and the run falls back to the input (`expRoot`, never the forged rebasing); a witness listing an argument
  not in the input (`7x`) fails `coordsIn`.
- **A two-generator lattice** (the lead's case), built below the parser since input cannot write `ι`:
  e^{(1+ι)x/3}·e^{x/2}·sin(x/2). Its arguments `x/2`, `±ιx/2`, `(1 + ι)x/3` span a rank-2 lattice in `(x, ιx)` whose
  basis is not among them; the check accepts the witness, the builder refuses the input (`expRoot`) and builds the
  rebased one, and the run answers `integral`. So the check and the builder take a multi-generator basis.
- **No witness** for inputs the builder already takes: sin x·sin 2x, eˣ·sin x, e^{2x}·eˣ, sin(x/2)·cos x, x·sin x.
- **Still refused, worded:** nested exponentials needing rebasing inside an argument, e.g. sin(e^{x/2})·e^{x/3}
  (the check's own tower needs the rebasing: QI-D5's typed fallback).

**Changed test expectations (rule 14; refused → answered, no integral/notElementary flip):**
- `Test/Adr76Tool.lean`: eˣ·sin(x/2)·sin(x/3) was `notAnswered` (`expRoot`, "The exponentials in the input would need
  a common root"); now `integral`, proved as printed. The refusal guard moves to sin(e^{x/2})·e^{x/3}.
- `Test/Adr76ArctanTool.lean`: the "unrelated expRoot keeps its text" control e^{x/2}·e^{x/3}·sin x is now answered
  (`(−36/61)·exp((1/6)·x)⁵·cos(x) + (30/61)·exp((1/6)·x)⁵·sin(x)`); the control moves to sin(e^{x/2})·e^{x/3}.

**Bee 12** ((tan(1012x) + tan(1013x))·cos(1012x)·cos(1013x)/cos(2025x), line 221 of the Bee inputs): not answered on
either binary. Main's tool times out at 60 s before reaching the ℚ(i) route; the branch times out at 300 s (93 MB).
Rebased, the run works with `e^{ix}` to powers about 1,000–2,000: **a speed item with the big-exponent ones**, not a
correctness question.

**Cosmetic, recorded:** a rebased exponential prints as a power of the base, `exp((1/6)·x)⁵`, where `exp(5x/6)` would
read better.

**No mutation table:** the change adds no signed definition and no checker; soundness does not depend on the
producer (every statement holds for any producer, QI-D5), and the forgeries above are its negative controls.

**Conservativity (checklist item 11; `q4/conserv.py`, correctness run, no lock):** main's tool (the arctan merge,
cb9fe84) against the branch, on the 1,006 inputs (T0's sets and the parity set), 60 s per run: **1,004 identical,
0 other differences**, 2 differing by the time limit only, in opposite directions (one timed out on each binary):
`routeTrig3` inputs taking 46–56 s, identical on both binaries at 300 s (verdict, route, antiderivative, holds,
notes). No T0 or parity input needs rebasing, so the producer changes none of them.

**Tests:** all Test files importing Tool plus `Test/Adr76*.lean` (68 files, including `Adr76Rebase`): 68 of 68 pass.

## 15. (b′): the anchor (frozen draft v1, for sign-off; 2026-12-23)

**The lead's decisions (2026-12-23):** (b′) first, then arcsin/arccos; (b) waits, its reason the one input (b′) cannot
take, e^{3x}·arctan(eˣ). The anchor `c` is a checked witness; the statements hold for any `c` that passes, at every
point reachable from `c` (a hypothesis on the segment, for the trigonometric, arctan and log arguments only); at
`c = 0` it reduces to today's `AdmQ`; `checkQ` is decided in the same draft.

**Draft:** `notes/research/analytic-model/adr68/qi/bprime/DraftBPrime.lean`, tests `TestsBPrime.lean` beside it. It
compiles on main 21398d6f5 with the statements `sorry`, and the `#guard`s pass. At the build it becomes
`Risch/Analytic/QI/Anchor.lean`.

**Measured on the draft (2026-12-23):**
- **The reduction at `c = 0` on the 1,006 inputs** (`Reduction.lean`, the tool's parser and converter): 972 give a
  `DExpr`, 943 are `AdmQ`, and **0** of those fail `AdmQAt 0`. No current answer gets a weaker claim.
- **Mutation table** (`mutants-bprime.json`, `mut-bprime.out`; shared harness): N1 `valAt` of `log` at value 1 giving
  1, N2 arctan accepted at any rational value, N3 `segArgs` without log arguments, N4 without trigonometric
  arguments, N5 `checkQ'` ignoring the anchor, N6 a trigonometric argument not checked, N7 an inverse of zero
  accepted: **7 caught, 0 equivalent, exit 0**; BASE 4.7 s.
- **checkQ′ on arctan(x + 1):** its display is refused with `c = 0` and accepted with `c = −1` (a `#guard`).

### 15.1 Definitions (QI-D9, for sign-off)

- `valAt c`: a rational value at `x = c` by syntax (`val0` at `c`, plus inverses of nonzero values, integer powers,
  `log` of an argument with value `1`, `arctan` of one with value `0`).
- `AdmQAt c`: every trigonometric argument has a rational `valAt c`, every arctan argument the value `0`.
- `segArgs`, `SegOK c s e`: every trigonometric, arctan and log argument is defined along the segment `[c, s]` (log:
  positive). The whole integrand may be undefined at `c`.
- `ImAdmAt c r u`, `CsetAt c r`, `acDomAt c s`: A3b's domain with `c` for `0` (A3b's own definitions unchanged;
  `csetAt_zero : CsetAt 0 r = Cset r`).
- **Q3b-W′, Q3b-D2′:** `CheckQW'` gains `c : ℚ := 0`, and `checkQ'` uses `AdmQAt w.c` (see 15.4).

### 15.2 Statements (for sign-off)

- `csetAt_zero`; `admQ_imp_at0`, `segOK_of_admQ` (the reduction: an `AdmQ` input is `AdmQAt 0` and every point is
  reachable from 0, since its arguments are defined everywhere).
- **QI-NV′ `runQ_khyps_exist_at`, QI-NE′ `runQ_notElementary_on_at`, QI-NV′ `runQ_real_nonvacuous_at`:** the signed
  statements with `(hadm : AdmQ e = true)` replaced by `(c : ℚ) (hc : AdmQAt c e = true)` and the point's
  `(hseg : SegOK c s e)`.
- **Q3b-S′ `checkQ'_antiderivOn`:** Q3b-S with `SegOK w.c t (diffQ …)` added to the pointwise hypothesis on `I`.
- The option-(a) statements stay (they follow at `c = 0`); the tool cites the `_at` ones.

### 15.3 How the tool finds the anchor and the intervals (untrusted; the claim is checked as stated)

- **The anchor:** candidates `0` first (today's answers unchanged), then the points where an argument's parts are
  `0` or `1` by syntax: zeros of linear arctan/trig arguments, `log u` with `u` linear (`u(c) = 1`), and `c = 1` for
  `log x`; the first that passes `AdmQAt c` is the witness.
- **The intervals:** the segment hypothesis holds for every `s` in the connected component, around `c`, of the set
  where every argument in `segArgs e` is defined. The tool computes it from the arguments' singular points (zeros of
  denominators and of log arguments, nonpositive log arguments): for factors linear over ℚ the endpoints are exact
  (`x > 0`, `x > −2`); otherwise the real roots are isolated by ADR 0071's Sturm sequences and printed as decimals
  with their polynomial under `--details`, as EP's interval readings are. The wording names the component: "On every
  open interval where the integrand is defined, for x > 0", and the germ form outside it.
- **The claim is checked as stated:** the reading cites `SegOK c s e` for `s` in the named component; the component
  is a convex set on which each argument is defined (the tool's root isolation is ADR 0071's, proved), so `SegOK`
  holds there. Points outside the component get the germ form (QI-I, QI-NEg), as option (a)'s inadmissible inputs do
  today.

### 15.4 `checkQ`: the anchor in the same change (proposed)

`checkQ` needs `AdmQ` of the difference `derivD(display) − integrand` (Q3b-D2). Without the anchor, arctan(x + 1)'s
display stays "checked numerically" although QI-NV′ gives its interval. **Proposed: `CheckQW'.c` in the same change**,
the producer passing the input's anchor (the display's arguments are the input's, so the same `c` passes), and
Q3b-S′'s `SegOK` on `I`. Then arctan(x + 1) and the six log-argument entries are proved as printed on their components.

### 15.5 Checklist

1. **Rule 9c.** Inputs: `e` (problem data), `c` (a witness, checked by `AdmQAt`), `s` (the point, quantified),
   `pr` (the rebasing producer's witness, checked by QI-D3). No problem data is supplied.
2. **Degenerate settings** (machine-checked as `#guard`s or test lemmas at the build): `c` where an argument's value
   is irrational (refused: arctan(x + 1) at `c = 1`); `c` at a singularity of an argument (`SegOK` fails at `s = c`;
   log x at `c = 0`: `valAt 0 (log x) = none`); `s = c`; an argument constant (`valAt` its value); `c = 0` on every
   `AdmQ` input (the reduction); inputs whose arguments need different anchors (sin(log x)·arctan(x + 1): refused for
   every `c`, a guard).
3. **Honest-input controls:** sin(log x) at `c = 1` accepted; cos(log(3x + 6)) at `−5/3`; arctan(x + 1) at `−1`;
   x⁵·log x and x·log x at `1`; sin(e^{3x−1}) at `1/3`.
4. **No unstated signatures:** every definition and statement above is in the draft.
5. **Path coverage:** a path test on sin(log x) (S0's `x:sinlog`) through the tool: integral, the interval form for
   x > 0, `checkQ'` with `c = 1`.
6. **Stand-ins:** none.
7. **Failure-site table:**

   | Site | Excluded by |
   |---|---|
   | the germ's imaginary part not rational at the anchor | `AdmQAt c` (`valAt` sound: `valAt_spec`, at the build) |
   | an arctan argument nonzero at `c` | `AdmQAt` asks `0` |
   | the segment crossing an argument's singularity | `SegOK c s e` (hypothesis) |
   | `exp` not injective on the domain | `acDomAt` (`Ec_injOn`'s proof at `c`) |
   | no realization exists | `runQ_real_nonvacuous_at` (non-vacuity) |
   | a weaker claim than today's | `admQ_imp_at0`, `segOK_of_admQ`, and the 1,006-input test |

8. **Mutation table:** above (7 caught). At the build it is rerun on the library file with the statements proved.
9. **Reach through Lean:** S1/S0's 9 covered entries and arctan(x + 1) as `#guard`s on `AdmQAt` with the tool's
   anchor; e^{3x}·arctan(eˣ) refused.
10. **Non-vacuity:** `runQ_real_nonvacuous_at`; the failure-site row above.
11. **Conservativity:** the tool on the 1,006 inputs before and after, identical (anchor `0` first).
12. **Negative controls non-vacuous:** each refused anchor is near an accepted one (arctan(x + 1) at `1` vs `−1`).

**Size:** `valAt`/`AdmQAt` and their spec (150), `CsetAt`/`acDomAt` (Ec_injOn at `c`, 120), the three statements'
proofs (option (a)'s with `c`: `lower_good`'s cases, `cset_eventually` at `c`; 250), `checkQ'` (60), the tool's anchor
and interval finder and wording (200), tests and statement checks (150): **about 930; proposed stop 1,200.**

### 15.6 Signed and built (2026-12-23)

**Signed (the lead, 2026-12-23), §15 as frozen on adr76-drafts (c282394ca), with:** the anchor goes into `checkQ` in
the same change, one checker (Q3b-D2, Q3b-S amended, old text below); `AdmQ e → AdmQAt 0 e` proved as a lemma; the
statement most likely to be false proved first; a line estimate before the first commit (sent: about 835, range
780–950; the lead: go, **stop 950**).

**What made the estimate grow from 300–500 (the lead's condition):** the segment hypothesis and the tool's interval
wording ("for x > 0"), which the first estimate did not have; the anchor inside `checkQ` (one checker, amended in
place, its statement check rows); the two reduction lemmas proved as lemmas (not only tested); the statement checks
and tests for all of it.

**One correction to the signed draft: log arguments left out of `segArgs` (confirmed by the lead, 2026-12-23).**
The draft listed trigonometric, arctan **and log** arguments in `SegOK`. With log arguments listed, the signed lemma
`segOK_of_admQ` is false. **Example: `log(1/x)`.** It is `AdmQ` (`AdmQ (.log a) = AdmQ a`), but the draft lists its
argument `1/x`, which is undefined at `0`, inside `[0, s]` for every `s > 0`; so `SegOK 0 s (log(1/x))` fails, and so
does the c = 0 reduction that makes the old statements corollaries. (`log x`, the example first reported, is not one:
its argument `x` is defined everywhere. `log(log x)` is another.) Why the draft was wrong: a log's germ condition is
local (its imaginary part is `0` near `s`; `GoodSub`'s log case asks nothing on the segment), so nothing in the proofs
needs a log argument along the segment; listing it only made the reduction false. A log inside a listed argument is
still covered, by that argument's `DefinedAt`. So `segArgs` lists trigonometric and arctan arguments only.
Machine-checked: `Test/Adr76Anchor.lean` (the draft's `segArgs` refuses `log(1/x)` on `[0, 1]` while `AdmQ` accepts it;
the built one passes by `segOK_of_admQ`). The draft's mutant N3 ("`segArgs` without log arguments") is now the
definition and is dropped from the table.

**Where `SegOK` occurs (the lead's check before the gate).** In the signed statements it is a hypothesis everywhere:
Q3b-S′'s `hI`, `runQ_khyps_exist_at`'s and `runQ_notElementary_on_at`'s `hseg`, `runQ_real_nonvacuous_at`'s `hseg`,
and `lower_good`'s premise. It is a conclusion in one signed lemma, `segOK_of_admQ`, the reduction itself
(`AdmQ e → SegOK 0 s e`). There the weaker `SegOK` is the point: it is exactly what the hypotheses above consume, so the
c = 0 corollaries (the old signed statements, text unchanged) follow with nothing lost.

**Built (standard axioms):**
- `Risch/Analytic/QI/AnchorDefs.lean`: QI-D9 (`valAt`, `AdmQAt`, `segArgs`, `SegOK`, `ImAdmAt`, `CsetAt`, `AcAt`,
  `acDomAt`), `csetAt_zero`, `valAt_spec`, `analyticAt_val_of_lower` (an expression of the fragment is real-analytic
  where defined, from QI-L).
- `Risch/Analytic/QI/Adm.lean`: `val0_valAt0`, `val0_defined`, **`admQ_imp_at0`** and **`segOK_of_admQ`** (the
  reduction); `GoodSub`, `trig_mem`, `good_log_one_add`, **`lower_good`** (proved first: the statement most likely to
  be false) and `khyps_of_good` generalized in place to the anchor; **`runQ_khyps_exist_at`**,
  **`runQ_notElementary_on_at`**, with the option-(a) statements as their `c = 0` corollaries (their text unchanged).
- `Risch/Analytic/QI/RealNV.lean`: `uIcc_eventually`, `cset_eventually`, `HypAt`, `khyps_eventually` at the anchor;
  **`runQ_real_nonvacuous_at`**; `runQ_real_nonvacuous` its `c = 0` corollary.
- `Risch/Display/Tower.lean`: Q3b-W, Q3b-D2, Q3b-S amended. **Old texts (replaced):** `structure CheckQW where
  intFirst : Bool; rc : RepCertK`; `checkQ`'s second conjunct `AdmQ (diffQ d fD w.intFirst)`; Q3b-S's hypothesis
  `hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)`. **New:** `CheckQW.c : ℚ := 0`;
  `AdmQAt w.c (diffQ d fD w.intFirst)`; `hI` with `∧ SegOK w.c t (diffQ d fD w.intFirst)`. With `c = 0` and an `AdmQ`
  difference the old check is the new one (`admQ_imp_at0`, `segOK_of_admQ`).
- **The tool** (`Tool/QIRoute.lean`): `anchorFor` (`c = 0` with the whole line on `AdmQ` inputs; otherwise candidates
  from the arguments' linear parts, the first passing `AdmQAt c`), `componentAt` (the interval around `c` where every
  listed argument is defined, when their `inv`/`log`/negative-power breaks are linear; otherwise no anchor), the
  interval named in the wording, readings citing the `_at` theorems when `c ≠ 0`, and `checkQ` at the input's anchor,
  "proved as printed" only where the difference's interval is the input's.

**Results:**
- sin(log x), x·sin(log x), sin²(log x)/x, the S1 entries with `log x`, `x·log x`, `x⁵·log x` as arguments: interval
  readings "for x > 0", proved as printed; cos(log(3x + 6)): "for x > −2"; arctan(x + 1): the interval reading on ℝ,
  proved as printed; sin(x·log x) (notElementary): the interval form for x > 0. e^{3x}·arctan(eˣ): germ, checked
  numerically ((b)'s reason).
- **Statement check:** `Test/Adr76Statements.lean` pins QI-D9, copies `admQ_imp_at0`, `segOK_of_admQ`, `csetAt_zero`
  and the three `_at` statements, and the amended Q3b pins; `scripts/test_adr76_statements.py` gains 5 rows (logic
  unchanged; two Q3b rows' patterns follow the amended text): checkQ ignoring the anchor, Q3b-S without `SegOK`, QI-NE′
  without `SegOK`, `AdmQAt` accepting arctan at any rational value, `valAt` giving log the value 1. **Passed, 2
  positive, 48 negative controls, 184 s.**
- **Mutation table** (library: `AnchorDefs`, `Adm`, `Tower`; `mutants-bprime-lib.json`, `mut-bprime-lib.out`): N1, N2,
  N4–N7 as in the draft (N3 dropped, above): **6 caught, 0 equivalent, exit 0.**
- **Conservativity** (`q4/conserv.py`; main's tool, seed 29ebe10, against the branch; the 1,006 inputs, 60 s per run):
  **1,006 identical, 0 differences** (T0's sets and the parity set are admissible at `0` or not on the route).
- **Changed test expectations (rule 14; no integral/notElementary flip):** `Test/Adr76Tool.lean`: sin(x·log x) was
  the germ form (QI-NEg), now the interval form for x > 0 (QI-NE′); the six S1 entries were germ-only (QI-I) and, where
  displayed, "checked numerically"; now the interval reading (QI-RE) and proved as printed. `Test/Adr76ArctanTool.lean`:
  arctan(x + 1) was germ / numeric, now interval / proved. `Test/Adr76Display.lean`, `Test/Adr76Arctan.lean`: the new
  signatures (`CheckQW`'s third field; `GoodSub`'s anchor; the non-vacuity example's `SegOK` by `segOK_of_admQ`).

## 16. arcsin/arccos at genus 0 (draft v2; signed by the lead, 2026-12-23)

**Signed 2026-12-23:** AS-S1′, AS-S2, AS-S3, `fwd`, `Plain`, `ParamAt`; `InArcG0` dropped; stop 2,000 lines, wiring and tests
included. Before the gate: a fresh reviewer tries to forge an accepted wrong answer or to meet the hypotheses with the
conclusion false.

**The lead's decisions (2026-12-23):** direction approved; any rational `u` whose curve `y² = 1 − u²` has genus 0,
else a plain refusal; arcsin and arccos together refused (π), each alone allowed; the rest of the integrand may
contain `exp`, `log` and trigonometric functions of `x` and `√(1 − u²)`; admissibility through (b′)'s anchor in `s`.

**v1's AS-S1 was false.** It did not ask for `S` to be defined at `(x, √(1 − u²))`. With `u = x` and the circle's
parametrization written in `t = s/(1 − 2s)`, `S = x/(1 + y − 2x)` has a pole at `x = 4/5`; Lean's `1/0 = 0` gives
`σ(4/5) = 0`, every hypothesis holds, and `G ∘ σ` is not continuous there (`CounterS1.lean`, `signedS1_false`; the
checker accepts the witness: `CounterS1Guard.lean`). The lead approved AS-S1′ with conditions: the identity
`X(σ t) = t` near `x`, `|u x| < 1` kept, the pole a permanent test and a failure-site row, AS-S2 and AS-S3 as full
statements. v1's text and draft are in git history (`003d3e275`).

**Draft v2** (`notes/research/analytic-model/adr68/qi/arcsin/`): definitions `DraftArcsin.lean`, proofs
`ArcProofs.lean` (no `sorry`, the three standard axioms), point facts `ArcPoints.lean`, the meaning of "elementary"
`ArcElementary.lean`, tests `TestsArcsin.lean`; `compile.sh OUTDIR` compiles them.

### 16.1 Definitions

- **AS-W `ParamW`** (witness): `X(s)`, `Y(s)` rational in `s`; `S(x, y)` rational in `x, y`. Unchanged.
- **AS-D2 `checkParam`** = `checkCurve` (`Y(s)² = 1 − u(X(s))²` in `ℚ(s)`) ∧ `checkLeft` (`S(X(s), Y(s)) = s`) ∧
  `checkRight` (`X(S(x, y)) = x`, `Y(S(x, y)) = y` in `ℚ(x)[y]/(y² − 1 + u²)`). Unchanged. Check 3 refuses split curves.
- **AS-D3 `fwd u w`** (now a definition; prose in v1): `x ↦ X(s)`; `a^(k/2) ↦ Y(s)^k` when `a = 1 − u²` in `ℚ(x)` and
  the exponent has denominator 2 (**new:** v1 had only `k = 1`); `arcsin a ↦ 2·arctan(u(X)/(1 + Y))` and
  `arccos a ↦ 2·arctan(Y/(1 + u(X)))` when `a = u` in `ℚ(x)`; everything else unchanged inside. `gOf u w e = fwd e · X′`.
- **`Plain e`** (new): the nodes `fwd` handles. Any other node, `y` included, is refused.
- **`ParamAt u w x`** (new; every "defined here" hypothesis in one place): `u` defined at `x`, `|u x| < 1`, `S` defined at
  `(x, √(1 − u(x)²))`, `X` and `Y` defined at `σ x`.
- **Dropped:** AS-D1 `InArcG0`. No statement needs it: a second argument, a non-rational argument or another root stays
  as it is under `fwd` and `InQI` refuses it. Choosing `u` is the producer's (untrusted) work.

`InQI` itself accepts no arcsin or arccos: they are rewritten before the route sees them, so `segArgs` is unchanged and
`inQI_handled` (§17) still holds as it is.

### 16.2 Statements (all proved in the draft)

- **AS-S0** `arcsin_eq_two_arctan`, `arccos_eq_two_arctan` (signed).
- **AS-S1′ `compose_sound`** (approved): for a checked witness, `u` and `S` defined at `x`, `|u x| < 1`, `X` defined at
  `σ x`, `g(σ x) = f(X(σ x))·X′(σ x)` and `G′ = g` at `σ x`: `(G ∘ σ)′(x) = f(x)`.
  *Condition 1:* `right_near` gives `X(σ t) = t` for `t ≠ x` near `x` from check 3 alone (an identity in
  `ℚ(x)[y]/(y² − 1 + u²)` read off finitely many `t`; `y² = 1 − u²` near `x` because `|u| < 1` there), and
  `X_sigma_near` extends it to a full neighbourhood by continuity, with `X′(σ x) ≠ 0`. *Condition 2:* `|u x| < 1` is a
  hypothesis; it makes `√(1 − u²)` differentiable at `x`.
- **AS-S2 `arc_notElementary_on`:** if the run answers `notElementary` on `gOf u w e` (admissible at `c`), then on any
  real `J` containing a point `x` with `ParamAt u w x`, `e` defined at `x` and `SegOK c (σ x) (gOf u w e)`, no `F` with
  `ElementaryOn J F` has `F′ = f` on `J` (`f` any analytic function agreeing with `e` near `x`).
  - **"Elementary"** is AC-1's `ElementaryOn` (D-A3), unchanged: at each point of `J` the germ lies in a finite tower
    over `ℂ(z)` of algebraic, logarithm and exponential steps, any complex constants. A formula containing arcsin is
    covered: `elementary_arcsin` proves that `arcsin(u)`, `u` rational and not constant, has such a germ
    (`√(1 − z²)` is algebraic, `arcsin z = −i·log(iz + √(1 − z²))`), and that it is the real arcsin on `(−1, 1)`.
  - **What "on `J`" requires (the lead's condition, 2026-12-23).** At each point `t` of `J`, a neighbourhood, not the point
    alone: `F` analytic at `t` with an elementary germ, and `F′ = f` on a complex neighbourhood of `t`. For `J = {x}` it
    says "no elementary antiderivative near `x`", which is the strongest case, and every larger `J` follows from it.
    `arc_notElementary_near` proves `{x}` with `F′ = e` asked only at the real points near `x` (no `f` in the statement).
    `F′(x) = f(x)` at the one point would exclude nothing (`derivative_at_one_point`, proved). So the statement is not
    weaker than it sounds. QI-NE′ (§15) uses the same definition, so the same reading holds for it.
  - **`X` not constant** is a hypothesis of the core lemma `elementaryAt_comp` (an elementary function composed with a
    rational `X` is elementary). In the headline it follows from check 3 (`X′(σ x) ≠ 0`).
  - v1's question (1) is settled: only composition with the rational `X` is used, never with `σ`.
- **AS-S3 `arc_printed_on`:** `P` is the printed formula in `x`, from any producer. If `checkQ` accepts `fwd u w P`
  against `gOf u w e` for a witness `q`, then `P` is an antiderivative of `e` (`DForm.AntiderivOn`, as Q3b-S) on any set
  of `x` with `ParamAt u w x`, `e` and `P` defined at `x`, and `SegOK q.c (σ x)` of the difference. No back-substitution
  is trusted: the printed formula itself is checked. 136 lines of proof (stop 200).

### 16.3 Checklist

1. **Rule 9c:** `u`, `e` problem data; `(X, Y, S)`, the anchors and `checkQ`'s certificate are witnesses; `P` is untrusted
   output, checked.
2. **Degenerate rows:** `u` constant: no witness passes check 3 (`Y(S)` would be constant). A split curve
   (`u = 2x/(1 + x²)`): check 3 (guard). `X` constant: excluded by check 3. `|u x| ≥ 1`: outside `ParamAt`. A pole of `S`
   (`x = 4/5`): the checker accepts the witness, `ParamAt` fails (`pole_not_usable`, proved).
3. **Honest controls:** the circle for `u = x`, usable on all of `(−1, 1)` (`circle_usable`, proved); the rotated circle
   for arccos; the affine witness for `u = 2x − 1`.
4. **Forgeries, each isolating one check:** `Y`'s sign flipped; the circle for `u = 2x`; one component of a split curve.
   Wrong formulas: the sign of `√(1 − x²)` in ∫ arcsin x and in ∫ arccos x.
5. **Path coverage, end to end through `checkQ`:** ∫ arcsin x, ∫ arccos x, ∫ arcsin x/√(1 − x²) (written both ways),
   ∫ arcsin(2x − 1), ∫ −3x√(1 − x²). Through `runQ`: `arcsin(x)/x` and `eˣ·arcsin x` answer `notElementary`, admissible at 0.
   **arccos** needs the rotated circle (`T(s) = s`, anchor 0) or anchor 1: with the first circle `T(0) = 1`, and `arctan 1`
   is not rational (guards for all three).
6. **Stand-ins:** the witnesses `(X, Y, S)` are written by hand; the producer is part of the build.
7. **Failure sites:**

   | Failure site | Excluded by |
   |---|---|
   | the witness not a parametrization of the curve | `checkCurve` (used by `at_near`) |
   | `S` not inverse to the parametrization | `checkRight` (`right_near`, `X_sigma_near`) |
   | the curve split (two branches of `√`) | `checkRight` (`right_near`: `Y(σ t) = √(1 − u²)`) |
   | **a pole of `S` at `(x, √(1 − u²))` (v1's flaw, `x = 4/5`)** | `ParamAt` (`S` defined there): `compose_sound`'s hypothesis; `pole_not_usable` |
   | a pole of `X` or `Y` at `σ x`, or of `u` at `x` | `ParamAt`; `paramAt_open` |
   | the wrong branch of `√` (`Y(σ x) < 0`) | `paramAt_at` (check 3 gives `Y(σ x) = √(1 − u²)`) |
   | `X′ = 0`, `X` constant | `X_sigma_near` |
   | `u ≤ −1` or `u ≥ 1` (arcsin undefined, `√` not differentiable) | `ParamAt`; `dy_at` |
   | a node the transform does not handle | `Plain` (`fwd_spec`'s hypothesis) |
   | another argument, another root | `sameV_val` (else left as it is, and `InQI` refuses it) |
   | a wrong printed formula | `checkQ` (`checkQ_point`, `arc_printed`) |
   | notElementary in `s` but elementary in `x` | `elementaryAt_comp`, `arc_notElementary_on` |

   Every row checked by `check_failure_sites.py` against the draft. **`checkLeft` is used by no proof** (check 3 is the one
   that carries AS-S1′ to AS-S3); it stays, as signed, as a second refusal of a wrong `S`.

8. **Mutation table** (`mutants-arcsin.json`, `mut-arcsin.out`; `--strict-listings`): **11 caught, 0 equivalent, exit 0.** A
   first run had one survivor (the exponent `k` ignored: every test had `k = 1`); tests with `k = −1, 3` were added.
9. **Reach through Lean:** at the build.
10. **Non-vacuity:** `circle_usable`, and the accepted instances of row 5.
11. **Conservativity:** the 1,006 inputs contain no arcsin; checked at the build.

**Size.** Definitions 202, proofs 1,091, tests and point facts 133: 1,426 lines against the 1,500 stop, before the
producer and the front end (estimate 300) and the statement check (100). **Stop: 2,000** (signed).

**Arcsin and arccos together** are refused for now (the lead, 2026-12-23). Once π is allowed as a constant,
`arccos u = π/2 − arcsin u` turns such an input into one with arcsin only, which this route then handles.

### 16.4 Built (2026-12-23); `segAll`, `checkArc`, `checkArcNE` and the two `affine_` statements signed the same day

**Library:** `Risch/Analytic/QI/ArcDefs.lean`, `ArcSound.lean` (the signed definitions and statements), `ArcAffine.lean`
(new: `segAll`, `checkArc`, `checkArcNE`, `affine_printed_on`, `affine_notElementary_on`). **Tool:** `Tool/ArcRoute.lean`.

**For which `u`.** `u = αx + β`, rationals `α ≠ 0`, `β`; one such `u` in the integrand; not arcsin and arccos together. The
witness is the circle (arcsin: `u = 2s/(1 + s²)`; arccos: `u = (1 − s²)/(1 + s²)`), so `s = 0` is the anchor, and it is
usable on all of `|αx + β| < 1` (`wAff_usable`). Other `u` need an interval check that `segCheck` cannot give (the review's
F3), and a rational point with `u = 0` (arccos: `u = 1`), which arcsin(1/x) does not have. `√(1 − u²)` is recognized only as
written: `√(4 − x²)` with `arcsin(x/2)` is not.

**One check per claim.** The review showed `checkQ` accepting false formulas when `Plain` or `SegOK` is forgotten. So
`checkArc` holds every hypothesis, `affine_printed_on` assumes only `checkArc = true`, and the tool calls only it
(`checkArcNE` for `notElementary`).

**The formula shown** is written back in `x` by untrusted code and is itself checked, so "Proved as printed". Its logarithms
have no `|…|` (`Plain` excludes it); the sign is chosen on the interval. A formula undefined where the integrand is defined
is not printed.

**Tests changed (rule 14):** `acos(x)`, `asin(x)`, `sin⁻¹(x)`, `cos⁻¹(x)`, `arcsin(x)`: refused → `integral`
(`Adr70Variable`, `Adr70ReadAsInput3`, `Adr76ArctanTool`); the symbolic-constants sentence names arcsin and arccos
(`Adr70ArctanText`). No flip between `integral` and `notElementary`.

**Old binary against new** (`main` b5048d65b's tool against 01f44b586's; 60 s limit): the 1,006 corpus inputs: 0 changed. The 275 Bee
integrands: 1 newly answered (`arcsin(x)^2`), 2 still refused with the new sentence. Two more differed only by machine load
and are identical when run alone.

**Times** (compiled, alone; before → after the fix below): `arcsin(x)` 2 → 1.5 s; `x*arcsin(x)` 14.5 → 2.0 s; `x^2*arccos(x)`
no answer in 200 s → 3.1 s; `arcsin(x)^2` 14.5 s (not helped); `arcsin(x)/x` 1.1 s; `eˣ·arcsin(x)` 3.6 s.
**The cause and the fix (2026-12-23):** measured phase by phase, `x*arcsin(x)` spent 11.5 of 13.8 s, and `x*arccos(x)` 62 of
66 s, in the write-back `s ↦ σ(x)`: `composeQY` never reduces its fractions. The search took 2–3 s and `checkArc` under 0.5 s.
The route now substitutes with `composeN` (`Tool/ArcRoute.lean`: one reduced fraction, then Horner's rule, reduced at each
step). It is untrusted, `composeQY` and every signed definition are unchanged, and `checkArc` checks the formula shown as before.
The formulas printed before are unchanged (10 of 10 compared); `x^2*arcsin(x)`, `x^3*arcsin(x)`, `x*arcsin(x)^2`, `x*arccos(2x)`
are newly answered within 60 s. `arcsin(x)^3` and `log(x)*arcsin(x)` still reach the limit.

**Later:** `defAll` and the tool's `TrigProved.definedEverywhere` did nearly the same job: merged in §16.5.

**Review:** `notes/reviews/2026-12-adr76-arcsin-review.md`.

### 16.5 One definedness check; the new `segAll` signed (the lead, 2026-12-23)

`Risch/Analytic/QI/DefinedAll.lean`: `definedEverywhere d` asks each condition of `d` (`defCond`, D-2) to pass `condEverywhere`: a
nonzero or positive rational constant, or a divisor `a` with `Plain a && nz a` (numerator `k·(1 + x²)ʲ`, `k ≠ 0`, no parameters).
It replaces `defAll` (§16) and the tool's `TrigProved.definedEverywhere` (ADR 0070 §28.31); both are deleted.
- **Changed signed definition:** `segAll e = InQI e && (segArgs e).all definedEverywhere` (was `.all defAll`). `checkArc`, `checkArcNE`
  and the statements of `segAll_sound`, `affine_printed_on`, `affine_notElementary_on` read the same as before.
- **`definedEverywhere_sound`:** for every value of the parameters and every real `t`, all conditions of `d` hold.
- **Nothing is lost** (`Test/Adr76DefinedAll.lean`, over copies of the old definitions): `segAll_of_old`, `new_of_defAll`, `new_of_trivial`.
- **What is new:** `segAll` accepts the logarithm of a positive constant inside an argument; the tool's sentence accepts divisors `k·(1 + x²)ʲ`.
- **`Plain` is needed:** `nz` reads a parameter as 0, so without it `1/(1 + a)` would pass. Permanent forgery, and a statement control.
- **The proof goes by induction on the formula**, not condition by condition: `nz (1/x)` holds, and `1/x` is 0 at 0 in Lean.
- **Not covered:** `2 + cos x`, `x² + 4`, `x⁴ + 1` (true, still refused).
- **Checked before the gate:** 76 test files passed (all that import the tool, and §16's). Of the 144 whole-line sentences compared with main's, 143
  are the same; `cos(x/2)⁰·(−1)⁻¹` now says "every real x", which is right.

### 16.6 arctanh as input, by its definition (2026-12-23; approved by the lead)

`arctanh(u)` (also `atanh`, `artanh`, `tanh⁻¹`) is read as `(1/2)·(log(1 + u) − log(1 − u))`. `Tool/Syntax.lean`'s `foldConst` puts the
definition in, so every route runs on it and no library definition changes.
- **Domain:** for real `u` both logarithms are defined exactly for `−1 < u < 1`, and each route's conditions already carry a logarithm's domain:
  `arctanh(x)`, `arctanh(x) − arctanh(x) + 1` and `exp(2·arctanh(x))` all hold on `−1 < x < 1` only (tests, with a control).
- **"Read as"** keeps the name and adds the definition with its domain; the `∫ … dx` line keeps the name.
- **Not covered:** `arctanh` of a number (a constant logarithm), with a letter (as its logarithm form: proved, not printed), square roots of
  its exponential (`1/cosh(arctanh x)`), and in a typed curve's integrand. Answers are printed with logarithms.
- **arcsinh and arccosh** need `√(u² ± 1)`: §18's step B.
- **Changed test expectations (rule 14):** `tanh⁻¹(x)` in `Test/Adr70ReadAsInput3.lean`: refused by name before, now `integral`, because arctanh is input;
  `coth⁻¹(x)` takes its place in the list of refused inputs. `Test/Adr76ArctanhTool.lean` is new.

## 17. What backs a printed interval: the sentence and `segCheck` (2026-12-23)

**The question (the lead):** the theorems need their conditions on the whole printed interval; is that proved, or does
only tool code connect the two? **Finding:** only tool code, and one sentence was wrong.

**The wrong sentence.** An integral said "On every open interval where the integrand is defined [and the logarithms'
arguments are nonzero]", beside "Proved as printed". `checkT_antiderivOn` and `checkQ_antiderivOn` ask `defCond` of the
**display** as well as of the integrand; the sentence left that out. Two inputs where it was false (main 342132950):
- `x*sin(x)+(x*exp(x)-exp(x))/(x^2+exp(2*x))`: the formula has `arctan(eˣ/x)`, undefined at `0`, where the integrand is
  `−1`. The formula jumps by π: over `[−1, 1]` the integral is −0.968, the formula's difference 2.173.
- `sin(log(x))+((x-1)*exp(x)-exp(x))/((x-1)^2+exp(2*x))`: "for x > 0", and the formula breaks at `x = 1`.
The theorems are sound. The logarithms' clause was about the proved form (`runQ_real_on`), not the formula shown. The
sentence is older than §15; Preview.3 (a12cd43e8) does not contain the route.

**Signed (the lead, 2026-12-23):**
1. With a formula shown: "On every open interval where the integrand and the formula shown are both defined." With a
   named bound: "For x > 0, on every open interval where … are both defined." (`SegOK` does not cover the formula's own
   poles, so a named bound needs the condition too.) Without a formula (the proved form only under `--details`) the old
   sentence stays: it is `runQ_real_on`'s.
2. **`segCheck c lo hi e`** (`Risch/Analytic/QI/SegCheck.lean`): the anchor inside `(lo, hi)`, and every argument
   `SegOK` lists defined on `(lo, hi)` by syntax (`defOn`: each `inv`, negative power and `log` has a linear argument of
   constant sign there). **`segCheck_sound`:** `segCheck c lo hi e = true → InIv lo hi s → SegOK c s e`.
3. An interval is printed only from the `lo`, `hi` that `segCheck` accepted for the input; if it refuses every
   candidate, no interval is named. `checkQ`'s "proved as printed" also asks `segCheck` of the difference on the same
   `lo`, `hi` (before: the two computed intervals had to be equal). On `AdmQ` inputs the whole line is `segOK_of_admQ`.
   The search (`componentAt`, `linParts`) stays untrusted.
4. The anchor search is not extended. The count: 2 of the 1,006 comparison inputs and 38 of 275 Bee integrands reach the
   route; one integral has no anchor (e^{3x}·arctan(eˣ), which has no rational one). Inputs that hit the time limit (26
   and 13) are not classified.

**Checklist.** Rule 9c: `c`, `lo`, `hi` are witnesses, `e` the input or the difference computed from it. Degenerate and
forged intervals (no bound, past the singularity, the wrong side of a log, across a pole, the anchor outside or at an
end, a nonlinear argument, `1/0`): `Test/Adr76Interval.lean`, each beside an accepted near miss. The producer: over a
family of 1,152 expressions every interval it returns is one the check accepts (a scratch fuzz: 12,991 of 12,991).
Statement check: section B17 and 5 negative controls (53 in all). Mutation table (`segcheck/mutants-seg.json`,
`mutate_common.py --strict-listings`): **9 caught, 0 equivalent, exit 0.** Conservativity: the 71 inputs tried that reach
the route keep verdict, formula and status; only the sentences change. The comparison inputs that take other routes are
untouched (the change is inside `route?`).

**Changed test expectations (rule 14; no integral/notElementary flip).** `Test/Adr76Tool.lean`: x·sin x's sentence was
"On every open interval where the integrand is defined."; 1/(5+3cos x)'s ended "the logarithms' arguments are nonzero."
Both are now the sentence above, because the old one left out the formula's condition. `Test/Adr76Anchor.lean` and the
six S1 entries: "…, for x > 0." is now "For x > 0, on every open interval …". The `interval` helpers accept both forms.

**Amended with the constructors `.y` and `.arccos` (the lead, 2026-12-23; in `dexpr-y`).** `segCheck` refuses both by
explicit cases, not through a catch-all: `linD` gives `none`, `defOn` gives `false`. Those cases reach only an argument
`segArgs` lists; for a bare `arccos x` or `y` it lists nothing and the check passed (harmless: `AdmQAt` refuses both
first, and `SegOK` is then true). So `segCheck` now starts with `InQI e &&`, and `InQI` names both (values unchanged).
`segCheck_sound`'s statement is unchanged. Mutation table: S10, S13, S14 added
and caught; S11 and S12 (one defence dropped) are equivalent alone, since `InQI` refuses the same inputs.
**For §16:** when `InQI` starts accepting arcsin and arccos, `segArgs` must list their arguments in the same change.
`inQI_handled` (`Test/Adr76Interval.lean`) fails otherwise; three controls show it does.

**Recorded for later (the lead):** `−arctan(x·e^(−x))` is the same antiderivative as `arctan(eˣ/x)`, with no break at
`0`. Choosing pole-free forms in general (Rioboo's idea) would improve the display.

## 18. One root of a quadratic, with exp, log, trig and inverse trig functions (design v2, 2026-12-23; statements drafted in Lean, nothing signed or built)

**The class.** `f` built from `x`, `√q` for one quadratic or linear `q ∈ ℚ[x]`, and exp, log, trig and inverse trig functions, nested
freely. Other radicands are allowed when they are `q·r²` with `r ∈ ℚ(x)` (`√(4 − x²)` with `arcsin(x/2)`: `1 − (x/2)² = q/4`).

**The method.** A rational parametrization `x = X(s)`, `√q = Y(s)`, `s = S(x, √q)` turns `f dx` into `f(X, Y)·X′ ds` with no root; the ℚ(i)
route runs on it; the formula is written back through `S` and checked in `s` against the integrand, as §16 does.

### 18.1 What §16 fixes and what it does not

§16's statements are general in `u` and in `(X, Y, S)`, but the curve is always `y² = 1 − u²`. So they cover `√(4 − x²)` (as `2√(1 − u²)`,
`u = x/2`) and not `√(x² + 1)`, `√(x² − 1)` or `√x`: `1 − u² = x² + 1` has no real `u`.

### 18.2 One method instead of three (in fact four)

| Today | Root | Functions | Runs over | What the theorem speaks about |
|---|---|---|---|---|
| §16 `ArcRoute` | `√(1 − u²)`, `u` linear | all, with arcsin or arccos | ℚ(i) | the real formula on real intervals |
| `routeExpr6` (ADR 0009) | one root, genus 0 | exp, log | ℚ | any realization in a differential field |
| typed curves (ADR 0070 §28.27) | `yⁿ = a(x)`, genus 0 | exp, log | ℚ | the same, `y` any root of the curve |
| **§18** | `√q` | all | ℚ(i) | the real formula on real intervals |

- **§16 is absorbed entirely:** it is `q = 1 − u²`, `r = 1`. `affine_printed_on` and `affine_notElementary_on` become corollaries, and `ArcRoute`
  becomes one producer of witnesses.
- **`routeExpr6` and typed curves with n = 2: the computation can be shared, the theorem cannot yet.** ADR 0009's `rischG0_sound` holds for
  every realization (every branch, complex points included). §18's holds for the real function `√q`. Replacing one by the other would
  weaken what the typed route claims.
- **`yⁿ` with n ≥ 3** needs `ℚ(x)[y]/(yⁿ − a)` in the checker instead of `a + b·y`.
- **So, in steps.** A: §18 replaces §16. B: §18 takes what `routeExpr6` and the typed route refuse (trig, inverse trig). C, a separate
  decision: prove a realization-level theorem for `runQ`, then retire ADR 0009's run for exp and log. C needs a comparison of every answer
  and time first. **Not known:** whether `runQ`'s proofs give such a theorem without new work.

### 18.3 Constants such as √2

- **`√(2 − x²)` does not need √2.** `x = 1, y = 1` is a rational point, and lines through it parametrize the curve over ℚ. The obstacle is
  a curve with no rational point: `√(3 − x²)`, since `x² + y² = 3` has none.
- **A constant is needed** (1) when `y² = q` has no rational point; (2) when two radicands differ by a non-square constant (`√(1 − x²)` with
  `√(2 − 2x²)`); (3) when the input itself has one, as `arcsin(x/√2)`.
- **Now: refuse**, with a sentence naming the constant. The pure algebraic cases stay with `routeExpr6`, which answers `√(3 − x²)` and
  `x²·√(3 − x²)`. It integrates `1/√(3 − x²)` too but prints nothing, although the answer is the `arctan(x/√(3 − x²))` it prints for
  the other two: a display gap, not a method gap.
- **How often:** 2 of Rubi's 1,018 entries without letters (18.6), against 113 in the class.

**`√(3 − x²)` over ℚ(i) (paper analysis, the lead's question 4).** With `s = x + iy`: `x = (s + 3/s)/2`, `y = (s − 3/s)/(2i)`, and `dx/y = i·ds/s`. So
`1/√(3 − x²)` becomes `i/s`, with no √3. This works for every `±m²x² + bx + c`; those with `+m²` have a rational point already.
- **notElementary (CQ-S2) carries over at a complex point.** `elementaryAt_comp`, `runQ_notElementary_germ` and `runQ_khyps` already allow any `s₀ ∈ ℂ`.
  It needs `X(s₀) = x`, `Y(s₀) = y` and `X′(s₀) ≠ 0`, so a little more than the map `X`, but no inverse function `σ`.
- **The run's input must have coefficients in ℚ(i).** `runQ` takes a real `DExpr`; a version on `ExprK KI` is needed.
- **Realizations: the anchor can stay real.** The segment need not run through complex `s`: take the domain §15 builds in `x`, and compose its
  germs with `X`. Arguments free of `y` keep today's anchors. For `cos √(3 − x²)` there is no anchor at all: it would need a rational point.
- **Printed formulas (CQ-S1, S3) need the complex version:** `σ` complex-valued, `checkQ` at `σ x`, and a real formula. On `|s|² = 3`, `s̄ = 3/s`, so
  the real part is again rational in `s`; `i·log s` becomes `arctan(x/y)`. The formula shown is checked, so finding it needs no proof.
- **It cannot give √3 in an answer:** `1/(x·√(3 − x²))` becomes `2i/(s² + 3)`, whose logarithms have coefficients with √3.

| | ℚ(i) with complex `s` | constants ℚ(i, √d) |
|---|---|---|
| Curves | `±m²x² + bx + c`, and others with a point over ℚ(i) (`2x² + 3` has one, `2x² + 5` has none) | any, with a suitable `d` |
| Answers and inputs containing √d | no | yes |
| `s` real | no | yes |
| What exists | germ theorems at any `s₀`; ℚ(i) fixed | number fields `NF P`; `lower_good` for any field |
| New work | the four points above | a field per input, with a checked proof of irreducibility; `RatFn` and `ev` over ℚ(√d); √d in `DExpr` |
| Lines (guess, not measured) | 900–1,300 | 1,500–2,500 |

**Recommendation: neither now.** Rubi without letters has 2 such entries of 1,018; the corpus and the Bee have none. If one is wanted later, number
fields answer more, including inputs like `arcsin(x/√2)`. Nothing in A or B has to be redone for either.

### 18.4 Statements

**The Lean draft (for signature):** `~/scratch/qi/conic/DraftCQ2.lean`, sha256 `0385d3a7bc55…`; everything in it is proved, CQ-S1 to S3 by the reviewer
  (`notes/reviews/2026-12-adr76-conic-review.md`). The statements are v1's (`98601862c783…`); only docstrings changed.
- **Proved in it:** CQ-S5 (`conic_segOK`); `checkConic (1 − u²) w = checkParam u w`; `fwdC = fwd` for `r = 1`; and from CQ-S1 to S3, word for word, all
  the signed §16 statements about a general `u`: AS-S1′, both forms of AS-S2, and AS-S3 on a set. `affine_printed_on` and `affine_notElementary_on` use
  only these, so they and `checkArc`, `checkArcNE` do not change.
- **Witness change from v1:** `rs` lists pairs `(a, r)`, not only `r`, so that `1 − a² = q·r²` keeps the `a` listed (`a` and `−a` would both fit).
- **CQ-S4 is a clause of `ConicAt`** (`0 < r x` for each pair), not a separate statement.
- **CQ-S5 as proved:** if `σ` is continuous on the open segment from `x₀` to `x` with `x` added, the anchor is in the closure of `σ`'s values there, and
  every listed argument is defined at the anchor and at those values, then `SegOK`. Conditions are on `g`'s arguments, in `s`.
- **Numeric test** (`num.py`): 71 checks on four curves, both signs of `r`, none failed.
- **The sign of `r`:** the checks accept `r` and `−r` alike. Step B needs a proved check of `0 < r` on the interval printed; it comes to the lead for
  signature, and until then no interval is printed for such answers.
- **Signed (the lead, 2026-12-24):** CQ-D1 to D4 and CQ-S1 to S5, for A and B, stop at 1,700 lines, once the amendment below is settled.

**Amendment to CQ-D3 (draft v3, `~/scratch/qi/conic/DraftCQ3.lean`, sha256 `56d47c5afaed…`; signed by the lead, 2026-12-24).** The review found that `arcsin(1/x)`
never has an anchor. The lead saw why: only because the arctan argument stays unreduced. For `x > 1`, `s = x − √(x² − 1)`, it is `s`, and `c = 0` works.
- **`RootW.red`:** a third list of witnesses, reduced forms in `s`. `argT rs raw` writes the first one with `sameV raw t` (exact), else `raw`. `fwdC` uses it
  for the arctan arguments of arcsin and arccos.
- **`argT_spec`:** the form written agrees with the raw one wherever both are defined. `ConicAt` asks each listed form to be defined at `σ x`; `checkRoots` asks
  it to be rational.
- **CQ-S1 to S5 are unchanged word for word** and proved again; with `red = []`, `fwdC` is the signed one, so §16's statements still follow.
- **`fwdC` lists every constructor.** Doing so showed that `| e => e` had also been handling rational constants.
- **Size:** about 96 lines, without tests.
- **Tests:** `arcsin(1/x)` with `c = 0` on `x > 1` and, with `s = x + √(x² − 1)`, `r = −1/x`, on `x < −1`: formula accepted, wrong signs and four wrong reduced
  forms refused, `arcsin(1/x)/x` notElementary. `wR_usable` proves `ConicAt` for every `x > 1`. `arccos(1/x)`: `(1 − s)/(1 + s)`, `c = 1`, both sides.
- `hlim` is not needed here: the reduced argument is defined at the anchor, so `segAll` or `segCheck` is enough.
- **`arccos(1/x)` on `x < −1` (the lead's point):** the anchor 1 is not a limit of `σ`, which stays in `(−1, 0)`, so `conic_segOK` does not apply.
  `arccos_left_segOK` proves `SegOK` for every `x < −1`: `(1 − s)/(1 + s)` is defined on all of `(−1, 2)`. `wL_usable` proves `ConicAt` there.
- **Two pieces (the lead, for step B):** on `x < −1` and `x > 1` the tool answers on both, each with its own witness and formula; if it can do only one,
  it says so.
- **Review of the amendment:** nothing false (`notes/reviews/2026-12-adr76-conic-review.md`, second round). Its M1, a form `1/0` that passes every check
  and leaves no usable point, is fixed: `checkRoots` asks `(evalR sVar 0 t).isSome` (signed, 2026-12-24; permanent test).
- **No claim about no points (the lead, 2026-12-24):** step B prints an interval only if a proved check says that every point of it, apart from listed poles,
  satisfies `ConicAt`; "all checks passed" never sits beside a claim about no points.

**Step A, built (2026-12-24).** `ConicDefs.lean`, `ConicSound.lean`, and `ArcConic.lean` with §16's five signed theorems about a general `u` as
corollaries, text unchanged; the old proofs are deleted from `ArcSound.lean`. Tests: `Test/Adr76Conic.lean`; pins and ten negative controls; RISCH-0076-8.

- **Often CQ-S5 is not needed.** With `X = 2s/(1 − s²)`, `S = x/(1 + y)` for `x² + 1`, and `S = y/(x + 1)` for `x² − 1`, the anchor is `s = 0`,
  `σ` stays in `(−1, 1)`, and `X` has no pole there. §17's `segCheck` on `(−1, 1)` then does the work. (v1's `X = (s² ∓ 1)/(2s)` had its pole at `0`.)

**Unchanged:** AS-S0; `compose_core`; `elementaryAt_comp`; `checkQ_antiderivOn`; QI-NE′; `segCheck_sound`; `definedEverywhere_sound`. The value lemmas in
`ArcSound.lean` (`rd_*`, `evalQY_val`, `composeQY_val`) are already stated for any `y² = q`.

**Restated for `q`, the old ones becoming corollaries** (`|u x| < 1` becomes `0 < q x`):

| §16 | §18 |
|---|---|
| `checkParam u w` | `checkConic q w`: `Y² = q(X)`; `S(X, Y) = s`; `X(S) = x`, `Y(S) = y` modulo `y² = q` |
| `ParamAt u w x` | `ConicAt q w x`: `q` defined and positive at `x`; `S` defined at `(x, √q x)`; `X`, `Y` defined at `σ x` |
| `fwd u w` | `fwdC q w rs`: `a^(k/2) ↦ (r(X)·Y)^k` where `a = q·r²`; `arcsin a ↦ 2·arctan(a(X)/(1 + r(X)·Y))` where `1 − a² = q·r²`; arccos alike |
| AS-S1′ `compose_sound` | CQ-S1: the same conclusion under `ConicAt` |
| AS-S2 (both forms) | CQ-S2: no function elementary near `x` is an antiderivative there |
| AS-S3 `arc_printed_on` | CQ-S3: the printed formula is an antiderivative wherever `ConicAt`, both sides are defined, the signs (CQ-S4) and `SegOK` hold |

**New:**
- **CQ-S4, the sign of `r`.** `√(q·r²) = |r|·√q`, so `r x > 0` is a hypothesis of CQ-S1 to S3. `rs` lists the `r` used, a witness: the checker
  recomputes `a = q·r²`. For `√((1 − x)/(1 + x)) = √(1 − x²)/(1 + x)` it holds on the whole domain. Where `r` changes sign the interval is
  split and each part has its own formula. Without this hypothesis the statements are false (`√(x²(1 + x²))` at `x < 0`).
- **CQ-S5, reaching the anchor.** §16 could use "defined at every `s`" because `1 + s²` never vanishes. For `x² ± 1`, `X = (s² ∓ 1)/(2s)` has a
  pole at `s = 0`, so `segAll` would refuse `arctan(x)/√(x² + 1)`. Proposed: if every trig and arctan argument of `f` is defined, in `x`, on the open
  segment from `x₀` to `x`, `ConicAt` holds there, `σ` tends to the anchor `c` at `x₀`, and the arguments are defined at `c` itself, then
  `SegOK c (σ x) g`. Reason: `σ` is continuous on that segment, so by the intermediate value theorem every `s` strictly between is `σ` of some
  point of it. `x₀` may be an end of the domain (`x₀ = 0` for `√x`, `x₀ = 1` for `√(x² − 1)`).
- **Two pieces of the domain** (`x² − 1`): each needs its own anchor and interval. On `x < −1`, `S = x + y` is negative, and `log(x + √(x² − 1))` is
  undefined there anyway.

arcsinh, arccosh and arctanh need no new definition: the reader can rewrite them as `log(a + √(a² + 1))`, `log(a + √(a² − 1))` and
`(1/2)·(log(1 + a) − log(1 − a))`.

**Covering the exp/log route's theorem too (step C).** `rischG0_sound` speaks about every realization: a differential field `L` with algebraically
closed constants, and any `x`, `y` in it with `x′ = 1`, `y² = q(x)`. What §18 would need:
1. `runQ`'s soundness in that form: `runQ_notElementary_germ`, and `runQ_integral_germ` as an identity in `L`, for any `L` and `κ : ℚ(i) → C` instead of
   germs. Their proofs go through `repOfK_sound` and `rischK₀E_sound`, which are already stated for any `L`. `C` contains `i`, being closed.
2. The change of variable in `L`: `s = S(x, y)`, and `L` with the derivation divided by `s′`. ADR 0009 has this (`Scaled`, `OrigRealization.toRealization`)
   for towers over ℚ; it is needed for exp/log expressions over ℚ(i).
3. The transform's value in `L`: `y` is *any* root there, so `√(q·r²)` must be read as `r·y`, not by a sign. `rischG0_sound` leaves the choice to the
   input; ours would have to say which root the typed `√` means.
4. A comparison of every answer and time with `routeExpr6` and the typed route.
Guess: 400–700 lines for 1 to 3. It is not in A or B.

### 18.5 Known traps, each to be a permanent test

A pole of `S` inside the domain (§16's `x = 4/5`); `r < 0`; the other branch, `x < −1`; `arctan(a)` with `a` infinite inside the interval (F2);
`|x|` or a parameter in the printed formula (F1); a formula undefined where `f` is defined (the 40-point test); two different roots; a split
curve (`q` a square); constants `r` that are not rational.

### 18.6 Reach

Measured with today's tool on the parametrized integrals, so the search is real; the write-back and the checks in `x` are not built, so these are upper
bounds for the printed answers.

| Set | In the class and refused today | Answered once parametrized |
|---|---|---|
| the 1,006 corpus inputs | 0 | **0** |
| Bee, 275 | 2 (`sin(√x)`, `arctan(√x)`) | **2**; **5** if arcsinh and arccosh are read |
| Rubi §4, §5, §7 without letters, 1,018 | 105 distinct | **61**: 31 with names read today, 30 with other inverse functions |
| the same files with letters set to 1 | sample of 90 of 4,193 distinct | **54 of 90** (8 with names read today) |

- **Without letters the root is mostly `√x`** (55 of the 61). **With letters at 1 it is mostly a quadratic:** 3,033 of the 4,193 have
  `1 − x²`, `x² + 1` or `x² − 1`. Both are needed.
- **Reading the other inverse functions matters as much as the method:** half of the 61, and 46 of the 54.
- **Why the rest fail:** the builder refuses square roots of exponentials, as in `exp(arctanh x)` (31 of 44 failures); 10 more end in another builder report,
  2 in an answer not printed, 1 at the time limit (25 s).
- Rubi's files were read at tree `32b79ced`; sections 5 and 7 are new downloads, kept in `~/scratch/qi/conic`. Classifier with refusing controls:
  `classify.py`.

### 18.7 Size and order (estimates)

| Step | Lines |
|---|---|
| A. general `q`; §16 as corollaries, no change in any arcsin answer | 400–600 |
| B. signs of `r`; CQ-S5; `√x`, `√(x² ± 1)`; tool wiring | 500–700 |
| Statement pins, forgeries, review fixes | 250–350 |
| **Proposed stop, A and B** | **1,700** |

Each step ends with a comparison of old and new answers. The Lean draft (18.4) comes for sign-off before A.

### 18.8 Decisions (the lead, 2026-12-23)

1. Statements for A and B drafted, stop at 1,700 lines, the old AS-S1′ to S3 as corollaries; C later.
2. arcsinh, arccosh, arctanh read by their definitions as logarithms, with their real domains (all `x`; `u ≥ 1`; `|u| < 1`) in the claims and in "Read as".
   arctanh first, separately (§16.6).
3. `√(3 − x²)`: neither route now (agreed, 2026-12-24).

### 18.9 Step B's interval check (draft, 2026-12-24; awaits its review and the lead's signature)

Asked for by the lead: one proved check that every point of the printed interval, apart from listed poles, satisfies `ConicAt`, and that there is such a
point; it also settles the sign of `r`. Draft: `~/scratch/qi/conic/DraftIv.lean` (about 425 lines, everything proved, the three standard axioms).

- **One primitive, `posOnP lo hi p`:** `p > 0` on `(lo, hi)`. Put `x = (lo + hi·t)/(1 + t)` (or `lo + t`, `hi − t`) and accept when some `p·(1 + t)ⁿ`,
  `n < 9`, has only coefficients `≥ 0`, one of them `> 0`. No gcd, no Sturm sequence.
- **`checkIv q w rs J`** (`J`: the ends, the poles, one point `pt`): `r > 0` is `posOnP`; a divisor of `S`, `X(S)`, `Y(S)` or a reduced form is
  `A(x) + B(x)·√q`, and `A² − B²q` has no root on the interval once the listed poles are divided out.
- **`checkIv_sound`:** every point claimed satisfies `ConicAt`, and `pt` is one. `checkIv_all`: if `q > 0` passes too, the claim is the interval without
  its poles; otherwise `q > 0` is printed as a condition (`x > 0` and `x² − 2 > 0`: irrational ends).
- **`checkReach`:** the anchor is reached from every point claimed: `segAll`, or `segCheck` on `(a, b)` with `a < σ(x) < b` proved the same way.
- **`conic_interval_printed`, `conic_interval_notElementary`:** the two sentences the tool would print.
- **Open:** that the integrand and the formula are defined at some point of the interval is not proved (§16 tests it with numbers: `definedWith`).
