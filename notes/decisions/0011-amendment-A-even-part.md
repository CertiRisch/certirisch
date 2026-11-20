# ADR 0011 amendment A: the Hyp-family routes integrate the even part `A` (a complete antiderivative certificate)

- **Status:** **draft v1, for the lead's review brief.** Nothing here is signed off.
- **Amends:** the meanings of the Hyp family's `integral` answers:
  - ADR 0011's E7 (`HypResult.Holds`, as amended by F3);
  - ADR 0013's F5 (`HypBResult.Holds`);
  - ADR 0015's L5 (`HypKResult.Holds`).

  The routed readings that quantify over them change with them (ADR 0014's F6 `hypReads`, ADR 0017's E7–E8 `hypBReads`/`hypKReads`, ADR 0024's Q6), but not textually: they cite `.Holds`. The record lives under ADR 0011, the origin of the even/odd split `A + B·y` and of the meaning the others inherit, by the letter convention (no ADR number needed).
- **Branch:** `hyp-even-part` (worktree `~/scratch/wt-hyp-even`, from `origin/main` `e41e9424`).
  - Scratch: `~/scratch/adr11A/` (`lean/DraftHypA.lean`, `lean/TestsHypA.lean`, `mutants.json`, logs).
  - Copies are in `notes/research/hyp-even-part/`.
- **Draft environment:** compiled in the worktree against `main` (`e41e9424`). `.lake/build` was copied from `~/scratch/wt-drift` (`298376ed`), which differs from `e41e9424` under `Risch/` only by 21 added `Risch/G5/` files, none imported here.
- **From:** the A7 scoping session (`~/scratch/a7-scope/REPORT.md`, C2 and its addendum) and the lead's brief below.

## Brief (the lead, 2026-11-19, verbatim)

> Good work: this is a real gap. Draft an amendment to the Hyp-family
> route ADRs (the plain and normalized Hyp, HypB, HypK routes): the
> routes integrate the y-free part A with risch Tower.base A (always
> integral) and include its certificate, so an integral answer's
> certificate is a complete antiderivative of the whole integrand.
> State: the amended meaning (srcVal = (∫A + odd-part antiderivative)′,
> no ev A left as integrand); conservativity (verdicts unchanged; the
> 78 trig entries' certificates unchanged since A = 0); e1, e2 as tests
> with A ≠ 0 and e0 as control; whether the analytic layer (ADR 0040's
> transfer, A5a) needs any change. Name the signed-off statements it
> touches. Full checklist (--strict-listings); stop for my review
> brief.

## Summary

**The gap.** Hyp's input is `y² = P` with the source written `A + B·y` (`toH`, checked by `checkSrcH`).
- Each `integral` meaning today reads `srcVal = ev A + (odd part's antiderivative)′`:
  - Hyp: `((h + b)·y)′`;
  - HypB: `(w y)′ + Σ c((log u)′ − (log σu)′)`;
  - HypK: the same over `ℚ(√d)`.
- The even part `A ∈ ℚ(x)` stays an integrand. Its elementary integral exists only through H4 (`hasElementaryIntegral_odd_iff`, non-constructive).
- No check reads `A` (`checkCurve`, `crOf`, `checkInf`, `checkLin`, `checkLog`, `checkLogK` read `P`, `B` and the witness).
- The A7 scoping found `A ≠ 0` answers on both the plain and the normalized route. They are this amendment's tests `e1` and `e2`.
- README's ADR 0014 paragraph says "a routed `integral` states its antiderivative in every model". For the Hyp family that is true today only of the odd part.

**The amendment.**
1. **D-E1 `baseInt A`.** The even part's certificate: v1's `risch` on the base tower `ℚ(x)`, which always answers `integral` (S-E1 `baseInt_check`, from `G0F.risch_base_integral`).
   - It is canonical: a function of `A`, which is problem data computed from `e` (`toXY`, `toH`; rule 9c).
   - No producer supplies it.
2. **D-E2, the answer's complete certificate** `fullCert`, and its value `val`:
   - Hyp: `⟨baseInt A, h + b⟩`, the antiderivative `∫A + (h + b)·y`.
   - HypB: `⟨baseInt A, w, logs⟩` (HypB's stage-2a `integral` as `⟨baseInt A, h + b, []⟩`), the antiderivative `∫A + w·y + Σ c(log u − log σu)`.
   - HypK: the same over `ℚ(√d)`.
3. **D-E3, the amended meanings `HoldsA`.** At build these become the bodies of the three signed-off `Holds`; the names are kept. `integral`: `srcVal = val R (complete certificate)`, i.e. `srcVal = (∫A + odd part's antiderivative)′`, **with no `ev A` left as an integrand.** The other cases are unchanged (decision 4 covers `notElementaryLog`).
4. **The meaning is equivalent to the signed-off one in every realization** (S-E3 `holdsA_iff` ×3), because `(∫A)′ = A` there (S-E2 `certVal_baseInt`). So:
   - the entry points' soundness carries over (S-E4);
   - so does W5 on the original curve (S-E5);
   - the routed readings are unchanged up to `↔` (S-E6).
   - **No verdict and no answer changes**, and the run is not touched (decision 1).
5. **Tests.** `e1`, `e2` (Hyp, plain and normalized), HypB (plain, normalized, and through stage 2a) and HypK (plain, normalized), each with `A = x`, and the controls with `A = 0`:
   - `e0`;
   - the corpus entries `hypB … m:702` and `hypK … m:746`.

   The `A ≠ 0` answers' complete certificates carry `∫x = x²/2`, and the controls' carry the empty certificate.

| part | content | in the draft |
|---|---|---|
| D-E1 | `baseInt` | definition |
| D-E2 | `HypFull`, `HypBFull`, `HypKFull`; `HypResult.fullCert`, `HypBResult.fullCert`, `HypKResult.fullCert`; `HypFull.val`, `HypBFull.val`, `HypKFull.val` | definitions |
| D-E3 | `HypResult.HoldsA`, `HypBResult.HoldsA`, `HypKResult.HoldsA` | definitions |
| S-E1 | `baseInt_check` | **proved** |
| S-E2 | `certVal_baseInt` | **proved** |
| S-E3 | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` | **proved** |
| S-E4 | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA`, `rischHyp_fullCert` | **proved** |
| S-E5 | `rischHyp_norm_origA` | **proved** |
| S-E6 | `hypReadsA`, `hypBReadsA`, `hypKReadsA` (definitions); `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` | **proved** |
| tests | 39 `#guard`s; `val_e1`, `certVal_zero_ne` | pass; **proved** |

- **No `sorry`:** `grep -c sorry` on the combined file gives 0.
- **Axioms:** all 15 `#print axioms` (13 draft statements, 2 test lemmas) show `[propext, Classical.choice, Quot.sound]`.

## Decisions for the lead

1. **How the answer "includes" the certificate.**
   - **(a) Recommended: a projection of the answer.** `fullCert` is computed from the answer and `A` (`baseInt inp.A`). The run (`rischHyp`, `rischHypB`, `rischHypK`, `routeExpr*`, `routeTrig*`) is not changed, so verdicts and answers are unchanged by construction. Rule 9c holds: the base certificate is the output of a verified deterministic procedure on problem data, so it is canonical, and nothing is supplied.
     - **Where this differs from the brief's wording:** the run does not itself call `risch Tower.base A`. The integration happens in `fullCert`, which is part of the answer's certificate as a definition, not as stored data.
   - **(b) A constructor field, filled by the run.** Each `integral` constructor of `HypResult`, `HypBResult` and `HypKResult` would gain `ia : TowerIntegralCert Tower.base inp.A`, plus a proof that it equals `baseInt inp.A` or passes `checkTowerIntegral`.
     - This changes three signed-off inductive types (ADR 0011 E5, ADR 0013 F4, ADR 0015 L3) and every positional pattern on them. `grep` finds about 50 positional `.integral`/`.integralLog`/`.integralLogK` patterns across `Risch/` and `Test/`.
     - It adds no meaning that (a) lacks.
     - Estimate: +300–600 lines over (a), calibrated.
2. **The meanings' bodies.**
   - **Recommended, the brief's form:** at build, `HoldsA`'s bodies replace the three `Holds` bodies (names kept). The routed readings, which cite `.Holds`, then carry the amended meaning with no textual change.
   - The old form survives as a lemma (S-E3, read right to left).
   - Alternative: keep `Holds` and add `HoldsA` beside it. This needs no downstream patching, but `ev A` stays in the signed-off meaning, which the brief rules out.
3. **W5 (`rischHyp_norm_orig`, ADR 0024).** Its statement names `R.ev s.A`.
   - **Recommended:** keep it (it is a true signed-off statement about the realization) and add S-E5 beside it.
   - W5′ and W5″ conclude `.Holds R'`, so they carry the amended meaning automatically.
4. **`notElementaryLog` (HypB) is unchanged.** Its meaning keeps `ev inp.A` inside a decomposition that supports a `notElementary` claim. It names no antiderivative.
5. **Scope.**
   - Only the Hyp family (the brief).
   - A grep for the pattern `srcVal = … ev … .A +` in other `Holds` definitions finds it only in `Risch/Hyp/` and `Risch/HypK/`.
   - The other families' meanings (Jac, JacK, Super, Tor, GCInt, Sqrt, G5, NLM) were **not audited** for an analogous unintegrated part. Recommended: a short read-only audit before A7 scopes them.

## The amended meaning (D-E3), as it will read at build

```lean
def HypResult.Holds (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
      -- = certVal C R.ev (baseInt inp.A) + ((R.ev (c.h + c.lin.solVal)) * R.y)′
  | .notElementary .. => (unchanged)
  | .refused _ => True
```

HypB's `integralLog` and HypK's `integralLogK` read `srcVal = HypBFull.val R ⟨baseInt inp.A, c.w, c.logs⟩` and its HypK twin, where:
- `val = certVal C R.ev base + (w·y)′ + Σ c·(logDeriv(a + b y) − logDeriv(a − b y))`;
- `certVal` (ADR 0009's A1) is `(ev v)′ + Σ cᵢ logDeriv(ev uᵢ) + Σ_rs Σ_α α logDeriv(S(α))`: the derivative of the even part's antiderivative `v + Σ cᵢ log uᵢ + Σ α log S(α)`.

## Signed-off statements and definitions this touches

**Changed at build (definitions, sign-off needed):**
- ADR 0011's E7 `HypResult.Holds` (`integral` body);
- ADR 0013's F5 `HypBResult.Holds` (`stage2a` through E7; `integralLog` body);
- ADR 0015's L5 `HypKResult.Holds` (`integralLogK` body).

**New (sign-off needed):** D-E1–D-E3 and S-E1–S-E6.
- `baseInt` is a new definition that a headline statement's meaning will depend on, so it falls under CLAUDE.md's "any new definition that a headline statement depends on".

**Unchanged in text, changed in meaning through `.Holds` (each proved equivalent):**
- ADR 0014's F6 `hypReads` and `Routed.Holds`;
- ADR 0017's E7–E8 `hypBReads`, `hypKReads`, `Routed2.Holds`;
- ADR 0024's Q6 `Routed3.Holds`;
- ADR 0022/0024's trig readings, which cite `routeExpr2`/`routeExpr3`'s `.Holds`.

**Signed-off statements whose proofs need patching (statements unchanged).** Each proof that unfolds an `integral` body needs one rewrite by S-E2 (or S-E3):
- H8 `rischHyp_sound` and H8′ `rischHyp_hasElementaryIntegral` (`Risch/Hyp/Sound.lean`);
- G3 `rischHypB_sound` (`Risch/Hyp/LogSound.lean`);
- M4 `rischHypK_sound` (`Risch/HypK/Run.lean`);
- the routes' soundness and `integral` corollaries that destructure these (`Risch/Route/{Sound,Run2Sound,Run3,Norm,Equations,BridgeHypK}.lean`, `Risch/Trig/{Reads,Run3}.lean`, `Risch/Tor/Run.lean`).

These are the files that cite the three soundness theorems or W5. Their statements are unchanged.

**Signed-off statements that stay true and unchanged.** These are statements about checks and realizations, not meanings:
- G9 `checkLog_srcVal`, M2 `checkLogK_srcVal`, H4 `hasElementaryIntegral_odd_iff`;
- `Route/Equations.lean:93`;
- W5 `rischHyp_norm_orig` (decision 3);
- the statement checks that pin them (`Test/Adr14Statements.lean:106`, `Test/Adr24Statements.lean:141`, `Test/HypSignedOff.lean`, `Test/HypKSignedOff.lean`).

**A test that pins a body.** `Test/HypLogGenControl.lean:86-92` proves `HypBResult.Holds R (.integralLog …) ↔ (… R.ev inp.A + …)` by `Iff.rfl`. At build its `integralLog` case becomes the amended body (or the S-E3 rewrite); its purpose, the generator-free control, is unchanged.

**README.** The ADR 0014 paragraph (line 71, "a routed `integral` states its antiderivative in every model") becomes true of the Hyp family's even part too. The build adds one clause naming the even part's certificate.

## Conservativity

- **Verdicts unchanged.** The amendment changes no run: `rischHyp`, `rischHypB`, `rischHypK`, `routeExpr`, `routeExpr2`, `routeExpr3`, `routeTrig`, `routeTrig3` and every producer are as on `main`. `fullCert` is a function of the answer. The routed verdicts in the tests (`some true` on `e1`, `e2`, `b2`, `k2`) are the signed-off run's.
- **Meanings equivalent.** S-E3 and S-E6 hold in every realization, so no `integral` reading is weaker or stronger. No answer flips, and no expected answer changes (rule 14).
- **The 78 trig entries' certificates.**
  - Their stored `A` is `0` in all 78 (A7 scope addendum: the script `count_A.py` over `Test/RouteNorm0*.lean`, with a negative control; `checkSrcH` forces the stored `A` to be the source's even part).
  - `baseInt 0` is the empty certificate (`#guard shape (baseInt 0) == (0, 0, 0)`).
  - `fullCert` copies the odd part verbatim (`h + b`; `w`, `logs`).
  - So each entry's complete certificate is its old one plus an empty even part. The controls `e0`, `b0` (corpus `hypB … m:702`) and `k0` (corpus `hypK … m:746`) machine-check this on three answers (`(…, true, some (0, 0, 0))`).

## The analytic layer: no change needed

`grep -rln 'HypResult\|hypReads\|hypBReads\|hypKReads\|HypRealization' Risch/Analytic` finds nothing.
- **ADR 0040's transfer (A3)** and **ADR 0041 (A4)** transfer only `notElementary` verdicts (`TrigTransfer.routeTrig3_notElementary_germ`, `Branch.negRad_not_elementary`). The amendment leaves every `notElementary` meaning textually unchanged.
- **ADR 0042 (A5a)** reads `integrateExpr`'s answers only, which this amendment does not touch.
- **A7 (scoped, not drafted).** The amendment settles its decision A7-D1 in favour of (a):
  - the Hyp family's pointwise statements will read `fullCert`;
  - the even part is A5a's `antiGerm` with `φ = ratHom z₀` on `baseInt A`, which is a `TowerIntegralCert Tower.base A`, the type A5a's branch layer takes unchanged.
  - The A7 scope's estimate row "A7-D1 (a)" (100–180 calibrated) drops the certificate part and keeps the branch layer (about 60–120).

## Definitions for sign-off (Lean text: Appendix A)

| id | name | what |
|---|---|---|
| D-E1 | `baseInt A : TowerIntegralCert Tower.base A` | `match risch Tower.base A with \| .integral ic _ => ic \| _ => ⟨0, [], []⟩`; the fallback is unreachable (S-E1) |
| D-E2 | `HypFull inp`, `HypBFull inp`, `HypKFull K inp` | `⟨base, odd⟩`; `⟨base, w, logs⟩`; `⟨base, w : LvlK K 0, logs : List (LogTermK K)⟩` |
| D-E2 | `HypResult.fullCert`, `HypBResult.fullCert`, `HypKResult.fullCert` | `some` on the `integral`-kind answers (HypB: `stage2a (.integral …)` and `integralLog`; HypK: `integralLogK`), `none` otherwise |
| D-E2 | `HypFull.val`, `HypBFull.val`, `HypKFull.val` | `certVal C R.ev base + (ev odd · y)′` (and the log part, as `logVal`/`logValK`) |
| D-E3 | `HypResult.HoldsA`, `HypBResult.HoldsA`, `HypKResult.HoldsA` | the amended meanings (above) |
| S-E6 | `hypReadsA`, `hypBReadsA`, `hypKReadsA` | the routed readings with `HoldsA` (draft only: at build they are `hypReads` etc. themselves) |

There is no new `instance`.

**Sanity tests** (Appendix B; checklist item 2):

| test | shows | fails if |
|---|---|---|
| `shape (baseInt X) == (X²/2, 0, 0)`, `shape (baseInt 1) == (X, 0, 0)` | honest polynomial even parts integrate | `baseInt` were empty or wrong (M1) |
| `shape (baseInt 0) == (0, 0, 0)` | the degenerate `A = 0` gives the empty certificate | the 78 entries' certificates would change |
| `baseInt X⁻¹` one log `(1, x)`; `baseInt (1/(x²+1))`, `baseInt (1/(x²−2))` one root sum each; each passes `checkTowerIntegral` | log and root-sum even parts | — |
| `checkTowerIntegral Tower.base X ⟨X², [], []⟩ == false`, `⟨0, [], []⟩` for `X` and `X⁻¹` `== false` | S-E1's check rejects near-miss certificates (rule 9) | the check were vacuous |
| route guards (below) | `A ≠ 0` answers carry `∫x = x²/2`; controls carry the empty one; the odd and log parts are kept | M3–M13 |
| `val_e1` (proved) | the complete certificate's value for `A = x`, odd part `1`, is `ev x + y′`, i.e. `(x²/2 + y)′` | S-E2 were wrong |
| `certVal_zero_ne` (proved) | dropping the even part changes the meaning: the empty certificate's value is `0 ≠ ev x` | — |

## Statements for sign-off (Appendix A)

| id | name | statement (short) |
|---|---|---|
| S-E1 | `baseInt_check` | `checkTowerIntegral Tower.base A (baseInt A) = true` for every `A` |
| S-E2 | `certVal_baseInt` | `ev : Lvl 0 →+* L`, `(ev x)′ = 1`, `C` constant (`C` algebraically closed, char 0) → `certVal C ev (baseInt A) = ev A` |
| S-E3 | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` | `r.HoldsA R ↔ r.Holds R` for every answer and realization |
| S-E4 | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA` | the entry points' answers satisfy `HoldsA` in every realization, for any producers |
| S-E4′ | `rischHyp_fullCert` | on an `integral` answer, `fullCert = some f` and `R.srcVal = HypFull.val R f` |
| S-E5 | `rischHyp_norm_origA` | W5 with `certVal C R.ev (baseInt s.A)` in place of `R.ev s.A` |
| S-E6 | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` | the routed readings with `HoldsA` ↔ the signed-off ones |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| stage or check | input | witness or problem data |
|---|---|---|
| `baseInt` | `A` | problem data: the stored `A`, checked by `checkSrcH` to be `toH`'s even part of the source computed by `toXY`/`normXY` from `e` |
| `baseInt` | its certificate | **neither**: computed by `risch` (a verified deterministic procedure) from `A`; nothing is supplied, so the certificate is canonical |
| `fullCert` | the answer, `A` | the answer's witnesses (`HypCert`, `HypLogCert`, `HypLogCertK`, unchanged) and `baseInt A` |
| `HoldsA` | a realization `R` | quantified over all (unchanged) |

- No problem data is supplied by a producer.
- No completeness, totality or `unknown`-iff claim is made or changed.
- At build, a one-line generalization of S-E2 to **any** certificate passing `checkTowerIntegral Tower.base A` (from `checkTowerIntegral_sound_gen`) states rule 9c's "any witness that passes its checks" form, should a producer ever supply one.

### 2. Degenerate settings

| setting | result | backed by |
|---|---|---|
| `A = 0` | the empty certificate; the complete certificate is the old one | `#guard shape (baseInt 0) == (0, 0, 0)`; the controls `e0`, `b0`, `k0` |
| `A` constant (`1`) | `∫1 = x` | `#guard shape (baseInt 1) == (X, 0, 0)` |
| `A` with a log or a root-sum part (`1/x`, `1/(x²+1)`, `1/(x²−2)`) | log term, root sum | `#guard`s, each with `checkTowerIntegral` |
| odd part `h = 0`, `b = 1` vs `h = 1`, `b = 0` | `h + b` kept | `oddR (routeExpr prB e1) == some 1`, `oddR (routeExpr pr e1) == some 1` (M4, M5 caught) |
| zero log part (HypB through stage 2a; `logs = []`) | complete certificate `⟨baseInt A, h + b, []⟩` | `logsR3 (routeExpr3 prN pr2S e1) == some 0` |
| zero `w` (HypK corpus entry, `w = 0`) | kept | `k0`, `k1` guards |
| zero derivation | S-E2 needs `(ev x)′ = 1`: no realization has the zero derivation (`x_deriv`) | S-E2's hypothesis |
| characteristic `p` | `C` has characteristic 0 (hypothesis of every `Holds`); `ℚ(x)` | the hypothesis |
| inputs outside the call-site shape | S-E2 holds for **any** `A` and any `ev` with `x′ = 1`, with no curve, no `P` and no `B`; `baseInt_check` for any `A` | the statements' generality |
| the unreachable fallback of `baseInt` | never taken | S-E1; mutant M2 listed equivalent |
| `HypK`'s `.base` | reads HypB's amended meaning | `HypKResult.holdsA_iff`'s `base` case (P10 caught) |

Each row was checked against S-E2/S-E3's own hypotheses: they assume only `x_deriv`, `const` and `[IsAlgClosed C] [CharZero C]`, which every `Holds` already assumes.

### 3. Honest-input controls

The amendment adds no reject exit and no refusal. The honest `A ≠ 0` inputs (`e1`, `e2`, `b1`, `b2`, `k1`, `k2`) are answered `integral`, with their complete certificates; they are not refused.

### 4. No unstated signatures

Every definition has a stated lemma:
- `baseInt`: S-E1, S-E2;
- `fullCert`: S-E4′ (Hyp), and the guards for HypB and HypK;
- `val`, `HoldsA`: S-E3–S-E6.

### 5. Path coverage

Every Hyp-family `integral` constructor on every router, through the run with untrusted producers (nothing hand-supplied as a stage output):

| router / route | constructor | `A ≠ 0` test | `A = 0` control |
|---|---|---|---|
| `routeExpr` `.hyp` | `HypResult.integral` | `e1` (`h = 1, b = 0` and `h = 0, b = 1`) | `e0` |
| `routeExpr3` `.base (.base (.hyp …))` | the same | `e1` | — |
| `routeExpr3` normalized `.hyp` | the same | `e2` (`a = x²(x³+1)`, `g = x`) | — |
| `routeExpr2` `.hypB` | `stage2a (.integral …)` | `e1` with `pr2S` | — |
| `routeExpr2` `.hypB` | `integralLog` | `b1` | `b0` (corpus `hypB … m:702`) |
| `routeExpr3` normalized `.hypB` | `integralLog` | `b2` | — |
| `routeExpr2` `.hypK` | `integralLogK` | `k1` | `k0` (corpus `hypK … m:746`) |
| `routeExpr3` normalized `.hypK` | `integralLogK` | `k2` | — |

- Not reached by a test: the normalized HypB's `stage2a` (same `fullCert` case as the plain one), and `HypKResult.base` (`False` in `Routed3.Holds`, unreachable).
- **Against the README:** line 71's claim is the one this amendment repairs. The trig paragraph (lines 110–113) counts answers, and its counts are unchanged.

### 6. Stand-ins

None. The producers in the path tests offer certificates as the corpus producers do (witnesses). The stored parts are `toH`'s, as an honest front end writes them. `baseInt` is computed.

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| the even part's certificate does not pass v1's check, or the run's `risch` on the base tower does not answer `integral` | `baseInt_check` |
| the even part's certificate's value is not `A` in some realization | `certVal_baseInt` |
| the amended meaning is weaker or stronger than the signed-off one (an `integral` answer's reading changes) | `HypResult.holdsA_iff`, `HypBResult.holdsA_iff`, `HypKResult.holdsA_iff` |
| an entry point's `integral` answer fails the amended meaning | `rischHyp_soundA`, `rischHypB_soundA`, `rischHypK_soundA` |
| an `integral` answer has no complete certificate, or its value is not the source's | `rischHyp_fullCert` |
| the normalized answer, read on the original curve, loses the even part | `rischHyp_norm_origA` |
| a routed reading changes (F6, E7–E8, Q6) | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` |
| no realization exists (item 10): the amended meaning is vacuous | `hypReads_iff`, `hypBReads_iff`, `hypKReads_iff` (the existence conjunct is the signed-off one, taken by Iff.rfl; it is proved by the signed-off bridges `hyp_bridge`, `hyp_bridge_norm`, `hypK_bridge`) |
| a verdict changes (rule 14) | `rischHyp_soundA` (the run is main's `rischHyp`; no run is redefined) |

Output: see "Commands run" (`check_failure_sites.py`).

### 8. Mutation table (the shared harness, `--strict-listings`)

`python3 scripts/mutate_common.py ~/scratch/adr11A/mutants.json --root ~/scratch/wt-hyp-even --strict-listings`. The spec has 13 helpers `sorry`'d, 13 `#guard`-mode mutants and 10 proofs-on mutants. Printed table:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (6.0 s)
M1 baseInt always empty: 19 #guard failures, 0 other errors -> caught
M2 baseInt's unreachable branch gives a non-empty certificate: 0 #guard failures, 0 other errors -> survives (equivalent: unreachable: risch on the base tower always answers integral (S-E1 baseInt_check, from G0F.risch_base_integral); no input reaches the fallback)
M3 Hyp fullCert drops the even part: 4 #guard failures, 0 other errors -> caught
M4 Hyp fullCert odd part h only: 1 #guard failures, 0 other errors -> caught
M5 Hyp fullCert odd part b only: 2 #guard failures, 0 other errors -> caught
M6 Hyp fullCert none: 8 #guard failures, 0 other errors -> caught
M7 HypB stage2a fullCert drops the even part: 1 #guard failures, 0 other errors -> caught
M8 HypB stage2a fullCert none: 2 #guard failures, 0 other errors -> caught
M9 HypB integralLog fullCert drops the even part: 2 #guard failures, 0 other errors -> caught
M10 HypB integralLog fullCert drops the logs: 2 #guard failures, 0 other errors -> caught
M11 HypK fullCert drops the even part: 2 #guard failures, 0 other errors -> caught
M12 HypK fullCert drops the logs: 1 #guard failures, 0 other errors -> caught
M13 HypK fullCert none: 4 #guard failures, 0 other errors -> caught
summary: 12 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
BASE (proofs on): 0 #guard failures, 0 other errors (6.5 s)
P1 Hyp HoldsA drops the even part: 0 #guard failures, 2 other errors -> caught (proofs on)
P2 Hyp HoldsA odd part h only: 0 #guard failures, 2 other errors -> caught (proofs on)
P3 HypB HoldsA drops the even part: 0 #guard failures, 1 other errors -> caught (proofs on)
P4 HypB HoldsA drops the logs: 0 #guard failures, 1 other errors -> caught (proofs on)
P5 HypK HoldsA drops the even part: 0 #guard failures, 1 other errors -> caught (proofs on)
P6 HypFull.val drops certVal: 0 #guard failures, 2 other errors -> caught (proofs on)
P7 HypBFull.val drops certVal: 0 #guard failures, 1 other errors -> caught (proofs on)
P8 HypKFull.val drops certVal: 0 #guard failures, 1 other errors -> caught (proofs on)
P9 HypBFull.val log sign: 0 #guard failures, 1 other errors -> caught (proofs on)
P10 HypK base case reads HypB's signed-off meaning: 0 #guard failures, 1 other errors -> caught (proofs on)
proofs-on summary: 10 caught, 0 listed survivors, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
exit 0
```

- **M2 (equivalent):** `baseInt`'s fallback branch is unreachable. `risch Tower.base A` answers `integral` for every `A` (S-E1).
- The proofs-on mutants (P1–P10) mutate the Prop-valued meanings and values. Each is caught by the S-E3 proofs failing: weaker evidence than a `#guard` (harness rule 8), as expected for meanings.

### 9. Corpus reach

The amendment changes no answer. Its reach claim is "every Hyp-family `integral` answer gets a complete certificate". This is measured through the Lean entry points on the path tests (item 5), not through a prototype. The trig corpus's 78 entries have `A = 0` (conservativity).

### 10. Non-vacuity

The amended meanings quantify over realizations, as the signed-off ones do. That a realization exists is the routed readings' existence conjunct. It is unchanged (S-E6's proofs take it by `Iff.rfl`) and proved by the signed-off bridges. Failure-site row "no realization exists" above.

### 11. Routing conservativity

No routing change. The verdict guards above run the signed-off routers with producers, and `fullCert` does not enter the run.

### 12. Negative controls are non-vacuous

- The rejected base certificates are near the honest one: `⟨x², [], []⟩` is off by a factor of 2 from `x²/2`, and the empty certificate claims `∫x = 0` and `∫1/x = 0`. Each is false, and `checkTowerIntegral` rejects it on content.
- The `A = 0` controls are corpus entries answered by the same routes as the tests. They differ only by the even part `x`.

### 13. Implementations of a level's questions

Not applicable (no level questions).

### 14. Statement check in `ci.yml`

At build: `Test/Adr11AStatements.lean` and `scripts/test_adr11A_statements.py` (negative controls) join `fullsuite.sh` and `ci.yml`'s trust-base self-tests step in the same merge.

## Stages, estimates, stop triggers

Lean lines including tests. Calibration as ADRs 0040–0042: ×2 on the rows marked "comp.".

| stage | content | first guess | calibrated |
|---|---|---|---|
| A-b1 port | D-E1–D-E3 into `Risch/Hyp/Defs.lean`, `Risch/Hyp/LogCert.lean`, `Risch/HypK/LogCert.lean` (the bodies replaced, decision 2); S-E1–S-E5 beside the soundness theorems; the draft's 297 lines are all proved | 200–300 | 200–300 (no comp.) |
| A-b2 `risch_base_integral` below `Hyp/Sound` | its proof today (`G0F/Total.lean`) uses `NLM.Sound`'s `psiX`/`hasLF_psiX`/`eq_psiX_iota`, and `NLM.Sound` imports `Hyp.Sound` (checked: import closure), so it must move to a module below `Hyp/Sound` (with those untrusted helpers, or by another proof) | 60–150 (comp.) | 120–300 |
| A-b3 downstream patches | proofs that unfold the `integral` bodies: H8, H8′, G3, M4, W5′/W5″'s proofs, the route and trig corollaries (about 12 files cite them), `Test/HypLogGenControl.lean` | 50–150 (comp.) | 100–300 |
| A-b4 tests | `Test/Adr11A.lean` (Appendix B, narrow imports; 6.0 s and 3.4 GB with the draft) | 220 | 220 |
| A-b5 statement check | `Test/Adr11AStatements.lean`, `scripts/test_adr11A_statements.py`; lemma-map rows; the mutation spec re-targeted at the library (harness rule 10); `fullsuite.sh`/`ci.yml` (item 14); README clause | 250–400 | 250–400 (no comp.) |
| **total** | | **780–1,220** | **890–1,520** |

Timebox for the build: 1 day. Past it, stop and report.

Stop triggers (stop and report to the lead):
- **A-S1:** the port needs a change to a signed-off definition or statement other than the three `Holds` bodies (for example, a soundness theorem's statement, `certVal`, `checkTowerIntegral`, or a router).
- **A-S2:** `risch_base_integral` cannot be proved below `Hyp/Sound` without moving a signed-off declaration.
- **A-S3:** any verdict guard in `Test/` changes, or any `Test/` file's expected answer changes (rule 14).
- **A-S4:** `Test/Adr11A.lean` exceeds `run_tests.py`'s 300 s default or the 6,144 MB cap.

## Commands run (2026-11-19)

Unless noted, from `~/scratch/wt-hyp-even` (`e41e9424`, branch `hyp-even-part`).

- `git worktree add ~/scratch/wt-hyp-even -b hyp-even-part origin/main`; `.lake/packages` symlinked from `~/risch`; `.lake/build` copied from `~/scratch/wt-drift`.
  - `git diff --stat 298376ed HEAD -- Risch`: 21 files, all added under `Risch/G5/`.
- `lake env lean ~/scratch/adr11A/lean/DraftHypA.lean`: exit 0, no output.
- `cat DraftHypA.lean TestsHypA.lean > AllHypA.lean; /usr/bin/time lake env lean AllHypA.lean`:
  - exit 0, `6.00 s 3431788 KB`;
  - no error or warning; all `#guard`s pass;
  - 15 `#print axioms` lines, each `[propext, Classical.choice, Quot.sound]`;
  - `grep -c sorry AllHypA.lean`: `0`.
- Mutation harness, as item 8: exit 0 (table there).
  - A first run exited 1: the listing keys were the full mutant names instead of `M2`/`P10`, which the harness reported as two orphan listings. P10 was listed as a survivor but was caught.
  - The spec was corrected (keys `M2`; P10's listing removed) and re-run.
  - One `#guard` (`baseInt 1`) was added before the final run.
- `python3 scripts/check_failure_sites.py notes/decisions/0011-amendment-A-even-part.md --section "7. Failure-site table" --draft ~/scratch/adr11A/lean/DraftHypA.lean`: exit 0:

  ```
  ok   row the even part's certificate does not pass v1's check, or the run's `risch` on the base tower does not answer `integral`: baseInt_check
  ok   row the even part's certificate's value is not `A` in some realization: certVal_baseInt
  ok   row the amended meaning is weaker or stronger than the signed-off one (an `integral` answer's reading changes): HypResult.holdsA_iff, HypBResult.holdsA_iff, HypKResult.holdsA_iff
  ok   row an entry point's `integral` answer fails the amended meaning: rischHyp_soundA, rischHypB_soundA, rischHypK_soundA
  ok   row an `integral` answer has no complete certificate, or its value is not the source's: rischHyp_fullCert
  ok   row the normalized answer, read on the original curve, loses the even part: rischHyp_norm_origA
  ok   row a routed reading changes (F6, E7–E8, Q6): hypReads_iff, hypBReads_iff, hypKReads_iff
  ok   row no realization exists (item 10): the amended meaning is vacuous: hypReads_iff, hypBReads_iff, hypKReads_iff, hyp_bridge, hyp_bridge_norm, hypK_bridge
  ok   row a verdict changes (rule 14): rischHyp_soundA, rischHyp
  failure-site check passed (9 rows, draft /home/claude/scratch/adr11A/lean/DraftHypA.lean)
  ```
- Import closure (Python over `import` lines): `Risch.NLM.Sound` and `Risch.G0F.Total` import `Risch.Hyp.Sound` and `Risch.Hyp.LogSound`, and `Risch.Hyp.Sound` does not import `Risch.NLM.Sound` (A-b2).
- `grep -rln 'HypResult\|hypReads\|hypBReads\|hypKReads\|HypRealization' Risch/Analytic`: no output (the analytic layer).
- `grep -rn 'HypResult.Holds\|HypBResult.Holds\|HypKResult.Holds' Risch Test`: besides the definitions, a docstring in `Risch/Route/Run.lean` and `Test/HypLogGenControl.lean:86-92` (A-b3).
- From the A7 scope (`origin/main` `f7941712`): `count_A.py` over `Test/RouteNorm0*.lean`, with stored `A = 0` in 30 + 11 + 37 entries, and its negative control.

## Appendix A: the Lean draft (`~/scratch/adr11A/lean/DraftHypA.lean`, verbatim)

```lean
import Risch.Route.Run3
import Risch.HypK.Run
import Risch.Hyp.LogSound
import Risch.G0F.Total

/-!
# ADR 0011 amendment A (draft v1): the Hyp-family routes integrate the even part

The Hyp, HypB and HypK entry points (ADRs 0011, 0013, 0015), and the routes that call them
(ADR 0014's `routeExpr`, ADR 0017's `routeExpr2`, ADR 0024's normalized `routeExpr3`), certify an
antiderivative of the odd part `B·y` only: every `integral` meaning reads
`srcVal = ev A + (odd part's antiderivative)′`, with the even part `A ∈ ℚ(x)` left as an
integrand. This amendment integrates `A` by v1's `risch` on the base tower (always `integral`:
`G0F.risch_base_integral`) and makes its certificate part of the answer's certificate, so the
amended meaning is `srcVal = (∫A + odd part's antiderivative)′`, with no `ev A` left.

- **D-E1** `baseInt A`: `risch Tower.base A`'s certificate (canonical: a function of `A`, which is
  problem data computed from `e`; rule 9c).
- **D-E2** the full certificates `HypFull`, `HypBFull`, `HypKFull` and the projections `fullCert`
  (the answer's complete certificate), with their values `fullVal`.
- **D-E3** the amended meanings `HoldsA` (at build: the bodies of the signed-off `Holds`,
  names kept).
- **S-E1** `baseInt_check`; **S-E2** `certVal_baseInt`; **S-E3** `holdsA_iff` (×3: the amended
  meaning is equivalent to the signed-off one in every realization); **S-E4** the entry points'
  soundness under the amended meaning; **S-E5** W5 on the original curve, amended;
  **S-E6** the routed readings (`hypReads`, `hypBReads`, `hypKReads`) unchanged up to `↔`.
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Route
open scoped Differential

/-! ## D-E1: the even part's certificate -/

/-- **D-E1.** The even part's antiderivative certificate: v1's `risch` on the base tower `ℚ(x)`.
It always answers `integral` (`baseInt_check`); the other branches are unreachable and give the
empty certificate. -/
def baseInt (A : Lvl 0) : TowerIntegralCert Tower.base A :=
  match risch Tower.base A with
  | .integral ic _ => ic
  | _ => ⟨0, [], []⟩

/-- **S-E1.** `baseInt A` passes v1's check, for every `A`. -/
theorem baseInt_check (A : Lvl 0) : checkTowerIntegral Tower.base A (baseInt A) = true := by
  obtain ⟨ic, h, hr⟩ := Risch.G0F.risch_base_integral A
  unfold baseInt
  rw [hr]
  exact h

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S-E2.** For any ring hom `ev : ℚ(x) → L` with `(ev x)′ = 1` into a differential field whose
`C` is constant, the even part's certificate value is `ev A`: `(∫A)′ = A`. -/
theorem certVal_baseInt (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  classical
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hψ : ∀ a, ev (Tower.base.D a) = (ev a)′ := fun a => by
    rw [chain_rule0 ev a, hx, mul_one]
  rw [checkTowerIntegral_sound_gen (C := C) Tower.base (baseInt A) (baseInt_check A) ev hψ hconst]
  unfold certVal
  congr

/-! ## D-E2: the answers' complete certificates -/

/-- **D-E2 (Hyp).** The complete certificate of a Hyp `integral` answer: the even part's
certificate and the odd part's antiderivative coefficient `h + b` (the antiderivative is
`∫A + (h + b)·y`). -/
structure HypFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  odd : Lvl 0

/-- **D-E2 (HypB).** `∫A + w·y + Σ c·(log(a + b y) − log(a − b y))`. -/
structure HypBFull (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : Lvl 0
  logs : List LogTerm

/-- **D-E2 (HypK).** As HypB over `K(x)`. -/
structure HypKFull (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  base : TowerIntegralCert Tower.base inp.A
  w : LvlK K 0
  logs : List (LogTermK K)

/-- **D-E2.** A Hyp answer's complete certificate (`integral` only). -/
def _root_.Risch.Hyp.HypResult.fullCert {inp : HypInput} : HypResult inp → Option (HypFull inp)
  | .integral c .. => some ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | _ => none

/-- **D-E2.** A HypB answer's complete certificate (`integral`-kind answers only; `stage2a`'s
`integral` as an empty log part). -/
def _root_.Risch.Hyp.HypBResult.fullCert {inp : HypInput} : HypBResult inp → Option (HypBFull inp)
  | .stage2a (.integral c ..) => some ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩
  | .integralLog c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2.** A HypK answer's complete certificate (`integralLogK` only; `.base` is HypB's). -/
def _root_.Risch.HypK.HypKResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} :
    HypKResult K inp → Option (HypKFull K inp)
  | .integralLogK c .. => some ⟨baseInt inp.A, c.w, c.logs⟩
  | _ => none

/-- **D-E2.** The value in a realization of a complete certificate's antiderivative,
differentiated: `(∫A)′ + ((h + b)·y)′`. -/
noncomputable def HypFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.odd * R.y)′

/-- **D-E2.** `(∫A)′ + (w·y)′ + Σ c·((log u)′ − (log σu)′)`. -/
noncomputable def HypBFull.val {inp : HypInput} (R : HypRealization inp C L) (f : HypBFull inp) : L :=
  certVal C R.ev f.base + (R.ev f.w * R.y)′ +
    (f.logs.map fun l => ((l.c : ℚ) : L) *
      (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
        Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum

/-- **D-E2.** As `HypBFull.val`, with `evK`. -/
noncomputable def HypKFull.val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypKFull K inp) : L :=
  certVal C R.ev f.base + (R.evK f.w * R.y)′ +
    (f.logs.map fun l => R.evK (LvlK.const l.c) *
      (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
        Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum

/-! ## D-E3: the amended meanings -/

/-- **D-E3 (Hyp; at build, the body of `HypResult.Holds`).** `integral`: the source names no
generator, and it is the derivative of the complete certificate's antiderivative. -/
def _root_.Risch.Hyp.HypResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypFull.val R ⟨baseInt inp.A, c.h + c.lin.solVal⟩
  | .notElementary .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-- **D-E3 (HypB; at build, the body of `HypBResult.Holds`).** `notElementaryLog` unchanged. -/
def _root_.Risch.Hyp.HypBResult.HoldsA {inp : HypInput} (R : HypRealization inp C L) : HypBResult inp → Prop
  | .stage2a r => r.HoldsA R
  | .integralLog c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypBFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .notElementaryLog c c₂ .. =>
      inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
      R.ev (remInput inp c).B * R.y =
        (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
      ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
      ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-- **D-E3 (HypK; at build, the body of `HypKResult.Holds`).** -/
def _root_.Risch.HypK.HypKResult.HoldsA {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) : HypKResult K inp → Prop
  | .base r => r.HoldsA R.toHypRealization
  | .integralLogK c .. =>
      inp.src.hasGen = false ∧ R.srcVal = HypKFull.val R ⟨baseInt inp.A, c.w, c.logs⟩
  | .refused .. => True

/-! ## S-E3: equivalent to the signed-off meanings -/

/-- **S-E3 (Hyp).** In every realization, the amended meaning is the signed-off one. -/
theorem HypResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp) :
    r.HoldsA R ↔ r.Holds R := by
  cases r with
  | integral c h hb =>
    simp only [HypResult.HoldsA, HypResult.Holds, HypFull.val, map_add,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementary c h hl => exact Iff.rfl
  | refused why => exact Iff.rfl

/-- **S-E3 (HypB).** -/
theorem HypBResult.holdsA_iff {inp : HypInput} (R : HypRealization inp C L)
    (r : HypBResult inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | stage2a r => exact HypResult.holdsA_iff R r
  | integralLog c h =>
    simp only [HypBResult.HoldsA, HypBResult.Holds, HypBFull.val, HypLogCert.logVal,
      certVal_baseInt R.ev R.x_deriv R.const]
  | notElementaryLog c c₂ h hl => exact Iff.rfl
  | refused why whyLog => exact Iff.rfl

/-- **S-E3 (HypK).** -/
theorem HypKResult.holdsA_iff {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) : r.HoldsA R ↔ r.Holds R := by
  cases r with
  | base r => exact HypBResult.holdsA_iff R.toHypRealization r
  | integralLogK c h =>
    simp only [HypKResult.HoldsA, HypKResult.Holds, HypKFull.val, HypLogCertK.logValK,
      certVal_baseInt R.ev R.x_deriv R.const]
  | refused why whyLog whyK => exact Iff.rfl

/-! ## S-E4: the entry points, under the amended meaning -/

/-- **S-E4 (H8 amended).** -/
theorem rischHyp_soundA (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).HoldsA R :=
  (HypResult.holdsA_iff R _).2 (rischHyp_sound prod inp R)

/-- **S-E4 (G3 amended).** -/
theorem rischHypB_soundA (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L) :
    (rischHypB prodA prodL inp).HoldsA R :=
  (HypBResult.holdsA_iff R _).2 (rischHypB_sound prodA prodL inp R)

/-- **S-E4 (M4 amended).** -/
theorem rischHypK_soundA {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) :
    (rischHypK prodA prodL prodK inp).HoldsA R :=
  (HypKResult.holdsA_iff R _).2 (rischHypK_sound prodA prodL prodK inp R)

/-- **S-E4 (the answer's certificate is complete).** On an `integral` answer, `fullCert` is
`some`, and the source value is its value's derivative form. -/
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) (hv : ∃ c h hb, rischHyp prod inp = .integral c h hb) :
    ∃ f, (rischHyp prod inp).fullCert = some f ∧ R.srcVal = HypFull.val R f := by
  obtain ⟨c, h, hb, hr⟩ := hv
  have hs := rischHyp_soundA prod inp R
  rw [hr] at hs ⊢
  exact ⟨_, rfl, hs.2⟩

/-! ## S-E5: W5 on the original curve, amended -/

/-- **S-E5 (W5 amended).** Hyp's normalized answer read on the original curve `y² = a`: the
antiderivative `∫A + ((h + b)/g)·y`. -/
theorem rischHyp_norm_origA {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C L) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = certVal C R.ev (baseInt s.A) +
          (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
    | .refused _ => True := by
  have h := rischHyp_norm_orig (C := C) hq prod s s₀ R
  rw [certVal_baseInt R.ev R.x_deriv R.const]
  exact h

/-! ## S-E6: the routed readings -/

variable (C) in
/-- `hypReads` with the amended meaning. -/
def hypReadsA (inp : HypInput) (r : HypResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0014's F6, ADR 0024's Q6).** The routed Hyp reading is unchanged up to `↔`. -/
theorem hypReads_iff (inp : HypInput) (r : HypResult inp) (v : L) :
    hypReadsA C inp r v ↔ hypReads C inp r v := by
  unfold hypReadsA hypReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypResult.holdsA_iff R r

variable (C) in
/-- `hypBReads` with the amended meaning. -/
def hypBReadsA (inp : HypInput) (r : HypBResult inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypBReads_iff (inp : HypInput) (r : HypBResult inp) (v : L) :
    hypBReadsA C inp r v ↔ hypBReads C inp r v := by
  unfold hypBReadsA hypBReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypBResult.holdsA_iff R r

variable (C) in
/-- `hypKReads` with the amended meaning. -/
def hypKReadsA (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.HoldsA R

/-- **S-E6 (ADR 0017's E7, ADR 0024's Q6).** -/
theorem hypKReads_iff (o : HypKOffer) (inp : HypInput) (r : HypKResult (QF o.d) inp) (v : L) :
    hypKReadsA C o inp r v ↔ hypKReads C o inp r v := by
  unfold hypKReadsA hypKReads
  refine and_congr Iff.rfl (forall_congr' fun K => forall_congr' fun hK => ?_)
  let _ : Differential K := restrictDifferential K hK
  exact forall_congr' fun R => imp_congr_right fun _ => HypKResult.holdsA_iff R r

end Risch.Hyp.EvenPart
```

## Appendix B: the tests (`~/scratch/adr11A/lean/TestsHypA.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0011 amendment A (draft v1): tests (appended to `DraftHypA.lean`) -/

namespace Risch.Hyp.EvenPart.Tests

open Risch Risch.Run Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Route Risch.G0K
open Risch.Hyp.EvenPart
open scoped Differential

local notation "X" => Lvl.x 0

instance : Fact (¬ IsSquare ((-1) : ℚ)) := QF.fact_not_isSquare (by decide +kernel)

/-! ## D-E1 sanity: `baseInt` on the degenerate and honest even parts -/

/-- A base certificate's shape: `v`, the number of log terms and of root sums. -/
def shape {A : Lvl 0} (c : TowerIntegralCert Tower.base A) : Lvl 0 × ℕ × ℕ :=
  (c.v, c.logs.length, c.roots.length)

-- `A = x`: `∫A = x²/2` (honest, a polynomial part).
#guard shape (baseInt X) == (X ^ 2 / 2, 0, 0)
#guard checkTowerIntegral Tower.base X (baseInt X)
-- `A = 0` (degenerate): the empty certificate, so the trig corpus's certificates gain nothing.
#guard shape (baseInt 0) == (0, 0, 0)
#guard checkTowerIntegral Tower.base 0 (baseInt 0)
-- `A = 1` (a constant): `∫A = x`.
#guard shape (baseInt 1) == (X, 0, 0)
-- `A = 1/x`: one log term `1·log x`.
#guard shape (baseInt X⁻¹) == (0, 1, 0)
#guard (baseInt X⁻¹).logs.map (fun p => (p.1, decide (p.2 = X))) == [(1, true)]
#guard checkTowerIntegral Tower.base X⁻¹ (baseInt X⁻¹)
-- `A = 1/(x² + 1)`, `A = 1/(x² − 2)`: a root sum each (non-rational residues).
#guard shape (baseInt (1 / (X ^ 2 + 1))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 + 1)) (baseInt (1 / (X ^ 2 + 1)))
#guard shape (baseInt (1 / (X ^ 2 - 2))) == (0, 0, 1)
#guard checkTowerIntegral Tower.base (1 / (X ^ 2 - 2)) (baseInt (1 / (X ^ 2 - 2)))
-- Negative controls (rule 9): S-E1's check is not vacuous. A wrong or empty certificate for
-- `A = x` is rejected (`⟨x², [], []⟩` is off by a factor 2; the empty one claims `∫x = 0`).
#guard checkTowerIntegral Tower.base X ⟨X ^ 2, [], []⟩ == false
#guard checkTowerIntegral Tower.base X ⟨0, [], []⟩ == false
#guard checkTowerIntegral Tower.base X⁻¹ ⟨0, [], []⟩ == false

/-! ## The routes (A ≠ 0 tests and the A = 0 controls) -/

/-- `x³ + 1`, `x³ − 1` (as `Expr` and as `Lvl 0`). -/
def P3 : Expr := .add (.zpow .x 3) (.rat 1)
def P3m : Expr := .add (.zpow .x 3) (.rat (-1))
def P3v : Lvl 0 := X ^ 3 + 1
def P3mv : Lvl 0 := X ^ 3 - 1
/-- `√a` as a radical node. -/
def sq (a : Expr) : Expr := .exp (.mul (.rat (1 / 2)) (.log a))

/-- Hyp: `e1 = x + (√(x³+1))′`, `e2` the same with radicand `x²(x³+1)` (normalized: `P = x³+1`,
`g = x`), `e0` the control (`A = 0`). -/
def e1 : Expr := .add .x (.mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3))
def e2 : Expr :=
  .add .x (.mul (.mul (.rat (3 / 2)) (.mul .x (.inv P3))) (sq (.mul (.zpow .x 2) P3)))
def e0 : Expr := .mul (.mul (.rat (3 / 2)) (.mul (.zpow .x 2) (.inv P3))) (sq P3)

/-- HypB: corpus entry `hypB:1.1.3.2 … m:702` (`1/(x·√(x³+1))`, `Test/Route2HypB01.lean`) as the
control, `+ x` (`A = x`), and its normalized twin (radicand `x²(x³+1)`: `1/√(x²(x³+1))`). -/
def b0 : Expr := .zpow (.mul .x (sq P3)) (-1)
def b1 : Expr := .add .x b0
def b2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3)) (-1))

/-- HypK: corpus entry `hypK:1.1.3.2 … m:746` (`1/(x·√(x³−1))`, `Test/Route2HypK01.lean`) as the
control, `+ x`, and its normalized twin. -/
def k0 : Expr := .zpow (.mul .x (sq P3m)) (-1)
def k1 : Expr := .add .x k0
def k2 : Expr := .add .x (.zpow (sq (.mul (.zpow .x 2) P3m)) (-1))

/-- Hyp's certificate for `B = P′/(2P)` on `y² = x³+1`: Bézout `1·P − (x/3)·P′ = 1`, `h = 1`,
`b = 0`. -/
def hcert : HypCert := ⟨1, -(X / 3), 1, .sol 0⟩
/-- The same antiderivative with `h = 0`, `b = 1` (`L(1) = P′ = 2·c_r`, `c_r = B·P = 3x²/2`):
the odd part `h + b` must keep `b`. -/
def hcertB : HypCert := ⟨1, -(X / 3), 0, .sol 1⟩
/-- HypB's log certificate (the corpus entry's, verbatim). -/
def bcert : HypLogCert := ⟨1, -(X / 3), 0, [⟨1 / 3, -1, 1⟩]⟩
/-- HypK's (the corpus entry's `hkC`, verbatim). -/
abbrev cc {K : Type} [Field K] [DecidableEq K] [CharZero K] (q : K) : LvlK K 0 := LvlK.const q
def kcert : HypLogCertK (QF (-1)) :=
  ⟨-1, (1 : Lvl 0) * X ^ 1 / 3, cc (⟨0, 0⟩ : QF (-1)),
    [⟨(⟨0, 1 / 3⟩ : QF (-1)), cc (⟨1, 0⟩ : QF (-1)), cc (⟨0, -1⟩ : QF (-1))⟩]⟩

/-- The stored part from `toH` on the problem's own source (what an honest front end writes). -/
def stored (q : XYProblem) : Option HypStored := (toH q.a q.src.f).map fun u => ⟨u.a, u.b⟩

/-- Untrusted producers: each offers its certificate only for its curve. -/
def pr : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcert) else none⟩
def pr2B : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, none, bcert) else none,
   fun _ => none, fun _ => none⟩
def prB : Producers :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3v then (stored q).map fun s => (s, hcertB) else none⟩
/-- HypB with a stage-2a certificate: `rischHypB` answers `.stage2a (.integral …)`. -/
def pr2S : Producers2 :=
  ⟨fun _ => none, fun q => if q.a = P3v then (stored q).map fun s => (s, some hcert, bcert) else none,
   fun _ => none, fun _ => none⟩
def prN : Producers := ⟨fun _ => none, fun _ => none, fun _ => none⟩
def pr2K : Producers2 :=
  ⟨fun _ => none, fun _ => none,
   fun q => if q.a = P3mv then (stored q).map fun s => (s, { d := -1, c := kcert }) else none,
   fun _ => none⟩

/-- A routed answer's tag, its stored `A` (is it `0`?), and the complete certificate's base
shape. -/
def fullR {e : Expr} : Routed e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .hyp _ _ _ _ s r => ("hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .direct _ => ("direct", false, none)
  | _ => ("other", false, none)

def fullR2 {e : Expr} : Routed2 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR r; ("base " ++ t.1, t.2)
  | .hypB _ _ _ _ s r => ("hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | _ => ("other", false, none)

def fullR3 {e : Expr} : Routed3 e → String × Bool × Option (Lvl 0 × ℕ × ℕ)
  | .base r => let t := fullR2 r; ("base " ++ t.1, t.2)
  | .hyp _ _ _ _ s r => ("norm hyp", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypB _ _ _ _ s r => ("norm hypB", decide (s.A = 0), r.fullCert.map fun f => shape f.base)
  | .hypK _ _ _ _ s _ r => ("norm hypK", decide (s.A = 0), r.fullCert.map fun f => shape f.base)

/-- The odd part of a Hyp answer's complete certificate is the signed-off one (`h + b`). -/
def oddR {e : Expr} : Routed e → Option (Lvl 0)
  | .hyp _ _ _ _ _ r => r.fullCert.map (·.odd)
  | _ => none

/-- The HypB/HypK complete certificates' log parts (count), and HypB's `w`. -/
def logsR3 {e : Expr} : Routed3 e → Option ℕ
  | .base (.hypB _ _ _ _ _ r) | .hypB _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | .base (.hypK _ _ _ _ _ _ r) | .hypK _ _ _ _ _ _ r => r.fullCert.map (·.logs.length)
  | _ => none

-- Hyp, plain route (ADR 0014's `routeExpr`): `A = x`, `∫A = x²/2`, odd part `1·y` unchanged.
#guard fullR (routeExpr pr e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr pr e1) == some 1
#guard (routeExpr pr e1).verdict == some true
-- `h = 0`, `b = 1`: the odd part is `h + b = 1`.
#guard fullR (routeExpr prB e1) == ("hyp", false, some (X ^ 2 / 2, 0, 0))
#guard oddR (routeExpr prB e1) == some 1
-- HypB answering through stage 2a (`.stage2a (.integral …)`): `∫A` and no log part.
#guard fullR3 (routeExpr3 prN pr2S e1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2S e1) == some 0
-- … reached through `routeExpr3`'s `.base`:
#guard fullR3 (routeExpr3 pr pr2B e1) == ("base base hyp", false, some (X ^ 2 / 2, 0, 0))
-- Hyp, normalized route (ADR 0024): `A = x`.
#guard fullR3 (routeExpr3 pr pr2B e2) == ("norm hyp", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 pr pr2B e2).verdict == some true
-- Control: `A = 0`, the base certificate empty, the odd part as before.
#guard fullR (routeExpr pr e0) == ("hyp", true, some (0, 0, 0))
#guard oddR (routeExpr pr e0) == some 1
-- HypB (ADR 0017's `routeExpr2`): `A = x`; the control is the corpus entry (`A = 0`).
#guard fullR3 (routeExpr3 prN pr2B b1) == ("base hypB", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b1) == some 1
#guard fullR3 (routeExpr3 prN pr2B b0) == ("base hypB", true, some (0, 0, 0))
#guard logsR3 (routeExpr3 prN pr2B b0) == some 1
-- HypB, normalized:
#guard fullR3 (routeExpr3 prN pr2B b2) == ("norm hypB", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2B b2).verdict == some true
-- HypK (ADR 0017): `A = x`; the control is the corpus entry.
#guard fullR3 (routeExpr3 prN pr2K k1) == ("base hypK", false, some (X ^ 2 / 2, 0, 0))
#guard logsR3 (routeExpr3 prN pr2K k1) == some 1
#guard fullR3 (routeExpr3 prN pr2K k0) == ("base hypK", true, some (0, 0, 0))
-- HypK, normalized:
#guard fullR3 (routeExpr3 prN pr2K k2) == ("norm hypK", false, some (X ^ 2 / 2, 0, 0))
#guard (routeExpr3 prN pr2K k2).verdict == some true

/-! ## Proved tests -/

variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The Hyp input of `e1`'s routed problem, written out (`P = x³+1`, `A = x`). -/
def inp1 : HypInput := ⟨P3v, .x, X, 0⟩

/-- **The complete certificate's value is the derivative of `x²/2 + y`** for `A = x` and odd
part `1` (S-E2 at an instance: the amended meaning names `∫A` explicitly). -/
theorem val_e1 (R : HypRealization inp1 C L) :
    HypFull.val R ⟨baseInt inp1.A, 1⟩ = R.ev X + R.y′ := by
  simp only [HypFull.val, map_one, one_mul]
  rw [certVal_baseInt (C := C) R.ev R.x_deriv R.const inp1.A]; rfl

/-- The even part's certificate is not the empty one when `A ≠ 0`: dropping it from the meaning
changes it (the empty certificate's value is `0`, not `ev x`). -/
theorem certVal_zero_ne (ev : Lvl 0 →+* L) (hx : (ev X)′ = 1)
    (hc : ∀ c : C, (algebraMap C L c)′ = 0) :
    certVal C ev (⟨0, [], []⟩ : TowerIntegralCert Tower.base X) ≠ certVal C ev (baseInt X) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  rw [certVal_baseInt ev hx hc]
  simp only [certVal, map_zero, List.map_nil, List.sum_nil, add_zero]
  intro h
  have := congrArg (fun z : L => z′) h.symm
  simp only [Derivation.map_zero, hx] at this
  exact one_ne_zero this

end Risch.Hyp.EvenPart.Tests

#print axioms Risch.Hyp.EvenPart.baseInt_check
#print axioms Risch.Hyp.EvenPart.certVal_baseInt
#print axioms Risch.Hyp.EvenPart.HypResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypBResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.HypKResult.holdsA_iff
#print axioms Risch.Hyp.EvenPart.rischHyp_soundA
#print axioms Risch.Hyp.EvenPart.rischHypB_soundA
#print axioms Risch.Hyp.EvenPart.rischHypK_soundA
#print axioms Risch.Hyp.EvenPart.rischHyp_fullCert
#print axioms Risch.Hyp.EvenPart.rischHyp_norm_origA
#print axioms Risch.Hyp.EvenPart.hypReads_iff
#print axioms Risch.Hyp.EvenPart.hypBReads_iff
#print axioms Risch.Hyp.EvenPart.hypKReads_iff
#print axioms Risch.Hyp.EvenPart.Tests.val_e1
#print axioms Risch.Hyp.EvenPart.Tests.certVal_zero_ne
```
