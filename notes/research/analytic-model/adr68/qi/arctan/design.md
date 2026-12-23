# ADR 0076 amendment (proposal): arctan as input to the ℚ(i) route (2026-12-22, for the lead)

Status: design only. Nothing built. Names marked "(read in source, not yet #checked)" are #checked at the draft.

## 1. What changes, and what doesn't

arctan u = (i/2)·(log(1 − iu) − log(1 + iu)) for real u. For real u, 1 ± iu has real part 1, so both principal
logs stay off the cut. The reading needs no new branch hypothesis.

**Definition changes (need sign-off; each a one-line case):**
- **QI-D1 `InQI`:** `InQI (.arctan a) = InQI a` (today: `false`, the catch-all).
- **QI-D2 `lowerQ`:** `lowerQ ι (.arctan a) = do let b ← lowerQ ι a; pure (cst(ι/2) · (log(1 − cst ι·b) − log(1 + cst ι·b)))`,
  with the `ExprK` constructors written out at the draft.
- **QI-D8:**
  - `AdmQ (.arctan a) = AdmQ a`, the same as `.log`: no new admissibility condition, because the log arguments
    1 ± iu are nonzero at every real point.
  - `val0 (.arctan a) = if val0 a = some 0 then some 0 else none`, so sin(4·arctan x) stays admissible. `val0_spec`
    gains one case, since arctan of an entire real function is entire on ℝ.
- **No change** to the builder (ADR 0018), `runQ`, `checkQ`, or any signed statement's text.

**Proofs extended, not restated.** Each gains an `arctan` case in its induction:
- `lowerQ_isSome` and `lowerQ_none` (QI-L1).
- **`lowerQ_real` (QI-L), the one real lemma.** At a real point where u is defined, the κ-reading of the lowering
  equals `Real.arctan u` near the point. It is proved from Mathlib's `Complex.arctan` (defined as
  −(i/2)·log((1 + zi)/(1 − zi))) and `Complex.ofReal_arctan` (read in source, not yet #checked), plus the quotient
  split log(p/q) = log p − log q for Re p, Re q > 0. The name for that split is to be found and #checked at the
  draft. For κ with κ(ι) = −i the two logs swap and the coefficient flips sign: the same value.
- `lower_good` (option (a)): the two log arguments are nonzero, with real part near 1, near every real point.
- `cvalκ_conj` (QI-CJ): conjugation swaps the two logs.
- RealNV / QI-NV: generic over `ExprK`; expected to need no change. To be confirmed at the draft.

**Display (Q3a, untrusted):**
- An answer whose tower has the two generators log(1 ± iu) is today refused by `ofTower` (`complexLog`), so the
  display falls back to numeric or unsupported.
- New rule: a conjugate pair of log generators with arguments 1 ± iu becomes ½·log(1 + u²) ± i·arctan u. The display
  coefficients become real, as for circular generators.
- Such displays then go through `checkQ`: its `lowerQ` handles the arctan the display now contains. So they are
  proved as printed, with no checker change.
- Other conjugate log pairs (a general p, σp, which the builder could create) keep `complexLog` in v1.

**Wording:**
- Today's "arctan is not supported as input yet; a later version will read it (as a logarithm with complex numbers,
  taking care to use the usual real values)" goes, for inputs in the fragment.
- arctan reads as `Real.arctan`, the principal value in (−π/2, π/2).

## 2. Reach (measured by grep on the input lists; through Lean at the build, checklist item 9)

- **Integration Bee (275 inputs): 8 contain arctan.** All 8 are answered today with "arctan is not supported as input
  yet". Expected after the change:
  - x·arctan x; eˣ·(log(1 + x²) − 2(1 + x)·arctan x); e^{3x}·arctan(eˣ); (arctan x − x·arctan x)/(1 − x + x² − x³):
    expected integral.
  - sin(4·arctan x): becomes exp(±2·(log(1 + ix) − log(1 − ix))), a rational function in disguise. The builder may
    answer it or refuse it with a typed report: to be measured.
  - cos(arctan x) = 1/√(1 + x²): exp of a half-integer multiple of a log, which is algebraic. Expected to be refused
    with the builder's typed report.
  - arctanh(x)/(1 + x²) + …: outside the fragment (arctanh; see §5, question 1).
  - arctan(√x): outside (a radical).
- **The conservativity set (1,006), plan B's 1,024, parity 135, T0, S1: 0 contain arctan.** So no existing answer can
  change. Checklist item 11's guard still runs, as for Q4.
- **The larger motivation is the read-back rule** (the lead, 2026-12-20: input accepts whatever "Read as" prints). Of
  the 160 answers measured then, 84 were not readable as input because of arctan, |…| or π. With this change, answers
  whose only obstacle is arctan read back. How many of the 84 that is: measured at the build.

## 3. Failure sites (draft table; each row gets a lemma at the draft)

| Site | Excluded by |
|---|---|
| u undefined at the point | `DefinedAt` hypothesis (as today) |
| 1 ± iu = 0 | impossible for real u; near a real point, Re(1 ± iu) is near 1 (`lower_good` case) |
| a principal log at its cut | Re(1 ± iu) > 0 near the point (`lowerQ_real` case) |
| log(p/q) ≠ log p − log q | both in the right half-plane (the split lemma) |
| the other embedding gives another value | the two logs swap and the coefficient flips (`cvalκ_conj` case) |
| arctan of a constant (arctan 1 = π/4) | the logs of 1 ± i·q are constant logs; the builder's typed constant refusal, worded as for π. Probe: what report it gives |
| arctan(0) | log 1 − log 1 = 0; probe that the builder accepts it, or refuses it with a typed report |

Rule 9c: no new witnesses. The lowering is a function of the input.

## 4. Size and stop

- Definitions: about 10 lines.
- Proof cases: 150–250 (QI-L's transfer is most of it).
- Q3a pair rule: about 80.
- Tests: about 100.
- Statement pins: about 20, plus about 5 negative-control rows (existing pattern):
  - `InQI`/`lowerQ`'s arctan case with the sign flipped;
  - ι for −ι;
  - `AdmQ` admitting it unconditionally;
  - `val0` giving arctan a nonzero value.
- **About 400–500 lines; proposed stop 650.** Time: 1½–2½ days, as estimated in the design.

## 5. Questions for the lead

1. **arctanh too?** arctanh u = ½·(log(1 + u) − log(1 − u)) needs only real logs, but the reading must require
   |u| < 1. Today `AdmQ`/`DefinedAt` don't express that, so it is a `DefinedAt` change (`DExpr`'s, ADR 0072),
   not just ours. Proposal: not in this item.
2. **The Q3a pair rule in this item or after?** Without it, arctan inputs answer with the proved form under --details
   and the display falls back to numeric or unsupported. Proposal: in this item, because the Bee answers need it to
   print.
3. **sin(4·arctan x), cos(arctan x):** if the builder refuses them, accept the typed refusal for now (as for π)?

## 6. The lead's answers (2026-12-22)

1. No arctanh in this item: it needs a change to ADR 0072's domain, so it is its own item later.
2. The display rule goes in this item, so answers print and `checkQ` proves them as printed.
3. Accept the builder's typed refusal for now where it refuses, as for π; name the reason plainly in the output.
- Also accept the usual input spellings (arctan, atan, tan⁻¹), and print answers back as arctan, so they read back
  as input. Measure the read-back gain at the build.
- #check the Mathlib names before the draft (after the Q3b gate: no Lean runs while my gate runs).
- Bring the full proposal with the definitions after Q3b merges.
- Next inverse-trig step after this: arcsin/arccos at genus 0 (the half-angle route through routeExpr6), on the
  roadmap.
- (the lead, later 2026-12-22) tan⁻¹ is main's parsing (Tool/Syntax): not in this build. The lead forwards the request
  to main: accept tan⁻¹ as arctan, with the Read-as line showing arctan(…), since the notation is ambiguous. This
  build covers arctan and atan.
- Consolidation plan accepted as drafted: record it (docs-only merge of ~/scratch/qi/consolidation/known-debt-entry.md
  after the Q3b gate).

## 7. Full proposal (2026-12-23, after Q3b merged at c57ac4e34; branch adr76-arctan, wt ~/scratch/wt-arctan)

### 7.1 Mathlib names, #checked (pinned toolchain; ~/scratch/qi/arctan/Checks.lean)
`Complex.arctan` (:= −I/2·log((1 + zI)/(1 − zI))), `Complex.ofReal_arctan`, `Complex.log_mul`, `Complex.log_inv`,
`Complex.arg_inv`, `Complex.abs_arg_lt_pi_div_two_iff`, `Complex.mem_slitPlane_iff`, `analyticAt_clog`,
`AnalyticAt.clog`, `Complex.log_conj`, `Real.hasDerivAt_arctan`. Not in Mathlib: `Complex.log_div`,
`Complex.mem_slitPlane_of_pos_re` (so the split is done with `log_mul` + `log_inv`). **The transfer identity
(i/2)·(log(1 − iu) − log(1 + iu)) = arctan u for real u is proved** there (standard axioms).

### 7.2 Probe (the builder on hand-lowered inputs; ~/scratch/qi/arctan/Probe.lean)
- The builder keeps the two generators exactly as log(1 − iu), log(1 + iu).
- integral: arctan x, x·arctan x, e^{3x}·arctan(eˣ), arctan(x)/(1+x²), (arctan x − x·arctan x)/(1 − x + x² − x³),
  arctan(x)²/(1+x²), sin(4·arctan x). All 7 are refused by today's Q3a (`complexLog`): the display rule is needed.
- refused with typed reports: cos(arctan x) (`expRoot`: today's text speaks of e^(x/2) and e^(x/3), misleading here);
  arctan(1) (the new-constant-log report).
- log(1 + x²) together with arctan x (sum and product) builds: displays mixing them can be checked.
