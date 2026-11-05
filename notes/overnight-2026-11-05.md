# Overnight 2026-11-05: summary

## Done

**P11a review, resolved and merged; tagged `v0.6-exp`** (`main` `081c2c4`). Review:
`notes/reviews/2026-11-05-p11a.md`; ADR 0005 "P11a review".
- **M-1:** `expLogDerivX` is now Lemma 7.3.1's heuristic (`expLogDerivCore`) plus cheap checked
  candidates where it is undecided: `m = α/η` an integer, P9b's `z`, and `α` in the level below.
  The signed-off oracle lemmas were re-derived.
  - The M-1 integral `∫ −2x·e^{−x²+e^{−x²}}` now answers `integral` with `v = e^{x²}·ψ`. Its tower's
    regularity is machine-checked.
  - The both-sides-true local-iff test is kept with the pre-M-1 oracle (`runUWith_local_iff`, the
    local corollary for any correct oracle).
  - New: §12's shape as an in-scope `unknown` with `Holds` true and `Good` false.
- **M-2:** C03 and C28 are recorded under P14 (`notes/p14-slow-inputs.md`).
- **L-1:** `Test/OracleNecessary.lean`: a wrong `no` turns an elementary integrand into `no`, and
  `noFam_not_correct` is proved.
- **L-2:** the retroactive checklist on `PLDQ.Good` and the two local-corollary theorems found
  nothing. Per your instruction, `PLDQ.Good` is signed off.
- **I-1:** the wording of `inst` is fixed.
- Full suite before the merge: `tests fail=0`, axiom audit 4834 declarations, `suite passed`.
  The new timed test `Test/LocalIffPositive.lean` takes about 13 min.

**1. P11b design, drafted, reviewed and revised (branch `p11b-design`, not merged).**
- ADR 0005 has "P11b design v1", "P11b draft v1" (Appendix L) and "P11b draft v2" (Appendix L.2).
  The draft files are `~/scratch/p11b/Draft.lean` (v2) and `Draft_v1.lean`.
- An independent adversarial review (fresh context) found 3 High, 4 Medium, 5 Low and 3 Info
  (`notes/reviews/2026-11-05-p11b-design.md`). I reproduced its machine checks.
  - H-1: `OracleCorrect` is too narrow.
  - H-2: with `sorry` bodies, fakes citing chosen questions satisfy every statement (rule 9c).
  - H-3: the log-level RDE stages over exp levels are missing and wrong there today. This is
    unreachable from today's `risch`.
- v2 resolves each finding. The full checklist was rerun and the failure-site check passes
  (15 rows).
- **P11b stops here for your sign-off.**

**2. R1 follow-ups** (`notes/research/r1-parametric-logderiv.md`, "Follow-ups").
- Raab 2012 §4.3.1 decides the **radical** form only. Lemma 4.13's element-form set is bounded,
  not computed.
- Gao's 2024 thesis text was not found. The citing papers use it only for additive
  decompositions; nothing suggests it treats the parametric logarithmic derivative problem
  (unverified).
- For pre-exit option (a): Raab would need an extra element-form step.

**3. Structure-theorem scoping** (`notes/research/structure-theorems-scope.md`).
- **Regularity milestone:** Thm 9.3.1 and Cor. 9.3.1 give a ℚ-linear-system regularity check,
  roughly 2,150–5,000 lines. This closes the irregular-tower caveat.
- **Kähler differentials may be avoidable:** a tower-descent proof of Thm 9.3.1 (the agent's
  sketch, needs review) reuses the project's per-step lemmas instead.
- **Closing the `unknown` gap** needs element-form root extraction and an unproved "provenance of
  α" lemma (high risk), roughly 3,000–8,200 more lines. A spike at one site is recommended first.

## Decisions waiting for you

1. **P11b** (ADR 0005 "P11b draft v2", decisions 1–8):
   - scope: all regular towers;
   - a new parametric driver `paramRdeXWith`, with P9 and `runX` kept on log towers;
   - 3-valued parametric answers (`cond`);
   - the headlines without `hT`, plus a new totality headline;
   - P9b at exp levels 3-valued;
   - **6** widen `OracleCorrect` (a signed-off definition) to every regular tower;
   - **7** revise P9's signed-off off-path signatures to 3-valued answers;
   - **8** bodies before statement sign-off.

   Revised estimate: 7,600–14,100 lines.
2. Whether to start the structure-theorem milestone with the regularity half (independent of the
   `unknown` half), and whether to run the provenance spike.
3. Still open from before: `formal-spec.md` §7 Q5 and Q6 (CLAUDE.md).

## CI

- 41951701141 (merge p11-iff-local): **success**.
- 41967176641 (merge p11a-review, tagged `v0.6-exp`): in progress when last checked. The tag was
  pushed before this run finished; the local full suite had passed.
- The research-notes merge (`f3472cb`, docs only) starts no CI run. No suite was run for it,
  since it changes no Lean file. The same holds for this note.
