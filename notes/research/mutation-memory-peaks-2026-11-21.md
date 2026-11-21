# Mutation specs: unmutated peaks under the 16384 MB cap (2026-11-21)

Measured before rule 13 of `scripts/mutate_common.py` (the memory cap, default 16384 MB; lead's
sign-off of 2026-11-21) merged, as the sign-off required. Every spec under `notes/` with a
`"mutants"` key (55 files): its BASE built exactly as `mutate_common._main` builds it (helpers
`sorry`'d, rule 12 for draft lists) and, with `prop_mutants`, its proofs-on BASE; each compiled
once through `mutate_common.compile_count` at the default cap (the measurement itself capped),
on `memcap` at `origin/main` 1aec97ee + the branch, built, at nice 19 with 2 jobs. Peak: the
compile session's resident memory as proclimit sums it (`lake` and `lean`; mapped files count
in each process's RSS).

**Result.** 87 compiles; none hit the cap. The highest peak is 9,713 MB (ADR 46's draft A7,
proofs on), 59% of the cap; 10 compiles are over half the cap (8,192 MB) and will print rule
13's half-cap warning: ADR 0042 (8,386 and 8,431 MB), ADR 0048 (9,305, 9,440), and the
analytic-model drafts A5a (8,432, 8,435), A7 (9,708, 9,713) and A5b (9,660, 9,661). A mutant
may use more than its BASE; a spec that needs more passes `--memory-max` in its runner with the
measured peak.

**Not measurable (11 specs, unrelated to the cap):** 9 BASEs are not clean on the current tree
(errors, no memory stop: drafts superseded by their built code or older layouts) and 2 specs no
longer load (a helper that no longer exists, `0028-mutants.json`; a test import downstream of a
listed module, `0046-mutants.json`). Their peaks are not known; they are listed below.

| spec | BASE | state | peak MB | s |
|---|---|---|---|---|
| `notes/decisions/0011A-mutants.json` | BASE | clean | 5333 | 48 |
| `notes/decisions/0011A-mutants.json` | BASE-PROPS | clean | 7453 | 122 |
| `notes/decisions/0019F-mutants.json` | BASE | clean | 4083 | 3 |
| `notes/decisions/0019F-mutants.json` | BASE-PROPS | clean | 4089 | 4 |
| `notes/decisions/0020-m2-mutants.json` | BASE | clean | 5238 | 15 |
| `notes/decisions/0022-mutants.json` | BASE | clean | 4103 | 3 |
| `notes/decisions/0023-mutants-cantor.json` | BASE | clean | 4128 | 4 |
| `notes/decisions/0023-mutants.json` | BASE | clean | 4399 | 30 |
| `notes/decisions/0027-mutants.json` | BASE | clean | 4789 | 32 |
| `notes/decisions/0028-mutants.json` | - | spec-error (SystemExit: helper integral_holds_reads: not found) | - | - |
| `notes/decisions/0028F-mutants.json` | BASE | clean | 4143 | 9 |
| `notes/decisions/0028F-mutants.json` | BASE-PROPS | clean | 4173 | 8 |
| `notes/decisions/0028R-mutants.json` | BASE | clean | 4153 | 70 |
| `notes/decisions/0028R2-mutants.json` | BASE | clean | 4161 | 105 |
| `notes/decisions/0029-mutants.json` | BASE | clean | 4922 | 34 |
| `notes/decisions/0030-f7-mutants.json` | BASE | clean | 4217 | 73 |
| `notes/decisions/0030-mutants.json` | BASE | clean | 4273 | 73 |
| `notes/decisions/0031-mutants.json` | BASE | clean | 4152 | 4 |
| `notes/decisions/0031R-mutants.json` | BASE | clean | 4188 | 9 |
| `notes/decisions/0032-mutants.json` | BASE | not-clean(0g,49e) | 5258 | 13 |
| `notes/decisions/0032B-mutants.json` | BASE | clean | 5273 | 34 |
| `notes/decisions/0033-mutants.json` | BASE | clean | 5581 | 32 |
| `notes/decisions/0034-mutants.json` | BASE | clean | 3786 | 3 |
| `notes/decisions/0034-mutants.json` | BASE-PROPS | clean | 3811 | 3 |
| `notes/decisions/0035-mutants.json` | BASE | not-clean(0g,52e) | 5303 | 104 |
| `notes/decisions/0036-amendB-mutants.json` | BASE | clean | 4076 | 11 |
| `notes/decisions/0036-amendB-mutants.json` | BASE-PROPS | clean | 4070 | 11 |
| `notes/decisions/0036-amendC-mutants.json` | BASE | clean | 4116 | 20 |
| `notes/decisions/0036-amendC-mutants.json` | BASE-PROPS | clean | 4112 | 19 |
| `notes/decisions/0036-mutants.json` | BASE | not-clean(0g,101e) | 5239 | 3 |
| `notes/decisions/0036-mutants.json` | BASE-PROPS | not-clean(0g,101e) | 5243 | 3 |
| `notes/decisions/0038-mutants.json` | BASE | not-clean(0g,101e) | 5334 | 7 |
| `notes/decisions/0038-mutants.json` | BASE-PROPS | not-clean(0g,101e) | 5332 | 7 |
| `notes/decisions/0038C-mutants.json` | BASE | clean | 5026 | 108 |
| `notes/decisions/0038D-mutants.json` | BASE | clean | 4888 | 4 |
| `notes/decisions/0038D-mutants.json` | BASE-PROPS | clean | 4882 | 4 |
| `notes/decisions/0038E-mutants.json` | BASE | clean | 5012 | 4 |
| `notes/decisions/0038E-mutants.json` | BASE-PROPS | clean | 5020 | 3 |
| `notes/decisions/0038F-mutants.json` | BASE | clean | 5108 | 114 |
| `notes/decisions/0038F-mutants.json` | BASE-PROPS | clean | 5114 | 114 |
| `notes/decisions/0038G-mutants.json` | BASE | clean | 4995 | 3 |
| `notes/decisions/0038G-mutants.json` | BASE-PROPS | clean | 4999 | 3 |
| `notes/decisions/0039-m1-mutants.json` | BASE | clean | 4918 | 73 |
| `notes/decisions/0039-m1-mutants.json` | BASE-PROPS | clean | 5084 | 78 |
| `notes/decisions/0039-m2-mutants.json` | BASE | clean | 5080 | 146 |
| `notes/decisions/0039-m2-mutants.json` | BASE-PROPS | clean | 5275 | 145 |
| `notes/decisions/0039-m4-mutants.json` | BASE | clean | 5063 | 113 |
| `notes/decisions/0039-m4-mutants.json` | BASE-PROPS | clean | 5294 | 112 |
| `notes/decisions/0039-m5-mutants.json` | BASE | clean | 5303 | 264 |
| `notes/decisions/0039-m5-mutants.json` | BASE-PROPS | clean | 5533 | 276 |
| `notes/decisions/0039-mutants.json` | BASE | clean | 4772 | 15 |
| `notes/decisions/0039-mutants.json` | BASE-PROPS | clean | 4772 | 15 |
| `notes/decisions/0039-mutants2.json` | BASE | clean | 4862 | 36 |
| `notes/decisions/0039-mutants2.json` | BASE-PROPS | clean | 4866 | 35 |
| `notes/decisions/0040-mutants.json` | BASE | clean | 7254 | 19 |
| `notes/decisions/0040-mutants.json` | BASE-PROPS | clean | 7377 | 29 |
| `notes/decisions/0041-mutants.json` | BASE | clean | 4664 | 4 |
| `notes/decisions/0041-mutants.json` | BASE-PROPS | clean | 4724 | 5 |
| `notes/decisions/0042-mutants.json` | BASE | clean | 8386 | 54 |
| `notes/decisions/0042-mutants.json` | BASE-PROPS | clean | 8431 | 50 |
| `notes/decisions/0043-mutants.json` | BASE | not-clean(0g,45e) | 5322 | 125 |
| `notes/decisions/0044-draft/mutants.json` | BASE | not-clean(0g,22e) | 5291 | 161 |
| `notes/decisions/0044-draft/mutants.json` | BASE-PROPS | not-clean(0g,22e) | 5333 | 155 |
| `notes/decisions/0044-mutants.json` | BASE | clean | 4903 | 220 |
| `notes/decisions/0044-mutants.json` | BASE-PROPS | clean | 4932 | 209 |
| `notes/decisions/0045-mutants.json` | BASE | not-clean(0g,32e) | 5367 | 167 |
| `notes/decisions/0046-mutants.json` | - | spec-error (SpecError: tests ../../Test/Adr46Path.lean: import Risch.Analytic.TrigGerm2 → Risch.Analytic.Algebraic (listed): a module downstrea) | - | - |
| `notes/decisions/0048-mutants.json` | BASE | clean | 9305 | 62 |
| `notes/decisions/0048-mutants.json` | BASE-PROPS | clean | 9440 | 63 |
| `notes/research/analytic-model/adr37/mutants.json` | BASE | clean | 4507 | 4 |
| `notes/research/analytic-model/adr37/mutants.json` | BASE-PROPS | clean | 4519 | 4 |
| `notes/research/analytic-model/adr37/v2/mutants-a1.json` | BASE | clean | 4516 | 3 |
| `notes/research/analytic-model/adr37/v2/mutants-a1.json` | BASE-PROPS | clean | 4521 | 3 |
| `notes/research/analytic-model/adr40/mutants-a3.json` | BASE | clean | 7252 | 17 |
| `notes/research/analytic-model/adr40/mutants-a3.json` | BASE-PROPS | clean | 7243 | 17 |
| `notes/research/analytic-model/adr40/v2/mutants-a3.json` | BASE | clean | 7266 | 18 |
| `notes/research/analytic-model/adr40/v2/mutants-a3.json` | BASE-PROPS | clean | 7269 | 18 |
| `notes/research/analytic-model/adr40/v3/mutants-a3.json` | BASE | clean | 7283 | 28 |
| `notes/research/analytic-model/adr40/v3/mutants-a3.json` | BASE-PROPS | clean | 7297 | 27 |
| `notes/research/analytic-model/adr41/mutants-a4.json` | BASE | clean | 4724 | 5 |
| `notes/research/analytic-model/adr41/mutants-a4.json` | BASE-PROPS | clean | 4721 | 4 |
| `notes/research/analytic-model/adr42/mutants-a5a.json` | BASE | clean | 8432 | 47 |
| `notes/research/analytic-model/adr42/mutants-a5a.json` | BASE-PROPS | clean | 8435 | 47 |
| `notes/research/analytic-model/adr46/mutants-a7.json` | BASE | clean | 9708 | 60 |
| `notes/research/analytic-model/adr46/mutants-a7.json` | BASE-PROPS | clean | 9713 | 61 |
| `notes/research/analytic-model/adr48/mutants-a5b.json` | BASE | not-clean(0g,47e) | 9660 | 63 |
| `notes/research/analytic-model/adr48/mutants-a5b.json` | BASE-PROPS | not-clean(0g,47e) | 9661 | 59 |
| `notes/research/hyp-even-part/mutants.json` | BASE | not-clean(0g,20e) | 4519 | 9 |
| `notes/research/hyp-even-part/mutants.json` | BASE-PROPS | not-clean(0g,20e) | 4534 | 10 |
