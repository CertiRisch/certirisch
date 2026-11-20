# ADR 0019 amendment F: Super's complete certificate (ADR 0011 amendment A's pattern)

- **Status:** v3, **signed off by the lead 2026-11-20** (recorded verbatim in ADR 0028 amendment
  F), after the targeted independent review of v1 (`notes/reviews/2026-11-20-g0x-super.md`).
- **Companion:** ADR 0028 amendment F (G0X's complete certificate,
  `notes/decisions/0028-amendment-F-full-certificate.md`), drafted and to be built together on the
  same branch; both follow **ADR 0011 amendment A** (the Hyp family's even part, signed off and
  merged 2026-11-20, `7d5db22`), the pattern's owner. The lead's decisions, the changes from v1
  and the build plan are recorded there and apply here.
- **Branch:** `g0x-super-v2` (`~/scratch/wt-g0x-super-v2`), from `g0x-super-even` at `702db6d3`
  (v1, filed as ADR 0011 amendment B, which the review started on).
- **Form:** a library draft (`Risch/Super/Defs.lean`, `Risch/Super/EvenPart.lean`); `lake build
  Risch` is green.
- **Amends:** ADR 0019's E7′ (`SupResult.Holds`); H8′ (`rischSup_sound`) keeps its text. The run
  (`rischSup`) is unchanged.

## The lead's decisions (verbatim)

2026-11-20 (on the proposal): "Super as A" (ADR 0028 amendment F quotes the full decision).
2026-11-20 (on v1): "(2) rename HoldsOdd to HoldsPre for G0X and Super (they have no odd part);
(3) file as amendments to ADR 0028 (G0X) and Super's ADR, citing ADR 0011 amendment A as the
pattern."

## Changes from v1

`SupResult.HoldsOdd` → `HoldsPre`, `SupResult.holds_iff_holdsOdd` → `holds_iff_holdsPre`,
`rischSup_soundOdd` → `rischSup_soundPre` (`47442bf3`); refiled from ADR 0011 amendment B, with
Super's tests, statement check, script rows and mutants split out unchanged (`45125561`):
`Test/Adr19F.lean`, `Test/Adr19FStatements.lean`, `scripts/test_adr19F_statements.py`,
`notes/decisions/0019F-mutants.json`. IDs (D-S1, S-S1, …) are v1's.

## Changes in v3 (the review)

The review's M-1 (`hconst`) concerns G0X only: Super's S-S3 already held in every realization.
**L-1:** the certificate-change table below adds the two `Test/SupChecks.lean` runs with `a₀ ≠ 0`
(lines 137, 139), and the comment above them (line 136, "the rational part is not integrated
here"), false after this amendment, is corrected. **N-1:** `Test/Adr19F.lean`'s header names Rubi
1.1.2.2:1182, as its test does (fixed by the v2 split). The script name's case in
`Test/Adr19FStatements.lean` and `scripts/test_adr19F_statements.py` is corrected (ADR 0028
amendment F, "Changes in v3").

## Summary

- E7′'s `integral` clause read `srcVal = ev(a₀) + (Σ_k (h_k + b_k)·y^k)′`: the `y⁰` component
  `a₀ ∈ ℚ(x)` was left as an integrand. Amended (D-S2),
  `srcVal = SupFull.val R (SupFull.ofCert inp c) = (∫a₀)′ + (Σ_k (h_k + b_k)·y^k)′`, with `∫a₀`
  ADR 0011 amendment A's `baseInt a₀` read by `certVal C` along the realization's `ev`.
- **Signature change:** E7′ takes `[CharZero C]` (its realization already carries `C`), as
  `certVal` requires. Not `IsAlgClosed`.
- **The pre-amendment body is kept** as `SupResult.HoldsPre`, verbatim, and the amended meaning is
  proved equivalent to it in every realization (S-S3: the realization carries `x′ = 1` and the
  constancy of `C`). H8′'s text is unchanged; it is proved from the old proof
  (`rischSup_soundPre`) and S-S3, as ADR 0011 amendment A's H8/G3/M4.
- **Certificates that change:** none in the corpus (every corpus `integral` has `a[0] = 0`); in
  the tests, two runs of `Test/SupChecks.lean` besides this amendment's own (below).
  **No verdict changes** (the run is untouched).

## Definitions (for sign-off)

Pinned by `Test/Adr19FStatements.lean`.

| | definition | where | content |
|---|---|---|---|
| D-S1 | `SupFull`, `SupFull.val`, `SupFull.ofCert`, `SupResult.fullCert` | `Risch/Super/Defs.lean` | `SupFull inp = ⟨base : TowerIntegralCert Tower.base (a.getD 0 0), coeffs : List (ℕ × ℚ(x))⟩`; `val R f = certVal C R.ev f.base + (Σ c·y^k)′`; `ofCert inp c = ⟨baseInt (a.getD 0 0), ks.map (k, h_k + b_k)⟩`; `fullCert (.integral c _) = some (ofCert inp c)`, `none` otherwise |
| D-S2 | `SupResult.Holds` (E7′, amended) | `Risch/Super/Defs.lean` | gains `[CharZero C]`; `integral`: `hasGen = false ∧ srcVal = SupFull.val R (SupFull.ofCert inp c)`; other clauses verbatim |
| — | `SupResult.HoldsPre` | `Risch/Super/Defs.lean` | E7′ as signed off (ADR 0019), verbatim |

Rule 9c: the complete certificate is a function of the input and the answer (`baseInt a₀`
computed from the input's `a₀`; the coefficients from the checked witness `c`). No producer
supplies it.

## Statements (for sign-off)

| | statement | where | hypotheses beyond the section's |
|---|---|---|---|
| S-S1 | `SupFull.val_ofCert`: `val R (ofCert inp c) = ev a₀ + (antideriv c)′` | `Risch/Super/EvenPart.lean` | none (the realization carries `x′ = 1` and `const`) |
| S-S3 | `SupResult.holds_iff_holdsPre`: `r.Holds R ↔ r.HoldsPre R` | same | none |
| S-S7b | `SupResult.fullCert_val`: `r.Holds R → r.fullCert = some f → srcVal = val R f` | same | none |
| S-S7c | `SupResult.fullCert_isSome_iff` | same | none |
| H8′ | `rischSup_sound`: `(rischSup prod inp).Holds R` | `Risch/Super/Sound.lean` | unchanged text (its context already has `CharZero C`) |

H8′'s old proof remains as `rischSup_soundPre`.

## Signed-off text this touches

| signed off | what changes | checked by |
|---|---|---|
| ADR 0019 E7′ (`SupResult.Holds`) | type (`[CharZero C]`) and the `integral` clause | `Test/Adr19FStatements.lean` (body and type pins) |
| ADR 0019 H8′ (`rischSup_sound`) | none in text; the type follows E7′ | `Test/SupSignedOff.lean` (unchanged, compiles) |

New trust-base files: `Test/Adr19FStatements.lean` and `scripts/test_adr19F_statements.py`.

## Certificate changes, measured

Through `rischSup` with the computed certificates and `fullCert`, by `#guard`s in
`Test/Adr19F.lean` (the two `SupChecks` rows: `a₀ ≠ 0` measured by the review's instrumented copy, the base parts
checked by a scratch `#guard` probe on `baseInt`, with a wrong-value control rejected; their
tests check only the verdict, so no expectation changes):

| input | answer | `a₀` | complete certificate |
|---|---|---|---|
| Rubi 1.3.2:1691 (corpus) | `integral` | `0` | empty base; coefficients `[(1, 0), (2, 3/4)]` (the signed-off ones) |
| `x + Rubi 1691`, `1/x + Rubi 1691` (constructed) | `integral` | `x`, `1/x` | `x²/2`, `log x` |
| `D(y/x) + x` on `y³ = x² + 1` (constructed) | `integral` | `x` | `x²/2`; coefficients `[(1, 1/x), (2, 0)]` (`h₁ = 1/x`) |
| `Test/SupChecks.lean:137`, `x·x` on `y⁴ = 3x² + 2` | `integral` | `x²` | `x³/3` (`v ≠ 0`, no logs; the review's L-1) |
| `Test/SupChecks.lean:139`, `y⁴` on `y⁴ = 3x² + 2` | `integral` | `3x² + 2` | `x³ + 2x` (`v ≠ 0`, no logs; the review's L-1) |
| Rubi 1.1.2.2:1182 (corpus) | `notElementary 3` | — | none |
| Rubi 1691 without a certificate | refused | — | none |

## Pre-sign-off checklist (CLAUDE.md)

1. **Rule 9c.** As above; `baseInt` is ADR 0011 amendment A's (signed off).
2. **Degenerate settings.** Characteristic `p`: excluded by `[CharZero C]`. `C` not constant: the
   realization carries `const`, so S-S3 needs nothing. `a₀ = 0`: the empty certificate (Rubi 1691;
   `#guard`). Witness degeneracy: none new.
3. **Honest-input controls.** No new reject exit; `fullCert = none` exactly off `integral`
   (S-S7c), with `#guard`s on `notElementary` and refused answers.
4. **No unstated signatures.** Every definition and statement is in the library and pinned.
5. **Path coverage.** Unchanged run; the end-to-end test is Rubi 1691 through `rischSup` with its
   computed certificate.
6. **Stand-ins.** None.
7. **Failure-site table.**

| failure site | excluded by |
|---|---|
| `∫a₀` is not an antiderivative in the realization | `SupFull.val_ofCert` (from ADR 0011 amendment A's `certVal_baseInt`) |
| the amended meaning is weaker or stronger than the signed-off one | `SupResult.holds_iff_holdsPre` |
| an `integral` answer fails the amended meaning | `rischSup_sound` |
| a complete certificate's value is not the source | `SupResult.fullCert_val` |
| a complete certificate is given off `integral` | `SupResult.fullCert_isSome_iff` |
| no realization exists (item 10) | unchanged: Super's realizations are ADR 0019's (`SupRealization` unchanged); every answer meets the meaning (`rischSup_sound`) |
| a verdict changes (rule 14) | `rischSup_sound` (the run is main's, unchanged) |

   `check_failure_sites.py` output: see "Commands run".

8. **Mutation table.** Spec `notes/decisions/0019F-mutants.json` (library draft: the 2 modules
   `Risch/Super/Defs.lean`, `Risch/Super/EvenPart.lean`; tests `Test/Adr19F.lean` and
   `Test/Adr19FStatements.lean`; 4 proofs `sorry`'d, rule 12).
   `python3 scripts/mutate_common.py notes/decisions/0019F-mutants.json --root . --strict-listings`
   (`nice -n 19`): **exit 0**; BASE 3.8 s; 6 of 6 caught, nothing listed; proofs-on: BASE 3.4 s,
   3 of 3 caught (v3 re-run). Output: `notes/research/full-cert/mutation-run-0019F.txt`.

   | mutant | `#guard` failures | |
   |---|---|---|
   | S1 `ofCert` drops the base certificate | 3 | caught |
   | S2 `ofCert` drops `h_k` | 1 | caught |
   | S3 `ofCert` drops `b_k` | 3 | caught |
   | S4 `ofCert` no coefficients | 4 | caught |
   | S5 `fullCert` none on `integral` | 4 | caught |
   | S6 `fullCert` some off `integral` | 2 | caught |

   Proofs-on: Q5 E7′ leaves `a₀` as an integrand; Q6 E7′ drops the no-generator conjunct; Q7
   `SupFull.val` drops `certVal`: 3 of 3.

   **v1's first run had a survivor here, S2**: no Super test certificate had a Hermite part
   `h_k ≠ 0`. The constructed control `D(y/x) + x` (`h₁ = 1/x`; certificate from
   `scripts/sup_frontend.py`, accepted by `rischSup`'s checks) was added; the run above is with it.
9. **Corpus reach.** Measured through the Lean entry point (the table above).
10. **Non-vacuity.** As the failure-site row: unchanged.
11. **Routing conservativity.** No routing change.
12. **Negative controls are non-vacuous.** Each of `test_adr19F_statements.py`'s 10 controls fails
    at the line it perturbs (`~/scratch/g0x-super/gen/fail_sites2.py`, exit 0); the
    pre-amendment-body perturbation of E7′ is equal to the amended body in every realization
    (S-S3), so only the body pin catches it, which is what it tests.
13. **Implementations of a level's questions.** Not applicable.
14. **Statement check in `ci.yml`.** At build, with the `fullsuite.sh` step, in the same merge.

## Tests

- `Test/Adr19F.lean`: 13 `#guard`s (the table above). Narrow import (`Risch.Super.EvenPart`): 3 s.
- `Test/Adr19FStatements.lean`: 4 statement copies (`type_of%`, `#same_binders`), body pins of the
  amended E7′ (every clause), `HoldsPre`, `fullCert` per constructor, `SupFull.val`,
  `SupFull.ofCert`, and the types of E7′ and `HoldsPre`. 3 s.
- `scripts/test_adr19F_statements.py`: 2 positive, 10 negative controls, pass.
- `Test/SupChecks.lean`: line 136's comment corrected (L-1); compiles.
- Recompiled, unchanged: `Test/SupSignedOff.lean` (v1 also: `Test/SupChecks.lean`,
  `Test/SupPath.lean`, `Test/SupSwapModel.lean`).

## Commands run (2026-11-20, on `g0x-super-v2`, v3)

- `lake build Risch`: exit 0 (4814 jobs).
- `lake env lean` on `Test/Adr19F.lean`, `Test/Adr19FStatements.lean`, `Test/SupSignedOff.lean`,
  `Test/SupChecks.lean`:
  exit 0.
- `python3 scripts/test_adr19F_statements.py`: passed (2 positive, 10 negative controls).
- `python3 ~/scratch/g0x-super/gen/fail_sites2.py scripts/test_adr19F_statements.py`: 10 of 10 ok,
  exit 0.
- The mutation run above: exit 0.
- `python3 scripts/check_failure_sites.py notes/decisions/0019-amendment-F-full-certificate.md
  --section "Pre-sign-off checklist (CLAUDE.md)" --draft <concatenation of
  Risch/Super/EvenPart.lean, Risch/Super/Sound.lean>`: exit 0, "failure-site check passed (7 rows …)".
