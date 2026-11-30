# Producer provenance: hint-free or hint-assisted (audit, 2026-11-21)

Read-only audit asked for by the lead (2026-11-21). For every producer that feeds a route, the
audit asks one question. Does the producer compute its witnesses from the integrand alone, or does
it read an external answer: Rubi's antiderivative (the 4th field of a Rubi test line), SymPy's
`integrate`/`risch_integrate`/`manualintegrate`, or any stored answer? It then re-tallies every
corpus reach record, per route, into two counts:
- **found by our own algorithm**;
- **certified from an external answer**.

The audit is of origin/main at f6a7c1a7. It was done in four parts by read-only sub-agents, and
their tally scripts are committed beside this note. I then checked their key file:line
citations myself: the reads in `prod5b.py`/`rt_front.py`, `const_frontend.py`,
`trig_frontend.py`, `run_trig_corpus_bq.py`, `run_g0qrubialg.py`, `run_hypcorpus.py`,
`run_supcorpus.py`, `tor_producer.py`, `many_logs.py`, `g0q_frontend.store` and
`prodP.produce_row`. I also re-ran all four tally scripts against the checkout, and each output
was identical to the recorded one. No Lean was compiled and nothing was re-run except the tally
scripts, so every count below is a count of the **committed** records (see §5).

## Definitions

- **Hint-free**: every witness is computed from the integrand by repo code, or the answer is
  computed by Lean itself (`risch`, `integrateRational`, `integrateExpr`, `rischG0With`,
  `integrateP buildS`, …).
- **Hint-assisted**: some witness field comes from an external answer. The tables name each
  field and where it comes from.
- **Not hint use**: reading the Rubi *integrand* (that is the problem), and reading Rubi's or
  SymPy's answer only to label, compare, gate publication or trigger a stop. Examples are the
  `rubi`/`sympy`/`expected` columns, rule-14 DIFFERENCE reports and `sympy_crosscheck`.
  **Entry selection** by Rubi's answer is not hint use either, but it is listed separately in §4.
- **Counting rule** for the re-tally: an entry counts under the class of the producer path that
  supplied its witnesses.
  - The split is per entry where the record shows the path (routed tags, G0-F's factor path,
    route4's recorded files, GI5a/GI5b term counts); per producer otherwise.
  - Only definite answers count: `integral*`, `notElementary*`, and Lean `integrateK`/`integrateC`
    `integral`.
  - Refusals, timeouts and reports are listed but count as neither.

## 1. Summary

| | definite answers found by our own algorithm | definite answers certified from an external answer |
|---|---|---|
| transcendental core and its corpora (rational, explog, expr, spec, constcorpus) | all | 0 |
| genus-0 / hyperelliptic / superelliptic / G0X / G0-F / Jac / Tor and routes 2, 4, 5, trig, norm | all | 0 |
| **const (`integrateC`, ADR 0026)** | 0 | **9** (all 11 entries take `G` and `x₀` from Rubi) |
| **trig `integrateK` (ADR 0018 / 0021)** | 0 | **426** (trig 21, trig2 350, trig_bq 55) |
| **general curves, GI5b producer (`prod5b`, ADR 0043)** | 0 | **268** (gi5b 232, amendment B's 36) |
| general curves, stage P (`prodP`, ADR 0045) | 567 | 0 |
| parametric (`integrateP`, over QT k / FQ k) | 74 / 438 | 0 |

**The finding most relevant to the algebraic case:**
- Every general-curve answer **with a non-empty log part** comes from Rubi's antiderivative.
  That covers GI5a answers with log terms and every GI5b answer with root terms.
- Every hint-free general-curve answer has an empty log part. All 567 are
  `gc gi5a integral/0` or `gc gi5a notElementary/0`.
- So the repo has no hint-free producer for log parts on curves. The 34 Rubi-assisted
  `notElementary` answers depend on Rubi too: Lean subtracts the Rubi-derived log part before it
  decides that the remainder is not elementary.

## 2. Producers

| producer (with its runners) | class | external reads, and the fields they feed (file:line) |
|---|---|---|
| `scripts/const_frontend.py`, ADR 0026 | **hint-assisted, every entry** | Reads Rubi's line, `F = parse_mathematica(p[3])` (:192). The certificate is `"G": Gtree`, Rubi's antiderivative (:193–194). **`x₀` too**: `sample_point(ent["expr"], Gtree)` (:195) tests G. Only `e` comes from the integrand. `Scripts/ConstRun.lean` reads `G` and `x0` (:83, :92). |
| `scripts/trig_frontend.py` + `run_trig_corpus.py`, ADR 0018 | **hint-assisted** | `G0 = parse_mathematica(Gs)` with `Gs` = Rubi's answer (:531, :542–544). The certificate of `integrateK e G` is Rubi's antiderivative. Exception, R-log-354: G = −csc x by hand (:537), still not computed by us. |
| `scripts/run_trig_corpus2.py` | **hint-assisted** | `G = TF.from_sympy(...(F))`, with F Rubi's antiderivative (:69–71). |
| `scripts/run_trig_corpus_bq.py`, ADR 0021 | **hint-assisted: `G` and the field `d`** | `G` from F (:156–158). `d = field_of(fs, Fs)` scans the integrand **and Rubi's answer** for √ constants (:115–135), then `TF.set_field(d)` (:154). |
| `scripts/gc/prod5b.py` + `rt_front.py` + `rt_roots.py`, ADR 0043 (GI5b) | **hint-assisted, every produced entry** | `rubi_side` → `RT.produce(fname, line, RUBI)` (prod5b :70, :204). `read_entry` parses `F = parse_mathematica(p[3])` (rt_front :47–51). With no log terms in F the entry is refused: "no log terms in Rubi's answer" (prod5b :73–74). From F come: **(a)** every GI5a log term and every GI5b root term (`log_terms` rt_front :379–416, `pairs_of` rt_roots :42–77; GP's `rootterm` gives R, e, u, u′); **(b)** the remainder `g1`, passed as `g_vec` to the second stage-P certificate (prod5b :230, :238–241); **(c)** `extra_primes` from the denominators of the Rubi-derived u, u⁻¹, g1, used in **both** certificates (:229–237); **(d)** `inf_pad` (:239–241); **(e)** part of the front end's radical frame (`rF = xrads(F)`, rt_front :84, :88). From the integrand: the curve and basis (stage P's; `find_map` maps the front end's curve onto it, :138–153). Lean's `run6b` recomputes the remainder itself from the given terms (`P5bHelpers.lean:24`). In the records, `extra_fibres` is empty and `Dinf == Dinf_rem` in all 290 produced rows, so (c) and (d) did not change the base certificate's support in practice. |
| `scripts/gc/prodP.py` (stage P), ADR 0045 | **hint-free** | Reads the integrand's text and Lean's `toXY` of it, and checks that the two agree (:1037–1045). Eisenstein witness, basis and certificate come from the curve (:735–782). It supplies no log terms (`PHelpers.lean:202`: `only5 ⟨cf, mkRW C cf, [], default⟩`). `rubi` is read only by `agree()` (:1113–1118). The `extra_primes`/`g_vec`/`inf_pad` hooks are used only by prod5b. |
| `scripts/gc/maxcert.py`, `rr.py`, `places.py`, `zcert.py`, `emit.py` | hint-free libraries | Pure functions of the curve or polynomial passed in. |
| `scripts/gc/prod.py`, `prod32.py`, `curves.py` | not corpus producers | Hand-made curve fixtures; no integrand and no answer is read. |
| `scripts/run_paramcorpus.py` → `integrateP buildS e` | **hint-free** | Lean reads only `e` and `k` (`Scripts/SpecCorpus.lean:524–533`), and `buildS` is a function of `e`. Rubi's answer (:88, :177) feeds only the `rubi_elementary` label, the rule-14 stop and the agree column (:178, :221–222, :256). |
| `scripts/hyp_frontend.py`, `hyp_log_producer.py`, `hyp_k_producer.py`, `run_hypcorpus.py` | **hint-free** | Bézout, Hermite, residues, the Pell path, places over K: all computed from the translated integrand (hyp_frontend :134–155, :259–277; hyp_log_producer :122–272; hyp_k_producer :77, :316–383). Rubi's F feeds only `rubi_kind` and rule 14 (run_hypcorpus :201, :307–308, :336). |
| `scripts/sup_frontend.py`, `run_supcorpus.py` | **hint-free** | Input is `S.translate(f)` (:91). F is a label and feeds the rule-14 check only (:73, :110–111, :128–130). |
| `scripts/sq_frontend.py`, `run_sqcorpus.py` | **hint-free** | Input is `Q.translate(f)` (:49). F is a label only (:24, :68, :76–77). |
| `scripts/jac_producer.py` | **hint-free** | 4 synthetic integrands (:39–46). The third tuple field is the guard's expected string, recorded from Lean, and is never an input. |
| `scripts/tor_producer.py` | **hint-free** | Residues, and its own prime search `find_prime` (:180–205). Rubi's F feeds only the `rubi` label and rule 14 (:318–334). The 8 entries are hard-coded. |
| `scripts/run_g0x_corpus.py` | **hint-free** (no Python producer) | `runG0X p.expr` computes everything in Lean. `EXPECTED` (Rubi's answer kinds, ADR 0028 §7) is a stop trigger only (:41–43, :101–114). |
| `scripts/g0f_producer.py`, `g0f_produce_one.py`, `run_g0fcorpus.py`, ADR 0031 | **hint-free** | Paths A, D and E work from the integrand (:309–355, :426–434). Path E uses the stored `phis` from `g0f_entries.json`. No repo script writes them: they come from the spike front end (`~/scratch/spike-gc-integrate/corpus/runfront.py`, integrand only). `phis_check_A.py` recomputes them: 71/71 equal, and the control φ+1 is flagged. That check depends on unversioned ~/scratch files (§5). |
| `scripts/g0k_frontend.py`, `run_g0krubialg.py` | **hint-free** | Candidate fields come from the radicand and the integrand's rational poles (:292–309, :375–435). The certificate comes from its own `integrate_over` (:219–244). Rubi's answer is a gate only: `run_g0krubialg.py` stops if `rubi != "integral"` (:71–72). |
| `scripts/g0q_frontend.py`, `g0q_sub_frontend.py` and their runners | **hint-free** (translators; Lean's `risch` answers) | The conic point and θ₀ come from the integrand (:297–368; sub :82–97). **`stored_args`/`stored_f` in `g0q_results.json` are not stored answers.** They are the integrand's exp/log arguments and the integrand itself, rewritten under x→X(t), y→Y(t) (`store`, :491–503). No script reads them back. `EXPECTED` and `--rubi` are gate and comparison only. |
| `scripts/route_producers.py` and `run_route_corpus.py`, `run_route4_corpus.py`, `run_route5_corpus.py`, `run_trig_route_corpus.py`, `run_norm_route_corpus.py` | **hint-free** | The problem is Lean's `toXY`/`toXYk`/`normXY`/`toG0F` of the expression ("The source is not re-derived from SymPy", route_producers :3–7). Witnesses come from the hint-free producers above. Earlier answers, `expected` and Rubi's kind are used only by the flip/loss classifiers. |
| `scripts/run_trig26.py` | **hint-free witnesses** | `routeTrig3` runs with empty producers on `eK`, built from f only (:119–120). Selection uses Rubi's answer (§4). |
| `scripts/make_corpus.py`, `run_corpus.py`, `many_logs.py`, `sympy_crosscheck.py` | **hint-free** | `producer_status` refers to the compiled Lean `integrateRational`. `many_logs.py` has a hint-assisted fallback, a hand `closed_form(n)` used when the producer does not answer `integral` (:50–53, :105–111). It was unused in the committed `many_logs.csv` (4/4 `certificate=producer`). `sympy_crosscheck` is comparison only. |
| `scripts/make_expcorpus.py`, `run_expcorpus.py`, `run_expr_corpus.py`, `run_speccorpus.py`, `run_constcorpus.py` | **hint-free** | Towers come from SymPy's `DifferentialExtension` on the integrand (no antiderivative is computed), or from Lean's builder (`integrateExpr`). Rubi's and SymPy's answers feed only `expected`, `strength` and the `sympy` column. Exceptions: 4 hand-written towers and 2 hand `EXPR_HAND` expressions, chosen by a human rather than computed (§5). |

## 3. Re-tally of the corpus records, per route

"Own" means found by our own algorithm; "ext" means certified from an external answer. Each
count is checked against the matching `tally_*.out` beside this note.

### Transcendental core

| record | route | own | ext | no answer |
|---|---|---|---|---|
| `results.json` (50) | `integrateRational` | 29 integral, 21 needsAlgebraicExtension | 0 | 0 |
| `many_logs.csv` (4) | `integrateRational` | 4 | 0 | 0 |
| `explog_results.json` (173) | `risch` | 122 integral, 50 notElementary (4 of these on hand towers) | 0 | 1 timeout |
| `explog_expr_results.json` (297) | `integrateExpr` | 120 integral, 50 notElementary (2 on `EXPR_HAND` expressions) | 0 | 2 report, 1 timeout; excluded 87 report, 37 no expr |
| `speccorpus_results.json` (173) | `risch` = spec | 172 (P10 40/17, P11a 80/29, P11b 2/4) | 0 | 1 timeout |
| `constcorpus_results.json` (57) | `risch`, `k0` (P10) | 40 integral, 17 notElementary (`k0` identical) | 0 | 0 |

### Genus 0, hyperelliptic, superelliptic, special curves

| record | route | own | ext | no answer |
|---|---|---|---|---|
| `g0q_results.json` (124) | `rischG0With` | 22 integral, 2 notElementary | 0 | 100 refused |
| `g0qsub_results.json` (124) | `rischSubWith` | 25 integral | 0 | 99 refused |
| `g0q_rubialg_results.json` (1272) | `rischG0With` | 1114 integral, **as `#guard`s in `Test/G0RubiAlg*.lean`** (see §5: the JSON `outcome` is Rubi's label) | 0 | 158 refused |
| `g0k_rubialg_results.json` (152) | `rischG0K` | 122 integral | 0 | 30 refused (no candidate field) |
| `hyp_results.json` (5309): stage 2a | Hyp | 73 integral, 410 notElementary | 0 | 4826 refused / no certificate |
| the same: stage 2b-1 | HypB | 74 integralLog, 2 notElementaryLog | 0 | 126 |
| the same: stage 2b-2 | HypK | 45 integralLogK | 0 | 81 (13 notElementary candidates without a certificate) |
| `sup_results.json` (215) | Sup | 15 integral, 65 notElementary | 0 | 135 refused |
| `sq_results.json` (1318) | Sq | 552 integral, 595 notElementary | 0 | 171 refused |
| `g0x_results.json` (260) | G0X | 10 integral, 6 notElementary | 0 | 244 refused |
| `g0f_results.json` (71) | G0-F | 68 integral (path A 27, D 13, E 28) | 0 | 3 (memory, timeout, refuses) |
| `Test/TorCorpus.lean` (8) | Tor | 8 notElementaryTor | 0 | 0 |
| `Test/JacCorpus.lean` (4) | Jac | 3 notElementaryJac | 0 | 1 refused (a control) |

### Routes (the expression front door)

| record | route | own | ext | no answer |
|---|---|---|---|---|
| `route_results.json` (297) | routeExpr (ADR 0014) | 121 integral and 50 notElementary unrouted; routed: sub 28, g0 22 integral, g0 2 notElementary | 0 | 33 report, 37 no expr, 4 direct report |
| `route_hyp_results.json` (483) | routeExpr hyp | 73 integral, 410 notElementary | 0 | 0 |
| `route2_hypB_results.json` (76) | routeExpr2 hypB | 74 integralLog, 2 notElementaryLog | 0 | 0 |
| `route2_hypK_results.json` (45) | routeExpr2 hypK | 45 integralLogK | 0 | 0 |
| `route2_g0k_results.json` (122) | routeExpr2 g0k | 122 integral | 0 | 0 |
| `route2_sq_results.json` (1147) | routeExpr2 sq | 552 integral, 587 notElementary | 0 | 8 timeouts |
| `route2_conservativity.json` (539) | routeExpr2 base | 535 | 0 | 4 direct report |
| `route4_results.json` (260) | routeExpr4 (ADR 0028 R) | 181 integral, 58 notElementary | 0 | 21 none |
| `route5_results.json` (71) | routeExpr5 g0f (ADR 0031 R) | 51 integral | 0 | 18 over the limit, 2 reports |
| `route_trig_results.json` (107) | routeTrig (ADR 0022) | 5 integral | 0 | 99 direct report, 3 not run |
| `route_norm_results.json` (107) | routeNorm (ADR 0024) | 83 integral, 8 notElementary | 0 | 13 no verdict, 3 not run |
| `trig26_results.json` (26) | routeTrig3, empty producers | 26 integral | 0 | 0 |

### Certified from a given antiderivative

| record | route | own | ext | no answer |
|---|---|---|---|---|
| `CONST_RESULTS.md` + `const_compiled.json` (11) | `integrateC e G x₀` | 0 | **9 integral** | 1 refused, 1 undetermined |
| `trig_results.json` (21) | `integrateK e G` | 0 | **21 integral** | 0 |
| `trig2_results.json` (363) | `integrateK e G` | 0 | **350 integral** | 3 refused, 10 timeout |
| `trig_bq_results.json` (72) | `integrateK e G` over Q(√d) | 0 | **55 integral** | 17 timeout |

### General curves and the parametric route

| record | route | own | ext | no answer |
|---|---|---|---|---|
| `gc_route_results.json` (914; prodP) | routeExpr6 | **92 integral, 475 notElementary, all with an empty log part** (`gc gi5a …/0`) | 0 | 346 report rootOverLog, 1 timeout |
| `gi5b_results.json` (275; prod5b) | routeExpr6 | 0 | **198 integral** (GI5a with log terms 77, GI5b with root terms 121), **34 notElementary** (GI5a 2, GI5b 32) | 22 report, 21 refused (13 "no log terms in Rubi's answer", 8 front end) |
| `gi5b_amendB36_results.json` (36; prod5b) | routeExpr6 | 0 | **36 integral** (GI5b) | 0 |
| `param_results.json` (484) | `integrateP` over QT k | 32 integral, 42 notElementary | 0 | 410 timeout |
| `param_ff_results.json` (484) | `integrateP` over FQ k | 165 integral, 273 notElementary | 0 | 46 timeout |

- **How the general-curve rows combine** (`overlap_C.out`):
  - The 275 gi5b ids and the 36 ids of amendment B are disjoint. Both sets are drawn from the
    346 rows that `gc_route_results` reports as `rootOverLog`.
  - Over the 914 rows: 567 answers are hint-free (92 integral, 475 notElementary) and 268 are
    Rubi-assisted (234 integral, 34 notElementary). 79 rows have no answer.
  - These figures combine two runs: gi5b ran on the library as it stood before amendment B.
- In 56 of gi5b's 254 produced rows, Rubi's special-function terms were dropped
  (`meta.special`). The remainder keeps them.

## 4. Entries selected by an external answer (not witnesses)

Each of these runners decides which entries it counts using Rubi's answer, though no witness
comes from it:
- **trig.** `run_trig_corpus2.py` keeps only entries that `classify(fs, Fs)` calls "M2-I reach"
  (:85). `run_trig_corpus_bq.py` keeps "elementary, no certificate" (:143–145) and also takes its
  field from F. `run_trig26.py` keeps entries by `classify`, `field_of` and a surd check on F
  (:109–116).
- **Parse failures.** `run_hypcorpus.py` (:199–203; it also supplies Sq's entries) and
  `run_supcorpus.py` (:72–75) parse Rubi's answer in the same `try` as the integrand. An entry
  whose antiderivative does not parse is silently dropped. **Not counted** in this audit.
- **Publication gates.** The G0 runners write nothing unless every answer equals the expectation
  derived from Rubi or SymPy: `run_g0qcorpus.py:169–173`, `run_g0qsubcorpus.py:213–217`,
  `run_g0krubialg.py:99–105` and `run_g0qrubialg.py:127–131`. The committed records are
  therefore only runs that agreed.
- **Hand-chosen entries.** The Tor entry list (8 Rubi-special lines) and Jac's 4 synthetic inputs
  were chosen by hand.
- **`run_g0krubialg.py`.** Its input set is the G0-Q rows refused with "no rational point", and
  it stops on any row whose Rubi label is not `integral` (:64, :71–72).

## 5. Caveats

1. **`g0q_rubialg_results.json`'s `outcome` is Rubi's label.** Python copies it in at
   `run_g0qrubialg.py:120`; it is not read back from Lean. Lean's verdict exists only as the 1114
   `#guard tag (rischG0With …) == "integral"` lines in `Test/G0RubiAlg1–10.lean`. The same holds
   for g0k's 122 (`Test/G0KRubiAlg*.lean`) and route2 g0k's 122 (`Test/Route2G0k0*.lean`). These
   counts are ours only because those `#guard` files pass. They are in the `Test/*.lean` suite,
   but this audit compiled none of them.
2. **The records are as committed.** Nothing was re-run, so the audit does not show that the
   current code reproduces any record. The gc records were generated in ~/scratch before the code
   moved to `scripts/gc/` (the README says only import paths changed).
3. **Some provenance traces depend on unversioned files in ~/scratch.** G0-F's `phis` and the
   `sympy`/`residue_type` text of `gc_route_entries.json` (from
   `~/scratch/scope-gc-answers/reach/`) cannot be traced from the repo alone. `residue_type` may
   come from Rubi's answer, but no producer reads it. route4's 56 recorded producer files were not
   re-hashed.
4. **Human-chosen towers and expressions.** The explog corpus has 4 hand towers (H-exp-x-plus-logx,
   H-exp-x-plus-logx-ne, H-unknown-T4, H-unknown-T4b) and 2 `EXPR_HAND` expressions. They are
   not taken from an answer, but our code did not compute them from the integrand either. One
   `DifferentialExtension` tower varies between runs (R-exp-1162).
5. **The delegated producers were checked once.** They were audited in depth by one part and
   checked by grep from the routes' side.
6. **Soundness is not the question here.** The Lean checks are meant to hold for any witness
   (rule 9c), so a Rubi-assisted answer is as sound as a hint-free one. The audit is about
   provenance, i.e. what a completeness or reach claim may rest on.
7. **`run_supcorpus.py` labels Rubi's `0` ("no result") as `elementary`.** It does not call
   `rubi_no_result` (:110–111), whereas Hyp and Sq do. This affects a label only.

## Reproducing

From the repo root, run `python3 -I notes/research/producer-provenance/tally_A.py .` and the same
for `tally_B.py` and `tally_D.py`. For part C, run `tally_C.py corpus` and `overlap_C.py corpus`.
Each `.out` beside its script is the committed output. On 2026-11-21 all four re-runs matched it
byte for byte. `phis_check_A.py` also needs the spike files in ~/scratch.
