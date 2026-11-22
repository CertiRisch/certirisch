# ADR 0055: the complete Lean tower builder

**Status: draft v0.1 (2026-11-22), for the lead's decisions; nothing signed off.** Prose, the
measurements R-T1–R-T3, the design, and the decisions it needs. The Lean draft (definitions with
sanity tests, statements with `sorry`, the pre-sign-off checklist) follows the decisions, as for
ADR 0051 v0.1.

Branch `adr55-tower-builder` (`~/scratch/wt-adr55`). Scoping: `~/scratch/tb-scope/SCOPE.md`.
Measurements: `~/scratch/tb-scope/rt/`. Reserved on `main` at `4921932f`.

## The lead's order and decisions, verbatim

The order (2026-11-21, ADR 0051's decision 3 and the architecture's §G.3): the tan-pullback stage
(ADR 0053, built and merged `3a0ffb57`), then a complete Lean tower builder (this ADR), then S2b
(ADR 0051).

The scoping brief (2026-11-22): "scope the next stage in the order, the complete Lean tower builder
(the Risch structure theorems deciding algebraic independence of exp/log terms; symbolic powers as
exp of log; the 1,929 producer failures from R2 as the test set). Scratch only: what exists
(decideS, the structure-theorem code), what's missing for totality with proved completeness, the
interface (decision 5), a calibrated estimate. Report; stop."

The decisions on the scoping (2026-11-22): "decision 1 is (c) then (b): choose generators up to
constants to absorb what can be absorbed; extend the parameters with log c and e^c as new generic
parameters for the rest (consistent with ADR 0044's generic-values meaning). Decision 2:
hyperexponential monomials recorded for later, not now. Before the ADR, measure with your
instrument: how many logConst entries (c) absorbs; how many expRoot entries build with a
lattice-based generator choice; how many then reach S2b. Report; stop."

After ADR 0053's gate (2026-11-22): "Report the tower-builder measurements when that run finishes
(no rush), then draft the tower builder's ADR from them."

## The lead's decisions on v0.1 (2026-11-22), verbatim

"Decisions on ADR 0055: D1 (a) a new RepCertC beside RepCertK, leaving repOfK, repOfS and their
signed-off statements untouched. D2 (a) formal constant symbols that must cancel in the top value,
with a proved specialization theorem covering both answers: integral (no denominator of the
antiderivative vanishes when the symbols are read as the actual constants, or the statement says
where) and notElementary (non-elementarity at generic symbols implies it at the actual values, via
invariance of elementarity under extension of constants, since the symbols cancel from the
integrand); the δ-test stays a measurement only. D3 (a) one ADR, completeness under its own stop
trigger. D4 refuse rootOverLog with a proved meaning (out of the transcendental class). Use
FQ(k+3) (no more than 3 new constants measured). Write the Lean draft and the full checklist
(--strict-listings); stop for my review brief."

## Summary

Measured through compiled Lean (an untrusted prototype builder in `speccorpus`, over
`FQ (k + 6)`, 180 s per entry, no lock) on the 1,929 parametric entries `buildS` fails on, the
design below builds **1,549** (80%), all with an exp step, so all go to S2b's queue (R-T3); 380 time
out; **none is refused**:

- **R-T1 (logConst, 1,745):** 1,186 need no `log κ` parameter (1,115 absorbed by choosing
  generators up to constants, checked by a δ-test whose control shows the constant reaches the
  top before absorption; 71 where it never reaches the top), 44 of them with an `e^q` parameter;
  156 need `log κ` as a new parameter (42 also `e^q`); 359 time out.
- **R-T2 (expRoot, 174):** 153 build with a lattice generator choice (115 need an exp generator
  **rebased** by a log generator, `xⁿ` from `x^{4n−1}`; 38 only a rescaling); 21 time out. The
  first run, without rebasing, refused 119 of them as "algebraic": 115 now build (the refusal
  was the prototype's defect), 4 time out (undecided).
- **expConst (10):** all build with an `e^q` parameter.
- **Constants met per built entry** (absorbed or not): at most 3, so `FQ (k + 3)` suffices: 153
  none, 1,203 one, 179 two, 14 three.

**Two findings shape the design.**

1. **The signed-off certificate language cannot express any of it.** ADR 0018's `RepCertK`
   (checked by `repOfK`, and over `ConstSpan` fields by ADR 0044's `repOfS`) has three
   annotations: `.gen` (the node's value *is* a new generator: `exp(v)` or `log(v)` exactly),
   `.rw 1 k` (an exact rewrite, `N = 1` only: `exp(v) = Πρⱼ^{kⱼ}` when `v = Σkⱼθⱼ`, and
   `log(v) = Σkⱼθⱼ` when `v = Πρⱼ^{kⱼ}`) and `.plain`. Every subterm's value is exact
   (`IsRepK`'s `hvals`). So there is no rescaled exp generator (`exp(a/d)`), no rebased one
   (`exp((a + Σcₗθₗ)/d)`), no log pair (`N > 1`), and no constant. Every one of the 1,929 needs at
   least one of these.
2. **Constants cannot be absorbed into exact subterm values.** `ExpLog`'s functional equations
   (`E_add`, `Lg_mul`) fix every constant: in `x^n · log(c·x^n)` (encoded
   `exp(n·log x) · log(c·exp(n·log x))`), `Lg(c·xⁿ) = Lg c + n·Lg x` when `c ∈ P`. A tower without
   `log c` exists (`K(x)(t, G)`, `t′ = 1/x`, `G′ = n·t′·G`, realized `t ↦ Lg(c·xⁿ)/n`,
   `G ↦ c·xⁿ`), but in it the subterm `log x` is `t − (Lg c)/n`, which is not in the tower. The
   constant cancels only in the integrand's value (`exp(n·log x) = G/c`). **Absorption therefore
   needs a representation that is exact at the top and exact up to constants below it.**
   `RealizationK` already allows this (it asks only for a differential embedding `ρ`, not
   `ρ(t) = Lg(·)`); `IsRepK` does not.

## Context: what exists

From the scoping (`~/scratch/tb-scope/SCOPE.md` §1, `file:line` on `origin/main` at the time):

- **The tower check is decided exactly over every `ConstSpan` field:** `checkTowerS_regular_iff`
  (`Risch/Const/CheckSpanK.lean`), `stepCheckS_spec`, and the structure theorems over `K`
  (`logDeriv_isDeriv_iffS`, `deriv_isLogDerivRadical_iffS`). Regular means no new constants
  beyond `K`; relation coefficients are in `ℚ`.
- **No builder has a completeness theorem.** ADR 0008's `build` (over `ℚ`) has totality and sound
  reports, and lists completeness as out of scope. `buildK` needs `ConstCoords` (algebraic `K`).
  `decideS`/`buildS` (`Risch/ParamFront/Run.lean`) is untrusted with no theorems; `integrateP`
  takes the producer as a parameter and re-checks its certificate (`repOfS_sound`), so soundness
  holds for any producer.
- **Tower steps are `log` and `exp` only** (`StepK`); an exp step is `θ′ = b′θ` with `b` in the
  level.
- **ADR 0018's reports** already name the cases (`ReportK`, `Risch/BuildK/Check.lean`):
  `logConst` (a new constant `log κ`), `expConst` (`e^q`), `expRoot` with kind `rootOverLog`
  (an `N`-th root of a log step's argument; "not a claim that the value is outside `ℚ(x)`") or
  **exp pair** ("a rescaled exp generator expresses it; deferred"), and `logRoot` (**log pair**,
  "deferred"). This ADR builds what those reports defer.
- **The interface model** is ADR 0052's decision 5 (every service a Lean interface with contract,
  correctness and completeness; consumers take the interface; implementations computable; checked
  accelerators behind it), with `CompleteOn` (ADR 0052, A-D6) and ADR 0053's `TanCompleteOn` as the
  target shape.

**The test set** (scoping §2, through Lean: `speccorpus paramwhy`, `decideS` with the reason it
gives up, all 1,929 finished): the parametric entries on which `buildS` fails.

| reason at the first failing subterm (`buildS` order) | entries |
|---|---:|
| `logConst` (a log of `κ·Πρᵏ`, `κ ≠ 1`: a new constant `log κ`) | 1,743 |
| `logConst` and `logRoot N = 2` | 2 |
| `expRoot N` (`N = 2…15`) | 174 |
| `expConst` | 7 |
| `expConst` and `expRoot` | 3 |
| **total** | **1,929** |

Every `logConst` entry has a symbolic power: the constant comes from the front end's encoding
`uᵐ = exp(m·log u)` (`log(c·xⁿ)` beside `xⁿ`; `(f·x)ᵐ` beside `xⁿ`). None has a log of an
`x`-free argument.

## Measurements R-T1–R-T3

**Instrument.** `speccorpus … paramproto` (scratch: `~/scratch/wt-tb/Scripts/SpecCorpus.lean`,
uncommitted; copies `~/scratch/tb-scope/rt/SpecCorpus.v1.lean`, `SpecCorpus.v2.lean`), compiled,
run by `~/scratch/tb-scope/rt/p2.py 180 10 paramproto` (180 s per entry, 10 at a time, `--no-lock`
correctness mode, nice 19, each compile and run under the 16 GB cap; peak RSS 91 MB). It is an
untrusted builder over `FQ (k + J)`, `J = 6` spare parameters for the new constants, using the
repository's `spanQS`, `constOfK`, `radProdK`, `combQK` and `TowerK`:

- exp nodes: the ℚ-span relation; integral → a rewrite (with an `e^q` parameter if `q ≠ 0`);
  a fractional exp coefficient → restart with that generator **rescaled** (`exp(a/d)`); a
  fractional log coefficient → restart with an exp generator **rebased**
  (`exp((a + Σcₗθₗ)/d)`, `cₗ` solving `rₑcₗ ≡ rₗ mod 1`), or refuse `algebraic` if no exp
  generator's denominator allows it;
- log nodes: the multiplicative relation `vᴺ = κ·Πρᵏ`; `κ ≠ 1` → a `log κ` parameter;
- absorption (R-T1): rerun with each log generator shifted by `s = p/(N·r·m)` (`p` the constant's
  parameter); **absorbed** when the top value and the tower's `w`s are equal under `p` and
  `p + 1` (the δ-test); the control `run1_depends` checks that without the shift they differ;
- **self-check** (added in run 2): every exp node's value `V` satisfies `D V = D B·V` and every
  log node's `D V·U = D U` in the tower (`B`, `U` the child's value).

**Controls** (`controls2.json`, `controls2.out`; all as expected): C1 `xⁿ·log(c·xⁿ)` absorbed;
C2 the same plus `log x` not absorbed; C3 `e^{2x}·eˣ` rescaled; C4 `log x·exp(½ log x)` algebraic;
C5 `eˣ·e^{x+1}` an `e^q` parameter, not absorbed; C6 `log x² + log x` a log pair; C7
`log x + log(−x)` (`κ = −1`) not absorbed; C8 a log tower; C9 two powers absorbed; C10
`x^{−5n−1}·(c + xⁿ)` rebased; C11 `x^{n+½}·xⁿ` algebraic; C12 `x^{2n+1}·xⁿ` rebased.
**Negative control of the self-check:** with the rebase's `Πρₗ^{−cₗ}` factor deleted, it fails
on C10 and C12 (and still passes C3, which is not rebased).

**Results, run 2** (`p_paramproto.jsonl`, `rt_v2_summary.txt`; all 1,929 finished, exit 0):

| first failing reason (`buildS`) | entries | built, no constant | log constant absorbed | log constant never reaches the top | `log κ` parameter | `e^q` parameter only | timeout |
|---|---:|---:|---:|---:|---:|---:|---:|
| `logConst` | 1,745 | — | 1,115 (44 also `e^q`) | 71 | 156 (42 also `e^q`) | — | 359 |
| `expRoot` | 174 | 153 (115 rebased, 38 rescaled) | — | — | — | — | 21 |
| `expConst` | 10 | — | — | — | — | 10 | — |
| **total** | **1,929** | **153** | **1,115** | **71** | **156** | **10** | **380** |

- **R-T1:** of the 1,745 `logConst` entries, **1,186 need no `log κ` parameter** (1,115 + 71),
  156 need it; 359 time out.
- **R-T2:** of the 174 `expRoot` entries, **153 build**; 21 time out.
- **R-T3:** **all 1,549 built entries have an exp step**, so all reach `integrateP`'s "an exp
  step (S2b)" exit; none answers today. 739 of them are elementary by Rubi.
- **Self-check:** passed on all 1,549.
- **Refusals:** none (`algebraic`: 0).
- **Timeouts:** 380 (106 Rubi-elementary), the cost of `FQ (k + 6)` arithmetic with 6 spare
  parameters when at most 3 are used; the builder sizes `j` to need.

**Run 1 against run 2.** Run 1 (`p_paramproto.v1.jsonl`, the same instrument without rebasing or
the self-check) built 1,423, refused 134 `algebraic`, and timed out on 372. Of the 134: 115 build
after rebasing (all `expRoot`), 5 build with parameters (`logConst`), 14 time out (4 `expRoot`,
10 `logConst`; undecided). The self-check costs time (≈ ×1.3–2.5 per
entry): 31 entries built in run 1 time out in run 2, and 37 the other way. Built in either run:
1,580.

**What the numbers do not show.** The prototype's absorption is the δ-test, not a proof (decision
D2); the counts are of entries whose top value the test finds free of the constant. Each built
entry is a candidate for S2b, not an answer.

## The design

### B1. The certificate language: `RepCertC` (generators up to constants)

A new certificate type beside `RepCertK` (decision D1), checked by a new `repOfC`. Per node:

| annotation | node | checked | value |
|---|---|---|---|
| `.plain` | `x`, `cst`, `+`, `·`, `−`, `⁻¹`, `zpow` | as `repOfK` | as `repOfK` |
| `.gen` | `log v` | `v ≠ 0` | `t` (new log step `log v`), exact |
| `.genE d c` | `exp v` | `d ≥ 1`; `c` on log steps only | new exp step with argument `(v + Σcₗθₗ)/d`; value `tᵈ·Πρₗ^{−cₗ}` (exact: `exp(v) = exp(arg)ᵈ·Π exp(θₗ)^{−cₗ}`) |
| `.rw 1 k` | `exp v` | `v = Σkⱼθⱼ` | `Πρⱼ^{kⱼ}`, exact (as `repOfK`; a fractional coefficient is a `.genE` restart, or `rootOverLog` on a log step) |
| `.rw N k` | `log v` | `vᴺ = Πρⱼ^{kⱼ}` | `Σ(kⱼ/N)θⱼ`, exact (a **log pair**: `v` and the `ρⱼ` lie in `P`, so `N·Lg v = Lg(vᴺ) = ΣkⱼLg ρⱼ` by `Lg_mul`) |
| `.rwc N k κ` | `log v` | `vᴺ = κ·Πρⱼ^{kⱼ}`, `κ ∈ K`, `κ ≠ 0` | `Σ(kⱼ/N)θⱼ` **+ a defect** `δₚ` (`κ` need not lie in `P`: `log(c·xⁿ)` is defined for `c < 0` at points where `xⁿ < 0`, `log c` is not) |
| `.rwc 1 k q` | `exp v` | `v = q + Σkⱼθⱼ`, `q ∈ K`, `q ≠ 0` | `Πρⱼ^{kⱼ}` **× a defect** `μₚ` (`μₚ` stands for `E(q)`; fractional coefficients as for `.rw`) |

`.genE` covers rescaling (`c = 0`) and rebasing (R-T2: `x^{4n−1}` beside `xⁿ` needs
`G = exp(((4n−1)·log x + log x)/4) = xⁿ`, then `x^{4n−1} = G⁴·x^{−1}`). It is exact.

**Defects.** `δₚ` (additive, a constant of `L`) and `μₚ` (multiplicative, a nonzero constant)
are formal symbols, one per `.rwc` node. The checker computes every value in
`LvlK K n [δ, μ^{±1}]` (a polynomial ring over the level, localized at the values the walk
inverts), with the relations the annotations state (`μₚᴺ = e^{q}` is *not* a relation: `e^q` is
new; `exp(N·δₚ) = κ` relates `δₚ` to `κ` but is not algebraic, so it is not used), and accepts
when:

- **absorbed:** the top value lies in `LvlK K n` (free of every `δ`, `μ`), or
- **new parameters (decision 1 (b)):** otherwise each remaining defect becomes a new parameter of
  `FQ (k + j)` (`δₚ ↦ log κ`, `μₚ ↦ e^q`, scaled), and the top is computed there.

Soundness (absorbed): in a structure where `e` is defined, `ρ` maps each generator to its
subterm's value plus (times) the constant the defect stands for, so `ρ` is a differential
embedding (`RealizationK` needs no more), and the evaluation `δₚ ↦ (the constant)` is a ring hom
on the localized ring (each inverted value maps to the inverted subterm's value, nonzero by
`Defined`). The top is free of the defects, so `ρ(top) = e.eval`. **No hypothesis on the
constants' values is needed:** an absorbed entry has ADR 0044's meaning unchanged.

Soundness (new parameters): the hom `FQ (k + j) → C` exists when the old parameters' values and
the new constants (`Lg κ`, `E q`) are algebraically independent; the meaning is ADR 0044's,
extended to them (as the lead decided, "consistent with ADR 0044's generic-values meaning").
Non-vacuity: for algebraically independent old values, all but countably many choices keep the new
constants independent (ADR 0053's TP-S7b argument, one analytic function per polynomial).

### B2. The builder: `buildC`

Computable, over `FQ k`, in dependency order (a node after its children; logs before the exps
whose arguments contain them where the lattice needs it):

- **exp side:** the ℚ-span check (`spanQS`) gives `D v = Σ rⱼwⱼ`. If `r` is integral: `.rw`
  (or `.rwc` with `q`). If some exp generator has a fractional coefficient: restart with that
  generator rescaled/rebased (`.genE d c`, `d = den rₑ`, `cₗ` solving `rₑcₗ ≡ rₗ (mod 1)`). If a log
  generator has a fractional coefficient that no exp generator's denominator absorbs: refuse
  `rootOverLog` (`algebraic`).
- **log side:** the multiplicative relation `vᴺ = κ·Πρᵏ` (structure theorem over `K`):
  `κ = 1`: `.rw N k`; else `.rwc N k κ`.
- **absorption:** after the walk, the top's defects are read off; the builder chooses the
  log generators' realization shifts (the prototype's `shiftsOf`), so that defects cancel where
  they can.
- **parameters:** the defects left in the top become new parameters (`FQ k → FQ (k + j)`,
  `j` as needed: R-T measured `j ≤ 3`).

### B3. The meaning and the refusal reasons

- **Representable** (on the input alone, ADR 0052's R1): `e`'s exp/log subterms generate, over `K`
  extended by the new constants they force, a regular exp/log tower, in some exp/log structure.
- **Refusals:** `undefined` (as ADR 0053's TP-S8b), `rootOverLog` (the value needs an `N`-th root
  of a log step's argument: algebraic over the tower; Cor. 9.3.1; the algebraic case), and nothing
  else under the completeness statement (`newConstant` does not exist under decision 1 (b)).

### B4. The interface (ADR 0052 decision 5)

```lean
structure TowerBuilder (K : Type) ... where
  build : ExprK K → Except BuildRefuse (RepCertC K)
  sound : ∀ e c, build e = .ok c → (repOfC e c).isOk     -- free: repOfC re-checks
  complete : ∀ e, Representable e → ∃ c, build e = .ok c
  refused_meaning : ∀ e why, build e = .error why → why.Meaning e
```

`integrateP` takes the interface; `buildS` and SymPy become accelerators behind it with checked
output. The S2b front end (ADR 0051) and the tan stage's later merge into `ExprK` take it too.

### B5. Completeness (the least calibrated part)

If `e` is representable, `buildC` returns a certificate `repOfC` accepts. The argument is an
exchange: the field generated by `e`'s exp/log values has a transcendence basis among them;
`stepCheckS_spec` and `checkTowerS_regular_iff` identify it step by step in the builder's order;
the lattice step (B2) realizes every other exp/log value as a monomial (with a defect); the
rebasing loop terminates (each restart multiplies a denominator into an exp generator; the
denominators divide the relation's, bounded by the input). Nothing like it exists in the
repository.

## Decisions for the lead

- **D1. A new certificate type, or the signed-off one amended.**
  - (a) **`RepCertC` beside `RepCertK`** (recommended): `repOfK`/`repOfS` and their signed-off
    statements stay as they are; `integrateP` tries `RepCertK` first (today's 2,517 builds are
    unchanged: conservativity by construction, checklist item 11's guard on a producer-answered
    entry).
  - (b) Amend ADR 0018's `RepCertK` and `IsRepK` (signed-off definitions; every statement over them
    re-checked).
- **D2. The absorption check.**
  - (a) **Formal defects** (B1; recommended): sound for every value of the constants; absorbed
    entries need no hypothesis beyond ADR 0044's.
  - (b) Every constant a new parameter first, absorbed ones dropped afterwards: needs the same
    specialization argument as (a), and until it is proved the absorbed entries carry the generic
    hypothesis on `log κ`.
  - (c) The prototype's δ-test (top value equal under `p` and `p + 1`): a measurement, not a
    proof; not proposed for the checker.
- **D3. Completeness in this ADR or after it.**
  - (a) One ADR, staged: B1–B4 (certificate, checker, builder, sound, reach) then B5 under its own
    stop trigger (recommended: the reach does not wait for B5, and B5 is the uncalibrated part).
  - (b) Two ADRs (0055 without completeness; a later one for B5).
- **D4. `rootOverLog` scope.** Refuse with an iff meaning (the algebraic case; recommended), or
  leave it as an unproved report.

## Estimate (raw lines, then calibrated)

From the scoping's table (§4), updated for the certificate extension:

| part | raw lines |
|---|---|
| scope, meaning, refusal reasons, interface, `CompleteOn` statement | 300–500 |
| B1: `RepCertC`, `repOfC`, soundness with defects (localized ring, specialization hom) | 900–1,700 |
| B2: exp lattice with rebasing (computable, proved where B5 needs it) | 600–1,200 |
| B2: log side (`κ`, `N`), new parameters `FQ k → FQ (k + j)`, transport | 900–1,700 |
| nesting order with invariants | 400–800 |
| **B5: completeness** (exchange argument) | 1,500–3,000 |
| tests, statement check with negative controls, reach (1,929 + regression on `buildS`'s 2,517) | 500–800 |
| **total raw** | **5,100–9,700** |

Calibrated (×1.5 for new proof territory, as the scoping argued): **≈ 7,700–14,500**. B5 is the
least calibrated; its range is the scoping's, unchanged.

## Stop triggers (proposed)

1. Lines past 15,000.
2. Any existing answer changes (rule 14): the regression run over `buildS`'s builds must answer
   exactly as before (D1 (a) makes this structural).
3. The defect soundness (B1) does not close in the localized ring as described: stop and report
   before falling back to D2 (b).
4. The built entry point's reach on the 1,929 falls short of R-T's by more than 10% (checklist
   item 9: the claim is re-measured through the built checker).
5. B5's exchange argument needs a structure theorem not in the repository.

## Pre-sign-off checklist

Not yet run: it runs on the Lean draft, after the decisions. The measurements above are through
compiled Lean (`speccorpus`), but through an untrusted prototype, not a signed-off checker; item 9
re-measures through `repOfC` at the build.
