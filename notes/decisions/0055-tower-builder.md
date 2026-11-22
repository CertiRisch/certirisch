# ADR 0055: the complete Lean tower builder

**Status: draft v1 (2026-11-22), for the lead's review brief; nothing signed off.** v0.1 (prose,
the measurements R-T1–R-T3, the decisions) was answered by the lead (below); v1 adds the Lean draft
(`~/scratch/adr55/Draft.lean`, Appendix A: definitions, statements with `sorry`), its tests
(Appendix B) and the full pre-sign-off checklist (`--strict-listings`).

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

## Changes in v1 (the Lean draft; the lead's decisions on v0.1)

- **D1 (a):** a new certificate `RepCertC` and checker `repOfC` beside ADR 0018's; `repOfK`,
  `repOfS` and their statements are untouched (the draft imports them and changes nothing).
- **D2 (a):** the constant symbols are the three extra variables of `FQ (k + 3)`; a **ledger** of
  exp facts `E(a) = b` (witnesses) is what lets the checker evaluate the constants a rewrite drops.
  The symbols must cancel from the tower and the top value, checked by a **descent** witness over
  `FQ k` (lifts compared exactly). The **specialization theorem** is TB-S2; how it meets the lead's
  two clauses is below ("How D2 is met"). The δ-test is not used anywhere in the draft.
- **D3 (a):** completeness is TB-S8, with its own stop trigger (5).
- **D4:** `rootOverLog` is a typed refusal whose meaning is "outside the transcendental class"
  (`InTransClass`, TB-D8), TB-S6.
- **`FQ(k+3)`:** `cfFQ k` fixes `J = 3`; a fourth constant is the refusal `tooMany`.
- **v0.1's B1 table changed in three places,** found while writing the checker:
  - a log pair (`.rw N k` on a log) is exact, but its *shifted* generators are not: the shift
    enters the rewrite's constant (`rwL`'s `λ = (Σ mᵢaᵢ − Σ kⱼhⱼ)/N`), as it does `rwE`'s and
    `genE`'s (C14, C15 test both directions);
  - the defects of v0.1 (`δₚ`, `μₚ`, one per node) became **generator shifts** (`genL h`) plus the
    ledger: a node's value is exact *given* the shifts and the ledger's facts, so the checker
    decides every identity in `LvlK K' n` (no localized ring, no formal `μ`);
  - absorption is checked by the **descent**: the top value lies over `FQ k`, and so does the
    tower's derivation (its `w`s); so S2's run and its answer are over `FQ k`. (The draft first
    compared the steps' data; the reach run found 55 of the first 412 entries absorbed by R-T but
    not by that test, all with a symbol left in an exp step's argument and not in its derivative,
    e.g. `S-E-3.1.4-709`, `x⁵(d + e·xʳ)(a + b·log(c·xⁿ))`. Comparing derivations descends them:
    test C16.)

## The design (v1: the Lean draft, Appendix A)

### TB-D1. Lifts

`FQL.liftFn j : FQ k → FQ (k + j)` keeps each sparse polynomial and reads it with more variables
(the quotient is respected because `relB`, the cross-multiplication test, is computed on the sparse
polynomials alone: `liftPair_resp`, proved). `Frac.mapF`, `LvlK.mapF`, `TowerK.mapF` map
coefficients through the levels (`Σ φ(cᵢ)Xⁱ`, then numerator over denominator in `Frac K'`). All
are plain computable functions; their ring-hom properties are TB-S0a and TB-S0b (statements),
used only in proofs. (v1 first defined them as `RingHom`s with the proof fields `sorry`; `#guard`
refuses to evaluate anything that depends on `sorry`, so the computable layer is sorry-free.)

### TB-D2. The ledger

A symbol `σᵢ` (`i < 3`) stands for a constant of the structure. An entry records one exp fact:

| entry | `a` | `b` | the symbol stands for |
|---|---|---|---|
| `logK i c b` | `c·σᵢ` | `b` | `Lg b / c` (`E(c·σᵢ) = b`) |
| `expK i a` | `a` | `σᵢ` | `E(a)`, a new constant `e^a` |

`combA m = Σ mᵢaᵢ`, `combB m = Π bᵢ^{mᵢ}`: an integer combination and its exponential.
`ledgerOK`: entry `i` is about `σᵢ`, `c ≠ 0`, `b ≠ 0`, at most `J` entries (so each symbol's value
is determined by its entry: `LedgerValues`).

### TB-D3, TB-D4. The certificate and the checker

`RepCertC = (visit : List (ℕ × AnnC), ledger, descent?)`. `visitC` per node (every value computed
from `e` and the witnesses; identities decided in `LvlK K' n`):

| annotation | node | checked | value |
|---|---|---|---|
| `.plain` | `x`, `cst`, `+`, `·`, `−`, `⁻¹`, `zpow` | as `repOfK` (`1/0`, `0^{−k}` refused) | as `repOfK` |
| `.genL h` | `log v` | `v ≠ 0` | new step `log v`; value `t − h` (the generator is the log shifted by `h`) |
| `.genE d c q m` | `exp v` | `d ≥ 1`; `q − Σcⱼhⱼ = Σmᵢaᵢ` | new step `exp((v − q + Σcⱼθⱼ)/d)`; value `tᵈ·Πρⱼ^{−cⱼ}·Πbᵢ^{mᵢ}` |
| `.rwE k m` | `exp v` | `v = Σkⱼθⱼ + q` (`q` computed, `constOfK`); `q + Σkⱼhⱼ = Σmᵢaᵢ` | `Πρⱼ^{kⱼ}·Πbᵢ^{mᵢ}` |
| `.rwL N k m` | `log v` | `v ≠ 0`, `N ≥ 1`, `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}` | `Σ(kⱼ/N)θⱼ + (Σmᵢaᵢ − Σkⱼhⱼ)/N` |

Why each value is the subterm's value in a structure (TB-S1's plan): with `ρ(t) = Lg u + h` for a
shifted log generator and `ρ(G) = E(ρ(arg))` for an exp generator, `E(ρθⱼ) = ρⱼ·E(hⱼ)` (log
steps) or `ρⱼ` (exp steps); every identity above is `E` of both sides, using `E_add`, `Lg_E`, `E`
injective on `A`, and the ledger's facts. A rescaled generator `exp(arg/d)` needs `arg/d ∈ A`, and
a shift `h ∈ A`: the meaning's hypothesis `QDiv` (`A` contains the constants and is divisible), true
in ADR 0037/0040's germ models.

`repOfC ι J σ e c`: the walk; every subterm visited; then either **no descent**, and the tower over
`K'` must be regular (`regularS`), or **a descent** `(n, T₀, top₀)` over `K₀`, and the checker
requires `towEq (TowerK.mapF ι T₀) T`, `LvlK.mapF ι top₀ = top`, and `T₀` regular. `towEq` compares
the steps' kinds and their `wⱼ` (`u′/u`, `b′`), i.e. the derivation, not the steps' data: an exp
step's argument may keep a symbol that its derivative loses (`exp(r·t − r·σ/n)` descends to
`exp(r·t)`), and a generator is realized only up to a constant anyway.

### TB-D5. The builder

`buildC cf e₀` (computable; untrusted where it searches, but it re-checks its result with
`repOfC` and its refusals carry meanings):

- **Pass 1**, in post-order, with restarts for rescaling and rebasing (at most 12; the measured
  maximum was 1): `spanQS` on `D v` (exp) or `D v / v` (log); a fractional coefficient on an exp
  generator rescales it; on a log generator, an exp generator in the relation is **rebased**
  (`cₗ` solving `rₑcₗ ≡ rₗ (mod 1)`), else `rootOverLog`; a constant the ledger cannot express gets
  a new entry (`expK` for `e^q`, `logK i 1 κ` for `log κ`), at most 3, else `tooMany`.
- **Pass 2**, if pass 1 met log constants: the same with the log generators **shifted** to absorb
  them (the prototype's choice, `shiftsOf`: a log generator in the relation, or one whose
  `K`-multiple is an exp generator's argument; `h = σᵢ/(N·rⱼ[·m])`), pass 1's ledger kept.
- **The mirror:** each pass also runs the checker's walk over `K₀` with the same annotations and the
  symbols read as `0` (the witnesses `h`, `q` erased). Its tower and top value are the descent
  candidate, kept only if their lifts equal the main walk's (else no descent). It also supplies the
  constant `q` a `genE` drops: the main value minus the mirror's lifted value, when constant. (A map
  `FQ (k+3) → FQ k` that erases the symbols does not exist on the quotient: `n/d` and `n·g/(d·g)`
  erase differently when `g` vanishes; the mirror avoids it.)
- Pass 2's certificate when it has a descent, else pass 1's; then `repOfC` (an error is `internal`).

### TB-D6. The run

`integrateC R e₀`: ADR 0044's `integrateP buildS e₀` first (**`viaP`**, conservativity, TB-S4);
on its refusal, `buildC`; a checked certificate gives **`ranAbs`** (a descent and a log tower over
`FQ k`: `rischK₀` over `FQ k`), **`ranGen`** (no descent, a log tower over `FQ (k+3)`: `rischK₀`
over `FQ (k+3)`, the symbols generic: decision 1 (b)), or **`toS2b`** (an exp step: ADR 0051's;
claims nothing yet); or the builder's typed refusal.

### TB-D7. The meaning and its hypotheses

`ResultC.Holds` is ADR 0044's (`integral`: an elementary integral; `notElementary`: none, with any
constants; `invalidTower`: the tower is irregular), read at `κ : FQ k →+* C`. `ResultC.Hyp` states,
per kind, **where** it holds (the lead's "or the statement says where"):

- `ranAbs`: `QDiv`; `LedgerDefined` (the ledger's data lie in `FQ k`, and each `logK` entry's `b`
  is in `P`: its log is defined); the symbols' values `s` the ledger determines (`LedgerValues`);
  `SpecDefined` (a subring of `FQ (k+3)` with a ring hom to `C` reading `FQ k` by `κ` and `σ` as
  `s`, containing every coefficient of the walk's values and the shifts).
- `ranGen`: `QDiv` and a reading `κ' : FQ (k+3) →+* C` extending `κ` and consistent with the ledger
  (exists iff the symbols' values are algebraically independent over `κ(FQ k)`: generic).

### TB-D8. The class and the interface

- `ValidC e₀`: defined in some germ model `M r` (ADR 0037) with a `QDiv` structure (as ADR 0053's
  `TanValid`).
- `ChainTrans`, `InTransClass e₀`: in some such model, every exp or log subterm's value is in the
  field generated over `ℂ` by `X` and the earlier subterms' values, or transcendental over it.
- `RepWith cf e₀`: some certificate with this configuration passes `repOfC`.
- `RefuseC.Meaning`: `undefined` ↦ `¬ ValidC`; `rootOverLog` ↦ `¬ InTransClass`; `tooMany` ↦
  `¬ RepWith`; `internal` ↦ `False`.
- `TowerBuilder` (ADR 0052 decision 5): `build`, `checked`, `complete` (valid, in the class,
  representable with this configuration ⇒ built), `refused_meaning`; `towerBuilderFQ k` is the
  instance (TB-S9).

## The statements (Appendix A; each `sorry` in the draft)

| | statement | content |
|---|---|---|
| TB-S0a | `FQL.liftFn_hom` | the lift `FQ k → FQ (k+j)` is a ring hom |
| TB-S0b | `LvlK.mapF_hom` | along a ring hom, `LvlK.mapF` is a ring hom fixing `x` and mapping constants |
| TB-S1 | `repOfC_sound` | no descent: regular over `K'`, every subterm valued, and for every reading `κ'` consistent with the ledger, in every `QDiv` structure where `e` is defined, an embedding with every subterm's value |
| TB-S2 | `repOfC_specialize` | **the specialization theorem:** a descent: `T₀` regular, and at the actual values (no independence) an embedding of `T₀` sending `top₀` to `e₀`'s value, under `QDiv`, `LedgerDefined`, `LedgerValues`, `SpecDefined` |
| TB-S3 | `integrateC_sound` | the run's answers hold (both answers, each kind under its `Hyp`) |
| TB-S4 | `integrateC_viaP` | conservativity: where ADR 0044's run answers, the run answers the same |
| TB-S5 | `buildC_checked` | the builder's certificates pass the checker |
| TB-S6 | `buildC_refused_meaning` | each refusal means what it says (over `FQ k`) |
| TB-S7 | `absorbed_nonvacuous` | non-vacuity: a valid input with an absorbed certificate has a germ model where every `ranAbs` hypothesis holds |
| TB-S8 | `buildC_complete` | **completeness** (stop trigger 5): valid, in the class, representable with three symbols ⇒ built |
| TB-S9 | `towerBuilderFQ` | the interface instance (a `def` from TB-S5, TB-S6, TB-S8) |

## How D2 is met (for the review)

The lead's D2: a specialization theorem covering both answers, "integral (no denominator of the
antiderivative vanishes when the symbols are read as the actual constants, or the statement says
where) and notElementary (non-elementarity at generic symbols implies it at the actual values, via
invariance of elementarity under extension of constants, since the symbols cancel from the
integrand)".

- **The run on an absorbed input is over `FQ k`, not `FQ (k+3)`.** The descent puts the top value
  and the tower's derivation over `FQ k`, so S2's run (`rischK₀`) on `(T₀, top₀)` and its
  certificate have no symbol at all.
  - *integral:* the antiderivative's denominators contain no symbol, so none can vanish when the
    symbols are read as the actual constants. The statement still says where the
    *specialization of the walk* is defined (`SpecDefined`): the walk's interior values (the
    subterms below the top, e.g. `log x = t − σ/n`) carry the symbols, and TB-S2's proof reads them
    at the actual values to show that the embedding of `T₀` sends `top₀` to the integrand.
  - *notElementary:* TB-S2's embedding is a realization of `T₀` in the actual structure, so S2's
    `notElementary` (which holds in every realization) applies there directly. **No
    constant-extension argument is needed**, because nothing is run at generic symbols.
- **Where the lead's route was aimed.** The symbols can stay in the tower's step *data* while the
  top value is free of them (`exp(r·t − r·σ/n)`, from a shifted `log x` inside `xʳ`). The tower's
  derivation depends only on the steps' `w`s, which lose the symbol, so that tower is the base
  change of one over `FQ k`: the descent compares derivations (`towEq`) and covers it, with no
  generic run. A generic run read at the actual values would need more than invariance under
  constant extension: at generic symbols the realization of `exp(r·t − r·τ/n)` is not the
  integrand's `xʳ` (it is `xʳ·E(r(s − τ)/n)`), so the generic answer is about another function.
  **For the review:** whether this replaces the constant-extension route; the inputs the descent
  does not cover (the top value itself keeps a symbol) are `ranGen`, generic (decision 1 (b)).

## Decisions for the lead (v1)

1. **`QDiv` is a new hypothesis** of the meaning (ADR 0044's meaning has none of this kind): `A`
   must contain the constants and be divisible, for shifted and rescaled generators. True in the
   germ models; stated where it is used (`Hyp`).
2. **`LedgerDefined` asks each `log κ` entry's `κ` to be in `P`** (for `log(c·xⁿ)` this follows
   from `e` being defined, as `c·xⁿ ∈ P` and `xⁿ ∈ P`; the draft does not derive it in general).
3. **`tooMany`'s meaning is `¬ RepWith`**, defined through the checker: not "on the input alone"
   in ADR 0052 R1's strict sense (it names `repOfC`). The alternative is a semantic count of new
   constants (the transcendence degree of the constants the subterms generate over `κ(FQ k)`),
   much harder to state and to prove against.
4. **The builder's ledger search is bounded** (`solveA`/`solveB`: one entry, `|m| ≤ 6`). TB-S8 then
   needs a complete search (a lattice over the ledger), part of the completeness work.
5. **`ranAbs` has no example today.** Absorption needs an exp (the constants come from the power
   encoding), and an absorbed pure log tower does not occur: two logs that differ by a constant
   both appear, or no constant arises. Every absorbed input in the corpus goes to `toS2b`; S2b
   (ADR 0051) is `ranAbs`'s consumer. The path is stated and type-checked, not exercised.

## v0.1's design (superseded by v1's where they differ)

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

## v0.1's decisions for the lead (answered: see the lead's decisions above)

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

## Pre-sign-off checklist (CLAUDE.md), v1

### 1. Rule 9c table

| input | kind | how it is checked |
|---|---|---|
| `e₀ : ExprK (FQ k)` | problem | (the integrand) |
| `ι`, `J`, `σ` (`cfFQ k`) | the run's fixed configuration | `σ.length = J` (F8) |
| visit order, positions | witnesses | each position once, children before parents (`getE`), all visited (F15) |
| `genL h` | witness (a constant) | none needed: any shift is sound (the generator is realized as `Lg u + h`); a shift that does not absorb leaves the symbols in the top (F10) |
| `genE d c q m` | witnesses | `d ≥ 1` (F6); `q − Σcⱼhⱼ = Σmᵢaᵢ` (F6); the step and value computed |
| `rwE k m` | witnesses | `v − Σkⱼθⱼ` constant (computed, `constOfK`); `q + Σkⱼhⱼ = Σmᵢaᵢ` (F7) |
| `rwL N k m` | witnesses | `v ≠ 0` (F13), `N ≥ 1` (F7), `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}` (F1) |
| the ledger | witnesses (facts `E(a) = b`) | well formed (F5); its facts are the meaning's hypotheses (`LedgerConsistent`, `LedgerValues`): any ledger is sound given them, and `LedgerValues` *defines* the symbols' values from it |
| the descent `(T₀, top₀)` | witnesses | the lifted tower's kinds and `w`s, and the lifted top value, equal to the computed ones (F2, F3, F4, F4b), `T₀` regular (F9b) |

No sub-problem is cited: refusals are typed reasons; the builder's come from relations it computes
from `e₀` (`spanQS`, `constOfK`).

### 2. Degenerate settings (Appendix B)

| setting | row | result |
|---|---|---|
| characteristic `p`, zero derivation | — | not reachable: `FQ` has characteristic 0 (instance); the tower's derivation is fixed (`x′ = 1`) |
| the zero integrand; `x`; constants | D1, D2, D6 (`log 1`), D7 (`e⁰`) | built, height 0, a descent |
| `1/0`, `log 0`, `0⁻²`, `log(x − x)` | D3, D4, D5, D10 (builder); F11–F14 (checker) | `undefined`; the checker rejects each |
| a log of a parameter | D8 `log n` | a symbol, generic |
| repeated factors | C6 `log x² + log x` | a log pair, exact |
| zero or trivial witnesses | F6 (`d = 0`), F5 (`c = 0`, `b = 0`), F15 (a missing visit), shifts `0` (pass 1 of C1, honest) | rejected / accepted as appropriate |
| ledger vectors shorter than the ledger | C5 (the `exp` entry made after earlier visits) | accepted: missing entries are `0` |
| more symbols than `J` | D9 (four constants: `tooMany`), D9b (three: built), F5 (a four-entry ledger) | as stated |
| a statement more general than its uses | the checker accepts any certificate | F1–F15 |

### 3. Honest-input controls

Every rejecting exit has an honest input that passes it: F0 (C1's certificate with a descent, C2's
without), the C rows (each builder exit), H1–H2 (ADR 0044's answers untouched), D1–D8.

### 4. No unstated signatures

Every definition the meaning or a statement uses is in Appendix A; TB-S0a–TB-S9 state every
stage (the lifts, the checker with and without a descent, the run, conservativity, the builder's
checked output, its refusals, non-vacuity, completeness, the interface).

### 5. Path coverage

`integrateC`'s branches: `viaP` (H1 integral, H2 notElementary), `ranGen` (H3 `log n`: integral over
`FQ 3`), `toS2b` (H4 C1: an absorbed exp tower), `refused` (H4 C4 `rootOverLog`; D3 `undefined`, D9
`tooMany`), `unchecked` (unreachable by TB-S5), `ranAbs` (**no example**: decision 5 above). The
builder's exits: rescale (C3), rebase (C10, C12), `rootOverLog` (C4, C11), new `exp` and `log`
entries (C5, C2, C7, D8), absorption by both shift candidates (C1, C14; C9 in R-T), `tooMany` (D9).

### 6. Stand-ins

None: every test runs the builder and the checker. The builder's ledger search is bounded
(decision 4).

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| the descent's tower (its derivation) or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a coefficient's denominator vanishes | `repOfC_specialize`, `absorbed_nonvacuous` |
| a rescaled generator's argument `/d`, or a shift, is not in `A` | `repOfC_sound`, `repOfC_specialize` |
| the tower is irregular (over `FQ k` or `FQ (k+3)`) | `repOfC_sound`, `repOfC_specialize` |
| a subterm is left without a value | `repOfC_sound` |
| an answer is read at dependent symbol values | `integrateC_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class is refused, or `internal` happens | `buildC_complete`, `buildC_refused_meaning` |
| a refusal's reason is false (e.g. R-T run 1's false `algebraic`) | `buildC_refused_meaning` |
| no realization exists | `absorbed_nonvacuous` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |
| a `notElementary` answer at generic symbols read at the actual values | `repOfC_specialize`, `integrateC_sound` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table" --draft ~/scratch/adr55/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row the descent's tower (its derivation) or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a coefficient's denominator vanishes: repOfC_specialize, absorbed_nonvacuous
ok   row a rescaled generator's argument `/d`, or a shift, is not in `A`: repOfC_sound, repOfC_specialize
ok   row the tower is irregular (over `FQ k` or `FQ (k+3)`): repOfC_sound, repOfC_specialize
ok   row a subterm is left without a value: repOfC_sound
ok   row an answer is read at dependent symbol values: integrateC_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class is refused, or `internal` happens: buildC_complete, buildC_refused_meaning
ok   row a refusal's reason is false (e.g. R-T run 1's false `algebraic`): buildC_refused_meaning
ok   row no realization exists: absorbed_nonvacuous
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
ok   row a `notElementary` answer at generic symbols read at the actual values: repOfC_specialize, integrateC_sound
failure-site check passed (16 rows, draft /home/claude/scratch/adr55/Draft.lean)
exit 0
```

### 8. Mutation table (the shared harness, `--strict-listings`)

MUTATION_OUTPUT

### 9. Corpus reach through the Lean entry points

REACH_OUTPUT

### 10. Non-vacuity

TB-S7 (`absorbed_nonvacuous`) and the failure-site row "no realization exists". `ranGen`'s
hypotheses hold for readings `κ'` that send the symbols to values algebraically independent of
`κ(FQ k)` (generic, as ADR 0044's P-S9A); `ranAbs`'s need no independence.

### 11. Routing conservativity

`integrateC` runs ADR 0044's `integrateP buildS` first and returns its answer unchanged (TB-S4).
Guards: H1 (`log x`, integral through the producer `buildS`) and H2 (`1/log x`, notElementary).
Mutant M24 (ADR 0044's answers not tried first) is caught by them.

### 12. Negative controls are non-vacuous

| control | near an honest certificate |
|---|---|
| F1 | C1's certificate with one ledger value changed |
| F2 | C1's certificate with the descent's top value moved by 1 |
| F3, F4, F4b | honest certificates with another input's descent (same level for F3, F4b) |
| F5 | C2's certificate with a malformed ledger (one defect each) |
| F6, F7 | honest certificates with one annotation changed |
| F8 | C1's certificate with the wrong number of symbols |
| F9, F9b | an honest-shaped certificate whose only defect is the dependent second log |
| F10 | C1's certificate with the shift doubled |
| F11–F14 | the checker's undefined cases, as plain or generator annotations |
| F15 | an honest certificate minus its last visits |

### 13. Implementations of a level's questions

None here: the run calls `rischK₀` with ADR 0039's `dyn` parameters (`dyn_sound`), as ADR 0044.

### 14. Statement check in ci.yml

At build: `Test/Adr55Statements.lean` (TB-S0a–TB-S9 verbatim, the definitions pinned) with its
negative-control script, registered in `ci.yml` and `fullsuite.sh` (trust base: the lead's
sign-off before the gate, as ADR 0053's).
