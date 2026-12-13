# ADR 0064: witness generators and non-free ledgers (the `notFree` ADR)

**Status:** scoping (docs only), for sign-off. No Lean in this pass. The lead's order (2026-12-11):
"After it [the 4.4–4.5 gate] lands, scope the notFree ADR (docs only, survey before estimating,
using what step 4 built) and stop for sign-off."

**Origin.**
- ADR 0051 v3's split: the relation route's completeness (`relDyn`'s body, iterated and composite
  relations) and S2b-W (`ranAbsW`/`ranGenW`, `zrDyn`) were left to a later ADR. C-S4 and C-S5 were
  proved in S2b-R so that `ranRel` is sound.
- ADR 0063 §11.4, option (A), the lead's decision (1) of 2026-12-11: this ADR takes ADR 0063's
  item 3 (the builder's completeness with witness generators off `sfIn`). It is renamed "witness
  generators and non-free ledgers". Its stages are:
  - N1: the relation route's completeness;
  - N2: the shared witness realization;
  - N3: S2b-W's answers on it;
  - N4: the builder's completeness with witness generators off `sfIn`.

## 1. What is refused today (measured on `main` after ADR 0063 step 4)

`runE (towerBuilderFQ 0) repCanon`, compiled from `adr63-step44` with `lake env lean`; probe
`~/scratch/adr63/step4/s44/ProbeNF.lean`.

| input | certificate | `sfIn` | `noWitB` | answer | true answer | stage |
|---|---|---|---|---|---|---|
| `C-TD_eS` = `√2·e^{x²}` | no descent, 2 entries, no witness | yes | yes | refused `notFree` | notElementary | N1 |
| `C-TD_eZ` = `(√2² − 2)·e^{x²}` | the same | yes | yes | refused `notFree` | integral (`= 0`) | N1 |
| `C-TD_e4` = `(∛4³ − 4)·e^{x²}`, `∛4 = e^{⅔ log 2}` | the same | yes | yes | refused `notFree` | integral (`= 0`) | N1 |
| `x + √2` | the same | yes | yes | refused `notFree` | integral | N1 |
| `√(log 2)·e^{x²}` (`β = σ₀`, a symbol) | 3 entries | yes | yes | refused `notFree` | notElementary (if the constants are independent) | N1 |
| `2^{1/4}·e^{x²}` (review N-2a: composite) | 2 entries | yes | yes | refused `notFree` | notElementary | N1, composite |
| `CE2` = `exp(½·log x²)` | witness, 2 entries | yes | no | refused `notFree` | integral (`±x`) | N2–N3 |
| `W6` = `exp(½·log((log x)²))` | witness, 2 entries | no | no | refused `notFree` | integral | N2–N4 |
| `W7` = `log x + W6` | witness, 2 entries | no | no | refused `notFree` | integral | N2–N4 |

**Corpus reach.**
- `sfIn` corpus (2,462 translated entries, ADR 0063 4.0): 3 entries refused `notFree`, the three
  `C-TD_e*` above. All reach N1 only.
- The 900 entries outside `sfIn` (ADR 0063's step-0 set): witness generators in pass 1 on none.
  `noWitB` is true on every measured entry in 4.0's run (903 of 911; 8 out of time) and in E3's run
  (905 of 914; 9 out of time). The step-4 builder refuses `"witness generator in pass 1"` on none.
- In the `sfIn` corpus, no witness certificate occurs among the 2,451 built (4.0).
- So N2–N4 reach **no corpus entry**. They answer constructed inputs (CE2, W6, W7) and close the
  signed refusal `runCert_hasW`.

## 2. Survey: what exists (before estimating)

**The relation route (ADR 0051 S2b-R, built and merged).**

| piece | file (lines) | what it gives |
|---|---|---|
| C-D9 `RelCert` (`j`, prime `p`, `ns`), `beta`, `check`; `freeOfVar`, `towerFreeOfVar`, `SubR` | `S2b/Rel.lean` (146) | the checked relation `σ_j^p = β` |
| C-S4 `relCert_sound` | `S2b/RelSound.lean` (177) | the check exponentiates to `σ_j^p = β` in any consistent structure |
| C-S5 `kummer_elem_iff` | `S2b/Kummer.lean` (216) | `f = Σ αⁱ fᵢ` has an elementary integral iff every `fᵢ` does (Galois descent, `isLiouville_of_finiteDimensional`) |
| `irrCheck` and its soundness | `S2b/Irr.lean` (169) | `β` is not a `p`-th power, from one rational point |
| the split check, `ranRel`'s soundness | `S2b/RelFree.lean`, `RelFreeC.lean`, `RanRel.lean`, `RanRelInt.lean`, `RanRelWalk.lean`, `RanRelParts.lean`, `ConstExt.lean` (283 + 271 + 368 + 292 + 167 + … + 136) | `ranRel` sound for any proposer (C-S7's branch) |
| `relRoute` in C-D3 `integrateE` | `S2b/IntegrateE.lean` | **one** relation step; a candidate is taken only if the remaining ledger (without `σ_j`) passes `freeE` (review N-2's check) |
| C-D13 `relDyn` | `S2b/CompleteOn.lean` | the placeholder `fun _ _ _ => []` (signed body: no candidates) |

**The witness side.**

| piece | file (lines) | what it gives |
|---|---|---|
| `Tgt`, `Tgt.ext`, `Tgt.exists_prim` | `TB/NL/Tgt.lean` (86) | a differential field over the germs with constants `ℂ`, closed under adjoining a primitive. Missing: an `ExpLog` structure on the extension (what `WitExt` needs), and the global choice of constants |
| `mem_of_logDeriv_prim` | `TB/NL/Prim.lean` (198) | brings `yᴺ` down past a transcendental primitive |
| `LogExt` | `TB/NL/LogExt.lean` (195) | a log of a germ with a zero or pole at `r`, with no new constants |
| C-D4 `WitExt` | `S2b/Meaning.lean` | the definition only: a differential extension `L' ⊇ L` with an `ExpLog` structure extending `S` |
| `runCert_hasW` (signed refusal), C-D15″ `zrDyn = zrNone` | `S2b/IntegrateE.lean`, `CompleteOn.lean` | witness certificates are refused; the zero-log rebuild proposes nothing |

**What step 4 built (ADR 0063 4.2–4.5) and where it applies.**

| piece | file (lines) | use here |
|---|---|---|
| S4-D1 `IndepRun`, S4-D1h `LedgerIndep`, S4-S0 `ledgerIndep_iff`, `indepRun_of_ledgerIndep`, `fvar_algIndep`, `indep_vals` | `TB/Interface.lean`, `TB/NL/IndepExt.lean` (217), `IndepConv.lean` (153) | **N1:** the relation route's `κ'` "without `σ_j`'s entry" is the relative form. ADR 0063 §11.4: one predicate, which step 4 fixed |
| S4-S5 `ledgerFree_of_indep`, `rel_zero`, the symbol order (`SymF`, `LedOK`, `OI`, `bpass_OI`), `GF`, `fvar_zpow_not_mem` | `TB/NL/FreeL.lean` (330), `Ord.lean` (237), `OrdStep.lean` (259), `OrdPass.lean` (138), `FreeFQ.lean` (125) | **N1:** "the remaining ledger is free" after one relation step is S4-S5's argument with `σ_j` removed. **N4:** the order invariant is proved for witness-free passes only (`bstep_OI` needs `hasW = false`), so it must be extended to `genW` steps |
| the realization invariant on ledger runs (`LReal`, `RX.visitL`, `bstep_go_rxL`, `walk_allL`, `loopA_ne_root_indep`, `loopA_no_repeat_indep`) | `TB/NL/RXL.lean` (255), `RXLStep.lean` (141), `WalkL.lean` (124), `CompleteL.lean` (219), `Ab.lean` (146) | **N4:** the walk with `κ'' = algebraMap ∘ κ'`, witness-free today. N4 adds the `genW` step with N2's realization |
| the generalized (Sat) (`rsG`, `SatIG`, `satIG_snoc`, `rsAxL0`, `rsAxLs`) | `TB/NL/SatG.lean`, `SatN.lean`, `SatL.lean` (156 + 137 + 85) | **N4:** splits at any level under any `ψ` |
| TB-D7′ `CertInAκ`, TB-S1′ `repOfC_sound_κ` (E3 (i)) | `TB/Interface.lean`, `TB/Sound1.lean` | **N3:** `ranGenW`'s hypothesis already reads through `κ'`; N3 needs `repOfC_sound_κ` with witness generators (in `L'`) |
| S4-S6's chain: `integrateE_genB`, `buildFQ_pass1`, `bpass_go_sh` | `S2b/HypIndep.lean` | **N3:** the non-vacuity of `ranGenW` goes the same way, once `zrDyn` has a body (`integrateE_genB` is stated for `zrNone`) |
| S4-D7's guard (`noWitB`), S4-D6's meaning | `TB/Builder.lean`, `TB/Interface.lean` | **N4** lifts the guard's last clause (`"witness generator in pass 1"`) |
| `exists_decPt` (C-S9c) | `TB/PointExists.lean` | **N1:** the pattern for proving that an irreducibility point exists (`Nat.find` over enumerated points) |

## 3. What each stage needs

**N1, the relation route's completeness** (on `S2bIn`; see decision 2 for a wider scope).
1. `relDyn`'s body: relations by `spanQS` on the ledger's exponents (an exp exponent that is a
   rational combination of the others), the prime `p`, `β`, the split by reduction modulo
   `σ_j^p − β` and the norm, and an irreducibility point. Untrusted and computable; every output is
   re-checked by the run (rule 9c).
2. Completeness: on every in-scope input whose builder certificate is non-free, a candidate exists
   and passes every check. That is:
   - the relation exists (`spanQS`'s completeness);
   - an irreducibility point exists (as C-S9c, `Nat.find`);
   - the split checks;
   - `towerFreeOfVar` holds;
   - the remaining ledger passes `freeE`.
3. **Composite exponents** (`2^{1/4}`, review N-2a): `RelCert` takes a prime `p`. Either a chain of
   prime steps, with a ledger entry for each intermediate radical (a builder change), or a
   prime-power `RelCert` with its own descent statement (C-S5 for `X^{p^e} − β`).
4. **Iterated relations** (`√2·√3`, review N-2b's `e6`): one step leaves a non-free ledger, so
   `relRoute` refuses. Iterating means `relRoute` recurses on the parts, which changes C-D3's body (a
   signed provenance body): decision 3.

**N2, the shared witness realization.** `WitExt`'s construction:
- `Tgt` extended to an `ExpLog` structure on the extension;
- the witness generators' constants, chosen globally over the pass;
- the second walk.

One construction serves both N3 and N4 (ADR 0063 §11.4).

**N3, S2b-W's answers.**
- Lift `runCert_hasW` (a signed refusal), so that `ranAbsW`/`ranGenW` are given.
- `zrDyn`'s body: the builder re-run with `σᵢ ↦ 0` on zero log entries (CE2).
- The transfers down: an answer in `L'` read in `L` (Liouville).
- Soundness: C-S7's `ranAbsW`/`ranGenW` branches, today vacuous.

**N4, the builder's completeness with witness generators off `sfIn`.**
- Extend the order invariant (`OI`), the realization (`LReal`, `RX`) and the no-repeat argument to
  `genW` steps, with N2's realization.
- Lift S4-D7's last clause.
- S4-S2's class loses `NoWitRun`; S4-D5 `S2bInW₂` widens accordingly.

## 4. Estimates (raw new lines, before the lead's ~2× composition factor)

| stage | basis | raw |
|---|---|---|
| N1, single prime step (`relDyn`'s body and its completeness on `S2bIn`) | ADR 0063 §11.10: the W spike's half less the descent already proved, 950–2,100. That figure predates two items: `relDyn`'s completeness (the candidate exists and passes) and the irreducibility point's existence (C-S9c's pattern). §11.10 counted them in the W spike's "relation extraction" and "decomposition" rows | 950–2,100 |
| N1, composite exponents | prime chain or prime-power certificate; my guess, unscoped | 300–900 |
| N1, iterated relations | `relRoute` recursion with its soundness and completeness by induction on the number of relations; my guess, unscoped | 400–1,000 |
| N2 + N3 | ADR 0051 v3.5, 1,300–3,200 (with `zrDyn`), less 200–400 reused from step 4 (`IndepExt`, `fvar_algIndep`, `CertInAκ`, S4-S6's chain) | 1,100–2,800 |
| N4 | ADR 0063 §11.10, 600–1,500. 4.3's invariants exclude `genW` explicitly (`bstep_OI`, `pass_OI`, `bstep_go_rxL` take `hasW = false`), so each needs a `genW` case. Raised | 900–2,200 |
| **total** | | **3,650–9,000** (N1 alone 1,650–4,000) |

With the ~2× composition factor (ADR 0036 §12.13), plan with the upper half.

## 5. Decisions for the lead

1. **Order and extent.**
   - **(a, recommended)** N1 first, then stop with a report. N1 holds the only corpus reach (3 `sfIn`
     entries) and the constructed constant radicals.
   - **(b)** N1–N4 as one programme. N2–N4 reach no corpus entry: no witness certificate among the
     2,451 `sfIn` certificates (4.0), and `noWitB` true on every measured entry of the 900 outside
     `sfIn`. Their value is closing `runCert_hasW` and S4-D7's last refusal; the corpus
     weight is in roadmap item 3 (`u^m`, 1,507 entries).
2. **N1's scope.**
   - **(a, recommended)** `S2bIn` (`sfIn`), as ADR 0051 planned.
   - **(b)** Also step 4's class (non-free ledgers off `sfIn`), with the relative independence
     hypothesis (independence of the symbols other than `σ_j`, ADR 0063 §11.4).

   No measured input needs (b): every non-free probe above is `sfIn`.
3. **Iterated relations** change C-D3's provenance body (`relRoute` recursing on its parts):
   - **(a)** in N1, with review N-2b's `e6` as the target;
   - **(b)** deferred; N1 then answers single-relation ledgers only, and `e6`-type inputs stay
     refused.
4. **Composite exponents:**
   - **(a)** prime chains (a builder change: intermediate radicals as ledger entries);
   - **(b)** a prime-power `RelCert` (a C-D9 change, and C-S5 for `X^{p^e} − β`);
   - **(c)** deferred.
5. **Number:** reserve the next free ADR number in `RESERVED.md` (rule 14b) before drafting.
6. **Triggers:** a checkpoint after N1's statements; a trigger at 4,000 raw for N1.

## 6. The lead's decisions (2026-12-11), verbatim

> ADR 0064 decisions: (1) N1 first, then stop with a report. (2) N1 on
> sfIn first; record extension to step 4's class as the intended next
> stage. (3)+(4) Design N1 for the whole radical-constants case at once:
> the constant field extended by all certified multiplicative relations
> among ledger constants (iterated relations and composite exponents
> together, Kummer theory over FQ), with the single prime step as a
> special case. Changes to integrateE's signed body are acceptable;
> bring them with N1's statement texts. (5) Checkpoint after N1's
> statements; trigger 4,000 raw lines for N1. Survey the machinery
> before estimating, as usual.

**Recorded (decision 2):** the intended next stage after N1 is the extension to ADR 0063 step 4's
class: non-free ledgers off `sfIn`, with towers that mention symbols and the relative independence
hypothesis.

## 7. N1: the statements checkpoint (2026-12-11; draft `0064-draft/N1Draft.lean`)

### 7.1 Survey additions (before estimating)

**Mathlib (`#check`ed by compiling the draft against `main` `3c1bb15d`'s library):**
- `X_pow_sub_C_irreducible_of_prime` and `X_pow_sub_C_irreducible_iff_of_prime`
  (`FieldTheory/KummerPolynomial.lean`);
- `X_pow_sub_C_irreducible_of_prime_pow_of_ne_two` and `X_pow_sub_C_irreducible_iff_of_odd`
  (`KummerExtension.lean`);
- `X_pow_mul_sub_C_irreducible`, the tower step;
- `norm_root_X_pow_sub_C`;
- cyclic Kummer theory: `autAdjoinRootXPowSubC`, `isCyclic_of_isSplittingField_X_pow_sub_C`.

**Missing from Mathlib:** a degree theorem for several radicals at once: Kneser's theorem, or
Mordell's 1953 theorem for real radicals. The project's C-S5 (`kummer_elem_iff`) is one prime step
over an arbitrary differential field, so towers go by induction.

**More probes** (current run; `~/scratch/adr63/step4/s44/ProbeNF2.lean`, `ProbeNF3.lean`). All are
`sfIn`, have no witness generator, and are refused `notFree`:

| input | ledger | what it shows |
|---|---|---|
| `√4·e^{x²}` | `[log 4, exp(½σ₀)]` | **degenerate:** the radicand `4` is a square in `F`; the builder does not saturate log bases |
| `e^{√2}·e^{x²}` | `[log 2, exp(½σ₀), exp(σ₁)]` | a free entry whose exponent is a dependent symbol: the reading must be `ψ` on `F[σ_D]`, not a field hom |
| `log(1+√2)·e^{x²}` | `[log 2, exp(½σ₀), log(1+σ₁)]` | a free log entry whose argument mentions a dependent symbol |
| `2^{1/3}·√2·e^{x²}` | `[log 2, exp(⅓σ₀), exp(½σ₀)]` | two generators on one base (degree 6) |
| `√2·√3·e^{x²}` | 4 entries | iterated (review N-2b) |
| `2^{1/6}·e^{x²}` | 2 entries | composite order 6 |
| `√(−2)·e^{x²}` | `[log(−2), exp(½σ₀)]` | not in class (`−2 ∉ (cS r).P`), so outside the scope |
| `e^{½(log 2 + log 3)}·e^{x²}` | 3 entries | one generator over two log entries |

### 7.2 The design

**One certificate for the whole case.**
- A ledger in symbol order is a tower. A dependent exp entry `θ = σ_j` has `n·a_j = Σ nᵢ aᵢ` over
  the free entries, so `θⁿ = w = Π bᵢ^{nᵢ}`.
- In Smith form, the radical constants are generated by cyclic generators `θ_g`, with
  `θ_g^{n_g} = w_g ∈ F`, where `F = ι(K₀)(free symbols)`.
- N1-D1/D2 `RadGen`/`RadCert`: the generators (entry `j`, order `n ≥ 2`, coefficients `ns`). The
  run checks each exponent identity exactly in `FQ (k + J)`, and computes each radicand from the
  integers (rule 9c).
- Covered as special cases: ADR 0051's single prime step (one generator of prime order), composite
  orders (one generator of order 4 or 6), iterated relations (several generators) and mixed ones
  (`2^{1/3}·√2`).
- N1-D3 `SplitCertR`: `f = Σ_e θ^e·f_e + Σ_g (θ_g^{n_g} − w_g)·h_g`, the parts free of the dependent
  symbols, checked by identity.
- N1-D5 `radRoute` replaces C-D3's `relRoute` (a change to the signed body; decision (3)+(4)): the
  first candidate whose certificate and split pass, whose tower is free of the dependent symbols, and
  whose free entries pass `freeE`. The parts are run by `rischK₀E`.

**The reading (N1-D6 `HypRad`, C-D4's `ranRel` clause amended).**
- `ψ : F[σ_D] →+* C` agrees with a field hom `κ'` on `F` and sends each dependent symbol to its
  radical. Every ledger entry is consistent through `ψ`. This is the shape `e^{√2}` and
  `log(1+√2)` need.
- **Decision N1-a:** the radical monomials are linearly independent over `κ'(F)` (the full degree),
  as a clause of the hypothesis.
- Soundness (N1-S3) then needs only per-step irreducibility from the degree count (N1-S2, by
  induction on C-S5). It holds in every structure, with no degree theorem.
- The degree theorem appears only in non-vacuity at real values: N1-S5, Mordell's theorem, where
  every radical constant is a positive real.
- Integral answers need no degree. That is C-S5's `⇐`.

**The statements** (all in the draft; `sorry` = to be built):

| | statement | what |
|---|---|---|
| N1-S1 | `radGen_sound` | C-S4 per generator: `θⁿ = w` under any consistent reading |
| N1-S2 | `kummer_tower_elem_iff` | C-S5 for a tower: `Σ θ^e f_e` elementary iff every `f_e` is, given linear independence |
| N1-S3 | `radRoute_sound` | C-S7's branch, any proposer: integral ⇒ elementary integral; a non-elementary part ⇒ none |
| N1-D7 | `S2bInN1` | the scope: `S2bIn ∧ NoWitRun` (an exp's argument may mention a log) |
| N1-S4 | `integrateE_completeOn_N1` | C-S2 amended in place: `S2bInW₂ ∨ S2bInN1` |
| N1-S5 | `real_radicals_linIndep` | Mordell (real radicals): non-vacuity's core |
| N1-S5′ | `sqrt2_not_mem` | non-vacuity's first instance: `√2·e^{x²}` |

**Rule 9c.** Every input of the route is either a witness (the generators, the split, the
proposer's candidates) or computed by the run from `f`: the ledger, `top`, the exponents, the
radicands `w_g` (from integers), the monomials, the free-entry sublist, and the parts. No problem
data is supplied.

**Degenerate rows** (to be backed by `#guard`s in the build):
- `n = 1` is rejected by the check (`2 ≤ n`).
- A zero radicand is excluded by `ledgerOK` (`b ≠ 0`).
- Absolute log entries are excluded from relations, as C-D9.
- An empty box (`boxIdx [] = [[]]`, sanity checked) means no generator, so the route is never
  entered.
- **`√4` (radicand a perfect power):** the certificate passes, but the degree clause is false
  (`θ = 2`), so the answer claims nothing there. Decision N1-b.

### 7.3 Estimate (raw lines; trigger 4,000)

| piece | raw |
|---|---|
| definitions, checks, `radRoute`, `ResultE.ranRel` retyped, `HypRad`/`Holds` amended, pins | 300–700 |
| N1-S1 (C-S4's proof generalized) | 100–250 |
| N1-S2 (the tower by induction on C-S5; intermediate fields, degree bookkeeping) | 500–1,200 |
| N1-S3 (the `ranRel` soundness files, ~1,100 lines today, re-typed for several generators) | 500–1,200 |
| N1-S4: `radDyn` (relations by `spanQS`, Smith form over ℤ, the split by reduction) and its completeness (the output passes; the free entries pass `freeE`; the parts decided) | 1,400–3,400 |
| N1-S5′ (one generator) | 100–300 |
| **N1 without Mordell** | **2,900–7,050** |
| N1-S5 (Mordell's real-radicals theorem, from Mathlib's cyclic Kummer theory) | 800–2,000 |
| **N1 with Mordell** | **3,700–9,050** |

**Against the trigger:** the midpoint without Mordell (≈5,000) is above 4,000. The scoping figure
(1,650–4,000) did not count two things: the proposer's completeness (the Smith form and the split
production, proved to pass the checks), and the several-generator re-typing of `ranRel`'s soundness.

### 7.4 Decisions for the lead

- **N1-a. The degree:**
  - **(a, recommended)** a clause of `HypRad`; Mordell only for non-vacuity, which can be staged
    after N1's headline.
  - **(b)** certified by the run: a valuation matrix modulo `p` at a rational point. Soundness then
    needs a Kneser-type theorem in an arbitrary algebraically closed `C`, which is larger.
- **N1-b. Perfect-power radicands (`√4`):**
  - **(a, recommended)** a builder normalization: saturate log bases, so `log 4` becomes `2·log 2`.
    That is an ADR 0055 amendment, and then `√4` is an integer relation.
  - **(b)** accept: the answer is given, but its hypothesis is false there.
- **N1-c. The trigger:** raise N1's to 7,000 (without Mordell), or split it.
  - N1.1: the route, N1-S1–S3 (1,400–3,350).
  - N1.2: completeness, N1-S4 (1,400–3,400).
  - N1.3: non-vacuity, N1-S5′, then N1-S5.

  Each split stage has its own checkpoint.
- **N1-d. `ResultE.ranRel` re-typed** (it carries `RadCert`/`SplitCertR` instead of
  `RelCert`/`SplitCert`): a change to a signed inductive, beyond C-D3's body, for sign-off with the
  statement texts.

### 7.5 The lead's decisions on N1 (2026-12-11), verbatim

> N1 decisions: (a) the degree stays a clause of the answer's
> hypothesis; note in the ADR that under the independence condition the
> free part meets ℚ̄ only in ℚ, so Mordell over ℚ gives it at real
> values. (b) Amend ADR 0055's builder to saturate log bases (a
> multiplicative basis of the rational log bases, or state exactly what
> is covered); bring the amended text. (c) Split into N1.1 (S1–S3), N1.2
> (S4), N1.3 (S5′, then S5), each with its own checkpoint; stop after
> N1.1 for my decision on N1.2. (d) ranRel re-typing and N1-S1–S5′,
> N1-D7 statement texts signed off.

**Note for (a): the free part meets `ℚ̄` only in `ℚ`.**
- `κ : FQ k →+* ℂ` is a ring hom from a field, so it is injective, and the parameters' values
  `κ c₀, …, κ c_k` are algebraically independent over `ℚ`. So `κ(FQ k)` is purely transcendental
  over `ℚ`.
- Under the independence condition, the free symbols' values are algebraically independent over
  `κ(FQ k)`. So `κ'(F)` is purely transcendental over `ℚ`, and an element of `κ'(F)` algebraic over
  `ℚ` lies in `ℚ`.
- `ℚ̄` and a purely transcendental extension of `ℚ` are linearly disjoint over `ℚ`. So for
  radicands in `ℚ` (rational log bases), the radical monomials `θ^e` (real algebraic numbers) are
  linearly independent over `κ'(F)` iff they are over `ℚ`.
- Mordell's theorem over `ℚ` (positive rational radicands, the case Besicovitch proved first) then
  gives `HypRad`'s degree clause at real values. N1-S5 can therefore be stated and proved over `ℚ` for
  rational radicands.
- Radicands outside `ℚ` (log bases in `ℚ(c)`, or mentioning a free symbol) need Mordell over the real
  field `κ'(F)`, which is N1-S5 as drafted. Recorded for N1.3.

### 7.6 Decision (b): the ADR 0055 amendment (amendment Q, for sign-off before it is built)

**What it covers, exactly.** After the amendment, **every rational log base in the ledger is not a
perfect power in `ℚ`**: a log entry whose argument `b` is a positive rational has `b ≠ r^d` for
every `r ∈ ℚ` and `d ≥ 2`. So `√4·e^{x²}` becomes an integer relation (`log 4 = 2·σ`, `σ = log 2`;
`e^{½·log 4} = e^{σ} = 2`). A single radical over one rational base then always has full degree.

**What it does not cover.**
- A product of several rational bases that is a perfect power: bases 18 and 2 give
  `√(18/2) = 3`, with no entry `log 3`. The degree clause is false there, and the answer claims
  nothing.
- Log bases in `ℚ(c) ∖ ℚ` or mentioning a symbol.

**Why not a full multiplicative basis now.**
- A saturated basis of the rational bases (the lattice of their exponent vectors over a coprime base,
  saturated by Hermite form) has rank at most the number of rational log arguments. But its elements
  are not inputs: 18 and 2 need `log 3`.
- Creating them means several ledger entries in one step, or a pre-seeded initial ledger. Either one
  breaks the "one entry per exp/log position" bound that TB-S8's ledger-size argument uses, and
  pre-seeding changes `bpass`'s initial ledger `[]` inside step 4's signed definitions (`NoWitRun`,
  `LedgerIndep`, `usedSyms`).
- My guess is 600–1,500 raw for the full basis, against 100–250 for amendment Q.

**The amended text** (TB-D5 `logConstAnn`; `ConstOps` gains `ratQ`; new untrusted helpers
`natRootE`, `primRoot`):

```lean
/-- (amendment Q) A constant's value in `ℚ`, if it is one (untrusted; `FQ`'s: a constant
representative, evaluated). Default `none`: no normalization. -/
ratQ : K → Option ℚ := fun _ => none          -- new `ConstOps` field

/-- (amendment Q) The exact natural `d`-th root, if any (binary search, as `natRootExact`). -/
def natRootE (a d : ℕ) : Option ℕ := …

/-- (amendment Q) A positive rational's primitive root: `q = r^d` with `d` maximal
(`d ≤ log₂ (max num den)`), `r` not a perfect power. -/
def primRoot (q : ℚ) : ℚ × ℕ :=
  ((List.range (Nat.log 2 (max q.num.natAbs q.den) + 1)).reverse.findSome? fun i =>
      let d := i + 2
      match natRootE q.num.natAbs d, natRootE q.den d with
      | some a, some b => some ((a : ℚ) / b, d)
      | _, _ => none).getD (q, 1)

-- in `logConstAnn`, after `κ0` and `nE` are computed and the `κ0 = 1`, `κ0² = 1` branches:
    let (κr, d) : K × ℕ := match cf.ops.ratQ κ0 with
      | some q => if 0 < q ∧ q ≠ 1 then let rd := primRoot q; ((rd.1 : K), rd.2) else (κ0, 1)
      | none => (κ0, 1)
    -- the relation and the new entry are for `κr`; `log κ0 = d·log κr`
    let rel : Option (ℕ × List ℤ) := match cf.ops.logRel (lg.map (·.2)) κr with …   -- `κr` for `κ0`
    match rel with
    | some (N2, m) =>
      .ok (.rwL (2 * N * N2) (k.map (2 * N2 * ·))
        (place (m.map (2 * d * ·)) (nE.map (2 * N2 * ·)) L.length), L, false)
    | none =>
      if L.length < cf.J then
        let i := L.length
        let L' := L ++ [.logK i 1 κr false]
        .ok (.rwL N k (place [] nE L'.length |>.set i d), L', true)
      else .error (.internal "ledger full")
```

`relOK` is re-checked with `κr` and `d`: `npowB κr (2 * N2) = (Π b^m)²` gives
`κ0^{2·N2} = (Π b^{d·m})²`. TB-S8's proofs (one entry per step) are unchanged in shape. TB-S10
(`ledgerFreeB_sound`) and the checker are untouched: the certificate's identities are re-checked
as before.

## 8. N1.1 checkpoint (2026-12-11; branch `adr64-n1`, not merged)

**Done.** Code `dc53e8d0`, tests `01499dbe`, trust base `e506a80d` (for sign-off). Full `lake build`
green (6052 jobs), no `sorry`. The axioms of `radRoute_sound`, `kummer_tower_elem_iff`,
`radGen_sound` and `integrateE_completeOn` are `propext`, `Classical.choice` and `Quot.sound`.
`test_s2b_statements.py`: 192 negative controls, exit 0. Preflight passed. Size: 2,261 raw lines
added, 588 deleted, against the estimate of 1,400–3,350.

**What was built:**
- N1-D1–D4 (`Risch/S2b/Rad.lean`).
- C-D12 `RelProp`, the radical proposer.
- `ResultE.ranRel` re-typed.
- N1-D5 `radRoute`, used by C-D3's `relRoute`.
- N1-D6 `HypRad` as C-D4's `ranRel` clause.
- **N1-S1** `radGen_sound` (`RadSound.lean`). The radicand is read through its exponents' positive and
  negative parts, because a base such as `1 + √2` has no inverse in `F[σ_D]`.
- **N1-S2** `kummer_tower_elem_iff` (`RadKummer.lean`):
  - One generator of any order `n = p·m`: C-S5 at the top step `F₀(θ^p) ⊂ F`, then the induction
    hypothesis over `F₀ ⊂ F₀(θ^p)`. The prime step's irreducibility comes from the minimal
    polynomial's degree, which the independence of monomials fixes; no roots of unity are needed.
  - Several generators: one at a time over `F₀(θ₁)`.
  - Kolchin's linear disjointness (`linIndep_const_sub`) carries `HypRad`'s degree clause from `C` to
    the level field.
- **N1-S3** `radRoute_sound` (`RanRad.lean`):
  - the ψ-walk over any subring (`RadWalk.lean`);
  - the one-variable lemmas of ADR 0051's chain, for the dependent set (`RadFree.lean`);
  - the extension `F₀(θ)` built inside `L`, with Mathlib's intermediate-field derivations;
  - N1-S2, then the constant extension.
- ADR 0051's one-generator theorems `ranRel_notElementary_sound` and `ranRel_integral_sound` are
  removed, superseded.

**Tests** (`Test/S2bC2.lean`, real runs with `dyn`):
- `√2·e^{x²}`: notElementary.
- `(√2² − 2)·e^{x²}` and `(∛4³ − 4)·e^{x²}`: integral.
- `2^{1/4}·e^{x²}`: notElementary (a composite order; ADR 0051's prime-only certificate refused it),
  and its zero variant integral.
- `√2·√3·e^{x²}`: notElementary through a two-generator stub, refused by the one-generator stub.
- Controls: a perturbed two-generator certificate is refused. `Test/S2bC1.lean`'s negative controls
  reject a wrong order, order 1, tripled coefficients, a missing part, a changed `h`, and no generator.

**Changes to the signed texts (for sign-off):**
1. **`HypRad` gains `CertInA`'s division clause, and the certificate's visit as an argument.** The
   draft's docstring said the scales are read into `A`, but its formal text had only the shifts. The
   ψ-walk needs the clause for rescaled exp generators. It strengthens the hypothesis, so answers claim
   less.
2. **N1-S3 takes `(P m).SoundE` instead of `(P m).Sound`.** `Sound` is `RunParamsK`'s log-stage
   soundness; the parts' exp levels need `SoundE`, as ADR 0051's `ranRel` theorems did.
3. The pins of ADR 0051's two superseded theorems are removed (the re-typing was signed off).
   `relDyn` has the new type; its body is still `[]` (N1.2's).

**Recorded:** `scripts/gen_s2b_statements.py` is stale. `Test/S2bStatements.lean` has been edited
directly since ADR 0063 step 4, so the generator no longer reproduces the file.

**Next: N1.2**, completeness (N1-S4), on your decision. It needs:
- `radDyn`'s body: the relations by `spanQS`, the Smith form over ℤ, the split by reduction;
- the proof that its output passes the checks, that the free entries pass `freeE`, and that the parts
  are decided.

Amendment Q (§7.6) is still awaiting sign-off. It concerns non-vacuity (N1.3), not N1.2's
completeness.

## 9. N1.2: `radDyn`'s body, for sign-off (2026-12-12; draft `0064-draft/N12Draft.lean`)

**The lead's decisions (2026-12-11), verbatim:** "HypRad's division clause, N1-S3 on SoundE, and pin
commit e506a80d signed off. Gate N1.1 now. Then N1.2: bring radDyn's body for sign-off first;
checkpoint once the body and Smith-form step are in. Separately: either update
scripts/gen_s2b_statements.py to reproduce the current statement file or retire it with a note
(trust-base, to me). Amendment Q waits for N1.3."

**The generator script: retired**, on branch `s2b-gen-retire` (`73df5806`), for sign-off.
- It no longer runs: it stops at `RelProp`, whose text it expects from ADR 0051's v3.4 draft.
- It has not reproduced the statement file since ADR 0063 step 4, and nothing invokes it.
- Making it reproduce the file would mean encoding every hand edit since then.
- The statement file's header now says it is maintained by hand. The negative control
  (`test_s2b_statements.py`) checks every pin as the file stands.

**The body** (C-D13; draft text compiles against N1.1). `RelProp` gives the proposer `σ`, the ledger
and `top`. It reads `k = m − σ.length` and computes with `repCanon`; every candidate is re-checked by
the run. The body builds one candidate:
1. **`splitLedger`.** Log entries are free. An exp entry is dependent when `spanQS` finds its exponent
   is a rational combination of the free entries' exponents, and free otherwise.
2. **`gensOf`.** One generator per dependent entry, of order the lcm of its coordinates'
   denominators. **`directSum`, the Smith-form step:** the dependents' classes in `ℚ^B/ℤ^B` must form
   a direct sum of cyclic groups of those orders. If not, no candidate.
3. **`reduceTop`.** The split: `top` is reduced modulo each `θ_g^{n_g} − w_g` in turn. A denominator
   that mentions a radical is rationalized by its norm, a resultant in `θ_g` (`1/(x − √2)` becomes
   `(x + √2)/(x² − 2)`).

**A gap the Smith-form step exposes: related radicals.** N1-D2 (signed) makes every dependent entry a
generator. When two dependent radicals are related, the certificate's degree clause is false, and an
answer would claim nothing. The builder gives each radical its own entry. Measured on the current run
(`~/scratch/adr63/step4/s44/ProbeNF4.lean`), all `sfIn`, no witness generator, refused `notFree`
today:

| input | dependent entries | relation |
|---|---|---|
| `2^{1/4}·√2·e^{x²}` | `σ₁⁴ = 2`, `σ₂² = 2` | `σ₂ = σ₁²` |
| `√2·2^{1/4}·e^{x²}` | the same, other order | the same |
| `√2·2^{3/2}·e^{x²}` | `σ₁² = 2`, `σ₂² = 8` | `σ₂ = 2σ₁` |
| `2^{1/6}·2^{1/3}·e^{x²}` | `σ₁⁶ = 2`, `σ₂³ = 2` | `σ₂ = σ₁²` |

None is in the corpus: the three corpus entries have one radical each.

**Options:**
- **(a) Monomial generators** (amends N1-D1/D2/D3/D6 and N1.1's proofs).
  - A generator is a Laurent monomial `θ_g = Π σ_j^{c_gj}` in the dependent symbols, with
    `θ_g^{n_g} = w_g`.
  - Every dependent symbol is derived: `σ_j = Π θ_g^{e_jg} · (free monomial)`, an integer relation
    checked by its exponent identity, like N1-S1 with `n = 1`.
  - The split gains `(σ_j − derived)·h_j` terms. The Smith form chooses generators whose classes are a
    basis.
  - This covers every radical ledger. A ledger generator alone is not enough: `G = ℤ/2 × ℤ/4`
    generated by the classes of `2^{1/4}·3^{1/2}` and `2^{1/4}` has no basis of ledger classes.
  - My guess: 500–1,200 raw on top of N1.2, including re-proving N1-S3's split reading for derived
    symbols.
- **(b) Refuse** (no amendment). `directSum` fails, `radDyn` proposes nothing, and the run refuses
  `notFree`, honestly. N1-S4's scope then needs a run-level predicate ("the dependent radicals are
  independent"), as step 4 used `NoWitRun`. That is not input-only (R1).
- **(c) A builder amendment.** Rebase exp entries of one base class onto a single generator (as
  amendment Q does for log bases). It needs restarts when the generator arrives after its powers
  (`√2` before `2^{1/4}`). It changes the builder's ledger invariants, and step 4's walk proofs read
  them.

**Recommendation:** (b) for N1.2, with (a) recorded as N1's next stage. N1.2 then proves completeness
on the independent-radicals class, which holds every measured input; (a) widens it without touching
N1.2's proof structure.

**N1.2's size, re-estimated** (raw; the split producer was underestimated at §7.3):

| piece | raw |
|---|---|
| `splitLedger`, `gensOf` | 100–200 |
| `directSum` (Smith form over ℤ, small matrices) | 200–400 |
| `reduceTop` (reduction in one variable over the other variables' fractions; norms by resultants, for level denominators) | 600–1,400 |
| N1-S4's completeness (the candidate passes every check; the free entries pass `freeE`; the parts are decided) | 1,400–3,400 |
| **N1.2** | **2,300–5,400** |

§7.3 had 1,400–3,400 for N1.2.

**Decisions needed:**
1. Sign off `radDyn`'s body (the three steps).
2. The related-radicals gap: (a), (b) (recommended) or (c).
3. A trigger for N1.2 given the re-estimate.
4. The generator script's retirement (`s2b-gen-retire`).

## 10. N1, option (a): the amended definitions, for sign-off (2026-12-12; draft `0064-draft/N1aDraft.lean`)

**The lead's decisions (2026-12-12), verbatim:** "Generator-script retirement (s2b-gen-retire) signed
off; gate it. radDyn: splitLedger and reduceTop signed off. Related radicals: option (a) before N1.2's
completeness proof, so N1-S4 is proved once against the final generators. Let directSum's Smith form
produce the monomial generators (a basis of the group the dependent exponents generate modulo the free
lattice). Bring amended N1-D1/D2/D3/D6 and the revised gensOf/directSum for sign-off. Checkpoint once
(a) and N1.1's proofs are re-established; trigger 7,000 raw for N1.2 including (a)."

**The group and its basis.**
- Notation: `B` the free entries, `D` the dependent ones, `r_j ∈ ℚ^B` dependent `j`'s coordinates.
- The group is `G = (ℤ^B + Σ ℤ r_j)/ℤ^B ≅ ℤ^D/Rel`, where `Rel = {u | Σ u_j r_j ∈ ℤ^B}`.
- The Smith form gives a basis `v_g` of `ℤ^D` with `Rel = ⊕ d_g v_g`. The classes with `d_g ≥ 2`
  are a basis of `G`, of orders `n_g = d_g`.
- The draft compiles against `main` after N1.1.

**The amended texts:**
- **N1-D1 (amended) `RadGen`:** a generator is a monomial `θ_g = Π_j σ_j^{us_{g,j}}` in the dependent
  symbols (`us ≥ 0`), of order `n ≥ 2`, with `n·Σ us_j a_j = Σ ns_i a_i` over the free entries, so
  `θ_g^{n_g} = w_g`. Exponents are chosen nonnegative: shifting `u_{g,j}` by `r_j`'s order changes
  `θ_g` only by a free factor. So `θ_g` lies in `R_D = F[σ_D]` and `HypRad`'s reading is unchanged.
- **N1-D1′ (new) `RadDer`:** every dependent symbol is derived,
  `σ_j = Π_g θ_g^{cs_{j,g}} · Π_i b_i^{ms_{j,i}}`, checked by its exponent identity: an integer
  relation, so no root of unity arises.
- **N1-D2 (amended):** `RadCert` holds the generators and the derived symbols; the dependent entries
  are the derived ones. New checks: `RadGen.check` (the monomial's exponents off the dependent entries
  are zero) and `RadDer.check`. `RadCert.check` adds the derived symbols.
- **N1-D3 (amended):** the split gains one term `(σ_j − Π θ_g^{cs}·w′_j)·k_j` per derived symbol.
  The `k_j` obey the same side conditions as the `h_g`.
- **N1-D6 (amended):** `HypRad` reads each generator's value as `ψ(θ_g)`, the monomial read by `ψ`.
  The degree clause is over these values. The explicit `θ` list and its clause are dropped: `ψ`
  fixes the values.
- **`gensOf`/`directSum` (revised):** from `splitLedger`'s dependents, the relation lattice, its
  Smith form with its transforms, the generators (`us = v_g mod the r_j's orders`), and each derived
  symbol's `cs = (V⁻¹)_{j,·} mod d`, with `ms = r_j − Σ cs·q_g`, which is integral. It returns `none`
  if the Smith form fails.
- N1.1's certificates (one generator per symbol) are the case `θ_g = σ_{j_g}`, `σ_{j_g} = θ_g`. The
  table in §9 (`2^{1/4}·√2`, `√2·2^{3/2}`, `2^{1/6}·2^{1/3}`) then gets one generator each:
  `2^{1/4}`, `√2` and `2^{1/6}`.

**Re-establishing N1.1's proofs** (with (a), under the 7,000 trigger):
- **N1-S1:** for a monomial `θ`, the exponent `Σ us_j a_j` is read as a sum. Plus **N1-S1′** for a
  derived symbol, the same argument with `n = 1`. 150–350.
- **N1-S2:** unchanged. It is about values `θ_g ∈ F`, whatever produced them.
- **N1-S3's setup:** the monomials read by the walk; the new split terms vanish by N1-S1′; the degree
  clause read through `ψ(θ_g)`. 300–700.
- Tests, pins and mutants for the new definitions: 200–400.
- **Option (a) in all: 650–1,450.** N1.2 with (a): 2,950–6,850, against the trigger of 7,000.

**Decisions needed:**
1. Sign off the amended N1-D1/D2/D3/D6, the new N1-D1′, and the revised `gensOf`/`directSum`.
2. After sign-off, the order of work: (a)'s definitions, N1.1's proofs re-established, then
   `splitLedger`/`gensOf`/`reduceTop`, then a checkpoint.

## 11. A gap in §10's signed N1-D1/D2, and amendment A1 (2026-12-12; stop for sign-off)

**The lead's decisions (2026-12-12), verbatim:** "Signed off: amended N1-D1/D2/D3/D6, new N1-D1′,
revised gensOf/directSum (§10). Order as proposed: (a)'s definitions, N1.1's proofs re-established,
checkpoint; then splitLedger, gensOf, reduceTop, then N1-S4. Add the three related-radical probes as
tests once gensOf has a body. Trigger stays at 7,000 raw." And: "Overnight: at the checkpoint after
(a)'s definitions and N1.1's re-established proofs, write the report into the ADR and keep going:
splitLedger, gensOf, reduceTop (bodies already signed off), the related-radical probe tests, then
N1-S4. Stop only for signed-text changes, the 7,000 trigger, or a failed approach. Same
documentation-only gate-failure rule."

**The gap.** It was found while starting to code §10, before any Lean was written on the branch
(`adr64-n12`, no commits).
- §10's `RadGen.mono` reads `σ.getD p` and `RadGen.expo` reads `Lg.getD p`, both by **list
  position** `p`.
- `RadGen.check` allows `us_p ≠ 0` when `dep.contains p`. But `dep` holds entry **indices**:
  `RadDer.check` finds `d.j` with `find? (idx == d.j)`, and `coeffsOK` tests `en.1.idx`.
- No check and no stated invariant makes a ledger's positions equal its indices. I searched `Risch/S2b`
  for such an invariant and found none. N1.1's `RadGen` read by index throughout (`find?`,
  `σ.getD g.j`).

**A certificate that passes the signed checks and claims something false.**
- Take `Lg = [expK 1 0, logK 0 c b false]`, with `b` free of `σ₁`.
- The certificate: `ders = [⟨1, [0], [0, 0]⟩]` (so `dep = [1]`) and `gens = [⟨[0, 1], 2, [0, 2]⟩]`.
- Every signed check passes:
  - `us₁ ≠ 0` with `dep.contains 1`;
  - `coeffsOK`: position 0 has index 1, which is dependent, and its coefficient is 0;
  - `expo = Lg[1].a = c·σ₀` and `2·c·σ₀ = 2·c·σ₀`;
  - the radicand is `b²`;
  - the derived symbol: `0 = 0·expo + 0`.
- The generator claims `σ₁² = b²`. Under any consistent reading, `σ₁ = E(0) = 1` and `b` is
  arbitrary, so the claim is false.
- So N1-S1 for monomial generators, stated for any `Lg` like N1.1's, is false.
- The run's ledgers may in fact list entries in index order; I have not established whether they do.
  If they do, N1-S3 could carry that invariant instead. A1 removes the dependence altogether.

**Amendment A1** (draft `0064-draft/N1aDraft.lean`, section `A1`; compiles). Read a generator through
the entries, as `freeMono` already does:
- `monoA = Π_e b_e^{us_e}` and `expoA = Σ_e us_e·a_e` over `Lg.zip us`.
- `checkA`: `us_e ≠ 0` only on **exp entries whose index is dependent**, so `b_e = σ_{idx e} ∈ R_D`
  and `E(a_e) = b_e`.
- Everything else as signed. `HypRad`'s `hθ` and `SplitCertR.check`'s `θ` then read `monoA σ Lg g`.
- `gensOf`'s output changes only in where `us` is placed: by the dependents' ledger positions.
- The estimate is unchanged.

**Decision needed:** sign off A1, or keep the signed text and have N1-S1/N1-S3 carry a
positions-equal-indices hypothesis, proved for the run's ledgers. That hypothesis would need its own
proof, about 100–300 raw if the builder keeps index order.

## 12. Checkpoint: (a) and A1 in, N1.1's proofs re-established; a gap in N1-D3's side conditions (2026-12-12; stop for sign-off)

**The lead's decisions (2026-12-12), verbatim:** "Amendment A1 signed off: generators read through
the entries (θ = Π b_e^{us_e}, exponent Σ us_e·a_e over Lg.zip us), us_e ≠ 0 only on exp entries
with dependent index. Add the §11 counterexample as a negative test (the certificate must now fail
its checks), and a mutant that reads by position. Continue as planned, overnight rules as before."

### 12.1 The checkpoint (branch `adr64-n12`)

- **Code (`bcea764a`).**
  - `Rad.lean`: §10's definitions with A1 (`RadGen` `us/n/ns`, `RadGen.mono`/`expo` through
    `Lg.zip us`, `RadDer`, `RadCert` with `ders`, `freeMono`, `coeffsOK`, the three checks,
    `SplitCertR` with `ks`).
  - `Meaning.lean`: `HypRad` with the degree clause on `ψ(θ_g)`.
  - `RadSound.lean`: N1-S1 `radGen_sound` re-proved through a shared lemma `ledger_read`, and the new
    N1-S1′ `radDer_sound`.
  - `RanRad.lean`: N1-S3's chain `rad_setup` re-established. It now reads every element of `R_D`
    through `hP0`, and the derived terms vanish by N1-S1′. `radRoute_sound` keeps its signed
    statement.
  - N1-S2 is unchanged. The full build is green (6052 jobs).
- **Tests (`1d890a94`).**
  - The stub proposers are rewritten. `S2bC1`, `S2bC2` and `FFCanonRuns` pass with every earlier
    guard unchanged.
  - New negative controls: a derived symbol's exponent doubled is refused; no derived symbol is
    refused.
  - The **§11 counterexample** fails its checks. The guard shows that the generator's check refuses
    it while the derived symbol's check passes, and that the position reading's exponent identity
    would have held.
  - An honest `√2` control passes.
  - A guard records that the derived term's `k` is free when `θ = σ_j`: the factor `σ_j − θ` is zero
    in `FQ`, so any `k` reads to 0.
- **Trust base (committed for sign-off with this section).**
  - `Test/S2bStatements.lean`: the radical pins regenerated from the code's text, with new pins
    `RadDer`, `RadGen.mono`, `RadGen.expo`, `freeMono`, `coeffsOK`, `RadDer.check` and
    `radDer_sound`. It compiles.
  - `scripts/test_s2b_statements.py`: the 0064 mutants updated, and new ones added: the A1 mutants
    (`RadGen.mono` and `RadGen.expo` read by position, the monomial allowed on any entry), plus
    `RadDer.check` without its identity, `RadCert.check` without the derived symbols, the split
    without the derived terms, `RadDer` without `ms`, `radDer_sound` without the generator checks,
    and `HypRad`'s degree clause at exponent 1. There are 198 controls, every pattern unique. The run
    passed: "2 positive, 198 negative controls; 139 section positive controls; 339 compiles".
  - `notes/lemma-map.md`: RISCH-0064-1 adds `radDer_sound`.
- **Size:** 639 insertions and 294 deletions under `Risch/` and `Test/`, against the 650–1,450
  estimate for (a).
- **Statement texts changed as a consequence of the signed definitions:** N1-S1 now reads `hθ :
  g.mono σ Lg ∈ R` and `hw : freeMono σ Lg g.ns ∈ R` in place of `σ.getD g.j 0` and `g.w`. N1-S1′ is
  new. I bring both with the pins.

### 12.2 The gap: N1-D3 has no split when `top`'s denominator mentions a radical

It was found while designing `reduceTop`.
- **The signed condition.** N1-D3 requires the `h_g` and `k_j` to have denominators free of the
  dependent symbols, at both the tower level (`denCoeffs`) and the coefficient level (`coeffsF`'s
  denominators).
- **The algebra.**
  - In `FQ m` a dependent symbol is an indeterminate.
  - Every relation `θ_g^{n_g} − w_g` and `σ_j − Π θ^{cs}·w′_j` is a polynomial in the dependent
    symbols, because `us, cs ≥ 0`.
  - So `Σ rel·h + Σ rel·k` has a denominator free of them, and so does `Σ θ^e f_e`.
  - If `top`'s reduced denominator has a factor `D` that mentions a dependent symbol, then
    `top − Σ θ^e f_e` keeps `D` in its denominator, since `D` does not divide the numerator.
  - So the identity cannot hold, for any choice of witnesses. Example: `e^{x²}/(x − √2)` with
    `f₀ = x·t/(x² − 2)` and `f₁ = t/(x² − 2)` forces `h = t/((x − σ)(x² − 2))`.
- **Measured** (`0064-draft/ProbeDen.lean`, on the current run). Both inputs are `sfIn`, have no
  witness generator and no descent, and are refused `notFree` today:

| input | `top`'s tower denominator free of the symbols | its coefficients' denominators free of them |
|---|---|---|
| `e^{x²}/(x − √2)` | no | yes |
| `e^{x²}/(1 + √2)` | yes | no |

- So N1-S4 cannot hold on the whole radical class under the signed N1-D3. N1.1's soundness is
  unaffected.

**Options:**
- **(F4) A multiplier, recommended.** `SplitCertR` gains a multiplier `d` and its witnesses `h′_g`,
  `k′_j`, with the same side conditions as `h`, `k`. The run checks two identities:
  - `d·top = Σ θ^e f_e + Σ (θ_g^{n_g} − w_g)·h_g + Σ (σ_j − …)·k_j`;
  - `d = N₀ + Σ (θ_g^{n_g} − w_g)·h′_g + Σ (σ_j − …)·k′_j`, with `N₀` nonzero and free of the
    dependent symbols, computed by the run as `d` with those terms removed.

  The run then decides the parts `f_e / N₀`. At the reading, `ψ(d) = ρ₀(N₀) ≠ 0`, because `ρ₀` is
  injective, so `top = Σ θ^e ρ₀(f_e/N₀)`. The producer takes `d` to be the norm cofactor of `top`'s
  denominator, which is what rationalizing computes anyway.
  - Changes: N1-D3's text, `radRoute`'s parts (C-D13's body), and N1-S3's chain (about 150–300 raw
    lines).
  - `HypRad` is unchanged. `d = 1` gives today's format.
- **(F5) Restrict the class.** N1-S4 holds only for `top` whose denominators are free of the dependent
  symbols, and the two inputs above stay refused `notFree`. This needs no amendment, but the class
  would not be input-only.

**N1.2's trigger.** At 7,000 raw lines, (a) has used about 930 (639 insertions plus 294 deletions).
`reduceTop` remains the largest item, and its design depends on this decision.

**Decisions needed:**
1. Sign off the trust-base changes in 12.1: the pins, the mutants and the lemma-map row.
2. Sign off the N1-S1 statement as amended, and N1-S1′.
3. The split gap: (F4) or (F5).

## 13. Amendment F4: the split's multiplier, the amended texts for sign-off (2026-12-12; draft `0064-draft/N1F4Draft.lean`)

**The lead's decisions (2026-12-12), verbatim:** "Signed off: (1) the trust-base changes (regenerated
radical pins, the 198 mutants including read-by-position, the RISCH-0064-1 lemma-map row); (2) the
amended N1-S1 and new N1-S1′. (3) Split gap: (F4), the certificate's multiplier d with d·top = Σ θ^e
f_e + relations and d = N₀ + relations, N₀ nonzero and radical-free; parts f_e/N₀. Amend N1-D3's
text, radRoute's parts and N1-S3's chain; bring the amended texts. Add e^{x²}/(x − √2) and
e^{x²}/(1 + √2) as tests (refused today, answered after). reduceTop then produces d by norms."

### 13.1 The amended texts

The draft compiles against `adr64-n12` with no warnings. In the draft the names carry a `4` suffix;
on the branch they replace `SplitCertR`, `SplitCertR.check` and `radRoute`'s parts.

- **N1-D3 (amended, F4).**
  - `SplitCertR` gains three witness fields: `d`, `hs'` and `ks'`. All of them are `LvlK (FQ m) n`
    values or lists of them.
  - `rels σ Lg rc hs ks` is the relation combination `Σ_g (θ_g^{n_g} − w_g)·h_g + Σ_j (σ_j −
    Π θ^{cs}·w′_j)·k_j`. It is moved out of the check into its own definition, unchanged.
  - `SplitCertR.n0 := d − rels hs′ ks′`, computed by the run.
  - `SplitCertR.parts := fs.map (· / n0)`.
  - The check adds the following:
    - `hs'` and `ks'` have the lengths of `gens` and `ders`;
    - `d`, `hs'` and `ks'` satisfy the side condition already required of `hs` and `ks`
      (denominators free of the dependent symbols, at the tower and the coefficient level);
    - `N₀`'s coefficients are free of the dependent symbols;
    - `N₀ ≠ 0`;
    - and the identity becomes `d·top = Σ_e θ^e·f_e + rels hs ks`.
  - The check and the parts use the same `n0`, so the `N₀` that is checked is the one divided by.
  - Rule 9c: `d`, `hs'` and `ks'` are witnesses, and `N₀` is computed by the run. Nothing is
    supplied as problem data.
- **`radRoute`'s parts (C-D13's body).**
  - `sc.fs.map fun fi => ⟨fi, rischK₀E … fi⟩` becomes
    `(sc.parts cf.σ o.ledger rc).map fun fi => ⟨fi, rischK₀E … fi⟩`.
  - The candidate filter `ok` is unchanged; it calls the amended check.
- **Compatibility.** `d = 1` with zero cofactors `hs'` and `ks'` gives `N₀ = 1`, and the parts are
  §12's `f_e`. Both are proved in the draft (`n0_one`, `parts_one`). Existing proposers port by
  adding these three fields.
- **N1-S3's chain.**
  - `radRoute_sound`'s statement is unchanged.
  - `rad_setup`'s conclusion `sc.fs = fs₀.map (LvlK.mapRH ιK)` becomes
    `sc.parts σ o.ledger rc = fs₀.map (LvlK.mapRH ιK)`. Its last conjunct is unchanged:
    `eval = Σ θ^e·ρ₀(f₀_e)`, where the `f₀_e` are now the parts.
  - `radRoute_spec` returns the parts as `sc.parts …`.
  - `split_parts_ne_nil` reads `parts.length = fs.length`.
- **The proof** (about 150–300 raw lines, as estimated in §12):
  1. `d`, `hs'`, `ks'`, `hs`, `ks` and every `θ^e·f_e` lie in `R_D` by the side conditions, so `ψ`
     reads them; the existing `hyread` gives this.
  2. `ψ` sends every relation to 0 (N1-S1 and N1-S1′, as at §12). So `ψ(d) = ψ(N₀)`, and
     `ψ(d)·(reading of top) = Σ θ^e·ψ(f_e)`.
  3. `N₀` and the `f_e` descend to `K' = otherSubD` (the same descent as today's `fs₀`), as `N₀'`
     and `f₀_e`, with `ψ(N₀) = ρ₀(N₀') ≠ 0`. This holds because `N₀' ≠ 0` (`mapRH` is injective),
     and `ρ₀` is a ring hom of fields, hence injective.
  4. Dividing gives `top`'s reading `= Σ θ^e·ρ₀(f₀_e / N₀')`, and `f_e / N₀ = mapRH (f₀_e / N₀')`.
  5. `HypRad` is unchanged.

### 13.2 Pre-sign-off checklist (the rows F4 adds)

- **Degenerate witnesses.**
  - `d = 0` with zero cofactors: `N₀ = 0`, refused by `N₀ ≠ 0`.
  - `d = 0` with `N₀ = −rels hs′ ks′ ≠ 0` and free: no such witness exists. A nonzero
    dependent-free element of the relation ideal would be read to 0 by `ψ`, but `ψ` agrees with the
    injective `κ'` on `F`. The soundness proof covers every witness that passes, so this is a
    consequence, not an assumption.
  - `N₀` with a dependent symbol in a coefficient: refused (the `N₀` freeness clause).
  - `d` whose denominator mentions a radical: refused (`side d`).
  - Wrong lengths of `hs'` or `ks'`: refused.

  Each of these becomes a `#guard` in `S2bC1` when the branch is amended (forgeries, rule 9b).
- **Honest controls.**
  - Today's stubs, ported with `d = 1`, keep every guard.
  - The two inputs below with `d` the norm cofactor. One example: for `e^{x²}/(x − σ)`, take
    `d = x² − σ²`. Then `d·top = x·t + σ·t`, and `N₀ = x² − 2` with `hs' = [−1]`. The parts are
    `x·t/(x² − 2)` and `t/(x² − 2)`.
- **Mutants for the trust base, brought with the pins when the branch is amended.**
  - the check without `N₀ ≠ 0`;
  - the check without `N₀`'s freeness clause;
  - `side d` dropped;
  - the parts as `fs`, not divided by `N₀`;
  - `n0` as `d`, without `rels`;
  - the identity without `d`.
- **Tests added (commit `04cc675d` on `adr64-n12`).** `Test/S2bRunE.lean` gains
  `e^{x²}/(x − √2)` and `e^{x²}/(1 + √2)`. Both are `sfIn`, and `runE` refuses both with `notFree`
  today. The file passes. Negative control: expecting `rel` fails. When `reduceTop` produces `d`,
  each flips from `refused notFree` to `rel`, with the part not elementary. This is not an
  `integral` ↔ `notElementary` flip, and it will be recorded here when it happens.

### 13.3 Next, after sign-off

1. Amend the branch to F4: definitions, the parts, and N1-S3's chain.
2. Port the stubs (`d = 1`) and add the forgeries above.
3. Bring the pins and mutants (trust base) for sign-off, then gate N1.2's first part together
   with `e4c1b60a`.
4. Then `splitLedger` and `gensOf` (Smith form), and `reduceTop` (computing `d` by norms).
5. Then the related-radical probe tests and N1-S4.

Raw lines so far: about 930 for (a), plus the F4 draft. Trigger: 7,000.

**Decision needed:** sign off the amended N1-D3 (`SplitCertR`'s `d`, `hs'`, `ks'`; `rels`, `n0`,
`parts`; the amended check), `radRoute`'s parts, and N1-S3's amended chain (`rad_setup`'s parts
conjunct; `radRoute_sound` unchanged).

### 13.4 F4 on the branch (2026-12-12; `adr64-n12`)

**The lead's decision (2026-12-12), verbatim:** "F4 (ADR 0064 §13) signed off: amended N1-D3
(SplitCertR with d, hs′, ks′; rels; n0 and parts from the same N₀), radRoute using sc.parts, and
N1-S3's chain via rad_setup. Proceed as listed: amend the branch, forgery tests, regenerated pins
and mutants (to me), gate with e4c1b60a, then splitLedger, gensOf, reduceTop, the probe tests and
N1-S4. Overnight rules still apply."

- **Code (`a2bf3c59`).**
  - `Rad.lean`: §13's texts (`SplitCertR` with `d`, `hs'`, `ks'`; `rels`; `SplitCertR.n0`;
    `SplitCertR.parts`; the amended check).
  - `IntegrateE.lean`: `radRoute` runs `sc.parts`.
  - `RanRad.lean`: in `rad_setup`, `hsum2`/`hsum3` become one lemma `hrels` (every relation
    combination with cofactors in `A` reads to 0). Then:
    - `ψ(d) = ψ(N₀)`;
    - `N₀` descends to `N₀'` with `ρ₀(N₀') ≠ 0` (`map_ne_zero`);
    - `ρ₀(N₀')·eval = Σ θ^e·ρ₀(f₀_e)`, which gives the parts `f₀_e/N₀'`.
  - The parts conjunct reads `sc.parts`. `radRoute_spec`, `split_parts_ne_nil` and both halves
    follow. `radRoute_sound`'s statement is unchanged.
  - Full build green (6052 jobs).
- **Tests (`2a434555`).**
  - The stubs are ported with `d = 1`.
  - `S2bC1`'s path runs `sc.parts`.
  - Honest controls, each passing:
    - `d = 1 + R₁` with `hs' = [1]`, which gives `N₀ = 1`, and `h` shifted by `top`;
    - `d = 2` with doubled numerators and cofactors, which gives `N₀ = 2`;
    - the radical-denominator forgery below with `σ_j` replaced by `2`.
  - Forgeries, each refused, each beside a passing sibling that differs only in the clause meant to
    refuse it:
    - `N₀ = 1 + R₁`: the identity holds, and the freeness clause refuses;
    - the zero split: `0·top = 0` holds, and `N₀ = 0` is refused;
    - `d = 0` with `N₀ = −R₁`: refused by freeness;
    - `d = 1 + R₁/σ_j` with `hs' = [1/σ_j]`: the identity holds and `N₀ = 1`, and the side
      conditions refuse;
    - wrong lengths of `hs'` and `ks'`;
    - `d = 2` alone.
  - `S2bC1`, `S2bC2`, `FFCanonRuns` and `S2bRunE` pass.
- **Trust base, for sign-off.**
  - `Test/S2bStatements.lean`: the `SplitCertR` and `SplitCertR.check` pins are regenerated from the
    code's text, with new pins `rels`, `SplitCertR.n0` and `SplitCertR.parts`. `radRoute`'s pin now
    runs `sc.parts`. The file compiles.
  - `scripts/test_s2b_statements.py`:
    - the derived-terms mutant moves to `rels`;
    - `radRoute`'s two existing patterns are updated;
    - new mutants: the check without `N₀ ≠ 0`, without `N₀`'s freeness, without `side d`, without
      `side hs'`, without the lengths of `hs'`/`ks'`, and the identity without `d`; `n0` as `d`; the
      parts undivided; `SplitCertR` without `d`; `radRoute` running `fs`.
    - In all there are 208 controls, every pattern unique. The run passed: "2 positive, 208 negative
      controls; 143 section positive controls; 353 compiles".
- **Size:** F4 is 221 insertions and 87 deletions under `Risch/` and `Test/` (estimate 150–300).
  (a) plus F4 come to about 1,240 raw lines, against the trigger of 7,000.

## 14. N1.2's producer in; a gap in N1-S4's signed scope (nested radicals) (2026-12-12; stop for sign-off)

**The lead's decision (2026-12-12), verbatim:** "F4 trust base 581da901 signed off. Preflight and gate
adr64-n12 (with e4c1b60a), then splitLedger, gensOf, reduceTop, the probe tests and N1-S4. Overnight
rules still apply."

### 14.1 What is in (branch `adr64-n12p`, on top of `adr64-n12`)

- **The gate** of `adr64-n12` (with `e4c1b60a` and `581da901`) was started after preflight passed;
  its result is reported separately.
- **`splitLedger` and `gensOf` (`190b40b7`).** `Risch/S2b/RadDyn.lean`:
  - `splitLedger` is the signed text.
  - `gensOf` computes a Smith form over ℤ, tracking the row transform `U` and `W = U⁻¹`. Column
    transforms are not kept, because `V` does not enter the generators.
  - It sets `d_t = N / gcd(N, s_t)`, takes generators `us = U_t mod ord(r_j)` with `n = d_t`, and
    derived symbols `cs = W_{j,t} mod d_t`, with `ms` integral.
- **`reduceTop` and `radDyn` (`85018208`).**
  - `FQ` substitution goes through `repCanon` and an `SP` evaluator (`fqSubst`, `lvSubst`).
  - **`reduceI`:** in `FQ (m + G)` with fresh `T_g`:
    1. Each dependent `σ_j` is replaced in turn by `φ_j = Π T^{cs}·w′_j`. The cofactor `k_j` is an
       exact division.
    2. Each `T_g`-polynomial is reduced modulo `T_g^{n_g} − w_g` by evaluate-and-divide. The cofactor
       is `h_g`.
    3. The box coefficients are read off, and `T_g ↦ θ_g` maps back.
  - A denominator that mentions a radical:
    1. `top = A/Dn`, with `Dn = clr top`.
    2. The coordinates `z` of `1/Dn` come by Gaussian elimination on `reduceI`'s columns.
    3. The multiplier is `d = Dn·Z`, so `N₀ = 1` (F4).
- **Wiring (`6f5349f3`; trust base `b279126e`, for sign-off).** C-D13's `relDyn` now has `radDyn` as
  its body. The full build
  passes: no proof depended on the empty body. The `relDyn` pin is updated, and there is a new
  `radDyn` pin. Three mutants (`relDyn` empty; `radDyn` without `reduceTop`; `radDyn` without the
  Smith-form generators) are added, and the `relDyn` mutant is re-targeted. The harness passed: "2
  positive, 211 negative controls; 144 section positive controls; 357 compiles".
- **Tests (`Test/S2bRadDyn.lean`).**
  - `gensOf` on built ledgers; `RadCert.check` accepts every result. The orders are the group's:

    | input | generators' orders |
    |---|---|
    | `√2` | 2 |
    | `2^{1/4}·√2` | 4 |
    | `√2·2^{1/4}` | 4 |
    | `√2·2^{3/2}` | 2 |
    | `2^{1/6}·2^{1/3}` | 6 |
    | `√2·√3` | 2, 2 |
    | `6^{1/2}·2^{1/4}` (`ℤ/2 × ℤ/4`) | 2, 4 |

  - The whole run with `radDyn`. Each answer is right. These are the three related-radical probes of
    §9 and §10:

    | input | answer |
    |---|---|
    | `√2·e^{x²}` | `rel [integral, notElementary]` |
    | `√2·2x·e^{x²}` | `rel [integral, integral]` |
    | `e^{x²}/(x − √2)` | `rel [notElementary, notElementary]` |
    | `e^{x²}/(1 + √2)` | `rel [notElementary, notElementary]` |
    | `2x·e^{x²}/(1 + √2)` | `rel [integral, integral]` |
    | `1/(x − √2)` | `rel [integral, integral]` |
    | `2^{1/4}·√2·e^{x²}` | part at `θ³` not elementary |
    | `√2·2^{3/2}·e^{x²}` | part at `θ⁰` not elementary |
    | `2^{1/6}·2^{1/3}·e^{x²}` | part at `θ³` not elementary |
    | `√2·√3·e^{x²}` | part at `θ₁θ₂` not elementary |

  - Negative controls, each refused:
    - an order doubled or halved;
    - a derived exponent or free factor changed;
    - a symbol left underived;
    - `reduceTop`'s multiplier dropped;
    - the multiplier's cofactors dropped;
    - a part or `h` changed.
- **Answers that changed (rule 14's record).** `Test/S2bRunE.lean`: `e^{x²}/(x − √2)` and
  `e^{x²}/(1 + √2)` were `refused notFree`; they are now `rel`, each part not elementary. No other test
  answer changed. `FFCanonRuns`, `S2bWide1`–`5`, `S2bSlow1`–`2` and `S2bC1`/`C2` pass unchanged. No
  `integral` ↔ `notElementary` flip.
- **Size:** about 520 raw lines for the producer, the wiring and the tests. N1.2 so far, including
  (a) and F4, is about 1,760, against the trigger of 7,000.

### 14.2 The gap: N1-S4's scope contains nested radicals, which the design refuses

N1-S4 (`integrateE_completeOn_N1`, signed 2026-12-11) states that every input in
`S2bInN1 = S2bIn ∧ NoWitRun` is decided. I measured 41 inputs with `runE` as wired
(`~/scratch/adr63/n12p/ProbeScope.lean`, three batches). Two are in scope and refused:

| input | `sfIn` | `hasW` | descent | run |
|---|---|---|---|---|
| `√(1+√2)·e^{x²}` | true | false | no | refused `notFree` |
| `(1+√2)^{1/3}·e^{x²}` | true | false | no | refused `notFree` |

- **Why.** The radicand `1 + √2` mentions a dependent symbol. The generator's `w` must be free of the
  dependent symbols (N1-D2's `depFree (freeMono ns)`), so no certificate passes, for any proposer.
  These are radical towers: the second radicand lies in the field of the first. The signed
  definitions cover one layer only, with every radicand in `F`.
- **Answered in the same batches**:
  - nested radicals that reduce to rational exponents: `√√2`, `√(2·√2)`;
  - radicands free of the radicals: `√(e+1)`, `√(log 2)`, `√(2/9)`;
  - `√4` and `8^{1/3}` (perfect powers; the answer claims nothing there, as decision N1-b);
  - `√(−2)`;
  - radicals beside other exps and logs, and in a denominator with an exp;
  - `log(√2)`;
  - integer relations among log-free exponents (the builder re-bases them, so the result is `gen`).
- **Not in scope** (`sfIn` false, or the builder refuses; out of `S2bIn ∧ NoWitRun`): `e^{√2·x}`,
  `log(x + √2)`, `2^x·√2`, `x^{1/2}`, `√(−1)`.

**Options:**
- **(G1′) An input-only restriction, recommended.**
  - `S2bInN1 := S2bIn ∧ NoWitRun ∧ noNestedRad e₀`.
  - `noNestedRad` says no `log` subterm's argument contains an `exp` whose argument contains a
    `log`; that is, no radicand contains a radical.
  - It excludes both measured failures. It also excludes `√√2`, `√(2√2)` and `log(√2)`, which do
    work, so it is sufficient, not exact.
  - Every measured in-scope input it keeps is answered.
  - Changes: N1-D7's text and N1-S4's scope (signed texts). No definition the run reads changes.
- **(G1) A run-level restriction.** Every ledger log entry's argument is free of the dependent symbols.
  This is exact, but not input-only, like `NoWitRun`.
- **(G2) Radical towers.**
  - Generators come in layers, each layer's radicands in the previous layer's field.
  - It needs N1-S2 per layer (Kummer over a field holding the earlier radicals), `HypRad`'s degree
    clause per layer, and a layered split and reduction.
  - It amends N1-D1/D2/D3/D6 again, and N1-S3.
  - My guess: 2,500–5,000 raw, beyond N1.2's trigger.

**Recommendation:** (G1′) for N1.2, with (G2) recorded as a later stage, as (a) was.

**Decisions needed:**
1. Sign off the wiring's trust base (`b279126e`: the `relDyn`/`radDyn` pins and the mutants).
2. The scope gap: (G1′), (G1) or (G2). With (G1′) or (G1), bring the amended N1-D7 and N1-S4 texts.

### 14.3 The lead's decision, and the amended texts for sign-off (draft `0064-draft/N1G1Draft.lean`)

**The lead's decision (2026-12-12), verbatim:** "Wiring trust base b279126e signed off. Scope gap:
N1-S4 on (G1), the exact condition (every log entry's argument free of the radicals); if cheap
(under ~300 lines), also prove noNestedRad ⇒ (G1)'s condition as an input-only corollary. Record
nested radicals (√(1+√2), (1+√2)^{1/3}) under the algebraic-constants item of the transcendental map,
not as an N1 gap. Bring the amended N1-D7 and N1-S4 texts."

- **The gate of `adr64-n12` passed:** merge `99124fb`, record `531da18d`, 44 m 38 s. (a), A1, F4,
  N1-S1/S1′/S3 re-established, and the trust bases `e4c1b60a` and `581da901` are on `main`.
- **The nested radicals** are recorded under the roadmap's algebraic-constants item (open item 4 of
  "Transcendental side"), not as an N1 gap.

**Two findings while writing (G1)'s condition** (measured with `runE` as wired, 7 more inputs):
- **"Every log entry's argument free of the radicals" is sufficient but not exact.**
  `log(√2 + e)·e^{x²}` violates it and is answered `rel`. Only the log entries that a radical's
  coordinates use enter a radicand `w_g` or a free factor `w′_j`.
- **A second refusal, outside the radicands.** `e^{x²+√2}` is `sfIn`, with no witness and no descent.
  It is refused because the exp generator `e^{x²+√2}` carries `√2` in the tower, so `radRoute`'s
  check that the tower is free of the dependent symbols fails. The certificate, the split and
  `freeE` all pass. `e^{√2}·e^{x²}`, `2^{√2}·e^{x²}` and `e^{1+√2}·e^{x²}` (a radical in a constant
  exponent) are answered.

So the exact condition has two parts. Both are proposed below.

**N1-D7′ (new) `RadFlatRun rep e₀`.** On every pass of pass 1 from every reached choice (as
`NoWitRun`), with the pass's ledger split as the run splits it (`splitLedger`):
- (i) the tower's generators are free of every dependent symbol;
- (ii) every log entry on which a dependent entry has a nonzero coordinate has an argument free of
  every dependent symbol.

**N1-D7 (amended)** `S2bInN1 rep e₀ := S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀`.

**N1-S4 (amended)** `integrateE_completeOn_N1`:
- The statement text is unchanged, with the scope through `S2bInN1`:
  `ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) (runE (towerBuilderFQ k) rep)` for
  every lawful `rep`.
- The docstring names `radDyn` as C-D13's body, now wired, and `RadFlatRun` among the proof
  obligations.

**Checks of the condition.** On the run's own ledger and tower (a proxy: `RadFlatRun` ranges over
every reached pass):

| input | (i) tower free | (ii) radicands free | run |
|---|---|---|---|
| `√2·e^{x²}` | yes | yes | `rel` |
| `√(1+√2)·e^{x²}` | yes | **no** | refused |
| `(1+√2)^{1/3}·e^{x²}` | yes | **no** | refused |
| `e^{x²+√2}` | **no** | yes | refused |
| `log(√2+e)·e^{x²}` | yes | yes | `rel` |
| `√(e+1)·e^{x²}` | yes | yes | `rel` |
| `e^{√2}·e^{x²}` | yes | yes | `rel` |
| `√√2·e^{x²}` | yes | yes | `rel` |

It separates every measured refusal from every measured answer. Whether it is exact on the whole
class is what N1-S4's proof settles. A further refusal it misses would come back here.

**The input-only corollary (`noNestedRad ⇒ RadFlatRun`): not cheap, so not built.**
- It would have to follow every reached pass of pass 1 and show what the builder puts into the tower
  and the ledger, from the input's syntax alone. That is the kind of builder invariant step 4's
  `NoWitRun` proofs needed (S4-S4).
- `noNestedRad` as in §14.2 would also need a second clause for (i): no radical in an exp argument
  that mentions `x`, as in `e^{x²+√2}`.
- My guess is 800–2,000 raw lines, well over the ~300 limit, so I have left it out. It can follow
  N1-S4 if wanted.

**Decision needed:** sign off N1-D7′ `RadFlatRun` (both clauses), the amended N1-D7, and N1-S4's
amended scope. Then I prove N1-S4 against them.

## 15. N1-S4 (2026-12-12; in progress)

**The lead's decision (2026-12-12), verbatim:** "Signed off: N1-D7′ RadFlatRun (clauses (i) and (ii)),
amended N1-D7 S2bInN1 := S2bIn ∧ NoWitRun ∧ RadFlatRun, and N1-S4's scope. Prove N1-S4. Separately,
record e^{x²+√2} (refused under clause (i)) as known debt: the same function as e^{√2}·e^{x²}, which
is answered; the cause is the builder keeping a radical constant inside an exp generator's argument.
Give a rough estimate for a builder fix that splits such constants into the ledger, making clause (i)
follow from the rest. No work on it now."

### 15.1 Known debt: `e^{x²+√2}` (clause (i))

- **The input.** `e^{x²+√2}` is `sfIn`, with no witness generator and no descent. It is refused
  `notFree` under `RadFlatRun`'s clause (i), so it is outside N1-S4's scope.
- **The same function, answered.** `e^{√2}·e^{x²}` is answered `rel`.
- **The cause.** ADR 0055's builder keeps the radical constant `√2` inside the exp generator's
  argument. The tower generator `e^{x²+√2}` then mentions a dependent symbol, and `radRoute`'s
  tower-freeness check fails. The certificate, the split and `freeE` all pass (§14.3).
- **A fix (not started).** When an exp argument has a constant summand that mentions a ledger symbol,
  the builder splits it off: a new exp ledger entry for `e^{c}`, and the generator for the rest. A
  radical then never enters the tower, so clause (i) follows from the rest of the scope.
- **Rough estimate: 600–1,500 raw.**
  - The builder change itself, in ADR 0055's signed definitions: 100–250.
  - Re-establishing what reads the builder's tower and ledger invariants: TB-S8's completeness on
    `sfIn`, (Sat), and step 4's `NoWitRun` proofs (S4-S4), 500–1,250.
  - Unscoped, and it needs sign-off as a builder amendment.

### 15.2 The proof plan (branch `adr64-n12p`)

- **Assembly.** This is C-S2's proof (`runE_total`), plus a third case for `S2bInN1`:
  - the builder builds (TB-S8 on `sfIn`) and gives no witness (`buildFQ_noWit_cert`, from
    `NoWitRun`);
  - a descent gives `ranAbs`, and a certified-free ledger gives `ranGen` (`fromBuilder_decided₂`);
  - otherwise `relRoute` takes `radRoute`'s candidate, and its parts are decided by
    `rischDyn_decided` on the regular tower.
- **The new obligation: `radDyn`'s candidate passes `radRoute`'s four checks.**
  1. **`RadCert.check`.** The Smith form's invariants: `S = U·M·V` diagonal, `U·W = 1`, with `U` and
     `W` integral. From them come the generators' and derived symbols' exponent identities and
     integrality. Each `w_g` and `w′_j` is free by `RadFlatRun` (ii).
  2. **`SplitCertR.check`.**
     - In `FQ (m+G)` the identities hold by construction: each cofactor is an exact quotient, so
       the telescoping identities are field identities.
     - What needs proof: `fqSubst f` is a ring map wherever the denominators survive `f`
       (`spEval` agrees with `MvPolynomial.eval₂` on `denK`, through `toFrac` and the lawful
       `repCanon`); `lvSubst` lifts it through `LvlK`; and the side conditions. A ring combination
       of elements with free denominators has a free canonical denominator, by `CanonUnique`.
     - For F4, the solve is nonsingular: `Dn` is not a zero divisor in `F[θ]/(rels)`.
  3. **The tower is free of the dependent symbols:** `RadFlatRun` (i), carried from pass 1's
     states to the run's output, as step 4 carried `NoWitRun` (S4-S4).
  4. **`freeE` on the free entries:** the free sub-ledger is ℚ-independent by `splitLedger`'s
     construction (`qindep_of_spanQS_none`; log symbols are distinct), then `freeE_complete`.
- **Revised estimate: 2,500–4,500 raw**, up from 1,400–3,400 at §7.3/§9. The substitution theory and
  the canonical-denominator lemma were not in the earlier count. N1.2 so far is about 1,760, so the
  total stays under the trigger of 7,000 at the top of the range, but only just.

### 15.3 Stop: a third gap in N1-S4's scope, and the proof's real size (failed approach, for decision)

No N1-S4 code has been written yet. The plan above met two problems before any was.

**(1) A third gap: a perfect-power radicand with the radical in a denominator.** Measured with `runE`
as wired:

| input | in `S2bInN1` | run |
|---|---|---|
| `e^{x²}/(√4 + 2)` | yes (`sfIn`, no witness, `RadFlatRun`: radicand 4 free, tower free) | refused `notFree` |
| `1/(√4 + 2)` | yes | refused `notFree` |
| `e^{x²}/(x + √4 + 2)` | yes | `rel` |
| `e^{x²}/(8^{1/3} + 2)` | yes | `rel` |
| `e^{x²}/(√2 + 1)` | yes | `rel` |

- **Why.** With `w = 4` a square, `F[θ]/(θ² − 4)` is not a field, and `θ + 2` is a zero divisor in
  it. F4 needs `d` with `d·top` having free denominators and `d = N₀ + relations`, `N₀` free and
  nonzero. Such a `d` would make `θ + 2` invertible modulo the relations, so none exists, for any
  proposer.
- The certificate format also cannot say `√4 = 2`. The ledger has `log 4` and no `log 2`, so the
  exponent identities cannot write `½·log 4` as an integer combination.
- `8^{1/3} + 2` is not a zero divisor (−2 is not a cube root of 8), so it is answered.
- **The exact condition.** The route can always succeed exactly when `F[θ]/(rels)` is a field (the
  symbolic Kummer condition). `HypRad`'s degree clause is the same condition at the reading; where it
  fails the answer already claims nothing (decision N1-b), but completeness still needs an answer.
- **Fixes.**
  - A third scope clause: the Kummer condition, a run-level Prop.
  - Or a ledger change that writes perfect-power radicands through their roots: integer `log`
    arguments factored, which is amendment Q's territory (N1.3).

**(2) The proof is larger than §15.2 estimated.** `SplitCertR.check`'s side conditions read the
canonical representation of each produced element, at every tower level. Completeness therefore needs
the converse of what soundness used (`lvl_mem_closureS`): an element of the ring generated by the
free sub-levels and the dependent symbols has free canonical denominators at every level.
- At the coefficient level this follows from coprimality: `CopCert.check_sound` and the UFD give
  "the canonical denominator divides every denominator". I checked this route.
- At the tower levels, the canonical denominator is a monic factor over `FQ` of a polynomial over the
  free subfield. That it lies over the free subfield is a Gauss-type fact: a field is algebraically
  closed in a purely transcendental extension. It is needed at each level of `LvlK`, together with
  the substitution `T ↦ θ` as a partial ring map through `LvlK`'s canonical forms.
- F4's solve also needs a reading-based argument that `Dn` is not a zero divisor, which is (1) again.
- **Revised estimate for N1-S4: 3,500–6,000 raw**, against about 5,240 left under the trigger. The
  earlier figures (1,400–3,400 at §9, 2,500–4,500 at §15.2) did not count the tower-level canonical
  forms.

**Options:**
- **(Q1) Land N1.2 now and make N1-S4 its own stage (recommended).**
  - Gate `adr64-n12p` as it stands: the producer, the wiring and the tests, with the trust base
    signed off (`b279126e`). Soundness holds for any proposer (N1-S3), so every answer is sound.
  - The README's completeness claim stays at `S2bInW₂` (C-S2 as merged) until N1-S4 lands.
  - N1-S4 then gets its own design pass first: the Kummer clause or Q for gap (1), and either the
    canonical-form theory, or a certificate amendment that lets the split carry its denominators as
    witnesses so completeness avoids the tower-level canonical forms.
- **(Q2) Continue N1-S4 now**, with the Kummer clause added to the scope (signed text) and the
  trigger raised for the revised estimate.
- **(Q3) Continue, restricting N1-S4 to `top` free of radical denominators** (F4's branch out of
  completeness). This removes gap (1) and the solve, but not the tower-level canonical forms (the
  cofactors still have them), so it saves perhaps 500–1,000.

**Decisions needed:**
1. Q1, Q2 or Q3.
2. Gap (1): the Kummer scope clause, or leave it to amendment Q (N1.3).

### 15.4 Known debt: radical constants inside exp and log generators (2026-12-12)

**The lead's decision (2026-12-12), verbatim:** "Drop (R); keep RadFlatRun clause (i) as signed.
Record one known-debt entry for the family "radical constants inside exp and log generators"
(e^{x²+√2}, log(√2·x), 1/(x·log(√2x)) which is elementary), pointing at the algebraic-constants item,
with the R-restricted (300–500) and log split (700–1,200) estimates and the Walk0 obstruction. Keep the
WIP commit 020dab10 as reference. Proceed with (Q) alone (budget 2,500 raw, checkpoint halfway), then
N1-S4's design pass."

This entry replaces §15.1; ADR 0055 amendment QR's (R) is dropped (ADR 0055, QR.4).

- **The family.** A radical constant (a dependent exp entry's symbol) inside an exp or log generator's
  datum. Each input below is `sfIn` with no witness generator. `RadFlatRun`'s clause (i) excludes it from
  N1-S4's scope, and the run refuses it `notFree`. Measured on `adr64-n12p` (`b279126e`) on
  2026-12-12; clause (i) was evaluated on the trace's final pass-1 state:

  | input | answer | clause (i) | note |
  |---|---|---|---|
  | `e^{x²+√2}` | `refused notFree` | fails | the same function as `e^{√2}·e^{x²}`, answered `rel` |
  | `log(√2·x)·e^{x²}` | `refused notFree` | fails | |
  | `1/(x·log(√2·x))` | `refused notFree` | fails | **elementary**: `log(log(√2·x))` |
  | `log(√2·x)/(x − √2)` | `refused notFree` | (not measured) | |
  | `e^{x²}/(x − √2)` (control) | `rel` | holds | |

- **The cause.**
  - Exp: the builder's `try2` keeps the constant `q` in the generator when `q` is outside the ledger
    exponents' ℤ-span.
  - Log: `genL` pushes the log's whole argument `v` (`Risch/TB/Check.lean`, `walkC`'s `.log`/`.genL`
    case), so `log(√2·x)`'s generator datum is `σ·x`.
  - `sfIn` admits both. A log argument may be a constant times an `x`-term, and an exp argument may
    have an `x`-free summand.
- **Where it belongs.** Roadmap item 4, algebraic constants (`notes/2026-11-21-roadmap.md`), next to
  the nested constant radicals.
- **Fix 1: (R) restricted, 300–500 raw** on top of the WIP. This is ADR 0055 amendment QR's (R),
  dropped (reference: branch `adr55-qr`, commit `020dab10`).
  - **What the WIP does.** It adds `hasDepExp` and a `tryR` branch to `bstep`'s exp case: a new exp
    ledger entry for `q`, which is then dropped by `genE`. It repairs the proofs this broke in `Fuel`,
    `CrossPass`, `CrossPassStep`, `L17`, `SF` and `Support`, about 340 lines with no `sorry`.
  - **The Walk0 obstruction.** `Walk0.bstep_W`, TB-S8's realization walk, stays open. Its shadow
    model computes every ledger exponent's realization from the input (`chAct`). The new entry's
    exponent is `q = constOfK(v − ι(v₀))`, the difference between the run's value and the `K₀`
    mirror's. The shadow cannot express that difference. On a generic constant field it is not
    determined by the symbols' values either: `WInv` fixes `F` only on `ι(K₀)` and on the `σᵢ`.
  - **The fix.** Fire only when `q` is a ℚ-combination of the ledger's symbols, which the run tests by
    `spanQS`. The shadow's entry is then `Σ rᵢ·sᵢ`.
  - **What it covers and what it leaves.** It covers `e^{x²+√2}` and `e^{x²+√2/3+√3}`, but not
    non-linear constants such as `e^{x²+1/(1+√2)}`. It does nothing for logs.
- **Fix 2: the log split, 700–1,200 raw.**
  - **The idea.** Split `log(c·u)` into `log c` in the ledger plus a generator `log u`; this mirrors
    (R).
  - **Why it costs.** `log(c·u) = log c + log u` holds only up to `2πik`. TB-S8's realization runs
    with zero log shifts, so the safe form gives `log c` a fresh log entry, as `logConstAnn` does
    after witness generators. That entry is ℚ-dependent on `½·log 2`, which puts a relation inside
    the ledger, and `radRoute` must then handle it.
  - **Parts of the estimate:**
    - a checker annotation and visit case: about 40;
    - a new case in each proof that cases on `genL` (36 files mention it): 300–500;
    - the builder: about 80;
    - pins and tests: about 80;
    - the interaction with `radRoute`: unknown.
  - It is a certificate-language change, so it needs sign-off.

### 15.5 Known debt: a saturated rational log basis (amendment QR's (Q), dropped; 2026-12-12)

**The lead's decision (2026-12-12), verbatim:** "(Q) dropped. Record it as known debt together with the
(R) entry, with the exactOK/lone-odd-use obstruction and the 300–700 estimate for (a); note in ADR
0055 that both builder normalizations for algebraic constants hit deep invariants (Walk0's model for
R, exactOK for Q), pointing at the algebraic-constants item. Keep 031b1054 as reference. Next: N1-S4's
design pass, with perfect-power radicands handled by a run-side perfect-power test in FQ (covering
rational and non-rational alike) as the starting preference; also consider denominators carried as
certificate witnesses. Stop for sign-off."

This entry sits beside §15.4. Both are builder normalizations of algebraic constants, and both belong
to roadmap item 4 (algebraic constants).

- **What (Q) was.** When a log constant `κ₀` is a positive rational outside the span of the ledger's
  rational log bases, `logConstAnn` would add one entry `log g` and not `log κ₀`. Here
  `κ₀ = g^c·Π bᵢ^{λᵢ}` with `c` maximal, computed from prime exponent vectors and checked exactly. The
  entry enters its position with coefficient `c`. There is no restart, and each position still adds
  at most one entry.
- **The WIP.** Branch `adr55-q`, commit `031b1054` (pushed; reference only; not green), about 220
  lines with no `sorry`.
  - The builder helpers `satStep` and `qSat`.
  - The re-basing equivariance in `CrossPassLog` (`ratOfK_map`, `qSat_map`, `qSat_some`).
  - The build stops at `L17`.
- **The obstruction: `exactOK`'s lone odd use.**
  - The checker (`Risch/TB/Check.lean`, `exactOK`, signed) lets a log entry be exact only when some
    visit uses it alone among the log entries with an odd coefficient.
  - A (Q) entry created with an even `c` fails this test: `√4`, `√9` and `√18/√2` all have `c = 2`.
    `setFlags` then makes the entry absolute.
  - N1's certificates refuse absolute entries: `S2b/Rad.lean` excludes them as radical bases, and
    `S2b/Rel.lean` allows only zero coefficients on them. So (Q) gives N1 nothing on the inputs it
    was meant for.
  - In addition, a later exp generator using the entry with an odd coefficient would fail `absOK`.
    That would be a new refusal; no such input was constructed.
  - The same rule is pass 1's invariant (`L17`'s `LInv`), which `pass1_cert_ok` uses.
- **A second, internal gap.** Walk0's realization needs "positive rationals lie in `S.P`". The
  abstract `ExpLog` axioms do not give it: `E(X/2)` may be `−2`. It holds at `cS r`, where the
  concrete statements instantiate `S`. So an internal hypothesis would carry it, with no signed text
  changed.
- **Fix (a): 300–700 raw** on top of (Q)'s remainder (my guess).
  - Amend `exactOK` so that an exact log entry whose value is a positive rational needs no odd lone
    use. `posOK` already admits a rational factor (`a = q·bⁿ`, `n` odd), and TB-S7 can show directly
    that such a value lies in `Pc r`.
  - Then re-establish `L17`, `CompleteOn` and `Absorbed`, and regenerate pins and mutants.
  - It is a certificate-language change, so it needs sign-off. Whether any soundness proof uses the
    lone odd use was not checked.
- **What replaces it.** N1-S4's design pass handles perfect-power radicands, rational and
  non-rational alike, with a run-side perfect-power test in `FQ` (the lead's starting preference).


## 16. N1-S4's design pass (2026-12-12; docs only, for sign-off)

**The lead's instruction (2026-12-12), verbatim:** "Next: N1-S4's design pass, with perfect-power
radicands handled by a run-side perfect-power test in FQ (covering rational and non-rational alike)
as the starting preference; also consider denominators carried as certificate witnesses. Stop for
sign-off."

N1-S4 (`integrateE_completeOn_N1`, scope `S2bInW₂ ∨ S2bInN1`, signed) has the two open problems of
§15.3:
- **(1)** perfect-power radicands with a zero-divisor denominator (`e^{x²}/(√4 + 2)`, refused today);
- **(2)** the split check's side conditions read canonical forms at every tower level, so its
  completeness needs a Gauss-type theory of canonical denominators.

Sections 16.1–16.2 take (1); 16.3 takes (2); 16.4 gives the plan and the estimate.

### 16.1 Survey (before estimating)

- **What a refusal means.** `ExpCompleteOn.refused_meaning`: a refusal that is not the builder's
  means `¬ (ValidC e₀ ∧ S e₀)`. So every input in the scope with a zero-divisor denominator must be
  answered, or the scope must exclude it.
- **What `Decided` needs** for `ranRel`: every part `integral`, or some part `notElementary`.
- **Existing tests for perfect powers and roots:**
  - `isPowQ` with `natRootExact_complete` (`S2b/Irr.lean`): complete for `p`-th powers in `ℚ`.
  - `nthRootCK` with `nthRootCK_sound`/`nthRootCK_complete` (`S2b/K1/B1Spec.lean`): `N`-th roots in
    `LvlK K₀ k` **up to a constant of `K₀`**, complete. It is not a test in `FQ m` itself, which is
    the constants.
  - `irrCheck_sound` (`S2b/Irr.lean`, ADR 0051 S2b-C1): certifies, by evaluation at a point, that
    `β ∈ FQ m` has no `p`-th root. It has no completeness theorem.
- **Mathlib (from §7.1):** Kummer's criteria for one radical (`X_pow_sub_C_irreducible_of_prime`,
  `X_pow_sub_C_irreducible_iff_of_odd`, `…_of_prime_pow_of_ne_two`). There is no degree theorem for
  several radicals at once (Kneser).
- **What the certificate fixes and what the reading fixes.**
  - `RadGen.check` checks exponent identities over the ledger, so a radicand `w_g` is always a ledger
    product `Π bᵢ^{nsᵢ}`.
  - `HypRad` reads the dependent symbols through the ledger in an arbitrary structure `S`. There a
    radical is any root of its relation. At `cS r` with exact log entries it is the positive real
    root.

### 16.2 (1) Perfect powers: the run-side test, and what it needs

**Finding 1: a certified perfect power falsifies `HypRad`'s degree clause.**
- If `w_g = u^p` with `u ∈ F` and `p | n_g`, then `Xⁿ − u^p` has the factor `X^{n/p} − u` over `F`.
- So `[F(θ_g) : F] < n_g`, and the box monomials are linearly dependent over `κ'(F)` at every
  reading.
- Then every `ranRel` answer is vacuously true there. Decision N1-b (b), "the answer is given, but
  its hypothesis is false", is that case.
- A perfect-power test is therefore useful only if it changes the certificate, so that the answer
  claims something.

**Finding 2: a meaningful reduced answer must pin the root.**
- `θ_g^{n/p} = ζ·u` for some `p`-th root of unity `ζ`, and nothing in the ledger fixes `ζ`. Example:
  `E(½·Lg 4)` may be `−2` in an abstract `ExpLog`, as found for (Q) (§15.5).
- At real readings the radical is the positive root, so `ζ = 1` for odd `p`, and `ζ = sign(u)` for
  `p = 2`.
- A reduced certificate therefore needs a sign witness `s ∈ {±1}`, with a `HypRad` clause: the
  reading takes `θ_g^{n/p} = s·u`.
  - For `u ∈ ℚ` the run takes `s = sign(u)`. The clause then holds at every real reading.
  - For `u` that depends on the parameters (`√((c−3)²)`), the answer holds where `s·u > 0`. That is
    non-empty for either sign, so non-vacuity is kept.

**Design PP (the starting preference).** Saturation inside N1's certificate, not in the builder.
That avoids both QR obstructions: Walk0's model and `exactOK`.
- **N1-D1/D2 amended.** `RadCert` gains extra free bases `(u_t, p_t, ns_t, s_t)`, all witnesses. The
  run checks:
  - `u_t^{p_t} = freeMono ns_t` exactly in `FQ m`;
  - `u_t` free of the dependent symbols and nonzero;
  - `s_t ∈ {±1}`.

  The exponent identities are taken over the ledger extended by the formal exponents
  `(1/p_t)·Σ ns_{t,i}·aᵢ`. The Smith form runs over the extended lattice.
- **Effect.** `√4`: base `u = 2`, `p = 2`, from `w = 4`. The generator's order drops to 1, so the
  dependent symbol is derived with free factor `s·u = 2`. Then `top = e^{x²}/4`, F4 is trivial, and
  the answer is `rel`, not elementary. `√18/√2`: base `u = 6` from `w = 36`. `√((e+1)²)`: base `e+1`.
- **N1-D6 amended.** `HypRad` gains the clause `S.E((1/p_t)·Σ ns_{t,i}·ãᵢ) = s_t·ψ(u_t)` for each
  extra base, where `ãᵢ` are the ledger exponents as the reading takes them.
- **The test (untrusted producer).** For each element `Π_g w_g^{e_g}` of the box group and each prime
  `p | ord`, it looks for a `p`-th root in `FQ m`, and for `4 | n` it also tests `−4·u⁴`. It covers
  rational and non-rational radicands alike.

**Finding 3: PP's completeness needs a degree theorem for several radicals.**
- N1-S4 must show the run answers every input in scope. After PP, the run's algebra
  `F[θ]/(rels)` must be a field, or F4's solve fails as in §15.3.
- "No perfect power in the box group (and no `−4u⁴`) ⇒ a field" is **Kneser's theorem**, with its
  cyclotomic side conditions. It is not in Mathlib (§7.1).
- Mathlib's one-radical criteria cover one generator of prime, odd or prime-power order. They do not
  cover several generators: `√2·√3`, `2^{1/4}·√3`, or `√18/√2` before saturation.
- The test's own completeness is also needed: if a `p`-th root exists in `FQ m`, the producer finds
  it. That is multivariate root extraction over `ℚ(c₀, …, c_m)`. `nthRootCK_complete` (one variable
  per level, up to a constant) and `natRootExact_complete` (the constant) may compose into it. That
  composition is not checked.

**Design K (the alternative): a Kummer scope clause.**
- N1-D7 amended: `S2bInN1 := S2bIn ∧ NoWitRun ∧ RadFlatRun ∧ KummerRun`.
- `KummerRun` says that on every pass of pass 1 (as `RadFlatRun`), the split ledger's radical
  algebra has no zero divisors.
- Inputs it excludes are refused `notFree`, which `refused_meaning` allows. Measured so far, those
  are only zero-divisor denominators over perfect powers.
- Completeness then has F4's solve from the field property directly: Gaussian elimination over a
  field.
- **Cost: 100–300.**
- **What it loses:** `e^{x²}/(√4 + 2)`, `1/(√4 + 2)` and `e^{x²}/(√((e+1)²) + e + 1)` stay refused.
  The perfect powers without such a denominator (`√4·e^{x²}`, `8^{1/3}·e^{x²}`) stay answered
  vacuously, as today.

**Estimates (raw; my guesses):**

| piece | PP | K |
|---|---|---|
| definitions (N1-D1/D2/D6 or N1-D7) and pins | 300–600 | 50–150 |
| N1-S1/S3 re-established for extra bases and the sign clause | 300–700 | — |
| the test in `FQ m` and its completeness | 500–1,200 | — |
| the degree theorem (Kneser, or Mathlib's one-radical cases plus a restriction) | 1,000–2,500 | — |
| completeness's use (F4's solve from the field property) | 100–300 | 50–150 |
| **total** | **2,200–5,300** | **100–300** |

PP with Kneser is about the size of N1-S5 (Mordell; §7.3: 800–2,000), which it would share Kummer
machinery with.

### 16.3 (2) Denominators carried as certificate witnesses

**Today.** `SplitCertR.check`'s side conditions read canonical forms:
- `side x` reads `denCoeffs n x` (depFree) and `coeffsF n x` (depDenFree);
- the parts' `coeffsF` must be depFree, and so must `N₀`'s.

Soundness used one direction (`lvl_mem_closureS`). Completeness needs the converse at every tower
level: an element of the ring generated by the free sub-levels and the dependent symbols has free
canonical denominators. That is §15.3's Gauss-type fact, the bulk of its 3,500–6,000.

**Design W: structured witnesses.**
- Each of `fs`, `hs`, `ks`, `d`, `hs'`, `ks'` is given as a polynomial in the dependent symbols,
  with coefficients in the **free tower**: `LvlK` over the constants without the dependent symbols,
  the field `rad_setup` already descends to.
- The run computes `x := Σ_e σ_D^e·ι(c_e)` (`ι` the inclusion, `LvlK.mapRH`) and checks the
  identities as today.
- **Freeness holds by type.** Every side condition and freeness clause is dropped, except `N₀ ≠ 0`
  (`N₀` is now free by construction).
- **Soundness gets simpler.** `ψ` reads `ι(c)` as `ρ₀(c)`, which `rad_setup` already proves. The
  descent of the parts to `K'` disappears.
- **Completeness.** The producer computes in the free tower with formal radicals: the box algebra
  `K'[θ]/(θ_g^{n_g} − w_g)`. The cofactors are exact quotients there. No canonical form of a
  big-field element is read, except one, `top`.
- **The one remaining risk: `top` itself.** The producer must write `top`, the checker's value in
  the big field, over the free tower.
  - My plan is a mirrored walk: the input evaluated again in the box algebra over the free tower,
    with a simulation lemma that the mirror maps to `top`. Step 4's and TB-S8's walks prove
    simulations of this kind.
  - Division by an element that mentions a radical is where (1) enters. In a field (K, or PP's
    saturated algebra) the inverse exists, and the mirrored walk computes it.
  - Whether the simulation avoids canonical forms entirely is not checked. If it does not, W saves
    less.
- **Rule 9c.** The witnesses are the coefficients. `top`, the radicands and `N₀` are still computed
  by the run.
- **What changes.**
  - N1-D3 (`SplitCertR`, its check, `rels`, `n0`, `parts`) and `radRoute`'s parts. These are signed
    texts.
  - The pins and the 208 + 3 mutants regenerated.
  - N1-S3's chain via `rad_setup`. Its statement is unchanged.

**Estimates (raw; my guesses):**

| piece | C (canonical forms, §15.3) | W |
|---|---|---|
| N1-D3 amended, pins, mutants, forgeries | — | 200–400 |
| N1-S3's chain re-established | — | 200–500 |
| the split's completeness | 2,000–3,500 | 900–2,200 (producer over the free tower, the mirrored walk, its simulation) |
| **subtotal** | **2,000–3,500** | **1,300–3,100** |

### 16.4 The plan and the estimate

N1-S4's other pieces are unchanged from §15.2:
- assembly as C-S2's third case: 300–600;
- `RadFlatRun` carried to the run's output: 300–800;
- `RadCert.check`'s completeness (the Smith form's invariants): 300–700;
- `freeE` on the free entries: 200–500.

Together, 1,100–2,600.

| plan | (1) | (2) | N1-S4 total | against the 5,240 left under the trigger |
|---|---|---|---|---|
| **K + W (recommended)** | 100–300 | 1,300–3,100 | **2,500–6,000** | inside at the midpoint |
| PP + W | 2,200–5,300 | 1,300–3,100 | 4,600–11,000 | over |
| K + C | 100–300 | 2,000–3,500 | 3,200–6,400 | inside at the midpoint |
| PP + C | 2,200–5,300 | 2,000–3,500 | 5,300–11,400 | over |

**Recommendation: K + W.**
- K closes (1) for completeness at 100–300.
- PP is the right long-term fix, and stays debt. It goes under roadmap item 4 beside §15.4–§15.5,
  with its estimate. Most of its cost is a Kneser-type degree theorem that N1-S5 (Mordell) would
  partly share, so it fits best with N1.3.
- W is preferred to C because it trades the tower-level canonical-form theory for a producer over
  the free tower with a simulation lemma. That is a shape step 4 and TB-S8 have already proved, and
  it also simplifies N1-S3. Its risk is the mirrored walk for `top` (§16.3).

**Pre-sign-off checklist rows this design adds** (to be backed by `#guard`s when built):
- **K.** An input in `S2bIn ∧ NoWitRun ∧ RadFlatRun` that fails `KummerRun`
  (`e^{x²}/(√4 + 2)`): refused, with `refused_meaning` holding. A control just inside
  (`e^{x²}/(√2 + 1)`): answered `rel`. A perfect power without a zero-divisor denominator
  (`√4·e^{x²}`): still answered.
- **W, forgeries.**
  - A coefficient list of the wrong length.
  - A structured `d` with `N₀ = 0`.
  - A coefficient that makes the identity fail by a relation multiple.
  - `σ_D` exponents beyond the box.

  Each sits beside a passing sibling.
- **W, degenerate witnesses.** All coefficients zero (`N₀ = 0`, refused); `d = 1` with zero cofactors
  (today's stubs, ported).
- **Conservativity (checklist item 11).** No routing change: `radRoute`'s candidate filter is
  unchanged. The `S2bRunE`/`S2bRadDyn` answers must stay as they are, including the producer-answered
  `rel` rows of §14.1.

**Decisions needed:**
1. **(1):** K (the Kummer scope clause; amends N1-D7 and N1-S4's scope, signed texts), or PP (amends
   N1-D1/D2/D6; Kneser), or another split.
2. **(2):** W (structured witnesses; amends N1-D3 and `radRoute`'s parts) or C (canonical-form
   theory, no signed change).
3. With K and/or W, I bring the amended texts as a draft (`0064-draft/N1S4Draft.lean`), compiled
   against `main`, with the checklist rows above. That is before any proof work.

### 16.5 The lead's decisions (2026-12-12)

**Verbatim:** "Gap (1): K (scope clause: the radical algebra is a field); PP to known debt alongside
N1.3 (both need degree theorems). Gap (2): W, after a time-boxed spike (half a day or so) on its
risk: write the mirrored walk for 2–3 inputs and start the lemma mapping it to the checker's top; if
it avoids canonical forms, W; otherwise the canonical-form theory. Then bring the amended texts
(N1-D7/N1-S4 scope for K, plus N1-D3/radRoute for W if chosen) as a draft compiled against main."

**Known debt: PP**, the perfect-power reduction of §16.2, at 2,200–5,300 raw. It is filed with N1.3
(non-vacuity, Mordell), since both need a degree theorem for several radicals. Until then,
`KummerRun` excludes perfect-power radicands with a zero-divisor denominator from N1-S4's scope.
**(Added at §16.20, the lead 2026-12-13.)** Visit order alone can push an input outside N1: in
`8^{1/6}·2^{1/2}·e^{x²}` the ledger's log entry is `log 8`, so the generator is `θ⁶ = 8`, `T⁶ − 8` is
reducible and `KummerRun` fails. In `2^{1/2}·8^{1/6}·e^{x²}` the entry is `log 2` and the generator
`θ² = 2`, inside N1 (§16.19's table, run through the builder). PP closes both routes.

### 16.6 The W spike: the mirrored walk avoids canonical forms (draft `0064-draft/N1S4Spike.lean`)

**What was built.** The file compiles against `main` (`c2a9f9bc`) with no `sorry`; it is about 440
lines.
- **The structured ring.** `R = LvlK K' n [σ_D]` is sparse, with exponent vectors aligned with `D`.
  `K'` is `subD m D`: `FQ.otherSubD` with a computable structure. `FQ.otherSubD` is a
  `Subfield.closure`, so the field instance on its subtype does not compile; `subD_eq` shows the two
  are the same subfield.
- **The inclusion** `ι_R` (`RP.emb`): `σ_v ↦ cst (fvar v)`, coefficients by `LvlK.mapF`.
- **The mirrored walk** (`mvisit`, `mwalk`) repeats `visitC`'s value computations on pairs `(A, B)`.
  - Plain nodes are field operations.
  - Constants are split over `σ_D` from any checked representative (`constRP`, `splitSP`).
  - Pushes lift the pairs, with the step datum descended.
  - `genE`, `rwE` and `rwL` read the mirrored tower's `θ`/`ρ` and the ledger's constants, split
    the same way.

**Result**, `ι_R(A)/ι_R(B)` against the checker's `top`:

| input | `D` | level | mirror = `top` |
|---|---|---|---|
| `√2·e^{x²}` | 1 symbol | 1 | yes |
| `e^{x²}/(x − √2)` | 1 | 1 | yes |
| `1/(x − √2)` | 1 | 0 | yes |
| `e^{x²}/(1 + √2)` | 1 | 1 | yes |
| `√2·√3·e^{x²}` | 2 symbols | 1 | yes |
| negative control: the mirror of `e^{x²}/(x − √2)` doubled | 1 | 1 | **no** |

**The lemma, started (proved, no `sorry`):**
- `emb_add`, `emb_neg`, `emb_c`, `emb_mul` (on well-formed exponent vectors) and `emb_up`. So `ι_R`
  is a ring map that commutes with the level inclusion.
- The value invariant `Rel v (A, B)`: `ι_R A = v·ι_R B` and `ι_R B ≠ 0`. It is kept by `·`
  (`Rel.mul`), `+` (`Rel.add`), `⁻¹` (`Rel.inv`), free constants (`Rel.c`) and `up` (`Rel.up`).
- `split_eval` (with `mono_modify` and `split_len`): a constant's split over `σ_D` is exact,
  `Σ σ^e·c_e = s`.

**Where canonical forms remain.** None at the tower levels.
- **Values** go through `ι_R`, a ring map from a typed ring. No canonical denominator of a level
  element is read.
- **Constants** are split from any checked representative (`FQOps.rep?`). Only its evaluation is
  used, not its canonicity. What remains is linking `spToFQ` to `FQ.mk`'s value through
  `mk_eq_evF`. That is coefficient level and routine.
- **Tower data.** The proof's mirror takes its tower from the run's tower, descended. The descent
  reads the tower's coefficients, which is exactly `RadFlatRun` (i) (`towerFreeOfVar`): a signed
  scope clause, already a hypothesis of N1-S4. The descent lemma is the one `rad_setup` uses.

  The prototype instead descends its own pairs by a degree-0 test. That passes on these inputs but
  would need cancellation in general, so the proof does not use it.

**Left for the lemma:**
- the push and ledger visits (`genL`, `genE`, `rwE`, `rwL`) against the descended tower;
- the fold over `walkC`;
- the `spToFQ`/`FQ.mk` link.

My guess is 400–800 raw. That is inside §16.3's 900–2,200 for W's completeness, which also counts
the producer over the free tower.

**Decision rule applied:** the mirrored walk avoids tower-level canonical forms, so **W**.

### 16.7 The amended texts, for sign-off (draft `0064-draft/N1S4Draft.lean`)

The draft compiles against `main` (`c2a9f9bc`). The names carry a `K`/`W` suffix; on the branch they
replace the signed ones.

**K:**
- **N1-D7″ `KummerRun` (new).** On every pass of pass 1 from every reached choice (as
  `RadFlatRun`), with the pass's ledger split by `splitLedger` and the run's Smith-form generators
  `gensOf` (C-D13's signed body): there are radicands `w_g` in the free field `F` (N1-D6's
  `freeField`), equal to the generators' `freeMono` values, with `F[T_g]/(T_g^{n_g} − w_g)` a field
  (`IsField` of the quotient of `MvPolynomial`).
  - It reads the run's own generators, as `RadFlatRun` reads `splitLedger`.
  - A version independent of the generators is possible. It would need the algebras of two Smith
    bases shown isomorphic, about +200–400. I recommend the run's generators.
- **N1-D7 (amended):** `S2bInN1 := S2bIn ∧ NoWitRun ∧ RadFlatRun ∧ KummerRun`.
- **N1-S4:** the statement text is unchanged; the scope goes through the amended `S2bInN1`.
  `RadFlatRun` is reproduced verbatim from `N1G1Draft.lean` (signed at §14.3).

**W:**
- **N1-D3a `subD` (new):** `FQ.otherSubD` with a computable structure (`subD_eq`).
- **N1-D3b `RDE` and `RDE.emb` (new):** a structured element of `R_D` (monomials in `D` with
  coefficients in the free tower) and its value in the full tower. Plus `RDE.wf`: every exponent
  vector has `D`'s length.
- **N1-D3 `SplitCertR` (amended, W).** The witnesses become:
  - `D`;
  - `fs` and `n0` in the free tower;
  - `hs`, `ks`, `d`, `hs'` and `ks'` as `RDE`.

  `N₀` is now a witness, typed free, where F4 computed it as `d − rels hs' ks'`.
- **The check (amended):**
  - `D` is the dependent symbols' variables;
  - the lengths as F4;
  - every `RDE` well formed;
  - `N₀ ≠ 0`;
  - F4's two identities: `ι(d) = ι(N₀) + rels hs' ks'` and
    `ι(d)·top = Σ_e θ^e·ι(f_e) + rels hs ks`.

  Every freeness and side clause that read a canonical form is gone. The check no longer takes
  `rep`.
- **`parts`:** `ι(f_e / N₀)`.
- **C-D12 `RelProp`:** returns `SplitCertW`.
- **N1-D5 `radRoute` (amended):** the W check and `sc.parts`. The candidate filter has the same shape.

**Pre-sign-off checklist (the rows K and W add):**
- **Rule 9c.**
  - Witnesses: `D`, `fs`, `n0`, `hs`, `ks`, `d`, `hs'`, `ks'`, and the proposer's candidates.
  - Computed by the run from `f`: `top`, the ledger, the `θ_g`, `w_g`, `w′_j`, `rels` and the box.
    `D` is checked against `rc.dep`, which `RadCert.check` checks against the ledger.
  - Nothing is supplied as problem data.
- **Degenerate witnesses.** Each is a `#guard` in the draft:
  - `N₀ = 0`: refused.
  - `D = []`, so every symbol is "free": refused, `D` ≠ the dependent symbols.
  - A missing part: refused (length).
  - `N₀` off by a free constant: refused (the multiplier identity).
  - Zero cofactors with `d = ι(1)` port today's stubs; to be added when the branch is amended.
- **Honest control.** §13.2's example for `e^{x²}/(x − √2)`, with `d = x² − σ²`, `N₀ = x² − 2`,
  `hs' = [−1]` and parts `x·t`, `t`: accepted.
- **Negative control of the guards.** Flipping the honest guard and the `N₀ = 0` guard makes both
  fail.
- **K's rows**, to be backed when the branch is amended:
  - `e^{x²}/(√4 + 2)` fails `KummerRun` and is refused, with `refused_meaning` holding.
  - `e^{x²}/(√2 + 1)` passes and is answered `rel`.
  - `√4·e^{x²}` is answered, as today.
- **Conservativity (item 11).** `radRoute`'s filter is unchanged in shape. Every
  `S2bRunE`/`S2bRadDyn` answer must stay as it is once `radDyn` is ported to W, including §14.1's
  producer-answered `rel` rows.
- **Mutants, for the trust base** when the branch is amended, from `mutate_common.py`, each beside a
  passing sibling:
  - the check without `D = dep`;
  - without `N₀ ≠ 0`;
  - without either identity;
  - without `RDE.wf`;
  - the parts undivided;
  - `RDE.emb` without the monomial;
  - `radRoute` with the old check;
  - `KummerRun` with `IsField` dropped.

**What follows sign-off:**
1. Amend the branch: the texts, and `radDyn`'s `reduceTop` ported to the free tower. The spike's
   `RP` arithmetic is its starting point.
2. N1-S3's chain re-established. It is shorter: the parts are `ι` of free-tower elements, so their
   descent goes.
3. The pins and mutants regenerated (trust base, to the lead).
4. Then N1-S4's proof as §16.4: assembly, `RadFlatRun` carried, `RadCert.check`'s completeness, the
   split's completeness by the mirrored walk with F4's solve from `KummerRun`, and `freeE`.

**Decision needed:** sign off K's texts (`KummerRun`, N1-D7) and W's texts (`subD`, `RDE`,
`RDE.emb`, `RDE.wf`, the amended N1-D3 with its check and parts, `RelProp`, `radRoute`).

### 16.8 K and W on the branch (2026-12-12; `adr64-s4`)

**The lead's decision (2026-12-12), verbatim:** "K and W texts (199b1908) signed off: KummerRun,
amended N1-D7; subD, RDE, RDE.emb, RDE.wf, amended N1-D3 (check and parts), RelProp, radRoute.
Proceed: amend the branch, port radDyn's split producer to the free tower, then bring pins and
mutants. Then N1-S4's proof; checkpoint as before, trigger 7,000 raw for N1.2."

**Code (`Risch/`):**
- **`Rad.lean`.** §16.7's texts: `subD`, `RDE`, `RDE.emb`, `RDE.wf`, `SplitCertR` (W),
  `SplitCertR.parts` and `SplitCertR.check`; `SplitCertR.n0` is removed. `FQ.otherSubD`'s definition
  moves here from `RadFree.lean` with its text unchanged, because `RadFree` imports `Rad`.
- **`IntegrateE.lean`.** `radRoute` with the W check and parts.
- **`CompleteOn.lean`.** `RadFlatRun` (§14.3), `KummerRun` and the amended `S2bInN1` (§16.7).
- **`RanRad.lean`.** N1-S3's chain re-established: `rad_setup`'s split section.
  - The cofactors are read through `RDE.emb`. A monomial in `σ_D` lies in `R_D`, and a coefficient
    is read by `ρ₀`.
  - The parts and `N₀` come through the ring isomorphism `subD ≃+* otherSubD` (`subD_eq` with
    `D = dep`), with no descent and no canonical form.
  - `split_parts_ne_nil` and `radRoute_spec` follow. `radRoute_sound`'s statement is unchanged.
- **`RadDyn.lean`, the producer ported to the free tower.** `reduceI`, `clr` and the `FQ`
  substitution are gone.
  - `toPair` reads `top`'s representation into a fraction `A/B` of polynomials over the free tower,
    each coefficient split over `D`.
  - `reduceW` reduces modulo the relations, with every cofactor in closed form.
  - `B` is inverted in the box algebra by Gaussian elimination on `reduceW`'s columns.
  - `d = B·Z(θ)`, `N₀` is `d`'s box coefficient at `0`, and the parts come from reducing `Z·A`.

**Tests:**
- `S2bC1`, `S2bC2` and `FFCanonRuns` replace their hand-built stub splits by `radDyn`. Under W a
  hand-built split cannot divide `top` in the full tower. The one-generator and four-entry
  restrictions are kept as filters.
- `S2bC1`'s F4 forgeries are restated over structured witnesses, each beside a passing sibling:
  - `d` changed by the relation with `hs′` unchanged, which fails the multiplier identity;
  - the same with `hs′` adjusted, which fails the split identity;
  - the zero split;
  - `N₀ = 0`;
  - `D = []`;
  - an exponent vector of the wrong length;
  - wrong lengths of `hs′` and `ks′`;
  - `d` doubled alone.

  The passing sibling has `d`, `N₀`, the numerators and the cofactors all doubled. §13's forgeries
  with a radical in `N₀` or in a denominator of `d` cannot be written under W.
- `S2bRadDyn`'s negative controls on `reduceTop` are restated the same way.
- `S2bRunE` gains K's rows:
  - `e^{x²}/(√4 + 2)` is refused `notFree`; it is outside the scope by `KummerRun`;
  - `e^{x²}/(√2 + 1)` is answered `rel`;
  - `√4·e^{x²}` is still answered `rel`.

**Trust base (`14ca587f`, for sign-off):**
- **`Test/S2bStatements.lean`.** The pins are regenerated from the code's text:
  - `subD`, `RDE`, `RDE.emb`, `RDE.wf`, `SplitCertR` (W), `SplitCertR.parts`, `SplitCertR.check`,
    `radRoute`;
  - `SplitCertR.n0`'s pin is removed;
  - new pins `RadFlatRun`, `KummerRun`, `S2bInN1`.
- **`scripts/test_s2b_statements.py`.** §13's F4 mutants are replaced by W/K mutants. Each is a
  perturbation of a pin that must fail to compile:
  - the check without `D = dep`, without `N₀ ≠ 0`, without the multiplier identity, or without
    `RDE.wf`; the split identity without `d`;
  - the parts undivided;
  - `SplitCertR` without `N₀`, or with the parts over the full field;
  - `RDE.emb` without the monomial; `RDE.wf` always true; `subD` the whole field;
  - `radRoute` running `fs`, or without the split check;
  - `KummerRun` without `IsField`; `S2bInN1` without `KummerRun`; `RadFlatRun` without clause (ii).
- **Run:** "2 positive, 217 negative controls; 149 section positive controls; 368 compiles".

**Size.** The branch is 671 insertions and 454 deletions under `Risch/`, `Test/` and `scripts/`
(`Risch/`: 405 and 262). N1.2 so far is about 2,430 raw lines, against the trigger of 7,000.

**Next:** N1-S4's proof, as §16.4. It has started: `Frac` written as numerator over denominator
(`ofP_eq_sum`, `eq_sum_div`, proved), the first step of `toPair`'s exactness.

**Decision needed:** sign off the trust base `14ca587f`.

### 16.9 Checkpoint: the proposer cannot see the walk (2026-12-12; for decision)

**The lead's decision (2026-12-12), verbatim:** "Trust base 14ca587f signed off. Gate adr64-s4 (K and
W, producer port, tests) so it lands before N1-S4's proof work, then continue N1-S4; checkpoints as
before, trigger 7,000 raw for N1.2."

**The gate passed:** merge `b33ebf96`, record `f96d39ed`, 44 m 23 s. K, W, the producer port, the
tests and the trust base `14ca587f` are on `main`.

**The gap in §16.6's conclusion.**
- §16.6 planned the split's completeness through the mirrored walk. But the proposer's interface
  (C-D12 `RelProp`, signed) receives only `σ`, the ledger and `top`, not the input or the
  certificate's visits. So `radDyn` cannot run the mirrored walk.
- The ported producer reads `top`'s canonical representation instead (`toPair`). Its completeness
  needs the denominator `B` it reads to lie outside the relation ideal, or there is nothing to invert
  even when `KummerRun` makes the algebra a field.
- A reading `ψ` with `ψ(B) ≠ 0` gives that. But `ψ(B) ≠ 0` for the canonical `B` amounts to "a
  readable `top` has a readable canonical denominator". That is canonical-form reasoning again,
  though milder than §15.3's freeness fact:
  - at each tower level, division by a monic denominator stays in the readable subring;
  - at the coefficient level, coprimality (`CopCert`, the UFD), the route §15.3 checked.
- The mirrored walk avoids it. Its denominator is the product of the inverted subterms' numerators.
  Each of those has a nonzero reading because the input is defined, by induction over the walk, with
  no canonical form.
- Both routes also need a reading `ψ` of `R_D` at real values: `σ ↦` the ledger's real radicals.
  TB-S7's ledger readings (`absorbed_core`) give it.

**Options:**
- **(M) Pass the walk to the proposer (recommended).**
  - `RelProp` gains the input's subterms and the certificate's visits. Both are already computed and
    checked by the run, so this respects rule 9c.
  - `radRoute` passes them (it gains the certificate `c`, which `relRoute` has).
  - `radDyn`'s producer computes `A/B` by the mirrored walk (the spike's prototype) instead of
    `toPair`.
  - Completeness: the simulation lemma (started in the spike) plus readability of `B` by
    induction.
  - Signed texts: C-D12 `RelProp`, N1-D5 `radRoute`, C-D13's body.
  - **Estimate: 500–1,000.**
- **(C′) Keep the interface, and prove the canonical denominator readable.** Monic division per level
  in the readable subring, plus coefficient coprimality. No signed change. **Estimate: 600–1,300.**

**Revised N1-S4 estimate.**
- §16.4's K + W total was 2,500–6,000.
- (M) or (C′) replaces part of W's 900–2,200 for completeness.
- The real-value reading `ψ` adds 200–500.
- The Smith form's correctness (`gensOf`, for `RadCert.check`'s completeness) looks like the upper
  end of its 300–700: the `smith` routine's invariants must be proved, and `gensOf` checks none of
  them.
- New range: **3,000–6,500**, against about 4,570 left under the trigger.

**Decision needed:** (M) or (C′). Until then I work on the pieces either option needs:
`RadCert.check`'s completeness (the Smith form), `RadFlatRun` carried to the output, `freeE` on the
free entries, and the assembly.

### 16.10 (M): the amended texts, for sign-off (draft `0064-draft/N1S4MDraft.lean`)

**The lead's decision (2026-12-12), verbatim:** "(M) signed off in principle: RelProp gains the
input's subterms and the certificate's visits, radRoute passes them, and radDyn's producer uses the
mirrored walk. Bring the amended RelProp, radRoute and C-D13 texts for sign-off before building on
them. N1.2 trigger raised to 9,000 raw; stop and report if the Smith-form correctness proof or the
real-value reading of dependent symbols runs well past its estimate. Continue the shared pieces
meanwhile."

The draft compiles against `main` (`46f21a17`). Names carry an `M` suffix.

- **C-D12 `RelProp` (amended).** The proposer takes the input's subterms and the certificate's visits,
  then the symbols, the ledger and `top`.
  - Rule 9c: both inputs are the run's. The subterms are computed from `e₀`, and the visits come from
    the certificate that `repOfC` checked.
  - The proposer stays untrusted. Every candidate is re-checked by N1-D2 and N1-D3, so soundness
    (N1-S3) holds for any proposer, unchanged.
- **N1-D5 `radRoute` (amended).** It gains the certificate `c`, which `relRoute` has, and passes
  `(e₀.mapC ι).subterms` and `c.visit`. The candidate filter and the parts are §16.7's.
- **C-D13's body (amended).**
  - `radDyn` passes the subterms and visits to `reduceTop`.
  - `reduceTop` computes `top = A/B` by the mirrored walk (`mwalkW`), then runs `splitFrom`:
    §16.8's reduction, box inverse and assembly, unchanged.
  - New untrusted helpers:
    - `wpEmb`, a pair's value;
    - `descendLv`, a tower datum descended coefficientwise, each coefficient checked free;
    - the mirror's state `MSt` and the visit `mvisitW`, the spike's prototype on §16.8's `WP`
      arithmetic.
  - `toPair` is no longer used.
- **Why it removes the canonical-form step.**
  - The mirror's `B` is a product of the inverted subterms' numerators.
  - Each has a nonzero reading because the input is defined, by induction over the walk.
  - The tower data are the run's own (free by `RadFlatRun` (i), the run's check), so `descendLv`'s
    exactness is the existing descent lemma.

**Sanity tests** (`#guard`s in the draft):
- The mirrored producer's candidate passes `RadCert.check` and the W check on the related-radical
  inputs: `√2·e^{x²}`, `e^{x²}/(x − √2)`, `e^{x²}/(1 + √2)`, `1/(x − √2)`, `2^{1/4}·√2·e^{x²}`
  (order 4), `2^{1/6}·2^{1/3}·e^{x²}` (order 6) and `√2·√3·e^{x²}` (two generators).
- `e^{x²}/(√4 + 2)`, outside `KummerRun`, gets no candidate.
- Negative control: a flipped guard fails.

**Pre-sign-off checklist rows:**
- **Rule 9c,** as above.
- **Conservativity (item 11).** `radRoute`'s filter is unchanged. Every `S2bRunE`, `S2bRadDyn`, `S2bC1`,
  `S2bC2` and `FFCanonRuns` answer must stay as it is once the branch is amended. Those tests call
  `radDyn` through `RelProp`, so they get the new arguments.
- **Mutants for the trust base**, when the branch is amended:
  - `radRoute` passing `[]` for the subterms or the visits;
  - `RelProp` without the visits;
  - `radDyn` with the split from `toPair` instead of the walk;
  - the `relDyn` pin re-targeted.

**Decision needed:** sign off the amended C-D12 `RelProp`, N1-D5 `radRoute` and C-D13's body
(`radDyn`, `reduceTop`).

### 16.11 Stop: the Smith-form correctness proof, and a cheaper route (for decision)

The lead asked me to stop and report if the Smith-form correctness proof runs well past its estimate
(300–700). After reading `smith`/`pivot`, I estimate it before starting: **600–1,200**.
- The proof needs the elimination invariants over list matrices: `A = U·M·V` with `V` unimodular, and
  `W·U = I`.
- It also needs a proof that `pivot`'s fuel (`2 + Σ|entries|`) suffices for a diagonal result.

**What completeness actually uses.**
- N1-S4 needs `RadCert.check` to pass on `gensOf`'s output whenever the input is in scope.
- If `gensOf` returns `some`, every identity the check verifies already holds by construction:
  - each generator's `ns` is `d_t·q_t` exactly, and `n·expo = Σ ns·a` then follows from
    `a_j = Σ_b r_{j,b}·a_b` (`splitLedger`'s `spanQS`, sound);
  - each derived symbol's `ms` is the residual `r_j − Σ cs·q_t`, so its identity is exact;
  - integrality is what `toInt?` tested when `gensOf` succeeded;
  - the other clauses (zeros on dependent entries, `w` free by `RadFlatRun` (ii), `dep` distinct,
    `R_D` data) come from the scope and the ledger.
- So Smith-form correctness is needed only to show that `gensOf` succeeds.

**Options:**
- **(S1) Prove the Smith form correct.** 600–1,200, no signed change.
- **(S2) Amend `KummerRun` (signed, small):** "`gensOf` succeeds and the algebra is a field", in place
  of "if `gensOf` succeeds, the algebra is a field". Smith-form correctness leaves N1-S4. An input
  where `gensOf` failed would be out of scope; none is known, and `gensOf` succeeds on every
  measured input. About 30 lines, plus the pin and a mutant ("`KummerRun` without `gensOf`
  succeeding").

**Recommendation: (S2).** It is the same kind of run-level clause as `RadFlatRun` and `KummerRun`'s
field condition. (S1) can follow as a separate stage if wanted.

**Decisions needed:** §16.10's (M) texts, and (S1) or (S2).

### 16.12 (M) on the branch; (S1)'s plan and a fuel amendment (2026-12-12; for sign-off)

**The lead's decision (2026-12-12), verbatim:** "(M) texts (§16.10) signed off: RelProp with subterms
and visits, radRoute passing them, and the mirrored-walk producer as C-D13's body. Smith form: (S1),
prove smith/gensOf correct (600–1,200 lines); not (S2), since "gensOf succeeds" in the scope would
make the completeness claim depend on our own producer. Trigger stays at 9,000 raw for N1.2."

**Branch `adr64-s4m`:**
- **Code (`8de5b109`).** §16.10's texts are installed:
  - `RelProp`, `radRoute` (it gains `c`), and C-D13's producer by the mirrored walk;
  - `toPair` is removed;
  - `radRoute_spec` and `radRoute_sound` take `c`. N1-S3's hypothesis `hr` now reads
    `radRoute … c o`; that is the statement text `radRoute`'s amendment implies.

  Full build green (6,090 jobs).
- **Tests (`9bbae2db`).** The proposer calls take the subterms and visits. Every guard is unchanged and
  passes: `S2bRadDyn`, `S2bRunE`, `S2bC1`, `S2bC2`, `FFCanonRuns`, `S2bC3b1`, `S2bC3b2`, `S2bP`.
- **Trust base (`4cb8bf7c`, for sign-off).**
  - The pins for `RelProp`, `radRoute`, `radRoute_sound`'s `hr`, `integrateE`'s call and `radDyn` are
    regenerated.
  - New mutants: `radRoute` passing no subterms, `radRoute` passing no visits, `RelProp` without the
    visits, and `radDyn` ignoring the visits.
  - Run: "2 positive, 221 negative controls; 150 section positive controls; 373 compiles".
- **Size.** 159 insertions and 83 deletions. N1.2 is at about 2,670 raw, against the trigger of 9,000.

**(S1)'s plan.** These are the facts `gensOf`'s success needs:
- (a) `W·U = I`;
- (b) each row `t` of `U·M` is `s_t` times an integer row, with `s_t = S_tt`. This follows from the
  invariant `∃ X, U·M = A·X` and a diagonal final `A`.

From (a) and (b), each generator's `d_t·q_t` and each derived symbol's residual `ms` are integral. The
proof has four parts:
1. the list-matrix operations' semantics and shapes, 150–250;
2. the invariants under each operation, 200–400;
3. each pivot step clearing its row and column and leaving earlier ones untouched, 200–400;
4. `gensOf`'s success and `RadCert.check` from (a) and (b), with `splitLedger`'s soundness, 200–400.

Total **750–1,450**, the upper part of the 600–1,200 estimate.

**A needed amendment: `smith`'s fuel (C-D13's body, signed).**
- `smith` computes its fuel once, `2 + Σ|M|`, from the original matrix, and reuses it at every pivot
  step.
- Within a step, each unfinished round strictly lowers the pivot's absolute value (Euclidean
  remainders), so the step's rounds are bounded by its first pivot, the least nonzero entry then.
- But row operations in earlier steps can grow the entries. So the first pivot of a later step is not
  provably below the original sum, and the fuel is not provably enough for a diagonal result.
- Measured: 9,000 random matrices (2×2 to 4×4, entries up to ±50) all came out diagonal. No failure is
  known; only the bound is unprovable.
- **The fix.** Each step's fuel is `2 + Σ|A|` of the current matrix. That is one line in `smith`:
  `(List.range (min D B)).foldl (fun s t => pivot D B t (2 + (s.1.map fun r => (r.map Int.natAbs).sum).sum) s) (M, eye D, eye D)`.
  The bound then holds by the argument above.

**Decisions needed:**
1. Sign off the trust base `4cb8bf7c`, then the gate of `adr64-s4m`.
2. Sign off the `smith` fuel amendment.

### 16.13 (S1) progress, and a fourth gap in N1-S4's scope (2026-12-12; stop for sign-off)

**The lead's decision (2026-12-12), verbatim:** "Trust base 4cb8bf7c signed off; gate adr64-s4m. smith
fuel amendment (fuel computed per step from the current matrix) signed off; update C-D13's pin with a
mutant restoring the fixed fuel. Then (S1). Trigger stays 9,000 raw."

**The gate of `adr64-s4m`** has been queued behind the gate lock since it started. Another session's
long compile holds the lock. Its result is reported separately.

**Branch `adr64-s1`, on `adr64-s4m`:**
- **The fuel amendment (`smith`, C-D13's body).** Each pivot step's fuel is `2 + Σ|A|` of the current
  matrix. Full build green; `smith` is still diagonal on the 9,000 random matrices.
- **Trust base (`73a9a491`, for sign-off).** A new pin `smith`, and the mutant restoring the fixed
  fuel. Run: "2 positive, 222 negative controls; 151 section positive controls; 375 compiles".
- **(S1), `smith`'s correctness (`bf1366c9`).** New file `Risch/S2b/SmithCorrect.lean`, 700 lines with
  no `sorry`; its axioms are `propext`, `Classical.choice` and `Quot.sound`.
  - `smith_inv`: `W·U = 1` and `U·M = S·X` for an integer `X`. Each swap, row operation and column
    operation is a product with an elementary matrix: a permutation submatrix or a transvection.
  - `smith_diag`: `S` is diagonal. `pivot_cleared` proves a pivot step clears its row and column:
    an unfinished round leaves a Euclidean remainder below the pivot, so the rounds are bounded by
    the step's first pivot, at most `Σ|A|`.

  The 750–1,450 estimate stands: about 700 lines for the Smith form, with `gensOf`'s success still to
  come.

**The fourth gap.** Measured with `runE` as on `adr64-s4m`:

| input | `hasW` | descent | `RadFlatRun` (i) | (ii) | ledger data in `R_D` | `gensOf` | run |
|---|---|---|---|---|---|---|---|
| `log(1/(1+√2))·e^{x²}` | false | no | true | true | **false** | `[2]` | refused `notFree` |
| `log(1+√2)·e^{x²}` (control) | false | no | true | true | true | `[2]` | `rel` |
| `log((3+√2)/(1+√2))·e^{x²}` | | | | | | | refused `notFree` |

- **Why.** `RadCert.check` (N1-D2) requires every ledger datum to lie in `R_D`: `depDenFree` on each
  entry's `a` and `b`, for the reading `ψ`. `RadFlatRun` (ii) constrains only the log entries that a
  radical's coordinates use.
- So a log entry whose argument has a radical in a denominator is in `S2bInN1`, and no candidate
  passes, for any proposer.
- N1-S4 as signed is therefore false on `log(1/(1+√2))·e^{x²}`. That holds unless `S2b`'s other
  clauses exclude it, and I see none that do.

**Options:**
- **(iii) A scope clause (recommended).** Add to `RadFlatRun` a clause (iii): every ledger entry's `a`
  and `b` have denominators free of the dependent symbols. It is `RadCert.check`'s own clause, read on
  the pass's ledger, as (i) is `radRoute`'s tower check.
  - Signed texts: N1-D7′ `RadFlatRun`, its pin, and a mutant.
  - Estimate: about 50, plus carrying it to the output (part of `RadFlatRun`'s carry, already planned).
  - The excluded inputs are radicals in a log argument's denominator, which belong with the
    algebraic-constants item.
- **(R′) Widen `R_D`.** Read the ledger in the localization at elements whose reading is nonzero.
  That amends N1-D6 `HypRad` and N1-S3's chain. My guess is 400–900.

**Decisions needed:**
1. Sign off the trust base `73a9a491` (the `smith` pin and mutant).
2. (iii) or (R′) for the fourth gap.

### 16.14 Clause (iii), the known debt, and N1-S4's scope in plain language (2026-12-13)

**The lead's decision (2026-12-13), verbatim:** "Trust base 73a9a491 signed off. Fourth gap: (iii),
RadFlatRun clause (iii) (every ledger entry's data has a denominator free of the dependent symbols),
with a pin and a mutant. Record log(1/(1+√2))·e^{x²} in the radical-constants known-debt family (note
it equals −log(1+√2)·e^{x²}, which is answered). Add a plain-language paragraph to ADR 0064 summarizing
N1-S4's scope: what it covers, what each clause excludes, with one example per exclusion. Then finish
(S1) and the rest of N1-S4."

**Known debt, added to §15.4's family (radical constants inside exp and log generators).**
- `log(1/(1+√2))·e^{x²}` is refused `notFree`. A log entry's argument has a radical in its
  denominator, so the ledger is not in `R_D`, and `RadFlatRun` (iii) now excludes it.
- It is the same function as `−log(1+√2)·e^{x²}`, which is answered `rel`.
- So is `log((3+√2)/(1+√2))·e^{x²}`.
- A fix would normalize log arguments with radical denominators (multiplying by the conjugate, a norm)
  or widen `R_D` (§16.13's (R′), 400–900). It belongs with the algebraic-constants item (roadmap
  item 4).

**N1-S4's scope in plain language.** N1-S4 promises an answer (an elementary integral, or a proof that
none exists) for every input in `S2bInW₂ ∨ S2bInN1`.
- `S2bInW₂` is the scope C-S2 already had: inputs whose ledger of constants is free, with no radical
  relations.
- `S2bInN1` adds inputs whose constants include radicals of one layer. These are roots of products of
  the input's log bases and exp constants, such as `√2`, `2^{1/3}`, `√2·√3` or `6^{1/2}·2^{1/4}`, wherever
  they appear in the integrand: as factors, in sums, in denominators, beside other exps and logs.
  - Covered examples: `√2·e^{x²}`, `e^{x²}/(x − √2)`, `e^{x²}/(1 + √2)`, `2^{1/4}·√2·e^{x²}`,
    `√2·√3·e^{x²}`, `log(1 + √2)·e^{x²}`, `√(e+1)·e^{x²}`.

Each clause of `S2bInN1` excludes one kind of input, with an example:
- **`S2bIn`** (`sfIn`, the input in ADR 0055's class, defined at some real parameter values) excludes
  integrands outside the transcendental class this route handles. Example: `e^{√2·x}`, a radical
  multiplying `x` inside an exp.
- **`NoWitRun`** (pass 1 pushes no witness generator) excludes inputs that need a complex logarithm
  to build their tower. Example: `exp(½·log x²)`, which is `|x|` (§1's `CE2`). Witness generators are
  N2–N3's.
- **`RadFlatRun` (i)** (the tower's generators free of the radicals) excludes a radical inside a
  generator. Example: `e^{x²+√2}`, the same function as `e^{√2}·e^{x²}`, which is answered (§15.4).
- **`RadFlatRun` (ii)** (the radicands free of the radicals) excludes nested radicals. Example:
  `√(1+√2)·e^{x²}`, a radical tower (§14.2; algebraic-constants item).
- **`RadFlatRun` (iii)** (every ledger datum's denominator free of the radicals) excludes a radical in
  a log argument's denominator. Example: `log(1/(1+√2))·e^{x²}` (above).
- **`KummerRun`** (the radicals' algebra is a field) excludes perfect-power radicands that make a
  denominator a zero divisor. Example: `e^{x²}/(√4 + 2)`, where `√4 = 2` and so `√4 + 2 = 4`. Without
  such a denominator a perfect power is still answered, vacuously (`√4·e^{x²}`; decision N1-b). The
  fix is the perfect-power reduction PP (§16.2), known debt with N1.3.

The run refuses every excluded input listed here: `notFree` for all but `e^{√2·x}`, which is outside
`sfIn` and may be refused by the builder instead (§14.2). Outside the scope, `refused_meaning` allows
either refusal.

### 16.15 Checkpoint: (S1) done, clause (iii) in (2026-12-13)

**The gate of `adr64-s4m` passed:** merge `f99389ed`, record `b0f2165b`, 44 m 26 s. (M) is on `main`.

**Branch `adr64-s1`:**
- **Fuel amendment** (`9124b129`) and the **`smith` pin and mutant** (`73a9a491`, signed off).
- **(S1), proved, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`:**
  - `Risch/S2b/SmithCorrect.lean` (`bf1366c9`, about 700 lines): `smith_inv` (`W·U = 1`, `U·M = S·X`)
    and `smith_diag` (`S` diagonal), as §16.13 described.
  - `Risch/S2b/GensCorrect.lean` (`1955ba4a`, about 540 lines):
    - `splitLedger_spec`: each dependent entry's exponent is the rational combination of the free
      exponents its coordinates give; positions are in range; free and dependent positions are
      distinct.
    - **`gensOf_some`: `gensOf` succeeds on every input**, with no hypothesis. Each row of `U·M` is
      `s_t` times an integer row (`smith_rows`). So `d_t·(U·R)_t` is integral (`dq_URq_int`). The
      reduced exponents give `q_t ≡ (U·R)_t` modulo integers (`qq_sub_URq_int`). With `W·U = 1`, the
      residuals are integral (`residual_int`). The rest bridges `gensOf`'s folds to these sums.
  - Size: about 1,240, inside the 750–1,450 estimate.
- **Clause (iii)** (`2104c1ed`): in `RadFlatRun`, as signed. Build green (6,091 jobs).
- **Trust base for (iii) (`e576d341`), for sign-off.** The `RadFlatRun` pin is regenerated, with a new mutant
  "`RadFlatRun` without clause (iii)". The "without clause (ii)" mutant is re-targeted at the new
  text.
  - While editing, I deleted the mutant "`S2bInN1` without `KummerRun`" by mistake. The harness still
    passed, at 222 negative controls, the same count as before. The unchanged count is how I caught
    it. The mutant is restored, and the harness re-run gives: "2 positive, 223 negative controls; 151 section positive controls; 376 compiles".

**Size.** The branch is 1,272 insertions and 10 deletions. N1.2 so far is about 3,950 raw, against the
trigger of 9,000.

**The rest of N1-S4 (my guesses):**

| piece | raw |
|---|---|
| `RadCert.check` passes on `gensOf`'s output: the identities from `splitLedger_spec`, the scope's clauses (ii) and (iii) at the output, `dep` distinct, every log entry exact in a witness-free pass 1 | 300–600 |
| `RadFlatRun` and `KummerRun` carried from pass 1's reached state to the run's output (as S4-S4 carried `NoWitRun`) | 300–800 |
| the split's completeness: the mirrored walk's simulation lemma (started in the spike), `reduceW`'s identities, the box inverse from `KummerRun`, and `descendLv` | 1,000–2,200 |
| the real-value reading of the dependent symbols (for `B` outside the relation ideal) | 200–500 |
| `freeE` on the free entries | 200–500 |
| assembly as C-S2's third case | 300–600 |
| **total** | **2,300–5,200** |

So N1.2 would end at 6,250–9,150: inside the trigger at the midpoint, and over it at the top of the
range. I continue, and stop if the running total approaches 9,000 before the proof closes.

### 16.16 Stop: the freeness checks read `rep`, and N1-S4 quantifies over every lawful `rep` (for decision)

**The lead's decision (2026-12-13), verbatim:** "Trust base e576d341 signed off. Continue N1-S4
(radical certificate check on gensOf's output next); stop and report if the running total nears 9,000
before the proof closes."

**The problem.**
- N1-S4 is signed for every lawful representative: `∀ rep, (∀ x, FQ.mk (rep x) = x) → ExpCompleteOn …`.
- The run's freeness checks read `rep`'s representative:
  - `depFree` and `depDenFree` (N1-D2: `RadGen.check`, `RadDer.check`, `RadCert.check`);
  - `towerFreeOfVar rep` in `radRoute` (N1-D5);
  - `RadFlatRun`'s clauses (N1-D7′).
- A lawful `rep` need not return a reduced pair. For example, the canonical pair with numerator and
  denominator both multiplied by `1 + c_v` is lawful, mentions `v`, and makes `freeOfVar` false for an
  element that is free of `v`.
- So a lawful `rep` that is reduced on the ledger's log arguments, but not on their products, passes
  `RadFlatRun` (ii). The generator's check `depFree rep k dep (freeMono …)` then fails, because it reads
  `rep` on the product. On such an input N1-S4 is false.
- C-S2's merged completeness never reaches the radical route, so this is new to N1-S4.

**What either fix needs: the converse for `repCanon`.**
- An element of the free subfield `FQ.otherSubD m D` has a canonical representative mentioning no
  variable of `D`.
- The route is §15.3's coefficient-level one. The element is `P/Q` with `P, Q` in the polynomial ring
  over the other variables, reduced there. That pair stays coprime in the full ring (Gauss).
  `CanonExists.complete` gives its certificate, and `okCanon_unique'` makes it `repCanon`'s pair.
- Today only the soundness direction (`freeOfVar_mem*`) exists.
- **Estimate: 400–900.** It was not in §16.15's table. The generators' freeness clause needs it, and so
  do the producer's `toKF` checks on the mirrored coefficients.

**Options:**
- **(R1) The checks read `repCanon` (recommended).** `depFree`, `depDenFree`, `radRoute`'s
  `towerFreeOfVar` and `RadFlatRun`'s clauses take `Risch.FF.repCanon` in place of `rep`.
  - Soundness is unchanged: the `freeOfVar_mem*` lemmas hold for any `rep`, `repCanon` included.
  - The scope becomes independent of `rep`.
  - N1-S4's statement text is unchanged. It holds for every lawful `rep`, because the checks no
    longer read it.
  - Signed texts: N1-D2's `depFree`/`depDenFree`, N1-D5 `radRoute`, N1-D7′ `RadFlatRun`; pins and
    mutants.
  - About 50 lines of text change, plus the converse lemma.
- **(R2) Restrict N1-S4's `S2bInN1` disjunct to `rep = repCanon`.** That is a headline statement
  change. C-S2's `S2bInW₂` disjunct keeps every lawful `rep`. It also needs the converse lemma.

**Revised estimate for the rest of N1-S4: 2,700–6,100**, with the converse lemma added. N1.2 would end
at 6,650–10,050 against the trigger of 9,000.

**Decision needed:** (R1) or (R2).

### 16.17 (R1) in, the converse proved (2026-12-13; trust base for sign-off)

**The lead's decision (2026-12-13), verbatim:** "(R1) signed off: depFree/depDenFree (N1-D2), radRoute's
tower check and RadFlatRun's clauses read repCanon instead of rep; N1-S4's statement unchanged. Bring
the amended texts with pins and mutants. Prove the converse lemma (free-subfield elements have a
dependent-variable-free canonical representative). N1.2 trigger raised to 10,500 raw; if it passes
that, stop and report rather than expect another raise."

**Branch `adr64-s1`:**
- **(R1) code (`aeec3df8`).**
  - `canonRep := repCanon` (in `Rad.lean`, which now imports `Risch.FF.Canon`).
  - `depFree` and `depDenFree` read `canonRep`; their `rep` parameter stays, so call sites are
    unchanged.
  - `radRoute`'s tower check and `RadFlatRun`'s three clauses read `canonRep`.
  - `rad_setup` reads `canonRep` through the same soundness lemmas (`freeOfVar_memOtherD` etc., which
    hold for any representative).
  - N1-S4's statement is unchanged. Build green (6,092 jobs).
- **Trust base (`f1a1762d`, for sign-off).**
  - Pins: `depFree`, `depDenFree`, `radRoute` and `RadFlatRun` regenerated; a new pin `canonRep`.
  - Mutants: `depFree` reading `rep`; `depDenFree` reading `rep`; `radRoute`'s tower check reading
    `rep`; `RadFlatRun`'s clause (i) reading `rep`; `canonRep` as another representative.
  - Run: "2 positive, 228 negative controls; 154 section positive controls; 384 compiles".
- **The converse (`0c9195ff`, `Risch/S2b/CanonFree.lean`, about 360 lines, no `sorry`; axioms
  `propext`, `Classical.choice`, `Quot.sound`).**
  - `repCanon_free_of_mem`: an element of `FQ.otherSubD m D` has a canonical representative mentioning
    no variable of `D`. `freeOfVar_canonRep_of_mem` gives it in the checks' form.
  - The route is §16.16's. The element is `P/Q` with `P, Q` free of `D`. It is reduced in the full
    ring, where a factor of a `D`-free polynomial is `D`-free by degrees. It is represented by `SP`s
    built from the `D`-free polynomials: `exists_rep_free`, with the `SP` operations mentioning no new
    variable (`SPFree`). The sign is fixed by `lint`, the pair is accepted (`okCanon_of`), and it is
    `canon`'s pair by uniqueness.
  - It came in at the low end of §16.16's 400–900.

**N1-S4 progress since §16.15.**
- **Radical certificate's completeness, in progress** (a scratch file on the branch's worktree, about
  300 lines so far, no `sorry`).
  - Proved:
    - reindexing over ledger positions;
    - coordinates;
    - each dependent's exponent over the free entries (`dep_a`);
    - `gensOf`'s body named (`gensOf_eq`, by `rfl`);
    - **a generator's exponent identity** (`gen_identity`).
  - Left: the derived symbols' identity, and the check's assembly (lengths, `coeffsOK`, the
    freeness clauses through the converse, `dep` distinct, (iii)).
  - A Lean-level snag cost time here and may recur. `FQ` declares its own `Add`/`Zero` instances, so
    `List.sum` over `FQ` does not match Mathlib's generic list lemmas syntactically. The helpers are
    stated for `FQ m`, with `erw` at the one `Finset` conversion.
- **Also added:** `SplitSpec` records each dependent's coordinate positions as distinct.

**Size.** The branch is 1,711 insertions under `Risch/`, `Test/` and `scripts/`. N1.2 so far is about
4,700 raw, counting the uncommitted scratch, against the trigger of 10,500.

**Decision needed:** sign off the trust base `f1a1762d`.

**Known friction (the lead, 2026-12-13: record, no refactor now): `FQ`'s `Add`/`Zero` instance diamond.**
- `Risch/FF/Field.lean` declares `FQ k`'s operations as standalone instances (`instance : Add (FQ k)`,
  `Zero`, `Mul`, …) and then builds `instField : Field (FQ k)` from them.
- A `List.sum` (or `List.foldr` with `+`) over `FQ m` elaborates with the standalone `Add`/`Zero`.
  Mathlib's generic list lemmas (`List.sum_toFinset`, `List.sum_map_mul_left`, `Finset` conversions…)
  reach the same operations through `Field`'s structure. The two are definitionally equal but not
  syntactically, so `rw` and `simp` fail without saying why.
- Today's workaround: the list helpers in N1-S4's proofs are stated for `FQ m` itself, and the one
  conversion to `Finset` sums uses `erw`.
- **Likely fix:** make the standalone instances agree with `Field`'s structure, by deriving `Add`, `Zero`
  etc. from `instField` instead of declaring them separately. Mathlib's lemmas would then apply
  directly. That touches the `FQ` construction, so it is a refactor for later.

### 16.18 Stop: the real-value reading is well past its estimate (2026-12-13; for decision)

**The lead's instruction (2026-12-13), verbatim:** "Continue: prove CheckHyps from the run's pass-1 state,
then the rest of N1-S4 (RadFlatRun/KummerRun carried to the output, the split's completeness via the
mirrored walk, the real-value reading, freeness of free entries, assembly). Run a full build before the
next commit. Don't stop at reports; stop only for signed-text changes, a failed approach, or the 10,500
trigger." The earlier standing instruction (§16.10) also applies: "stop and report if the Smith-form
correctness proof or the real-value reading of dependent symbols runs well past its estimate."

**Done since §16.17** (branch `adr64-s1`, all pushed, no `sorry`, only the allowed axioms, full build
green at 6,097 jobs before each commit):
- `643f62ab`, `Risch/S2b/RadCertCorrect.lean`: `radCert_check_ok`, the radical certificate's
  completeness, under `CheckHyps`.
- `e9bfebda`, `Risch/S2b/RadRun.lean`: `checkHyps_of_pass` (`CheckHyps` on a finished pass 1, from
  `LInv` and `RadFlatRun` (ii)/(iii)) and `out_of_pass1` (the checked output is pass 1's state, so
  `RadFlatRun` (i) applies to `o.T` directly). `Risch/S2b/WPEval.lean`: the split arithmetic's semantics
  and `reduceW_spec`, the reduction identity with the box form of the remainder.
- `2e5fcbac`, `Risch/S2b/GaussCorrect.lean`: `gaussSolve_complete`.
- N1.2 is at about 6,350 raw lines, against the 10,500 trigger.

**What the box inverse needs.** `splitFrom` succeeds only if `gaussSolve` finds the inverse of `B̃`.
Here `B̃` is the mirrored walk's denominator `B`, read in `K[T]/I`. `K` is the free tower (`LvlK` over
`subD`), and `I` is generated by the relations `T_g^{n_g} − w_g` and `σ_j − φ_j(T)`. By
`gaussSolve_complete` and `reduceW_spec`, that holds when:
- **(F1)** multiplication in `K[T]/I` has no zero divisors, which is purely algebraic. `KummerRun` makes
  `F[T]/I` a field over the free constants `F`. The box monomials' independence then has to be lifted
  from `F` to `K = F(x, t₁, …)` by clearing denominators through the iterated `Frac`, plus the standard
  monomials' independence modulo `I`. Estimate: 500–900.
- **(F2)** `B̃ ≠ 0`. **The run does not imply this algebraically.** An inverted subterm whose value is
  `σ₁ − σ₂` makes `B̃ = 0`, where `σ₁ = e^{log 2/2}` and `σ₂ = e^{log 8/6}` are both `√2`. The run computes
  with the `σ` symbolic, so `σ₁ − σ₂ ≠ 0` there. Only the input's definedness excludes this input: the
  realized value is `0`. So (F2) needs the real-value reading.
  **(Corrected at §16.19: this example cannot arise.** The builder relates the two log bases, and the
  Smith form derives `σ₂` from the same generator as `σ₁`, so `σ₁ − σ₂` is `0` in `K[T]/I`. (F2) still
  needs an assumption, but the reason is a different one.)

**Why the reading is not 200–500 (my estimate at §16.15).** That estimate assumed the dependent symbols
could be read through a ring map defined on the free constants. No such map is available. The free
symbols' realized values (`e`, `e^{e}`, …) are not known to be algebraically independent (a
Schanuel-type question), so no ring homomorphism from `F` to `ℂ` can be built. The reading has to be a
**partial evaluation** of `FQ` at the realized values instead:
1. every coefficient the mirror produces has a denominator that is nonzero at the realized values. That
   follows from the input being defined, by a lowest-terms (UFD) argument on canonical forms;
2. the mirror's pairs are realized step by step against the input's realized subterm values, each with
   a nonzero realized denominator.

That is an analytic simulation of the mirrored walk. Estimate: **1,500–3,000**. One risk: the
lowest-terms argument may need canonical-form facts the project does not yet have.

**Projection.**

| piece | raw |
|---|---|
| done (N1.2 so far) | ~6,350 |
| (F1): box monomials independent modulo `I`, lifted to `K` | 500–900 |
| (F2): the real-value reading (partial evaluation, analytic simulation of the mirror) | 1,500–3,000 |
| the mirror's symbolic simulation (`descendLv`, `constWP` succeed; `A/B` equals the run's value) | 600–1,200 |
| `SplitCertR.check`'s identities (`backW`, `thetaExp`, `n0 ≠ 0`, lengths, wf) | 300–500 |
| `freeE` on the free entries | 200–500 |
| assembly as C-S2's third case | 300–600 |
| **projected total** | **9,750–13,050** (midpoint about 11,400) |

The midpoint is above the 10,500 trigger, and (F2) alone is 3 to 6 times §16.15's 200–500.

**Options (for decision):**
- **(a) Continue with (F2) as a partial evaluation.** Expect to cross 10,500. The lowest-terms
  argument is the risk.
- **(b) A scope clause instead of (F2).** On every reached pass, the values the run inverts are nonzero
  modulo the radical relations. Like `KummerRun`, it would be stated on the run's reached state, which
  adds 100–200 for the clause and its link to the mirror. The projection drops to 8,350–10,250. Cost: the
  scope then names a property of the run's inverted values. That is close to (S2), which you rejected
  at §16.10, though it is about the input's values rather than about our producer succeeding.
- **(c) Leave N1-S4 here** and record (F2) as known debt in the radical-constants family. The proved
  parts stay; the headline waits.

I recommend (b) if a run-state clause on inverted values is acceptable, otherwise (a) with a new
trigger. (F1) and the rest are needed under every option.

### 16.19 (F2) under option (d): the amended `S2bInN1`, the √2 example, re-estimate (2026-12-13; for sign-off)

**The lead's decision (2026-12-13), verbatim:** "(F2): option (d): add to S2bInN1 (N1-S4's class) the
same independence condition N1's answers assume: LedgerIndep for the free constants plus the radical
degree clause, as step 4's InTransClassI does. Then the evaluation κ′ is a ring map and (F2) follows
from definedness. Bring the amended S2bInN1 text. Also check whether the σ₁ = e^{log2/2},
σ₂ = e^{log8/6} example can actually arise given how the builder relates log bases. Re-estimate with
(d); trigger stays 10,500."

**1. The √2 example cannot arise.** I ran it through the run's builder and `repOfC`, with
`splitLedger` and `gensOf` (`~/scratch/adr64s4/F2Ex.lean`, under `capped.sh`):

| input | ledger | free | deps | generators |
|---|---|---|---|---|
| `2^{1/2}·8^{1/6}·e^{x²}` | `log₀, exp₁, exp₂` | 1 | 2 | one, order 2 |
| `8^{1/6}·2^{1/2}·e^{x²}` | `log₀, exp₁, exp₂` | 1 | 2 | one, order 6 |
| `6^{1/2}·2^{1/2}·3^{1/2}·e^{x²}` (control) | `log₀, exp₁, log₂, exp₃, exp₄` | 2 | 3 | two, orders 2, 2 |
| `2^{1/2}·e^{x²}` (control) | `log₀, exp₁` | 1 | 1 | one, order 2 |

- **The log step relates the bases.** `logConstAnn` asks `opsFQ.logRel` for a multiplicative relation
  between the new argument and the ledger's log arguments: `relAt` compares prime exponent vectors at
  evaluation points, and the relation is re-checked symbolically. So `log 8` is rewritten as `3·σ₀`
  (`σ₀ = log 2`), with no new entry, and in the control `log 3` is rewritten as `log 6 − log 2`.
- **Both radicals stay as separate dependent entries.** But they have the same coordinate (½ on
  `σ₀`), so `gensOf` gives one generator `θ` with `θ² = 2` and derives both symbols from it. In `K[T]/I`
  both are `T`, so `σ₁ − σ₂` is `0`. The run never inverts it, and an input that does is undefined.
  §16.18's example is wrong (corrected there).
- **A side finding: the scope depends on visit order.** Visited the other way round (the second
  row), `log 8` comes first, so the generator is `θ⁶ = 8`. Then `F[T]/(T⁶ − 8)` is not a
  field (`T⁶ − 8 = (T² − 2)(T⁴ + 2T² + 4)`), `KummerRun` fails, and the input is outside N1. This is
  the perfect-power debt (PP, §16.2), reached through an order rather than a written `√4`. It adds no
  new debt, but the debt entry should name this route.
- **Where (F2) can really fail.** The builder detects the ℚ-linear relations between exponents and
  the multiplicative relations between log arguments, and the Smith form turns them into the
  generators' relations. A failure of (F2) without (d) needs an algebraic relation between the *free*
  symbols' values (`log 2`, `log 3`, `e`, `e^{e}`, …) that the builder does not detect. I know of no
  such input, and none can be ruled out without a transcendence theorem, so an assumption is still
  needed. (d) is that assumption.

**2. The amended text (for sign-off).** It type-checks against `adr64-s1` (`2e5fcbac`), in
`~/scratch/adr64s4/N1D7d.lean` under `capped.sh`. Two new definitions are added to
`Risch/S2b/CompleteOn.lean`, and `S2bInN1` gets one more conjunct.

```lean
open Risch.Analytic in
/-- **N1-D7‴ (new, (d)). The free constants are independent, and with the dependent symbols read by
`ψ` they read the ledger**, on every pass of pass 1 from every reached choice (as `RadFlatRun`). The
pass's ledger is split as the run splits it (`splitLedger`). There are values `s` of the symbols such
that the pass's free used symbols (`U`: entries' symbols outside `dep`) have values algebraically
independent over `κ(FQ k)`, and every reading `κ'` of `FQ (k + J)` extending `κ` with the free used
symbols at `s`, together with every evaluation `ψ` of `R_D` agreeing with `κ'` on `F` with the
dependent symbols at `s`, reads every ledger entry consistently in `cS r` (`HypRad`'s ledger clause).
`LedgerIndep` with the dependent symbols read by `ψ` instead of `κ'` (`LedgerIndep` itself is false on
every pass with a dependent entry: `σ_d² = 2` at the values). -/
def LedgerIndepN1 (rep : FQRep) (e₀ : ExprK (FQ k)) (κ : FQ k →+* ℂ) (r : ℝ) : Prop :=
  let cf := cfFQ rep k (nEL e₀)
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  ∃ s : ℕ → ℂ, ∀ rn, Reached cf sub sub0 rn →
    let st := BR.st (bpass cf rn sub sub0 [] [] (some []))
    let dep := (RadDyn.splitLedger cf.σ st.L).2.map fun d => (st.L.getD d.1 (.expK 0 0)).idx
    let U : Set ℕ := {i | (∃ ent ∈ st.L, ent.idx = i) ∧ i ∉ dep}
    AlgebraicIndependent κ.fieldRange (fun i : U => s i) ∧
    ∀ (κ' : FQ (k + nEL e₀) →+* ℂ) (ψ : radRing rep k (nEL e₀) dep →+* ℂ),
      (∀ c₀, κ' (cf.ι c₀) = κ c₀) → (∀ i ∈ U, κ' (cf.σ.getD i 0) = s i) →
      (∀ y (hy : y ∈ radRing rep k (nEL e₀) dep), y ∈ freeField rep k (nEL e₀) dep →
        ψ ⟨y, hy⟩ = κ' y) →
      (∀ j ∈ dep, ∀ hj : cf.σ.getD j 0 ∈ radRing rep k (nEL e₀) dep, ψ ⟨_, hj⟩ = s j) →
      ∀ ent ∈ st.L, ∃ (ha : ent.a cf.σ ∈ radRing rep k (nEL e₀) dep)
          (hb : ent.b cf.σ ∈ radRing rep k (nEL e₀) dep),
        algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩) ∈ (cS r).A ∧ match ent with
          | .logK _ _ _ true =>
              (cS r).E (2 * algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) =
                algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩) ^ 2
          | _ => (cS r).E (algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, ha⟩)) = algebraMap ℂ (M (r : ℂ)) (ψ ⟨_, hb⟩)

open Risch.Analytic in
/-- **N1-D7⁗ (new, (d)). N1's class with independent free constants** (as step 4's `InTransClassI`,
at the same `κ`, `r`): defined at real parameter values, transcendental chain there, and
`LedgerIndepN1` there. -/
def InTransClassN1 (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  ∃ (κ : FQ k →+* ℂ) (r : ℝ), RealK κ ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) (cS r) (X (r : ℂ)) e₀ ∧
    LedgerIndepN1 rep e₀ κ r

/-- **N1-D7 (C-D14‴; amended, (G1), K and (d)). N1's scope**: `S2bIn` inputs whose pass 1 pushes no
witness generator, whose radicals stay out of the tower and the radicands (`RadFlatRun`), whose
radical algebra is a field (`KummerRun`), and whose free constants are independent at the values where
the input is defined (`InTransClassN1`). … (rest of the docstring unchanged) -/
def S2bInN1 (rep : FQRep) (e₀ : ExprK (FQ k)) : Prop :=
  S2bIn e₀ ∧ NoWitRun (cfFQ rep k (nEL e₀)) e₀ ∧ RadFlatRun rep e₀ ∧ KummerRun rep e₀ ∧
    InTransClassN1 rep e₀
```

Notes on the text:
- **Why not `LedgerIndep` itself.** It asks all used symbols, dependent ones included, to be
  independent, which is false whenever a dependent entry exists. `LedgerIndepN1` restricts independence
  to the free used symbols, and reads the dependent ones through `ψ` on `R_D`. That is the shape of
  `HypRad`'s first three clauses (`κ'` on all of `FQ (k + J)`, `ψ` on `R_D` agreeing with it on `F`), so
  the same `κ'`, `ψ` serve both.
- **The radical degree clause is not added: it follows.** `KummerRun` makes `F[T]/I` a field. The map
  `F[T] → ℂ`, `f ↦ κ'(f)`, `T_g ↦ ψ(θ_g)`, kills `T_g^{n_g} − w_g`, because `ψ(θ_g)^{n_g} = κ'(w_g)` by the
  ledger clause and the generators' exponent identity (`gens_expo`, proved). A ring map out of a field
  is injective, so the box monomials `Π ψ(θ_g)^{e_g}` are linearly independent over `κ'(F)`. That is
  `HypRad`'s degree clause, from `KummerRun` and the new clause. Stated as well, it would be a redundant
  pin; I recommend leaving it out. **If you want it stated anyway**, it is one more conjunct inside the
  `∀ κ' ψ`: `∀ gens ders, gensOf st.L sp.1 sp.2 = some (gens, ders) → ∃ hθ, LinearIndependent …`
  (`HypRad`'s last clause, verbatim).
- **One `κ`, `r`.** `InTransClassN1` bundles definedness, the chain and independence at the same
  values, as `InTransClassI` does. `S2bIn`'s own `InTransClass` stays (for `sfIn`), and is now implied.
- **`κ'` exists.** Step 4's `NL.exists_ext` builds a `κ'` on all of `FQ (k + J)` from independence over
  any symbol set `U` (unused and dependent symbols go to fresh transcendentals). `ψ` exists on
  `R_D = F[σ_D]` for any values of `σ_D`, because the `σ_D` are independent variables over `F` in `FQ`.
  So the `∀ κ' ψ` is not vacuous.
- **Trust base.** `S2bInN1`'s pin in `Test/S2bStatements.lean` changes, the two new definitions get
  pins, and `scripts/test_s2b_statements.py` gets mutants for them: dropping the independence conjunct,
  `U` widened to all used symbols (which makes the class empty on N1 inputs), `ψ` replaced by `κ'` on
  dependent symbols, and the `κ`/`r` split from `Defined`. They come for sign-off before the gate.
- **Sanity tests** (`Test/`):
  - on `2^{1/2}·e^{x²}`, `LedgerIndep` (step 4's) is false: `s₁² = 2` contradicts independence. This is
    a `Prop` proof from the ledger, with the ledger read by `#guard`;
  - `LedgerIndepN1` fails when one ledger entry is misread: a positive control for the clause;
  - **non-vacuity** (checklist item 10) needs a defined input with a nonempty ledger whose free
    values are independent. With `k = 0` that needs Hermite–Lindemann (`log 2` transcendental), which
    Mathlib lacks (`Mathlib/NumberTheory/Transcendental/Lindemann/` has only the analytic part). With
    `k = 1`, `c₀^{1/2}·e^{x²}` at a real `κ c₀ = t` with `t`, `log t` algebraically independent needs
    step 4's planned countability argument (ADR 0063 stage 4.6, 400–900, not done there). I propose
    stating it with a failure-site row "no realization exists" and leaving the proof out of the
    trigger, as step 4 did.

**How (F2) goes under (d).** Take `κ'` (by `exists_ext`) and `ψ` from the clause, and `ρ₀`, the
realization of the free tower `LvlK (subD) n`, built by `descend` as in N1-S3 (`RanRad.lean`).
`ev : K[T] → M(r)` sends `T_g ↦ ψ(θ_g)`. It kills `I`: the relations `T_g^{n_g} − w_g` as above, and
`σ_j − φ_j(T)` by `der_identity` at the values. The mirror's `B` is a product of the run's realized
denominators, and each of those is the realized value of an input subterm the input divides by, so
`ev(B̃) ≠ 0` by `Defined`. So `B̃ ≠ 0`. No partial evaluation is needed, and the lowest-terms risk is gone.
(F1) stays algebraic, as at §16.18.

**3. Re-estimate with (d)** (raw `Risch/` lines; trigger 10,500):

| piece | §16.18 | with (d) |
|---|---|---|
| done (N1.2 so far) | ~6,350 | ~6,350 |
| the clause: `LedgerIndepN1`, `InTransClassN1`, the amended `S2bInN1` | — | 60–120 |
| (F1): box monomials independent modulo `I`, lifted to `K` | 500–900 | 500–900 |
| (F2): `κ'`, `ψ`, `ev` on `K[T]/I`, `ev(B̃) ≠ 0` from `Defined` | 1,500–3,000 | 500–1,000 |
| the mirror's symbolic simulation | 600–1,200 | 600–1,200 |
| `SplitCertR.check`'s identities | 300–500 | 300–500 |
| `freeE` on the free entries | 200–500 | 200–500 |
| assembly as C-S2's third case | 300–600 | 300–600 |
| **projected total** | 9,750–13,050 | **8,810–11,170** (midpoint about 9,990) |

The midpoint is under 10,500 and the top of the range is above it. The largest remaining uncertainty is
the mirror's simulation, now combined with (F2)'s `ev`. The optional non-vacuity proof (400–900) is
outside these figures. Tests and trust-base lines are not counted, as before.

**Asked for sign-off:** the three definitions above (the radical degree clause left out, as derived),
and the non-vacuity treatment (stated with a failure-site row, proof optional). On sign-off I add them
on `adr64-s1`, bring the pins and mutants, and continue N1-S4 at (F2).

### 16.20 (d) signed off; the definitions added, pins and mutants (2026-12-13)

**The lead's decision (2026-12-13), verbatim:** "Signed off: LedgerIndepN1, InTransClassN1, amended
S2bInN1 (degree clause left out, provided its derivation from KummerRun is a proved lemma);
non-vacuity via a failure-site row, proof optional, as in step 4. Add to the perfect-power debt entry
that visit order can push an input outside N1 (8^{1/6}·2^{1/2} vs 2^{1/2}·8^{1/6}). Bring pins and
mutants, then continue N1-S4 at (F2). Trigger 10,500."

- **The definitions** are added to `Risch/S2b/CompleteOn.lean` on `adr64-s1`, verbatim as §16.19.
- **The perfect-power debt entry** (§16.5, "Known debt: PP") now names the visit-order route.
- **The degree clause's derivation** becomes a proved lemma, a condition of the sign-off. It is
  `HypRad`'s last clause from `KummerRun` and `LedgerIndepN1`, and is added with (F2), which builds
  the same `κ'`, `ψ`.
- **Failure-site row (non-vacuity, checklist item 10):**

| failure site | excluded by | status |
|---|---|---|
| no realization exists: `InTransClassN1` is empty on every N1 input (no defined input whose free ledger values are independent) | not excluded by a proof. Given independent values, `NL.exists_ext` builds `κ'` and `ψ` exists on `R_D`, so only the instance is missing: with `k = 0` it needs Hermite–Lindemann (not in Mathlib); with `k = 1`, step 4's countability argument (ADR 0063 stage 4.6) | stated, proof optional (the lead, 2026-12-13, as step 4) |

- **Pins and mutants (trust base; for sign-off before the gate)**, commit `7f6558b2` on `adr64-s1`:
  - `Test/S2bStatements.lean`: new pins `LedgerIndepN1_C` and `InTransClassN1_C` (`rfl`), and
    `S2bInN1_C` updated with the new conjunct.
  - `scripts/test_s2b_statements.py`: 8 new perturbations:
    1. `S2bInN1` without `InTransClassN1`;
    2. `LedgerIndepN1` without the independence conjunct;
    3. `U` widened to every used symbol;
    4. dependent symbols read by `κ'` instead of `s`;
    5. `ψ` not tied to `κ'` on `F`;
    6. the absolute log entries' branch dropped;
    7. `InTransClassN1` with independence at other values (`∃ κ₁ r₁`);
    8. `InTransClassN1` without the chain.
  - The existing "S2bInN1 without KummerRun" pattern was adapted to the five-conjunct body.
  - Run: `python3 scripts/test_s2b_statements.py --jobs 3`, exit 0: "S2bStatements negative control
    passed (2 positive, 236 negative controls; 236 perturbations per section, 0 whole file; 156
    section positive controls; 394 compiles, 3 at a time)".
- **The degree clause, proved** (commit `bef4b631`): `Risch/S2b/RadDeg.lean` `degClause_of_kummer`
  gives `HypRad`'s last clause, in its own form, from `KummerRun`'s body for a checked certificate and
  `LedgerIndepN1`'s reading. Its core is `Risch/S2b/BoxRed.lean`:
  - box-reduced polynomials meet the Kummer ideal only in `0` (`boxReduced_mem_boxI`, by the
    `F`-linear box reduction);
  - so when `F[T]/I` is a field, an evaluation at roots of the radicands is injective on them
    (`eval_inj_of_isField`, `linIndep_box_of_isField`).
  
  `boxReduced_mem_boxI` is also (F1)'s first step. Together the two files are 352 lines. Full build
  green (6,099 jobs); `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.

### 16.21 (d) trust base signed off; stop: the mirror's `genE` case fails on in-scope inputs (2026-12-13; for decision)

**The lead's instruction (2026-12-13, overnight), verbatim:** "Overnight, conditional sign-off on the
(d) pins and mutants: if each of LedgerIndepN1 and InTransClassN1 is pinned, S2bInN1's pin is
regenerated, there is a mutant dropping each new conjunct, and the harness rejects all of them, treat
them as signed off and continue N1-S4 at (F2), proving the degree-clause lemma along the way. Stop for
anything else that changes signed text, a failed approach, or the 10,500 trigger. Same
documentation-only gate-failure rule."

**The conditions are met, so the (d) pins and mutants are signed off.**
- Both new definitions are pinned, and `S2bInN1_C` is regenerated (`7f6558b2`).
- A mutant drops each new conjunct (`8b9d5ce4`):
  - from `S2bInN1`: `InTransClassN1`;
  - from `InTransClassN1`: `RealK`, `Defined`, `ChainTrans`, `LedgerIndepN1`;
  - from `LedgerIndepN1`: the independence conjunct and the reading clause.
- §16.20's six other perturbations stay.
- Run: `python3 scripts/test_s2b_statements.py --jobs 3`, exit 0: "S2bStatements negative control
  passed (2 positive, 240 negative controls; 240 perturbations per section, 0 whole file; 156 section
  positive controls; 398 compiles, 3 at a time)".

**Progress.**
- The degree-clause lemma is proved (`bef4b631`, §16.20).
- `ca37b209`, `Risch/S2b/ConstWP.lean` (282 lines): the mirror's constants. These are
  `toFrac_spToFQ`, `mk_eq_spToFQ`, `splitSP_spec`, `wpEmb_eq_evalW` (`wpEmb` is an `evalW`, so
  `WPEval`'s arithmetic applies to it) and `constWP_spec` (a `constWP` pair is the canonical
  representative's numerator and denominator, with the denominator nonzero).
- Full build green (6,100 jobs); `#print axioms` gives only the allowed three.
- N1.2 is at about 7,040 raw lines.

**The stop: the mirror's `genE` case (`mvisitW`, part of `reduceTop` (M), signed off 2026-12-12) fails
on inputs the checker accepts.**
- **What differs.**
  - The checker's exp-generator visit pushes the generator `arg = (v − q + Σ c_j θ_j)/d`. Only `arg`
    has to be free, since it is the tower's data (`RadFlatRun` (i)), and the dropped constant `q`
    is matched against the ledger (`q − shK c = combA σ L m`).
  - The mirror instead descends the whole argument `v` to the free tower (`descendLv (val (ch b))`),
    and also asks `q` to be free (`toKF q`).
  - When the dropped constant involves a dependent symbol, `v` and `q` are not free, so the mirror
    returns `none`. Then `radDyn` proposes nothing, and the run refuses `notFree`.
- **Inputs** (`~/scratch/adr64s4/MirrorGenE.lean`, run through the builder, `repOfC`, `splitLedger`,
  `gensOf`, under `capped.sh`):

| input | ledger | tower free | `RadCert.check` | `mwalkW` | `runE` |
|---|---|---|---|---|---|
| `e^{√2}·e^{x²+√2}` | `log₀ (log 2), exp₁ (√2), exp₂ (e^{√2})` | yes | true | `none` | refused `notFree` |
| `e^{√2}·√2·e^{x²+√2}` | same | yes | true | `none` | refused `notFree` |
| `e^{√2}·e^{x²}·e^{x+√2}` | same | yes | true | `none` | refused `notFree` |
| `√2·e^{x²}·eˣ` (control) | `log₀, exp₁` | yes | true | some | `rel` |

  Without the `e^{√2}` factor (`e^{x²+√2}` alone), the generator is `exp(x² + √2)`, and the input is
  outside N1 by `RadFlatRun` (i). That case is correct.
- **These inputs are in `S2bInN1`, provided `log 2` and `e^{√2}` are algebraically independent over `ℚ`**
  (`LedgerIndepN1`'s free used symbols; Schanuel's conjecture predicts it, and no proof is known).
  - `sfIn` is true, there is no witness generator, and the tower is free.
  - The only dependent entry, `√2`, has its coordinate on `log 2`, whose argument `2` is free.
  - Every entry's denominators are free: `e^{√2}`'s exponent is the dependent symbol, but in a
    numerator.
  - `ℚ(log 2, e^{√2})[T]/(T² − 2)` is a field.

  So `integrateE_completeOn_N1` cannot be proved as signed. It is false for these inputs, unless
  `log 2` and `e^{√2}` turn out to be algebraically dependent.
- **A fix, prototyped in scratch.** In the mirror's `genE` case, descend `v − q` (the checker's own free
  part) instead of `v`, and drop `toKF q`. The rest of the case stays as it is:

  ```lean
  | .exp b, .genE d c q mm => do
      let w ← descendLv rep (val (← ch b) - LvlK.cst s.n q)
      let arg := (w + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK ↥(subD m D) s.n)
      … (cb, r and the push unchanged)
  ```

  On the three inputs, the prototype's candidate passes all four of the run's own checks:
  `RadCert.check`, `SplitCertR.check` against `o.top`, the tower's freeness, and `freeE` on the free
  entries. On the control it gives a candidate that passes as before. The fix is in the untrusted
  proposer: soundness (N1-S3) holds for any proposer, so no soundness statement changes.
- **Options (for decision):**
  - **(a) Amend `mvisitW`'s `genE` case as above** (signed body). Recommended.
    - It needs a test on the three inputs and a routing-conservativity guard (checklist item 11: the
      control's `rel` is unchanged).
    - It also means a review of the other cases for the same pattern. I checked: `genL` descends
      the log's argument, which is the tower's data itself. `rwE` and `rwL` read only `constWP` of
      ledger combinations.
    - It adds about 20 code lines, and makes the mirror's simulation of `genE` simpler (it mirrors
      the checker's `arg` directly).
  - **(b) Narrow the scope:** a `RadFlatRun` clause (iv), every exp generator's dropped constant free
    of the dependent symbols. This changes signed text, and excludes `e^{√2}·e^{x²+√2}`.

**Estimate.** Unchanged, at 8,810–11,170 under (a). The simulation's `genE` case gets simpler, not harder.

### 16.22 Option (a) signed off and done (2026-12-13)

**Decision (the lead, 2026-12-13).** Option (a): the mirror's `genE` case descends `v − q` (the
checker's own free part) and drops the freeness test on `q`. Pin `reduceTop` with a mutant restoring
the old behaviour; test the three inputs and guard the control. Continue N1-S4; trigger 10,500.

**Done** (`adr64-s1`, commit `2390590e`):
- `mvisitW`'s `genE` case, as in §16.21's text (signed body changed with sign-off).
- **Pins.** `radDyn`'s pin names `reduceTop`, so a change inside the mirror was not caught. New pins
  by `rfl`: `mvisitW_C`, `mwalkW_C`, `reduceTop_C`.
- **Mutants.** `mvisitW` with the old `genE` case (descends `v`, requires `q` free); `mwalkW` ignoring
  the visits; `reduceTop` with an empty walk. `python3 scripts/test_s2b_statements.py`: 243 negative
  controls, all rejected, 159 section positive controls, exit 0.
- **Tests** (`Test/S2bRunE.lean`), recorded answer changes (rule 14; refused → `rel`, not an
  `integral` ↔ `notElementary` flip):

  | input | before | after |
  |---|---|---|
  | `e^{√2}·e^{x²+√2}` | refused `notFree` | `rel` |
  | `e^{√2}·√2·e^{x²+√2}` | refused `notFree` | `rel` |
  | `e^{√2}·e^{x²}·e^{x+√2}` | refused `notFree` | `rel` |
  | control `√2·e^{x²}·eˣ` (checklist item 11) | `rel` | `rel` |
  | `e^{x²+√2}` (outside N1) | refused `notFree` | refused `notFree` |

  The "before" column is §16.21's diagnostic run on the signed body.
- Full build green (6,100 jobs). Related test files re-run, all pass: `S2bRadDyn`, `S2bP`, `S2bC1`,
  `S2bC2`, `FFCanonRuns`, `Adr55Build1`, `S2bWide1`–`5` (the slow files are left to the gate).

### 16.23 N1-S4 progress, and a stop on the 10,500 trigger (2026-12-13)

**Done since §16.22** (`adr64-s1`, all pushed; each commit with a green full build and the allowed
axioms only):

| commit | module | what is proved |
|---|---|---|
| `c3f59cec` | `MirrorSim` | `mvisit_sim`, `mwalk_sim`: the mirror simulates the checker, given the final tower free of `D` (on `canonRep`) and the shifts `0`. Tools: `descendLv_spec`/`descendLv_isSome`, `constWP_isSome`, `wpEmb`'s arithmetic. |
| `4573b953` | `MirrorSim` | `mwalk_top`: on a checked certificate with no witness generator, the mirror's pair for `top` is well formed, `wpEmb B ≠ 0`, and `top = wpEmb A / wpEmb B`. |
| `453bb190` | `SplitOK` | `reduceW_isSome`: the split's reductions succeed. |
| `89153639` | `SplitOK` | `mwalkW_TZ`: the mirror's pairs have no `T` exponent. |
| `00b2fed2`, `09b829d4` | `SplitCheck` | `backW_emb`, `thetaExp_mono`; **`splitFrom_check`: if the split succeeds, `SplitCertR.check` passes** (both F4 identities). |

Size: 1,747 new lines (912 + 323 + 512), plus about 110 for §16.22's change, pins and tests.
N1.2 is now at about **8,830 raw lines**.

**What remains for N1-S4:**

- **(R1) The split succeeds.** This needs Gauss's homogeneous condition and the multiplier's zero
  tail. Both follow from one evaluation `ev` (κ′ on the free tower via `descend`, `T_g ↦` realized
  θ_g), which kills the relations:
  - **(F1)** `ev` is injective on box-reduced polynomials: Kolchin's `linIndep_const_sub` plus
    `degClause_of_kummer`.
  - **(F2)** `ev(B) ≠ 0`: a second invariant over the walk, with `ev(B_p) ≠ 0` and
    `ev(A_p) = val_p·ev(B_p)`. For the constants, the canonical denominator divides `c·Q` by
    `bezout_const`. So the risk noted in F2PLAN is resolvable, and this is not a failed approach.
  - The realization setup (κ′, ψ, ρ₀) must be rebuilt without `rad_setup`'s `hsc`.
  - Estimate: 1,150–1,450 lines.
- **(R2) `freeE` on the free entries.** `LedgerFree` of the free sub-ledger from `LedgerIndepN1`,
  adapting `ledgerFree_of_indep`/`ledgerFree_of_ord` to the filtered ledger. Estimate: 300–500 lines.
- **(R3) Assembly** into `integrateE_completeOn_N1`: the radical route finds the candidate, then
  combine with C-S2's other cases. Estimate: 300–500 lines.

**Re-estimate.** 1,750–2,450 lines remain, so the projected total is **10,580–11,280**. The low end
is above the 10,500 trigger, so I have stopped. The measured overrun on this stage so far is about
1.3× the per-piece estimates.

**For decision:**
- (i) Raise the trigger to about 11,500 and continue (R1)–(R3) as planned.
- (ii) Land the proved pieces now through a code gate (they are untrusted-proposer proofs; no signed
  text changed since §16.22), then continue.
- (iii) Narrow N1-S4's claim. For example, state the split's success as a hypothesis now, and leave
  (F1)/(F2) to a follow-up. This changes signed text.

### 16.24 N1-S4: (R1) and (R3) proved, R2 left as known debt; stop under the 11,500 trigger (2026-12-13)

**Decision (the lead, after §16.23):** (ii), then (i).
- Gate the proved pieces now.
- Finish (R1)–(R3) under a firm 11,500 trigger.
- If the trigger is crossed, stop with the proved pieces on main and the headline recorded as known
  debt. Not (iii).
- After N1-S4 lands, pause radical constants and write a short inventory of what carries over to
  mixed towers.

**Gate 1 passed.** `adr64-s1` (§16.22's change, pins, mutants, tests, `MirrorSim`, `SplitOK`,
`SplitCheck`) is merged to main: merge `61dde1e`, record `bada8a1b`. It passed in 44 minutes.

**Proved since** (`adr64-s1`, 2,149 new lines; each commit with a green full build and the allowed
axioms only):

| module | lines | what it proves |
|---|---|---|
| `RadPsi` | 237 | `psi_exists`: `R_D` is a localization of `ℤ[X]` at the non-dependent polynomials, so ψ exists, extends κ′ on `F` and sends `σ_j ↦ s_j`. |
| `RadHyp` | 118 | `hypRad_of_N1`: `HypRad` at a reached pass, from `InTransClassN1` and `KummerRun`. |
| `RadReal` | 338 | `rad_setup0`: `rad_setup` without a split. `F_wpEmb`: the walk's reading of a mirror pair is its evaluation. `canonDen_dvd` and `GoodC`: the canonical denominator divides every denominator. |
| `RadDen` | 441 | `NodeRel` and `mwalk_rel`: the mirror's denominators. `den_read_ne_zero`: the (F2) core. |
| `RadF2` | 221 | `mwalk_top_F`: (F2), `top`'s denominator reads as nonzero. `F1_inj`: (F1), via Kolchin. |
| `SplitSucc` | 321 | `splitFrom_succeeds`: at a suitable evaluation, the split succeeds (Gauss and the multiplier's tail). `F_evalW`. |
| `RadOK` | 283 | **`reduceTop_ok`, which completes (R1)**: the radical proposer's split succeeds and passes the run's check. |
| `RadComplete` | 190 | **(R3)**: `relRoute_decided_N1`, `fromBuilder_decided_N1`, `runE_total_N1`, and **`integrateE_completeOn_N1_of_R2`**: N1-S4's statement, with R2 as a hypothesis. |

N1.2 is now at about **10,990 raw lines**.

**Known debt: R2 (freeE on the free entries).** The signed headline `integrateE_completeOn_N1` is not
proved. What is proved is `integrateE_completeOn_N1_of_R2`, whose only extra hypothesis is R2:

- **The statement.** For each N1 input's certificate without a descent, and the run's `gensOf`
  certificate, `freeE rep ptDyn k J (c.ledger.filter (· ∉ dep)) = true`.
- **Why it does not fit.** It needs `LedgerFree` of the free sub-ledger:
  - **The exponents' half.** This plausibly follows from `splitLedger`'s greedy basis (an exp
    entry is free only if `spanQS` fails) together with the log symbols being fresh.
  - **The log bases' half.** This needs a structure-theorem argument like step 4's
    (`FreeL`/`OrdPass`/`OrdStep`, about 960 lines). That argument rests on an injective field
    realization, and ψ on `R_D` is not one (it sends the dependent symbols to algebraic values).
  - **Estimate.** 400–700 lines, against the roughly 510 left under 11,500. So I stopped before
    the trigger rather than cross it partway through.

The signed statement and definitions are unchanged.

**Gate 2** (R1, R3, the conditional headline) is running at the time of writing. Its result will be
recorded when it finishes.

**Inventory: what carries over to mixed towers.** The lead asked for this at the pause.

*Carries over:*
- **The certificate split with witnesses.**
  - `SplitCertR` and its run-computed check (θ, w, `rels`).
  - `reduceW` and `backW`.
  - `splitFrom_check`: every successful split passes the check.
  - `splitFrom_succeeds`: success at any evaluation that kills the relations, reads `backW`, is
    injective on box-reduced polynomials and does not kill `B`.

  These are stated over an abstract evaluation, so they apply to any extension by radicals whose
  relations are monomial.
- **The mirror pattern.**
  - Replaying the checker's walk over a sub-tower: `mvisit_sim`, `mwalk_sim`.
  - Recording each visit's denominator: `NodeRel`.
  - Reading it at a realization: `den_read_ne_zero`, with an abstract reading Φ.
- **The realization machinery.**
  - `rad_setup0`, `F_wpEmb` and `F_evalW`.
  - `psi_exists`: a localization reading of a polynomial ring over a free field.
  - `canonDen_dvd` and `GoodC`: canonical denominators read as nonzero.
- **The Kummer step.** `BoxRed`, `degClause_of_kummer`, and Kolchin's `linIndep_const_sub` /
  `F1_inj`. These carry over for radicals of **constants** over any differential field whose new
  constants are controlled.
- **The form of the independence conditions.** `LedgerIndepN1`'s shape: free used symbols
  algebraically independent, plus a reading ψ of the dependent part that is consistent with the
  ledger.

*Does not carry over:*
- **Kolchin's lemma at the Kummer step needs the radicals to be constants** (θ′ = 0).
  - In a mixed tower an algebraic element over a non-constant field (`√x`, `√(1+eˣ)`) is not a
    constant, so `F1_inj` fails.
  - Linear disjointness needs Kummer theory over the differential field itself, in the style of
    Rosenlicht and Bronstein, ch. 9 (unverified citation).
- **`splitLedger` and `gensOf`** compute a Smith form over the exponents of constant symbols.
  Mixed towers need algebraic relations among non-constant generators, which is a different
  generator calculus.
- **The mirror's descent assumes the dependent symbols stay out of the tower** (`RadFlatRun`;
  `descendLv`, and `genE`'s `v − q`). In mixed towers the algebraic elements sit inside the tower.
- **The (d) realization reads constants.** κ′ and ψ are evaluations of constant fields. Algebraic
  functions need branch-aware realizations.
- **R2 itself** is specific to the constants ledger.

**Gate 2 passed** (45 min): merge `e4a97da`, record `16c5b53f`. R1, R3 and `integrateE_completeOn_N1_of_R2` are on main.

### 16.25 N1-S4 closed with known debt; radical constants paused (2026-12-13)

**Decision (the lead, 2026-12-13):**
- Leave `integrateE_completeOn_N1` as known debt.
- R2 is recorded precisely in `notes/known-debt.md` § "43. N1-S4's headline
  `integrateE_completeOn_N1` holds only modulo R2…": its statement, why step 4's injectivity
  argument fails here, and that the exponents' half is likely from `splitLedger`.
- `integrateE_completeOn_N1_of_R2` is on main (gate 2, merge `e4a97da`, record `16c5b53f`).
- **Radical constants are now paused.** Next is publication preparation, per
  `notes/pre-release-plan.md`.
