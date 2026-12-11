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
