# ADR 0065, amendment C: C1's chain construction and Round-2 speed (known-debt 44)

- **Status:** **signed off by the lead (2026-12-15)**, draft v1: decision C1 approved (F1, F2, F3, F5; stop rule
  1,000); C2: option (iii), F6 deferred, to be bundled with F4 later; C3: the §11 pointer is left to the
  general-curves session, to which the lead passes §8's facts. The lead, verbatim: "Amendment C: C1 approved (F1,
  F2, F3, F5; stop rule 1,000). C2: option (iii), F6 deferred, to be bundled with F4 later. C3: leave the §11
  pointer to the general-curves session; I'll pass it §8's facts. C5b-3's gate has already merged (c384e8af), so
  just check the lock as usual. Build it." Build log: §10.
- **The lead's instruction (2026-12-15):** "take on the fix yourself: write it as an ADR 0065 amendment (C1's chain
  construction: F1 mod-p chain, F3 elimination multipliers as proved-equal @[csimp], plus F2, F5 and F6), with sizes
  and the effect on C5a's test expectations, for my sign-off before building. F4 as a later follow-up; F8 not
  pursued. Coordinate with the general-curves session (it's working on C5c in Risch/GC/C5*); don't touch its files,
  and gate only when its C5b-3 gate isn't running."
- **Background:** known-debt 44 and its scoping note `notes/2026-12-15-debt44-absirr-profile.md` (merged `4d7bfab8`):
  the profile, the measured fixes F1–F8, and certificate-route timings on eleven curves.
- **Why a separate file:** the general-curves session is editing `0065-class-c.md` on `adr65-c5b3`. As with ADR
  0031's amendment R, the amendment lives beside the ADR. The lead may ask for a one-line pointer in §11 at merge.
- **Branch:** `adr65-amendC` (`~/scratch/wt-adr65amC`, from `main` `4d7bfab8`).

## 1. Prior decisions this builds on (rule 22)

Searched `0065-class-c.md` (including §11 and §18), the other ADR files, `CLAUDE.md` and `known-debt.md` for
`withChain`, `mkChain`, `spanBasis`, `D-C1-1`, `decision 5`, `csimp`, `stackDiag`, `stopPR` and "body pinning".

- **§8, decision 5** (2026-12-12): "reference implementations first; `@[csimp]` speed-ups only after measurement".
  The measurement is the scoping note above.
- **D-C1-1** (signed 2026-12-13): the (c4′) chain witnesses and `checkChain`, in the trust base. **Unchanged here.**
  The amendment changes only how the untrusted producer finds a chain that the unchanged `checkChain` accepts.
- **§11.3** (signed 2026-12-13): the Round-2 producer's design. F1, F2, F5 and F6 change its untrusted steps. This
  amendment is the sign-off request for those changes.
- **§18.17** (2026-12-15): body pinning for definitions named in pinned statements. It names `absIrrDecide` and
  `R2.finite`; the pins are scoped, not built.
  - F2 changes `absIrrDecide`'s body (§3). `R2.finite`'s text does not change, but its value does: it calls `round2`.
  - If the C1 body pins land first, this amendment updates the copies of those two bodies in the same merge.
- **Not pursued:** F8 (external producer; lead, 2026-12-15). **Deferred:** F4 (fast CompPoly division) and F7 (a
  compiled run).

## 2. What changes, in one table

| fix | where | kind | certificate fields that change | basis `B`, `Bi`, `δ` |
|---|---|---|---|---|
| **F1** chain on `Iʲ + pΛ` | `ChainProd.lean` (`mkChain`), `ChainSpec.lean` (proofs) | producer, untrusted | `k`, `ch`, `chW` | unchanged |
| **F2** no chain in Steps 1–2 | `R2Prod.lean` (new `round2` without `withChain`), `R2Decide.lean` (`absIrrDecide`, `hdim`) | producer | none in the output (Steps 1–2's certificates are discarded) | unchanged |
| **F3** D1's multipliers computed once | `Diag.lean`: `stepM` and `@[csimp] step_eq_stepM` | proved equal | none | unchanged |
| **F5** one stacked diagonalization per round | `R2Prod.lean` (`round`; `stopPR`/`stackDiag` read one `diag`) | producer refactor, same values | none | unchanged |
| **F6** rational content removed from each new basis element | `R2Prod.lean` (`round`, enlarge branch) | producer | through the basis, every field of later rounds | changed only where some element's content ≠ 1 (on the test curves: only the `n = 5` curve; §5) |

No checker, no certificate format, no signed statement text (except possibly F6's binder; §3.5, decision C2), no
`instance` of `Differential`, nothing in `Risch/DifferentialAlgebra/`. Nothing under `Risch/GC/C5*`.

## 3. The changes in detail

### 3.1 F1: chain levels `Iʲ + pΛ`

`mkChain` builds level `j + 1` as `spanBasis` of the products `G_a · L_j[b]` **reduced mod `p` coordinatewise**,
stacked on the `n` rows `p·eᵢ`. The witness of a product `v` (its coordinates over the new level) is
`W(v) = bc.2 (v mod p) + Σᵢ (vᵢ div p) · bc.2 (p·eᵢ)`. That is polynomial because `v mod p` and every `p·eᵢ` are
members of the spanned list (`spanBasis_coords`), and `vᵢ = (vᵢ mod p) + (vᵢ div p)·p`. The stop test is
unchanged: all entries of the level divisible by `p`. So are the fuel `n² + 2` and `withChain`'s fallback.

Validity (paper): `G·(Iʲ + pΛ) ⊆ Iʲ⁺¹ + pΛ`, because `G ⊆ Λ` and the structure constants are polynomial. And
`Iᵏ + pΛ = pΛ` once `Iᵏ ⊆ pΛ`. Proof changes in `ChainSpec.lean` (today 474 lines):
- `lev_span` becomes "every element of level `j` lies in `span(products of j + 1 generators) + pΛ`";
- `stopP_of_H`: under the unchanged (H), every such element has coordinates divisible by `p`;
- `checkChain_lev`: the witness identity above.

`withChain_checkChain` and `withChain_fields` keep their statements. `Test/Adr65ChainSpec.lean`'s guards still hold
(measured on its fixture `MC0`: `k = 2`, `checkChain` true, `m` and `Ψ` unchanged).

### 3.2 F2: Steps 1–2 without the chain

`absIrrDecide` keeps only the bases from Steps 1–2 (`| some (B, _) =>`). A `round2NC` (the same as `round2`, with
`.stop` returning the certificate without `withChain`) replaces `round2` in Steps 1–2 and in `hdim`. The lemma
`round2NC_fst : (round2NC C p f B₀).map Prod.fst = (round2 C p f B₀).map Prod.fst`, by induction on the fuel with
`withChain_fields`, lets every existing proof about Steps 1–2 (`absIrrDecide_rounds`, `absIrrDecide_eq_decideFrom`,
`R2H0`, `R2AcceptStep`) keep using `round2`'s facts. **The output of `absIrrDecide` is unchanged by F2**.

### 3.3 F3: `@[csimp]` on D1's step

`stepM` is `Risch.Diag.step` with `cr` and `cc` computed once into arrays (`cr r = 0` off `k < r`, where `rowElim`
does not read it). `@[csimp] theorem step_eq_stepM : @step = @stepM`, proved by `funext` and array extensionality,
pointwise from the definitions. It sits right after `step` in `Diag.lean`, before `stage` (which is compiled after
it), and leaves `diag_spec` and every proof untouched. Measured equal at every step (16 of 16) and **14×** faster on
the stacked diagonalization (scoping note §3).

### 3.4 F5: one stacked diagonalization per round

In an enlarging round, `stopPR` diagonalizes `[Φ mod p ; p·I]`, returns `none`, and `stackDiag` diagonalizes the
same matrix again. `round` computes it once (`let s2 := diag eucPoly (ofL (stackMat Phi p n) (n*n+n) n)`), and
`stopPR`/`stackDiag` become functions of `s2`. Rewrite lemmas `stopPR Phi p n = stopPRof (stackS Phi p n)` (and the
same for `stackDiag`) are `rfl`. They keep `R2EnlargeMain.lean` (22 uses), `R2Spec.lean` (7) and `R2Stop.lean` (3)
as they are, up to one `rw` per use. Same values.

### 3.5 F6: a content-free basis after each enlargement

After the enlargement normalizes each new element by the monic gcd of its numerator and denominator, F6 also divides
the numerator by its **rational content** (gcd of the coefficients' numerators over the lcm of their denominators,
positive). That is a unit scaling, so the order is the same. `R2EnlargeMain`'s span lemma needs one more step (a
unit multiple of a basis element spans the same `K[x]`-module). The rest of Round 2's proofs only use the basis's
span and determinant, up to a unit.

On the `n = 5` curve the enlargement makes one element whose content has 5,459 bits; removed, the basis has 3-bit
coefficients. On every other curve tested, every element's content is already 1, so `B` does not change (§5).

**The generic-`K` problem (decision C2).** `absIrrDecide` is generic over a field `K`, and "rational content" exists
only for ℚ. Three ways:

- **(i)** A class `BasisNorm K` (`unit : List (Poly K) → K`, nonzero), a low-priority instance `1` for every field
  and a ℚ instance by content; `round`, `round2` and `absIrrDecide` take `[BasisNorm K]`.
  - Completeness has to be proved for every instance (unit scaling), so `absIrrDecide_complete` gains a
    `[BasisNorm K]` binder. That is a pinned text change: one binder, and `Test/Adr65Statements.lean`'s pin is updated.
  - The class and its ℚ instance are new definitions that a headline depends on, so they are part of this sign-off.
  - Size **120–250**.
- **(ii)** The generic monic form: scale by the inverse leading coefficient of the first nonzero coordinate. No
  binder, but it **changed the basis of the ordinary-triple-point quartic** (`B`, `Bi`, and then `m`, `U`, `V`, `Vi`,
  `d`, `Cw`, `Ψ`) on today's test spread, so it is rejected.
- **(iii)** No F6.
  - `n = 5`: 175 s instead of 129 s for the producer, and 34 s instead of 14 s for `checkAccept` (certificate
    entries of 13,299 against 4,466 bits).
  - No other curve tested changes.

**Recommendation: (iii) now, (i) together with F4.** F1–F5 already bring `n = 5` from over an hour to about
3 minutes. (i) buys 1.4× on the producer and 2.4× on the checker for that curve, at the cost of a pinned-text change.
**Content normalization inside D1 is not proposed:** with F1–F5 it bought nothing on the quartics, and 8 % on `n = 5`
(118.5 s against 128.7 s, both with F6(a)). Normalizing D1's columns changed bases (high-multiplicity, triple point
and tacnode quartics).

## 4. Rule 9c table

| stage | input | witness or problem data |
|---|---|---|
| `absIrrDecide` | `C` | problem data |
| Round 2 (`round`, `round2`) | `p = sqfree (discPow C)`, `B₀ = powBasis`, the previous round's basis | computed from `C` (p, B₀), or produced by the previous round from `C` |
| F1's chain (`mkChain`) | the certificate `c`, its generators `G` (from `c.V`, `c.h`) | computed by the run; level bases and witnesses are witnesses, checked by `checkChain` |
| the checkers (`checkMax`, `checkMaxAt`, `checkAccept`) | `C`, `B`, `mc`, `Bi`, `mci`, `δ` | unchanged: `C` is problem data, the rest are witnesses, every sub-problem computed from them |
| C5a (`goodRedC`, `badBound`, `primeSearchC`) | the accept certificate | unchanged: computed by `absIrrDecide` from `C` (§17.6) and checked |

No stage gains an input. `absIrrDecide` stays a deterministic, verified procedure, so C5a's provenance ("the
acceptance certificate that C1's `absIrrDecide` returns") holds as before.

## 5. Evidence (prototype, interpreted, light jobs)

The prototype (`~/scratch/adr65amC/A1.lean`, drivers `runA.lean`, `runC.lean`, `runE.lean`, `runB_*.lean`; output
`results.log`) copies `round`'s and `absIrrDecide`'s bodies line by line, with D1 as `stepM` in a loop, F1's chain,
F2, F5, and optionally F6. Trager, the constants step, `infElt` and every checker come from the library. Each result
was passed to `AC.checkAccept` and, where the library finishes, compared field by field with the library's output.
Times in ms; timings of runs that shared the 2-CPU light slice vary by up to about 1.5×.

**F1 + F2 + F3 + F5** (the proposed build, no F6):

| curve | n | library `absIrrDecide` | amended | `checkAccept` | `B`, `Bi`, `δ` vs library | certificate fields that differ |
|---|---|---|---|---|---|---|
| cusp `y² = x³` | 2 | 29 | 22 | true, 3 | equal | `ch`, `chW` |
| `y² = x²(x−1)²(x+1)(x+2)` | 2 | 53 | 34 | true, 3 | equal | `ch`, `chW` (finite only) |
| `y³ = x²(x−1)²(x−2)` | 3 | 208 | 98 | true, 10 | equal | `ch`, `chW` |
| `(y² − x³)² − x⁷` | 4 | 1,178 | 415 | true, 35 | equal | `ch`, `chW` |
| `y⁵ = x²(x−1)³` | 5 | 1,533 | 570 | true, 59 | equal | `ch`, `chW` (finite only) |
| `y⁶ = x³(x−1)²` | 6 | 4,518 | 1,439 | true, 156 | equal | `ch`, `chW` |
| ordinary triple point `y⁴ + y³ − x³ + x⁴` | 4 | 15,475 | 728 | true, 92 | equal | `ch`, `chW` (finite only) |
| tacnode `y⁴ + xy³ + y² − x⁴` | 4 | 10,120 | 1,551 | true, 154 | equal | `ch`, `chW` (finite only) |
| cuspidal quartic | 4 | > 240 s | 2,488 | true, 254 | (no library result) | |
| **nodal quartic (§10.9a)** | 4 | **> 20 min** | **3,037** | true, 305 | (no library result) | |
| `n = 5` nodal (§10.9a.1) | 5 | > 60 min | 175,203 | true, 33,711 | (no library result) | |
| `n = 5` nodal, with F6(a) | 5 | | 128,682 | true, 14,007 | | |

Also run, all accepted with `B`, `Bi`, `δ` equal to the library's and only `ch`/`chW` different: C5a's five test
curves (next table).

**Effect on C5a's test expectations** (`Test/Adr65C5a.lean`, `Test/Adr65C5aSearch.lean`; the library against F1 +
F2 + F3 + F5; F6(a) gives the same rows, since it changes no basis on these curves):

| curve | pinned guard | library | amended |
|---|---|---|---|
| `Cell` `y² = −x³ − 1` | `good` at 2, 3, 5, 7, 11 = F, F, T, T, T | same | same |
| | `bbWith Cell Cell == some 12288`; `% 7 == 3` | 12,288 | **12,288** |
| | `search Cell == some 5` | 5 | 5 |
| | δ₁ + 1 rejected at 11 | rejected | rejected |
| `Ccusp` `y² = −x³` | `good` 2, 3, 5 = F, T, T; `search == some 3` | same | same (`badBound` 8,192 both) |
| `Cnode` | `good` 2, 3 = F, T; `search == some 3` | same | same (`badBound` 4,096 both) |
| `Cr4` | `good` 3, 5, 11 = F, T, T | same | same (`badBound` changes; not pinned) |
| `Cbad7` | `good` 5, 7 = T, F | same | same (`badBound` 226,775,649,501,184 both) |
| `Cy3` `y³ = x` (`C5aSearch`) | `goodRedC 2` true and `primeSearchC == some 5` | true, 5 | true, 5 (`badBound` 774,840,978 both) |

**No C5a expectation changes.** `badBound` includes the chain fields (`coeffsMC`), so it can change: on `Cr4` it
does, but no test pins `Cr4`'s value. The variants not proposed would have changed pins. Monic row normalization in
D1 doubles `Cell`'s `badBound` to 24,576, flipping `bbWith Cell Cell == some 12288` and `% 7 == 3`. Column
normalization and the monic F6 change bases.

**Other tests.** No test pins `ch`/`chW` of `absIrrDecide`'s output (searched: `Test/Adr65*.lean`).
`Test/Adr65Chain.lean` uses hand-written certificates (unaffected). `Test/Adr65ChainSpec.lean`: still `k = 2` (above).
Every other `Adr65*` test that calls `absIrrDecide` reads only `B`, `Bi`, `δ` and the non-chain fields, which do not
change on its curves. Each will be re-run at the build, and any change is recorded here (rule 14). The general-curves
session's C5b tests use a quartic chosen because the nodal one did not finish (§18.6); after the build the nodal
quartic can return to them, but that is the general-curves session's decision.

## 6. Sizes

| item | lines (proofs included) |
|---|---|
| F1: `mkChain` (+20), `ChainSpec.lean` (`lev_span`, `stopP_of_H`, `checkChain_lev`, the `mod`/`div` identity through `toPoly`) | 150–300 |
| F2: `round2NC`, `round2NC_fst`, `absIrrDecide`/`hdim` bodies, proof call sites | 40–80 |
| F3: `stepM`, `step_eq_stepM` | 40–100 |
| F5: `round` refactor, `rfl` rewrite lemmas, call sites in `R2EnlargeMain`/`R2Spec`/`R2Stop` | 30–80 |
| tests: the nodal and cuspidal quartics accepted (with `checkAccept`), F1's controls, `step = stepM` value guards, degenerate rows (§7) | 100–200 |
| **total without F6** | **360–760** |
| F6 option (i), if chosen | +120–250 |

Stop rule: 1,000 lines without F6, 1,300 with it. Past it, stop and report.

## 7. Pre-sign-off checklist

1. **Rule 9c:** §4. No problem data supplied; the provenance of C5a's certificate is unchanged.
2. **Degenerate settings** (run from the text; the "test" column says what exists now and what the build adds):

   | row | expected | evidence now | build test |
   |---|---|---|---|
   | `p = 1` (constant discriminant; §11.6a) | `x % 1 = 0`: the stop test holds on `G`, `k = 1`, no levels; F1 = today | by the definitions | `#guard` on a `withChain` with `p = 1` |
   | `p = t` (every run at ∞) | as today: `k = 1` when `G ≡ 0 mod t`, otherwise mod-t levels | all 11 curves' ∞ certificates accepted, `k∞` from 1 to 6 | guards on `y⁶` (`k∞ = 6`) and the triple point (`k∞ = 1`) |
   | every product ≡ 0 mod `p` | level 2 = a basis of `pΛ`, `k = 2` | nodal and cuspidal quartics, `MC0` | `MC0` guard (exists), nodal quartic |
   | zero multipliers (F1's `vᵢ div p` = 0; F6's scale) | F1: the witness reduces to `bc.2 (v mod p)`; F6: a zero vector has content 1 by definition (never divided by 0) | by the definitions | a guard with a zero product |
   | characteristic `p > 0` | the producer stays generic; F1 uses `%`/`/` over any field; F3 is an equality | not run over `ZMod` (`absIrrDecide` runs over ℚ in every caller) | a `ZMod 7` guard on `withChain` |
   | zero derivation, constant inputs | n/a (no derivation here); constant `F` coefficients: the cusp and `y⁵`/`y⁶` rows | measured | existing |
   | call-site generality | F1's lemmas hold for any certificate with polynomial structure constants, as (H) requires today | — | the `ChainSpec` statements keep (H) as their only hypothesis |
   | degenerate witnesses (empty chain, `k = 0`, a level dropped, witnesses zeroed) | rejected by the unchanged `checkChain` | rejected on the finite certificates (scoping note §3). At ∞, with `k = 1`, "witnesses zeroed" and "levels reduced" have nothing to change (vacuous there) | permanent guards on the nodal quartic's finite certificate |

3. **Honest-input controls:** every curve of §5 is accepted, with `checkAccept` true.
4. **No unstated signatures:** the new or restated lemmas are `round2NC_fst`, `step_eq_stepM`, the `rfl` rewrites of
   F5, and `ChainSpec`'s three restated lemmas (their statements given in §3.1). No headline changes, except
   decision C2's option (i).
5. **Path coverage:** every branch of `absIrrDecide` on accepted curves runs on the spread: enlarging and stopping
   rounds; runs at ∞ with and without levels; Trager; both accept re-runs. The constants branch
   (`constantsStep`) is untouched, apart from F5's shared diagonalization in its rounds. At the build: one refusal
   curve (`y² − 2x²`, `h = 2`) re-run.
6. **Stand-ins:** none. The prototype computes every stage, and the accept certificates are checked by the library's
   `checkAccept`.
7. **Failure-site table:** no new exit and no new failure site (the producer's `stuck` is unchanged; `withChain` keeps
   its fallback). At the build, `scripts/check_failure_sites.py` is run on the draft lemmas.
8. **Mutation table:** at the build, on a spec beside the draft (`~/scratch/adr65amC/mutants.json`), with
   `--strict-listings`. Planned mutants: F1's stacking without the `p·I` rows; the witness formula without the
   `div p` term; the `mod p` reduction dropped; F2 applied to the accept re-runs as well (so the certificate has no
   chain); `stepM`'s `cr` computed for every row (equal; listed as equivalent).
9. **Corpus reach:** n/a. The timing claims come from a prototype; at the build they are re-measured through the
   library's `absIrrDecide` and recorded here.
10. **Non-vacuity:** n/a (no answer's meaning changes).
11. **Routing:** n/a.
12. **Non-vacuous negative controls:** item 2's last row. The controls at ∞ are listed as vacuous, not counted.
13. **`ImplSound`/`ImplDecides`:** n/a.
14. **Statement checks:** no pinned text changes (without F6(i)). `Test/Adr65Statements.lean` is re-run at the build.
15. **`check_k_hyps`:** n/a (no signed statement is generalized).

## 8. Coordination and gate

- **The general-curves session** works on C5c in `Risch/GC/C5*` (branch `adr65-c5b3` and after). This amendment
  touches `Diag.lean`, `ChainProd.lean`, `ChainSpec.lean`, `R2Prod.lean`, `R2Decide.lean`, the C1 proof files that
  use them (`R2Complete`, `R2H0`, `R2AcceptStep`, `R2Total`, `R2EnlargeMain`, `R2Spec`, `R2Stop`) and new tests. It
  does not touch `Risch/GC/C5*` or the C5 tests.
- `Diag.lean` (D1) is also used by C1's `leftKernel` over `K` (`eucField`). F3 is an equality, so that use is
  unaffected.
- No general-curves session appeared among this session's message peers (2026-12-15), so nothing has been sent yet.
  The facts for it (rule 16) are this table and §5's "other tests" paragraph; they will be sent when it is reachable,
  or the lead can pass them on.
- **Gate:** only when the general-curves session's C5b-3 gate is not running. Before `gate_merge.sh`: no
  `gate_merge.sh` process for `adr65-c5b3`, and the lock free (`flock -n -s ~/scratch/ci-local/lock true`). One gate
  for the whole amendment, after F1, F2, F3 and F5 are built; each fix stays a separate commit (rule 4).

## 9. Decisions for the lead

- **C1.** Sign off F1, F2, F3 (as `@[csimp]`) and F5 as described, with the 1,000-line stop rule.
- **C2.** F6: (iii) now and (i) together with F4 (recommended); or (i) now (one binder added to the pinned
  `absIrrDecide_complete`, +120–250 lines, stop rule 1,300); or (ii) is rejected (it changes bases).
- **C3.** The pointer in `0065-class-c.md` §11: at merge, or left to the general-curves session.

## 10. Build log (branch `adr65-amendC`, 2026-12-15)

**Commits** (one per fix, rule 4):

| commit | fix | files |
|---|---|---|
| `8b9f0b79` | F3 | `Diag.lean`: `stepM`, `@[csimp] step_eq_stepM` |
| `b622a7b0` | F5 | `R2Prod.lean`: `stepPR`, `stepPR_eq`, `roundF`, `@[csimp] round_eq_roundF` |
| `d0db4969` | F1 | `ChainProd.lean`: `remP`, `pRows`, `modpList`, `witP`, `mkChain`. `ChainSpec.lean`: `cmulL_pDvd`, `cmulL_sup`, `lev_span` (now `prodSpan ⊔ pDvd`), `witP_coords`, `stopP_of_H` and `checkChain_lev` adapted |
| `7a2452a1` | F2 | `R2Prod.lean`: `roundNC`, `Out.mapStop`, `round_eq_mapStop`, `round2NC`, `round2NC_fst`. `R2Decide.lean`: `absIrrDecideNC`, `@[csimp] absIrrDecide_eq_NC` |
| `0085b106` | tests | `Test/Adr65AmendC.lean` |

**Size:** 489 lines added, 34 deleted (`Risch/` and `Test/`), against the estimate of 360–760 and the stop rule of
1,000.

**Deviations from the signed text, none of which changes a statement or an output:**
- **F2 and F5 are `@[csimp]` lemmas, not body changes.**
  - `absIrrDecide`, `round`, `stopPR` and `stackDiag` keep their bodies verbatim. Compiled and interpreted code
    run `absIrrDecideNC` and `roundF`, proved equal.
  - So no proof changed (§3.2 and §3.4 had planned rewrites in `R2Complete`, `R2H0`, `R2AcceptStep`,
    `R2EnlargeMain`, `R2Spec` and `R2Stop`).
  - `absIrrDecide`'s body is untouched, so §18.17's body pins, when built, see the same text.
- **F1 reduces with `remP p x = x − (x / p)·p`, not `x % p`.** CompPoly's `%` is Mathlib's remainder scaled by
  `lc(p)⁻¹`, so `x % p + (x / p)·p = x` fails for non-monic `p`. `withChain_checkChain` is stated for any
  certificate, with (H) as its only hypothesis, and stays that way: `remP` makes the witness identity exact for
  every `p`, `p = 0` included. In `absIrrDecide`, `p` is monic, so the two agree on every run. The test file pins
  the difference (`x % p != remP p x` for `p = 2x`), and mutant M4 is caught by that guard.

**Checks run (all in `~/scratch/wt-adr65amC`):**
- `lake build` (the whole library, through `scripts/capped.sh 16384`, 8 CPUs): green after each commit.
- **All 28 `Test/Adr65*.lean`** (each with `lake env lean -DautoImplicit=false` under `capped.sh`, two at a time,
  `~/scratch/adr65amC/runtests.sh`): 28 of 28 rc = 0, 0 errors. Among them `Test/Adr65Statements.lean` (the pins,
  unchanged), `Adr65C5a` and `Adr65C5aSearch` (§5's C5a expectations, unchanged as predicted), and `Adr65ChainSpec`.
- **`Test/Adr65AmendC.lean`:** rc = 0, 17.7 s.
- **`scripts/check_axioms.sh`:** "axiom audit passed (45734 declarations, 25 CompPoly bridge declarations)".
- **Mutation table** (§7 item 8). Command:
  `scripts/heavy_run.sh python3 scripts/mutate_common.py notes/decisions/0065C-mutants.json --root . --strict-listings --timeout 900`.
  Exit code 0. Library draft (rule 10): `Diag`, `DiagPoly`, `ChainProd`, `R2Prod`, `R2Decide`; tests
  `Test/Adr65AmendC.lean`. BASE: 0 `#guard` failures, 0 other errors (19.3 s, peak 4,848 MB).

  | mutant | `#guard` failures | verdict |
  |---|---|---|
  | M1 F1 levels without the rows `p·eᵢ` | 7 | caught |
  | M2 F1 witness without the `(vᵢ / p)·cPᵢ` term | 7 | caught |
  | M3 F1 no reduction (the exact span again) | 8 | caught |
  | M4 F1 `remP` by CompPoly's `%` | 1 | caught (the non-monic guard) |
  | M5 F1 rows `p·eᵢ` off the diagonal | 7 | caught |
  | M7 F2 `absIrrDecideNC` passes `B` for `Bi` | 5 | caught |
  | M8 F2 `round2NC` stops at the first enlargement | 2 | caught |
  | M9 F3 `stepM` leaves `V` un-updated | 4 | caught |
  | M10 F3 `stepM`'s column multipliers read the pre-elimination `A` | 0 | equivalent (`rowElim` changes only rows `r > k`, so row `k` of `A1` and `A2` agree) |
  | M11 F5 `stepPR`'s enlargement data from `U2` | 5 | caught |
  | M12 F5 `stepPR`'s stop test negated | 5 | caught |

  Summary line: "10 caught, 1 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings
  []". (The draft's M6 was a no-op pattern check and was dropped before the run.)
- **Failure-site table (§7 item 7):** n/a. No exit was added and no failure site changed, so the ADR has no
  failure-site table for `check_failure_sites.py` to read.

**Timing through the library** (§7 item 9). `~/scratch/adr65amC/Timing.lean`, interpreted, one light process,
alongside the mutation run, so the times are on a shared host. Times in ms:

| curve | n | `absIrrDecide` before | **after** | `checkAccept` |
|---|---|---|---|---|
| cusp `y² = x³` | 2 | 29 | 29 | 2 |
| `y² = x²(x−1)²(x+1)(x+2)` | 2 | 53 | 39 | 4 |
| `y³ = x²(x−1)²(x−2)` | 3 | 208 | 114 | 10 |
| ordinary triple point | 4 | 15,475 | 880 | 86 |
| tacnode | 4 | 10,120 | 1,764 | 149 |
| cuspidal quartic | 4 | > 240 s | 3,113 | 250 |
| **nodal quartic (§10.9a)** | 4 | **> 20 min** | **3,800** | 313 |
| `(y² − x³)² − x⁷` | 4 | 1,178 | 466 | 34 |
| `y⁵ = x²(x−1)³` | 5 | 1,533 | 644 | 58 |
| `y⁶ = x³(x−1)²` | 6 | 4,518 | 1,667 | 155 |
| `n = 5` nodal (§10.9a.1) | 5 | > 60 min | 132,389 | 22,295 |

Every certificate passes `checkAccept`. The "before" column is the scoping measurement (`main` at `4d7bfab8`).

**For the general-curves session** (facts for the lead to pass on, with §8's):
- `absIrrDecide` now finishes on §10.9a's nodal quartic in about 4 s interpreted. C5b's tests chose another
  quartic because it did not finish (§18.6); switching back is that session's call.
- No C5 test expectation changed.

**Gate (2026-12-15):** passed. `scripts/ci_local/gate_merge.sh adr65-amendC` ran 0 h 45 m 52 s, after waiting for the
lock behind ADR 0069's R1 gate. It merged as `5eafd99` and pushed with its record `notes/ci-runs/5eafd99….md`
(`b4f9b1bc`). The record's load line: outside the container, mean 0.5 / max 2.0 busy cores of 32.

**Known debt.** Known-debt 44 is updated: F1, F2, F3 and F5 are done. F4 and F6 are deferred together (decision C2).
The `n = 5` curve still takes about 2 min, plus 22 s for `checkAccept`.
