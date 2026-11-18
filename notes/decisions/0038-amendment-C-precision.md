# ADR 0038 amendment C: G5c's first milestone (place replacement, `checkPrin` complete at sufficient precision)

**Status:** draft v3 (2026-11-18). **Milestone 1 signed off by the lead (2026-11-18), with v3's `mc.one` hypothesis:** the
definitions C0-D1 (`SRep`, `repFibre`, `repS`), the amended G5-D6 (`KCert5`, `TCert5`, `checkK5`,
`checkTor5`, `discRank5`, with the cheaper conjunct `checkRepOld`) and C4-D1 (`precAtLeast`); the
statements C0-S1–S3, C4-S1, C4-S2 and the amended texts of G5-S1 and P4. **C5-S1 is G5c's target**,
with the degree-0 hypothesis (v2), recorded as the target, not built in milestone 1. Review:
`notes/reviews/2026-11-18-adr38C.md` (draft v1, `92205d1f`). Build: milestone 1 under C-T1/C-T2.

**C-T3 (2026-11-18) and draft v3.** The build found C4-S1 and C4-S2 false as signed off: `checkMax`
reads `mc.one` only through `lget` (so a `MaxCert` whose `one` has a trailing entry still passes
`checkMax` and `checkSupp`), but `checkPrin`'s product conjunct `leqN` requires
`(lscale (δ·δ′) mc.one).length ≤ n`, which then fails for every certificate; C5-S1 inherits it. The
lead's decision (2026-11-18), verbatim:

> Fix (a), signed off: add mc.one.length ≤ C.n as a hypothesis to
> C4-S1, C4-S2 and C5-S1, with OneLen.lean's instance as a control
> showing it's needed; record option (b) (checkMax requiring the length,
> an ADR 0029 change) as a possible later tightening. Also signed off:
> Test/Adr38Statements.lean and its negative-control script as updated
> (checklist item 14). When the mutation re-run reports (W2's new
> guard), fill in the table and appendices, record the sign-off with
> these hypotheses, merge the amendment under the lock, and continue
> milestone 1's build.

Draft v3 adds `hone : mc.one.length ≤ C.n` to C4-S1 and `hone : inp.mc.one.length ≤ inp.C.n` to
C4-S2 and C5-S1; nothing else changes. Control (tests, from `~/scratch/adr38c/v2/OneLen.lean`):
`MC_e31` with `one := MC_e31.one ++ [0]` passes `checkMax` and `checkSupp`, and `checkTor5` refuses
the honest `18·D` certificate (accepted with `MC_e31`) and the `N = 48` `24·D` one. **Possible later
tightening (option (b)):** `checkMax` could require `c.one.length = n` (an ADR 0029 change), which
would make the hypothesis redundant. **Signed off with these hypotheses (lead, 2026-11-18):**
milestone 1 as listed above, and the updated `Test/Adr38Statements.lean` with
`scripts/test_adr38_statements.py` (checklist item 14).

**Branch:** `adr38-amendC` (`~/scratch/wt-adr38c`). **Scratch:** `~/scratch/adr38c/` (`Draft.lean`,
`Tests.lean`, `Data48.lean`, `Data96.lean`, `assemble.sh`, `mutants.json`, logs).
**Scoping report:** `~/scratch/g5c-scope/REPORT.md` (2026-11-18).

## Milestone 1 built (2026-11-18, branch `g5c-m1`)

Every milestone-1 statement is proved verbatim (draft v3 text; `#print axioms`: `propext`,
`Classical.choice`, `Quot.sound` for each), and the amended definitions are in `Risch/`:

| piece | Lean | lines | estimate (raw) |
|---|---|---|---|
| D (C0-D1, C4-D1, amended G5-D6, `s′` through `Risch/G5`) | `RepDefs.lean`, edits to 8 files | 48 + 98 | 150–300 |
| C0-S1, C0-S2, `checkSupp_of_repOld` (L-3) | `Rep.lean` (`rep_placeIs`, `wdivFun_repS`) | 329 | 250–650 |
| G5-S1–S7, P4 on the amendment | within the edits above | — | 100–300 |
| S8/S9 kernel re-runs | `Test/Kernel/`: 170.2 s, 13.2 GB; 54.7 s (unchanged; C-T2 not near) | — | 0–100 |
| C0-S3 | `RepExt.lean` (`exists_rep`) | 712 | 600–1,500 |
| C4-S1 | `PrinComplete.lean` (`checkPrin_complete`) | ≈ 680 | 800–1,600 |
| C4-S2 | `PrinComplete.lean` (`checkTor5_complete`) | ≈ 65 | 100–200 |
| tests, statement check | `Test/Adr38CTests.lean` (82 guards), `Test/Adr38Statements.lean` (+5 statements, +5 controls) | 400 + 80 | 200–500 |
| **total** | | **≈ 2,410** | **2,200–5,150** (planning 3,450–7,800) |

- **C0-S3's construction.** A checked witness extends by `k ≥ 1` coefficients of its own Hensel
  root (`ys ++ Z_{<k}`, Hensel index `M + k`, root `Z_k`, the same `dinv`):
  `fPS w′ = (fPS w).comp (Z_{<k} + t^k X) = t^{M+k}(Ft′(Z)(X − W) + t^k R)` by a binomial expansion
  at the root. The other readings transfer because old and new computations approximate one series.
  The place's expansion is not needed, so the "least certain row" of the sketch did not arise.
- **C4-S1's construction.** `Π π^K` clears the poles of `a` and `a⁻¹`. The coordinates come from
  `span_eq_integralClosure`, the product check from `vecL_cmul` with coordinate uniqueness, and that
  check is where `mc.one.length ≤ n` is used. The readings return an order past a bound made of
  valuations at each listed place (presentation-free; C0-S1 says every re-witnessing names the same
  places), and soundness (`ord_of_ordFin`, `ord_inf_exact`) forces the value `mD − mE`.
- **Tests.** `Test/Adr38CTests.lean` holds the amendment's tests without the C5-only `degW`/`enumProd`
  sections, plus the review's `RevC.lean` verbatim (the q4 three-place control, the sharp `N = 25`
  bound, the degree-1 instance). Results: 82 guards; `run_tests.py`: 57 s, 4,859 MB, `fail=0`. One
  flipped guard per block (N = 48 RevPrec, F5, the `mc.one` control, q4) fails at its line.
- **The statement check** adds C0-S1–S3, C4-S1 and C4-S2, with five negative controls (C0-S2 without
  `hr`, C0-S3 with `N₀ + 1`, C4-S1 without `hone`, C4-S2 with `m + 1`, C0-S1 with the iff
  swapped). `test_adr38_statements.py`: 2 positive, 20 negative, passed; `lake env lean`: 2.3 s,
  4.19 GB. **Signed off by the lead (2026-11-18)**, verbatim: "Signed off: the statement-check
  additions (C0-S1–S3, C4-S1, C4-S2 and the five negative controls). Run gate_merge.sh g5c-m1."
- **Lemma map:** RISCH-0038-2 (`check_lemma_map.py`: passed, 0 warnings).

## Draft v2: the review's findings and the sign-off (2026-11-18)

The lead's decision on the review is quoted in the review note. What v2 changed:

- **H-1** (C5-S1 false for `deg D ≠ 0`): new C5-D2 `degW` (`Σ_w D(w)·deg μ_w` over the finite and
  infinite fibres); C5-S1 gains `degW inp.s inp.D = 0`. Control: the reviewer's `RevC.lean` §5
  (`D = (2, 3)` on `y² = x³ + 1`: every other hypothesis holds), with v2's `degW … == 1` guard.
- **L-1:** `enumProd` takes a decoder `dec : ℕ → Option (KCert5 ⊕ TCert5)`; C5-S1 assumes
  `∀ c, ∃ k, dec k = some c`. The tests use a lawful partial decoder; the false toy instance is gone.
- **L-3:** the conjunct is `checkRepOld` (`checkFibre` of the replaced old fibres only), with the
  **proved** lemma `checkSupp_of_repOld` (with `checkSupp s′` it gives `checkSupp inp.s`); G5-S3/S4 use
  it. This supersedes the earlier answer to Open question 2 (below). New genuine forgery F5∞ at
  infinity.
- **L-2:** the general per-place precision demand is stated (§The precision demand); the `N ≥ m + 1`
  summary is qualified as for `D = P − A` in general position.
- **The three-place control** (q4, weak separators): `RevC.lean` verbatim in the tests (and a
  permanent `Test/` file at the build).
- Checklist re-run (`--strict-listings`): §8, §Commands run.

## The lead's decisions on draft v1's open questions (2026-11-18), verbatim

> Decisions: (1) keep replacing the witness at infinity; (2) the full
> checkSupp inp.s conjunct (claims are read on inp.s); handle G5-S8's
> kernel time by splitting it into separate kernel declarations, as for
> S8, not by weakening the check; (3) C5-S1 for every encoding, with a
> stop trigger to fall back to one fixed encoding if its proof is
> disproportionate. [...] The review of amendment C is starting.

Recorded after draft v1 (`92205d1f`), which the review covers. No definition, statement or test
changes: (1) and (3) confirm the draft as written, (2) confirms the conjunct as drafted. What changes
here: the open questions are answered, C-T2 says how G5-S8's kernel time is handled, and a new stop
trigger C-T5 covers (3)'s fallback.

## The lead's decision (2026-11-18), verbatim

> Decisions: (1) option (a) is the approved direction; draft it as an
> ADR (or ADR 0038 amendment, your recommendation) for G5c's first
> milestone: C0 (place replacement identified through the old
> separators; KCert5/TCert5's replacement field; the checkSupp inp.s
> conjunct in checkK5/checkTor5) plus checkPrin completeness at
> sufficient precision. State plainly that a practical producer
> (ImplDecides for it, L-space at m in the hundreds) is a separate open
> problem; completeness is stated for the enumeration producer. Full
> checklist, --strict-listings; stop for my review brief. (2) Yes, the
> smaller milestone first. Also: add RevPrec.lean as the permanent test
> ADR 0038 says it is (through gate_merge.sh), and record the infCoords
> zero-coordinate precision demand in ADR 0038's notes.

## Amendment or new ADR: an amendment (recommendation)

An amendment of ADR 0038, not a new ADR:

- It changes ADR 0038's signed-off definitions (G5-D6: `KCert5`, `TCert5`, `checkK5`, `checkTor5`,
  `discRank5`) and the text of two signed-off statements (G5-S1, P4). Those changes and their
  checklist belong next to the originals, and ADR 0038's statement check
  (`Test/Adr38Statements.lean`) is the one that must follow them.
- It is ADR 0038's own deferred stage (G5c, entry condition T10), not a new design.
- Precedent: `0028-amendment-R-routing.md`, `0031-amendment-R-routing.md`.

The rest of G5c (C1–C5) would continue as further amendments or as ADR 0038's later stages.

## Summary

- **The problem (ADR 0038 H-1).** `checkPrin` reads orders only within the place witnesses'
  precision `N` (24 in the test data). For `D = P − A` in general position a non-torsion
  certificate needs `N ≥ m + 1`, with `m` about `p^g` (the general per-place demand: §The precision
  demand, v2); a torsion certificate needs `N` above `ord(D)·max|D(P)|`. `RevPrec` (now
  `Test/Adr38RevPrec.lean`): `24·D` is principal and refused.
- **C0 (option (a2)).** A certificate may **replace** the place witnesses of any fibre of `inp.s`,
  finite or at infinity (`rep : SRep`). `π` and `sep` are not part of the replacement: they stay
  `inp.s`'s. The checks read everything on `s′ = extS (repS inp.s rep) ext`, and gain the conjunct
  `checkRepOld` (v2, review L-3): `checkFibre` of the old fibres the replacement touches, which with
  `checkSupp s′` gives `checkSupp inp.s` (`checkSupp_of_repOld`, proved). The meaning (G5-D8) is unchanged and reads `inp.s`.
- **Why that is sound (C0-S1, C0-S2).** Re-running `checkFibre` with the old separators forces
  each new witness to name the old place at its index (the least moved index meets a separator
  that vanishes at the old place and is a unit at the new one). So `wdivFun` is the same on
  `repS inp.s rep` and on `inp.s`, and G5-S3/S4's proofs go through on `s′`.
- **Completeness at sufficient precision (C0-S3, C4-S1, C4-S2).** Witnesses exist at every
  precision (C0-S3); past some `N₀`, `checkPrin` accepts some certificate for every principal
  relation on a checked support (C4-S1). Corollary: **`checkTor5` is complete** (C4-S2): with G5-S4
  it decides "`m·D` is principal", at every `m`.
- **Machine-checked now** (62 `#guard`s): the H-1 case is certified with `N = 48` witnesses
  (`24·D`, `42·D`), `48·D` needs `N = 96` and passes there; swapped, misplaced and wrong-length
  replacements are refused; a broken `inp.s` repaired by the replacement is refused only by the new
  conjunct (the forgery that makes it necessary).
- **G5c's completeness target is stated now** (C5-S1, proved at a later milestone) **for the
  enumeration producer** (L-1 (i)).
- **The practical producer is a separate, open problem.** Neither this milestone nor C5-S1 gives
  item 13's `ImplDecides` for the producer the integrator would use: that producer must find `m`
  (an `L`-space computation over `F_p` at `m` in the hundreds; the prototype's dense method
  overflowed 4 GB) and emit `X`, `a` (hundreds of digits at `m ≈ 50`) and the witnesses. It is not
  in G5c's estimate (scoping report §5: a project of its own, guess 8,000–16,000).
- **Estimate (milestone 1, planning, composition rows ×2): 3,450–7,800 lines.** The scoping's
  3,400–6,800 missed C0-S3 (witnesses at every precision, 600–1,500), without which C4-S1 could be
  vacuous.

## Definitions for sign-off (`~/scratch/adr38c/Draft.lean`, Appendix A)

| # | names | content | change |
|---|---|---|---|
| C0-D1 | `SRep`, `repFibre`, `repS` | a replacement: per finite fibre (by index) and for the fibre at infinity, `none` or the new witnesses in order; `repFibre` keeps `π` and `sep`; entries past the last fibre are ignored | new (certificate language) |
| G5-D6 | `KCert5`, `TCert5` | a last field `rep : SRep` | amended |
| G5-D6 | `checkRepOld` | `checkFibre` of each old finite fibre that `rep` replaces (over `B`) and of the old fibre at infinity if replaced (over `Bi`) (v2, review L-3) | new |
| G5-D6 | `checkK5`, `checkTor5` | `s′ = extS (repS inp.s c.rep) c.ext`; new first conjunct `checkRepOld inp.C inp.B inp.Bi inp.s c.rep` (v1: `checkSupp … inp.s`) | amended |
| G5-D6 | `discRank5` | `s′` as above (no new conjunct: G5-S1 needs only `s′` checked) | amended |
| — | `baseW` | `s′` as above | proof side (not signed off) |
| G5-D7, G5-D8 | `Bounds5` … `rischG5`, `G5Result.Holds` | text unchanged (restated in the draft because their types changed) | — |
| C4-D1 | `precAtLeast` | every place witness of `s`, finite and at infinity, has `≥ N₀` coefficients of `y` (`Bool`) | new (statements) |
| C5-D1 | `enumProd` | the enumeration producer over a decoder `dec : ℕ → Option (KCert5 ⊕ TCert5)` (v2, review L-1): at prime `p`, the first `dec k`, `k < K`, whose check passes, a non-torsion one only with `c.p = p` | new (C5-S1's producer; target) |
| C5-D2 | `degW` | `degE s D + Σ_{w at ∞} D(w)·deg μ_w`: the degree of the witnessed divisor over the finite and infinite fibres (v2, review H-1) | new (C5-S1's hypothesis; target) |

**Differences from the scoping report** (§4.1):
- **`rep` covers the fibre at infinity too.** The scoping proposed finite fibres only, since
  infinity's demand does not grow with `m`. But it has a constant demand (`infCoords` counts zero
  coordinates as degree 0; measured up to 9; recorded in ADR 0038's notes, "After G5c's scoping"):
  on a curve whose `inp.s` has a short witness at infinity, completeness would fail there. The same
  identification lemma covers it (C0-S1 is stated for any curve with `checkMaxAt`, so it serves
  `C.atInf`). In scope (`gcd(n, deg f) = 1`) the fibre at infinity has one place, so the
  identification there is trivial.
- **The conjunct (v2, lead on review L-3): `checkRepOld`**, the cheaper equivalent of
  `checkSupp inp.s`: `checkMax`, `checkMaxAt`, the untouched fibres and the distinct `π` are
  already in `s′`'s `checkSupp`. `checkSupp_of_repOld` (proved in the draft) gives
  `checkSupp inp.s` from it and `checkSupp (extS (repS inp.s r) ext)`. With `rep := default` it
  reads nothing, so G5-S8/S9's kernel work is unchanged.

## Statements for sign-off (Appendix A)

**Changed text** (each occurrence of `extS inp.s c.ext` becomes `extS (repS inp.s c.rep) c.ext`;
nothing else changes):

| # | name | change |
|---|---|---|
| G5-S1 | `kprime5` | `s′` in `X`'s definition (2 occurrences) |
| P4 | `lemmaS5` | `s′` in its hypotheses and conclusion (9 occurrences) |

**Unchanged text, on the amended definitions:** G5-S2–S9 (`checkK5_discRank`, `checkK5_sound`,
`checkTor5_sound`, `checkK5_checkTor5`, `rischG5_sound`, `rischG5_src`, `checkK5_nonvacuous`,
`checkTor5_nonvacuous`). G5-S10 and P3a–P3e do not mention the certificates.

**New statements:**

| # | name | statement (informal) | milestone |
|---|---|---|---|
| C0-S1 | `rep_placeIs` | a fibre re-witnessed with the old `π` and `sep` that passes `checkFibre` (old and new) has the same number of places, and each new witness names the place of the old one at its index (`PlaceIs … ↔ PlaceIs …`); any curve with `checkMaxAt` | 1 |
| C0-S2 | `wdivFun_repS` | `checkSupp s`, `checkSupp (repS s r)` ⇒ `wdivFun (repS s r) m = wdivFun s m` for every `m` | 1 |
| C0-S3 | `exists_rep` | `checkSupp s` ⇒ for every `N₀` some `r` with `checkSupp (repS s r)` and `precAtLeast (repS s r) N₀` | 1 |
| C4-S1 | `checkPrin_complete` | `checkSupp s`, `mc.one.length ≤ n` (v3), shapes, `D = E + (a)` on `s` ⇒ `∃ N₀, ∀ r`, `checkSupp (repS s r)` and `precAtLeast (repS s r) N₀` ⇒ `∃ pc, checkPrin … (repS s r) mD mE pc` | 1 |
| C4-S2 | `checkTor5_complete` | `checkSupp inp.s`, `inp.mc.one.length ≤ n` (v3), `checkMults inp.s inp.D`, `m ≥ 1`, `m·D = (a)` ⇒ `∃ t, t.m = m ∧ checkTor5 inp t` | 1 |
| — | `checkSupp_of_repOld` | `checkRepOld … s r`, `checkSupp (extS (repS s r) ext)` ⇒ `checkSupp s` (**proved** in the draft; v2, review L-3) | 1 |
| C5-S1 | `rischG5_total_enum` | for every decoder `dec` with `∀ c, ∃ k, dec k = some c` (v2, L-1): in scope, `checkSupp inp.s`, `inp.mc.one.length ≤ n` (v3), `checkMults`, **`degW inp.s inp.D = 0`** (v2, H-1), a rational affine non-branch base point `(x_A, y_A)` with `nonWeier5` ⇒ `∃ K b`, `rischG5 (enumProd dec K) inp b` is not a refusal | target (later milestones) |

**Why C4-S1 is not vacuous.** `∃ N₀, ∀ r, (…N₀…) → …` would be trivially true if no `r` met the
precision hypothesis for large `N₀`. C0-S3 says such `r` exist for every `N₀`, so C4-S1 with C0-S3
gives `∃ r pc, checkPrin … (repS s r) …` (C4-S2's proof).

**Proof sketches** (*our reading*).
- **C0-S1.** `fibre_complete_of_checkMaxAt` on the old and the new fibre gives two injective
  families `P`, `Q` onto the primes over `π`, so `|ps| = |places|` and `Q = P ∘ σ` for a
  permutation `σ`. If `σ ≠ id`, take the least moved index `i`; then `σ(i) > i` and `j = σ⁻¹(i) > i`.
  The separator `u` of the pair `(i, j)`, read by the **old** check at the old witnesses
  (`placeOf_sep_mem`), lies in `P i`; read by the **new** check at the new witnesses
  (`placeOf_sep_not_mem` at index `j`), it is not in `Q j = P i`. Contradiction. Then `PlaceIs` for
  the new witness at `k` is `Q k = P k` (`eq_of_expansion`).
- **C0-S2.** `repS` changes only `places` and keeps the order of fibres; `wdivFun` sums
  `if PlaceIs w P then m else 0` over the zipped lists; C0-S1 per fibre (and at infinity) rewrites
  each summand.
- **C0-S3.** For each checked witness `w`, take the true expansion `y(t)` (S6/S7's `ε`), `ys′` its
  first `N′` coefficients, `M′ = N′ + δ` with `δ = ord_t F_y(x(t), y(t))` and `z0′ = y_{N′}`: in
  `G(t, Z) = F(x(t), Y_{N′} + t^{N′}Z) = Σ_k F^{(k)}/k!·t^{kN′}(Z − z(t))^k` the terms `k ≥ 2` have
  order `≥ 2N′ > N′ + δ` once `N′ > δ`, so every coefficient below `t^{M′}` vanishes in `Z` and the
  `t^{M′}` coefficient is linear with root `z0′`. `μ`, `α`, `e`, `c`, the irreducibility
  certificates, `unif` and `resgen` are reused: their orders are read exactly at the old precision
  and stay readable at the new one. The old separators pass on the new witnesses for the same
  reason. The least certain row: it needs the truncated computations of `checkPlace` related to the
  true series in the direction ADR 0029's soundness did not need.
- **C4-S1.** `a` has poles only at listed places, and every place over a listed `π` is listed
  (`fibre_complete`), so `δ_a·a` and `δ′·a⁻¹` are integral for some products `δ_a`, `δ′` of listed
  `π`'s: these give `u`, `aexp`, `u′`, `aexp′`, and `a·a⁻¹ = 1` gives the product conjunct exactly.
  `ordFin`/`ordInf` return the true order once the witness is longer than the numerator's order
  plus the band's offset (the scoping's demand formula, §1); `N₀` is the maximum over the listed
  places for this fixed certificate.
- **C4-S2.** C0-S3 and C4-S1 on `s = inp.s` with `ext = []`; G5-S4's padding lemma backwards;
  `wdivFun_repS` to move the relation to `repS inp.s r`.
- **G5-S1–S7 on the amendment.** `kprime5` and `lemmaS5` hold for every checked `s′`, so only the
  text changes; G5-S3/S4 get `checkSupp inp.s` from the new conjunct and `checkPrin`'s
  `checkSupp s′` by `checkSupp_of_repOld` (v2), then add `wdivFun_repS` between `prin_sound` on
  `s′` and the meaning on `inp.s`; S2, S5–S7 are unchanged in substance.
- **C5-S1** (later milestones): ADR 0038 §Completeness's C1–C4 at a prime past T20′'s bound, with
  `rep` for precision and for `p`-integral presentations of places of `E` already in `inp.s`
  (L-2), `ext` for `E`'s other fibres and for the base point (L-1), and the certificate's code as
  `K`. The torsion case is C4-S2.

## The precision demand (v2, review L-2)

`checkPrin` reads `ord_w(a)` at each listed place `w` from the witness's first `N_w` coefficients.
With `PCert`'s denominator `δ_a = Π π^{aexp_π}` and `oD_w` the order of `δ`'s other factor at `w`
(the scoping's §1, checked by the reviewer against `finBand`/`ordFin`), `ordFin` returns the true
order exactly when

- `ord⁺_w(a) + oD_w + e_w·aexp_π < N_w` (the numerator's order is read), and
- `oD_w + e_w·(aexp_π + 1) ≤ N_w` (the band fits),

and at an infinite place `ordInf` returns it when `ord_∞(a) + e·S < N` (`S` from `infCoords`,
independent of the witness, but with `infCoords`'s constant; ADR 0038's notes). C4-S1's `N₀` is
the maximum of these over the listed places for the canonical certificate.

**For `D = P − A` in general position** (`P`, `A` and `E`'s places in distinct fibres, `E(A) = 0`,
`oD = 0`) this gives `N ≥ m + 1` at `P` and `N ≥ m − d + 1` at `A` and its sisters: sharp
(the reviewer's `RevC.lean` §3: `24·D` passes with every finite fibre at `N = 25` and fails with
either left at 24). Otherwise it can be larger: with `E ∋ A` the pole at `A` is `m − d + E(A)`; with
`P` in `A`'s fibre, `P`'s demand is at least `2m − d + 1`. Nothing depends on the simple form: C4-S1
is `∃ N₀`.

## The enumeration producer and the practical one (L-1)

- **What is stated.** C5-S1 is totality for `enumProd`, a fixed computable producer that tries
  every certificate code below `K` and keeps the first that passes. It holds for every surjective
  decoder (v2, review L-1), so for `Encodable.decode` of every instance and for any fixed decoder.
  It gives "the run is total for some fixed
  producer", which the `∃ prod` form withdrawn in ADR 0038 v2 did not.
- **What is not stated.** `enumProd` is impractical (codes of certificates with hundreds of digits).
  **A practical producer, and `ImplDecides` for it, are a separate open problem**, outside G5c: it
  needs `m` (the order of `D̄` in `Pic⁰(C̄)(F_p)`, by an `L`-space computation over `F_p` with `m`
  in the hundreds), `X = red_A(m·D)` and `a` over `ℚ`, and the witnesses at `N ≈ m + 2`. It can be
  tested against the checker (every answer it gives is checked), but its completeness is not
  claimed.
- **Non-vacuity debt of C5-S1.** One surjective decoder must be constructed at C5 (the types are
  built from `ℕ`, `ℤ`, `ℚ`, lists and CompPoly's `CPolynomial ℚ`), else the statement is vacuous.
  The tests run `enumProd` on a lawful partial decoder (`toyDec k = toyCodes[k]?`; v2: v1's toy
  instance was false, review L-1).
- **Degree 0 (v2, review H-1).** A `D` of nonzero degree has no certificate (principal divisors
  have degree 0, and `deg X = 0`), so C5-S1 assumes `degW inp.s inp.D = 0`. ADR 0035's cited `D` (a
  residue divisor) has degree 0.

## Statement-level controls

| statement | hypothesis | control |
|---|---|---|
| G5-S3, G5-S4 (on the amendment) | the new conjunct `checkRepOld` (v1: `checkSupp inp.s`) | **machine-checked, genuinely false** (forgery F5): `inp.s`'s witness of `(0, 1)` on `y² = x³ + 1` has a wrong Hensel root, so it names no place and `wdivFun inp.s D` drops `(0, 1)`; the replacement supplies the true witness. `checkPrin` on `s′` passes with `3·D = div(a)`; the claim on `inp.s` would be "`3·(0, −1)` principal", false (degree 3). Refused only by the new conjunct (guards; mutants K1, T1). The same for `checkK5` on `C_g5f` (`A`'s witness broken): `discRank5` and `checkPrin` pass, only the conjunct refuses |
| C0-S1 | the old `sep` in the new fibre | the swap forgery: both witnesses of the fibre over `x` pass `checkPlace` and, with a fresh separator for the swapped order, `checkFibre` (guard); with the old separator it fails. On `iE3` the swap would present `−D`, certified by `a⁻¹` (guard: refused) |
| C0-S1 | `checkFibre` on the old fibre | as F5 (a broken old witness): argued at statement level by F5 |
| C4-S1 | `precAtLeast … N₀` | `RevPrec`: `24·D` principal and refused at `N = 24`; certified at `N = 48`; `48·D` refused at 48, certified at 96 (guards) |
| C4-S1, C4-S2, C5-S1 | `mc.one.length ≤ n` (v3) | **machine-checked:** `MC_e31` with a trailing entry in `one` passes `checkMax` and `checkSupp`; `checkTor5` refuses the honest `18·D` certificate and the `N = 48` `24·D` one (guards) |
| C4-S2 | `m ≥ 1` | `m = 0` refused (guard): `0·D = 0` is principal for every `D`, so without it C4-S2 would ask for a certificate the check refuses |
| G5-S3, G5-S4 | `checkRepOld` at infinity (v2) | **machine-checked, genuinely false** (F5∞): `D = (0, 1) − ∞` on `y² = x³ + 1`, `3·D = div(y − 1)`; `inp.s`'s witness at infinity has a wrong `z0` and the replacement supplies it. `checkPrin` on `s′` passes; the claim on `inp.s` would be "`3·(0, 1)` principal" (degree 3, false). Refused only by the conjunct (guards; mutant O2) |
| C5-S1 | `degW inp.s inp.D = 0` (v2) | the reviewer's `RevC.lean` §5: `D = (2, 3)` on `y² = x³ + 1` meets every other hypothesis (guarded) and has no certificate; `degW = 1` (guard) |
| C5-S1 | the base point (`nonWeier5`) | ADR 0038 §Completeness: at a Weierstrass `A` some classes are uncertifiable at every prime (the genus-4 case of review M-3, `red(31(P − A))`); argued, as there |

## Pre-sign-off checklist (CLAUDE.md)

### 1. Rule 9c table

| input | of | kind |
|---|---|---|
| `C`, `B`, `mc`, `Bi`, `mci`, `s`, `D` | `checkK5`, `checkTor5` | as ADR 0038 (base certificate passed through; `D` computed by ADR 0035's run); **`inp.s` is now checked**: its replaced fibres by `checkRepOld`, the rest inside `checkSupp s′` |
| `rep` | `KCert5`, `TCert5` | **witness**: place witnesses only. `π` and `sep` are not in it; they are read from `inp.s` |
| `s′ = extS (repS inp.s rep) ext` | — | **computed** by the checker |
| `p`, `m`, `ext`, `A`, `E`, `pc`, `gw`, `L` | as ADR 0038 | witnesses |
| `K`, `dec` | `enumProd` | producer parameters (untrusted; the run checks every answer) |

No sub-problem is cited. The meaning reads `inp.s`, never `s′`.

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | result | where |
|---|---|---|
| empty replacement (`default`) | the old behaviour (`RevPrec`'s two guards unchanged) | guards |
| identity replacement (the same witnesses) | unchanged results | guards (`rId`, `rIdG`) |
| entries past the last fibre | ignored | guard (`lens`) |
| `some []`, one place for a two-place fibre, three places | refused (`Σ e·f = n`, `sep`'s length) | guards |
| an empty replacement at infinity, a finite witness at infinity | refused | guards |
| `m = 0` with a replacement | refused | guard |
| `D = 0`, `a = 1`, on the replaced support | certified (`0` is principal); `a = 1` for `D ≠ 0` refused | guards |
| the wrong multiple at high precision (`PC_h3` for `24·D`, `PC_e3` for `3·D` of an order-6 `D`) | refused | guards |
| `precAtLeast` on an empty support, `N₀ = 0` | true | guard (empty support) |
| a broken `inp.s` in a replaced fibre (finite F5, infinity F5∞) | refused by `checkRepOld` alone | guards |
| a broken `inp.s` in an untouched fibre (F6, v2) | refused by `checkSupp s′` (`checkRepOld` passes) | guards |
| `checkRepOld` with the empty replacement | reads nothing (passes on a broken support) | guard |
| `degW` of `D` with a component at infinity; on the replaced support | counts it (`deg μ = 1`); unchanged | guards |
| a `D` of degree 1 (C5-S1's hypotheses otherwise) | excluded by `degW = 0` | `RevC.lean` §5 and v2's guard |
| characteristic `p`, the zero derivation | not applicable (no derivation; `p` only in the unchanged checks) | — |
| `D` outside the call-site shape | statements hold for any `D` | tests use hand-made `D` |

### 3. Honest-input controls (every reject exit)

- The new conjunct: every honest test passes it (`iE6`, `iE3`, `iPA`: guards).
- Replacements: `r48`, `r96`, `r48b`, `r48i`, `rId`, `rIdG` pass `checkSupp` and the checks
  (guards).
- The run: `torsion/24` on `iE6` with `r48` (was `noCertificate`), `nonTorsion/7/1` on `iPA`
  (guards); `enumProd` answers on both (guards).

### 4. No unstated signatures

Every new piece has a Lean statement (C0-S1–S3, C4-S1, C4-S2, C5-S1). Proof-internal lemmas
(the permutation argument, truncation agreement for C0-S3, the canonical `PCert`) are fixed at
build; none involves a new signed-off definition.

### 5. Path coverage

`rischG5`: unchanged text. Each branch is G5-S6/S7's case. The new path is a certificate with
`rep`: end to end through the run (`prodT` with `r48`: `torsion/24`; with the swap:
`noCertificate`; `enumProd`). **Not through ADR 0035's run** (ADR 0038 item 6, unchanged).

### 6. Stand-ins

- `D` hand-supplied (as ADR 0038).
- **The toy decoder** `toyDec` (lawful, partial; v2) only runs `enumProd`. No statement uses it.
- The `N = 48` witnesses come from ADR 0029's producer (`NYS = 48`); the `N = 96` ones from the
  scoping's `genw.py`; the `N = 25` ones and the q4 curve from the reviewer's copy of the producer
  (`~/scratch/review-adr38C/`). No G5c producer exists (F-4).

### 7. Failure-site table

| failure site | excluded by |
|---|---|
| a replacement witness names another place of the fibre (a swap) | `rep_placeIs` |
| a replacement witness names a place of another fibre, or none | `rep_placeIs`, `wdivFun_repS` |
| the divisor on `s′` differs from the one the meaning reads on `inp.s` | `wdivFun_repS`, `checkTor5_sound`, `checkK5_sound` |
| `inp.s`'s own witnesses unchecked (they name no place) | `checkSupp_of_repOld`, `checkK5_sound`, `checkTor5_sound` (the new conjunct) |
| `checkPrin` refuses a principal relation at every precision | `checkPrin_complete`, `exists_rep` |
| no witnesses long enough exist (C4-S1 vacuous) | `exists_rep` |
| a torsion `D` with no certificate | `checkTor5_complete` |
| Theorem K′ on a replaced support | `kprime5`, `lemmaS5` |
| the run stuck on a non-torsion `D` of degree 0 with a good base point | `rischG5_total_enum` (target, later milestone) |

`check_failure_sites.py` output: §Commands run.

### 8. Mutation table (the shared harness, `--strict-listings`)

Spec `~/scratch/adr38c/mutants.json` (copied to `notes/decisions/0038C-mutants.json`): 27 mutants of
the changed and new definitions only (C0-D1, the amended `checkK5`/`checkTor5`/`discRank5` with
`checkRepOld`, C4-D1, C5-D1, C5-D2); helpers `repFibre_π`, `repS_map_π`, `checkSupp_of_repOld`
(proved in the draft, `sorry`'d by the harness). ADR 0038's 69 mutants cover the unchanged conjuncts;
their text is unchanged. No `prop_mutants`: no Prop-valued definition is new or changed.

| run | draft | tests | result | exit |
|---|---|---|---|---|
| 1 (`mutate1.log`) | v1 (21 mutants) | 62 guards | 21 caught | 0 |
| 2 (`mutate2.log`) | v2 (27 mutants) | 88 guards | 26 caught; **W2** (`degW` at infinity unweighted) survives: every test curve's place at infinity has degree 1, as it always does in scope | 1 |
| 3 | v2, a `degW` guard on a synthetic support with a degree-2 witness at infinity | 89 | stopped (superseded by v3's edits) | — |
| **4** (`mutate4.log`) | **v3** (the `mc.one` hypothesis) | **93 guards** (79 + the review's 14) | **27 caught, 0 equivalent, 0 required, 0 unexplained, 0 stale** | **0** |

Run 4, the v3 record. Command (in `~/scratch/wt-adr38c`, nice 19, no lock: a correctness run):
`python3 scripts/mutate_common.py ~/scratch/adr38c/mutants.json --root ~/scratch/wt-adr38c --strict-listings`.
Printed table and exit code, verbatim:

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
R1 repFibre keeps old places: 28 #guard failures, 0 other errors -> caught
R2 repFibre drops sep: 21 #guard failures, 0 other errors -> caught
R3 repS index shift: 28 #guard failures, 0 other errors -> caught
R4 repS one entry for all: 19 #guard failures, 0 other errors -> caught
R5 repS ignores inf: 8 #guard failures, 0 other errors -> caught
R6 repS ignores fins: 21 #guard failures, 0 other errors -> caught
K1 checkK5 no checkRepOld: 1 #guard failures, 0 other errors -> caught
K2 checkK5 ignores rep: 1 #guard failures, 0 other errors -> caught
K3 checkK5 conjunct on the new fibres: 1 #guard failures, 0 other errors -> caught
T1 checkTor5 no checkRepOld: 2 #guard failures, 0 other errors -> caught
T2 checkTor5 ignores rep: 7 #guard failures, 0 other errors -> caught
T3 checkTor5 conjunct on the new fibres: 2 #guard failures, 0 other errors -> caught
D1 discRank5 ignores rep: 1 #guard failures, 0 other errors -> caught
P1 precAtLeast no inf: 1 #guard failures, 0 other errors -> caught
P2 precAtLeast strict: 3 #guard failures, 0 other errors -> caught
P3 precAtLeast any fibre: 2 #guard failures, 0 other errors -> caught
P4 precAtLeast no fins: 1 #guard failures, 0 other errors -> caught
E1 enumProd any prime: 1 #guard failures, 0 other errors -> caught
E2 enumProd unchecked K: 2 #guard failures, 0 other errors -> caught
E3 enumProd unchecked T: 4 #guard failures, 0 other errors -> caught
E4 enumProd off by one: 3 #guard failures, 0 other errors -> caught
O1 checkRepOld no finite part: 3 #guard failures, 0 other errors -> caught
O2 checkRepOld no inf part: 2 #guard failures, 0 other errors -> caught
O3 checkRepOld reads the untouched fibres: 5 #guard failures, 0 other errors -> caught
O4 checkRepOld index shift: 13 #guard failures, 0 other errors -> caught
W1 degW no inf: 3 #guard failures, 0 other errors -> caught
W2 degW inf unweighted: 1 #guard failures, 0 other errors -> caught
summary: 27 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings []
exit 0
```

Each of the conjunct's mutants (K1, K3, T1, T3) is caught by forgeries F5/F5∞ alone; O2 by F5∞.

### 9. Corpus reach

None claimed (as ADR 0038 item 9).

### 10. Non-vacuity

- G5-S8/S9 are restated on the amended definitions; their kernel proofs must be re-run (the
  certificates gain `rep := default`; with it `checkRepOld` reads nothing; stop trigger C-T2).
- C4-S1's hypothesis: C0-S3 (above).
- C5-S1's decoder: one surjective decoder at C5 (above).

### 11. Routing conservativity

No routing change.

### 12. Negative controls are non-vacuous

| control | why it is near an honest certificate |
|---|---|
| swap (F1) | each witness passes `checkPlace` on the fibre's `π`; with a fresh separator the fibre passes `checkFibre` (guarded) |
| another fibre's witness (F2) | a checked witness of the same curve at the same precision |
| wrong count (F3) | witnesses all checked; only the count differs |
| a finite witness at infinity (F4) | a checked witness of `C` |
| broken `inp.s` (F5) | every other conjunct passes (guarded: `checkSupp (repS …)`, `checkPrin` on `s′`, `discRank5`) |
| broken witness at infinity (F5∞, v2) | `checkPrin` on `s′` passes (guarded), and the `D` is honest torsion on the unbroken support |
| q4 (the review's three-place fibre, weak separators) | of 64 ordered triples of checked witnesses exactly the old order and its re-presentation pass; the swap passes with fresh separators (`RevC.lean` §1) |
| `48·D` at `N = 48` | the same certificate passes at `N = 96` |

### 13. `ImplSound` and `ImplDecides`

- `ImplSound`: G5-S3, G5-S4 on the amendment (unchanged statements).
- **`ImplDecides` for the torsion question "is `m·D` principal?" at a given `m`:** C4-S2 with
  G5-S4 make `checkTor5` decide it (for some certificate).
- **`ImplDecides` for the producer:** stated only for `enumProd` (C5-S1, later). **Not for a
  practical producer**: a separate open problem (§The enumeration producer).

### 14. Statement check in CI

At milestone 1's merge, `Test/Adr38Statements.lean` follows the amendment (G5-S1 and P4's new
text) and pins C0-S1–S3, C4-S1, C4-S2 (and C5-S1's text, by a `type_of%` check against a `sorry`-free
repository statement only once it is proved: until then C5-S1 is not in `Risch/`). Its negative
control `scripts/test_adr38_statements.py` gains controls for the new statements. Both are trust
base: proposed for sign-off with the build.

## Estimate (milestone 1)

Composition rows doubled (ADR 0034 §6.1; ADR 0038's calibration).

| piece | content | raw | planning |
|---|---|---|---|
| D | definitions in `Risch/G5/Defs.lean`; `s′` through `Risch/G5` (70 occurrences of `extS` in 9 files), tests' certificates gain `rep` | 150–300 | 300–600 (×2) |
| C0-S1 | `rep_placeIs` (`fibre_complete_of_checkMaxAt`, `placeOf_sep_mem`/`_not_mem`, `eq_of_expansion` exist) | 150–400 | 150–400 |
| C0-S2 | `wdivFun_repS` | 100–250 | 200–500 (×2) |
| S1–S7 | re-proofs on `s′`, the new conjunct in S3/S4 | 100–300 | 200–600 (×2) |
| S8/S9 | kernel re-runs | 0–100 | 0–100 |
| C0-S3 | `exists_rep` (truncation agreement, the Hensel step; **not in the scoping's estimate**) | 600–1,500 | 600–1,500 |
| C4-S1 | `checkPrin_complete` (canonical `PCert`, `ordFin`/`ordInf` exact past the demand) | 800–1,600 | 1,600–3,200 (×2, as scoped) |
| C4-S2 | `checkTor5_complete` | 100–200 | 200–400 (×2) |
| T | tests, statement check and its control | 200–500 | 200–500 |
| **total** | | **2,200–5,150** | **3,450–7,800** |

**Remaining G5c after milestone 1** (planning, from the scoping §6): C1 1,500–3,000, C2
5,000–10,000, C3 1,000–2,000, C4 1,200–2,400, C5 2,000–4,000, plus C5's surjective decoder
(100–300): **10,800–21,700**. The practical producer is not included.

## Stop triggers (milestone 1)

ADR 0038's T1–T10 apply. In addition:
- **C-T1:** C0-S3 needs more than 2,000 lines, or a change to ADR 0029's `checkPlace`.
- **C-T2:** G5-S8's kernel proof (on the amended `checkK5`) exceeds 300 s or the
  parallel memory cap. **Handling (lead, 2026-11-18):** split it into separate kernel declarations,
  as for S8 in ADR 0038 (its pieces in `Test/Kernel/G5NonVacK.lean`), not by weakening the check;
  stop and report only if the split pieces still exceed the limits.
- **C-T3:** any milestone-1 statement needs a hypothesis not listed here.
- **C-T4:** the milestone exceeds 1.5× its upper estimate (cumulative; T7's rule).
- **C-T5 (lead, 2026-11-18; for C5, not milestone 1):** C5-S1 is proved for every surjective
  decoder (v2's form of "every encoding"). If that proof is disproportionate (beyond the totality
  argument for a fixed decoder, costing more than C5's own estimate, 2,000–4,000), stop and propose
  falling back to one fixed decoder named in the statement.

## Open questions for the lead

1. ~~**`rep` at infinity:** keep it?~~ **Answered (lead, 2026-11-18):** keep replacing the
   witness at infinity.
2. ~~**The conjunct:** `checkSupp inp.s`, or the cheaper check of the replaced old fibres?~~
   **Answered:** the full `checkSupp inp.s` conjunct (claims are read on `inp.s`); G5-S8's kernel
   time by split kernel declarations (C-T2). **Superseded in v2** (lead, on review L-3): the cheaper
   conjunct `checkRepOld`, with the proved `checkSupp_of_repOld` giving `checkSupp inp.s`.
3. ~~**C5-S1's form:** every encoding, or one fixed instance?~~ **Answered:** every encoding, with
   stop trigger C-T5 for the fallback. v2 (review L-1): stated over every surjective decoder.

## Commands run (2026-11-18)

**v2 and v3** (from `~/scratch/wt-adr38c`, nice 19, no lock):

| command | result |
|---|---|
| `python3 ~/scratch/adr38c/prov/prov38C.py <reviewer transcript>` | the review note's provenance check (in the note): replayed == file, final message contains it |
| `lake env lean ~/scratch/adr38c/v2/Lem.lean` | `checkSupp_of_repOld` proved (no `sorry`) |
| `lake env lean ~/scratch/adr38c/v2/OneLen.lean` | `(2, 3, 2)`; `checkMax`: true; `checkSupp`: true; `checkTor5 iE6 ⟨18, …⟩`: true with `MC_e31`, false with the padded `one` (the C-T3 instance) |
| `~/scratch/adr38c/assemble.sh && lake env lean ~/scratch/adr38c/All.lean` (v3) | **93 `#guard`s pass** (79 + the review's 14), exit 0, 16 `sorry` warnings (the draft's statements; no test `sorry`) |
| `python3 scripts/mutate_common.py ~/scratch/adr38c/mutants.json --root ~/scratch/wt-adr38c --strict-listings` (v3) | 27 caught, 0/0/0/0; exit 0 (§8, run 4) |
| `python3 scripts/check_failure_sites.py notes/decisions/0038-amendment-C-precision.md --section "7. Failure-site" --draft ~/scratch/adr38c/Draft.lean` | `failure-site check passed (9 rows, draft ~/scratch/adr38c/Draft.lean)`, exit 0 |

**v1:**

All from `~/scratch/wt-adr38c` (branch `adr38-amendC` from `origin/main` `159ff991`; `.lake/build` copied from `wt-g5fu` and rebuilt with `lake build Risch.G5.Run`), nice 19, no lock.

| command | result |
|---|---|
| `lake env lean ~/scratch/adr38c/checks.lean` | `List.mapIdx`, `List.getElem_mapIdx`, `List.length_mapIdx`, `List.findSome?`, `Encodable.decode`, `Encodable.encodek`, `Fin.cast`, `List.getD`, `placeOf_sep_mem`, `fibre_complete_of_checkMaxAt`, `eq_of_expansion`, `checkSupp_spec`, `wdiv_exists`, `wdivFun_extD`, `baseW` exist |
| `lake env lean ~/scratch/adr38c/Draft.lean` | compiles; 16 `sorry` warnings, no error |
| `cd ~/scratch/adr38c/prod && ~/venvs/risch/bin/python -I prod.py --g5 e31 > E31N48.lean` (the reviewer's ADR 0029 producer, `NYS = 48`) | exit 0; curve, bases and separators identical to `E31Data.lean` (`diff`: empty); witnesses `M = 48` (finite), `49` (infinity) |
| `~/scratch/adr38c/assemble.sh && /usr/bin/time -v lake env lean ~/scratch/adr38c/All.lean` | **62 `#guard`s pass**, exit 0, 17 `sorry` warnings (16 draft, the toy `encodek`), no error; 3:16.6 wall (a gate was running), max RSS 4,271,340 kB (2:18, 4,273,316 kB at 56 guards on a quieter machine) |
| `python3 scripts/mutate_common.py ~/scratch/adr38c/mutants.json --root ~/scratch/wt-adr38c --strict-listings` | 21 caught, 0 equivalent, 0 required, 0 unexplained, 0 stale; exit 0 (§8) |
| `python3 scripts/check_failure_sites.py notes/decisions/0038-amendment-C-precision.md --section "7. Failure-site" --draft ~/scratch/adr38c/Draft.lean` | `failure-site check passed (9 rows, …)`, exit 0 |
| `grep -c extS` over `Risch/G5/*.lean` | 70 occurrences in 9 files (estimate row D) |

Also today, for the lead's other two items: `Test/Adr38RevPrec.lean` and ADR 0038's note merged through `gate_merge.sh adr38-revprec` (`11afdc44`, record `0ff22d85`, local CI passed in 37 min 46 s).

## Appendix A: the Lean draft (`~/scratch/adr38c/Draft.lean`, verbatim; draft v3)

```lean
import Risch.G5.Sound

/-!
# ADR 0038 amendment C (draft v3): G5c's first milestone

Option (a2) of the G5c scoping (`~/scratch/g5c-scope/REPORT.md` §4), approved as the direction by
the lead (2026-11-18): a certificate may **replace** the place witnesses of fibres of `inp.s`
(longer expansions, or another presentation of the same place); the fibre polynomial `π` and the
separators `sep` stay `inp.s`'s, and re-running `checkFibre` with those old separators identifies
each new witness with the old place at its index (C0-S1). The checks gain the conjunct
`checkRepOld` (v2, review L-3: `checkFibre` of the replaced old fibres; with `checkSupp` of `s′` it
gives `checkSupp inp.s`, `checkSupp_of_repOld`, so `inp.s`'s own witnesses denote places) and read
everything else on
`s′ = extS (repS inp.s rep) ext`. The meaning G5-D8 is unchanged: it reads `inp.s`.

In the build these definitions replace G5-D6/D7's in `Risch/G5/Defs.lean` under the same names.
Here they live in `Risch.G5C`, beside the repository's `Risch.G5` (whose changed names are hidden).

* **Changed definitions** (G5-D6): `KCert5`, `TCert5` (a field `rep`), `checkK5`, `checkTor5`,
  `discRank5` (`s′` and, for the first two, the `checkRepOld` conjunct); `baseW` (proof side,
  `s′`). G5-D7 and G5-D8: text unchanged, restated because their types changed.
* **New definitions:** C0-D1 `SRep`, `repFibre`, `repS`; G5-D6 `checkRepOld`; C4-D1 `precAtLeast`;
  C5-D1 `enumProd` (v2: over a decoder, review L-1); C5-D2 `degW` (v2, review H-1).
* **Changed statement text:** G5-S1 and P4 (`extS inp.s c.ext` becomes `extS (repS inp.s c.rep)
  c.ext`, nothing else). G5-S2–S9: text unchanged.
* **New statements:** `checkSupp_of_repOld` (proved here), C0-S1 `rep_placeIs`, C0-S2 `wdivFun_repS`, C0-S3 `exists_rep`,
  C4-S1 `checkPrin_complete`, C4-S2 `checkTor5_complete` (milestone 1); C5-S1 `rischG5_total_enum`
  (G5c's target, stated now, proved at a later milestone; v2: degree-0 hypothesis, a decoder).
-/

namespace Risch.G5C

open Risch.GC Risch.GCInt CompPoly
open Risch.G5 hiding KCert5 TCert5 checkK5 checkTor5 discRank5 Prod5 stepG5 searchG5 rischG5
  G5Result G5Refuse Bounds5 baseW kprime5 checkK5_discRank checkK5_sound checkTor5_sound
  checkK5_checkTor5 rischG5_sound rischG5_src lemmaS5

/-! ## C0-D1: place replacement -/

/-- **C0-D1.** A replacement of place witnesses: for each finite fibre of a support (by index)
and for the fibre at infinity, `none` (unchanged) or the new witnesses, in the fibre's order.
`π` and `sep` are not part of it: they stay the support's. -/
structure SRep where
  fin : List (Option (List PlaceW))
  inf : Option (List PlaceW)
deriving Inhabited

/-- **C0-D1.** A fibre with its place witnesses replaced; `π` and `sep` kept. -/
def repFibre (fw : FibreW) : Option (List PlaceW) → FibreW
  | none => fw
  | some ps => ⟨fw.π, ps, fw.sep⟩

/-- **C0-D1.** A support with the replacement applied fibre by fibre (the `i`-th finite fibre
takes `r.fin`'s `i`-th entry; missing entries are `none`). -/
def repS (s : WSupp) (r : SRep) : WSupp :=
  ⟨s.fins.mapIdx fun i fw => repFibre fw (r.fin.getD i none), repFibre s.inf r.inf⟩

/-- **G5-D6 (amended, v2, review L-3).** The old fibres the replacement touches pass `checkFibre`
(finite ones over `B`, the one at infinity over `Bi`). -/
def checkRepOld (C : Curve) (B Bi : OrderBasis) (s : WSupp) (r : SRep) : Bool :=
  ((List.range s.fins.length).all fun i =>
    (r.fin.getD i none).isNone || checkFibre C B (s.fins.getD i default)) &&
  (r.inf.isNone || checkFibre C.atInf Bi s.inf)

lemma repFibre_π (fw : FibreW) (o : Option (List PlaceW)) : (repFibre fw o).π = fw.π := by
  cases o <;> rfl

lemma repS_map_π (s : WSupp) (r : SRep) : (repS s r).fins.map (·.π) = s.fins.map (·.π) := by
  apply List.ext_getElem (by simp [repS])
  intro i h1 h2
  simp [repS, List.getElem_mapIdx, repFibre_π]

/-- The cheaper conjunct and `checkSupp` of `s′` give `checkSupp s`. -/
theorem checkSupp_of_repOld (C : Curve) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
    (mci : MaxCert) (s : WSupp) (r : SRep) (ext : List FibreW)
    (h₁ : checkRepOld C B Bi s r = true)
    (h₂ : checkSupp C B mc Bi mci (extS (repS s r) ext) = true) :
    checkSupp C B mc Bi mci s = true := by
  have hπ := repS_map_π s r
  simp only [checkRepOld, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Option.isNone_iff_eq_none] at h₁
  obtain ⟨hfin, hinf⟩ := h₁
  simp only [checkSupp, extS, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    beq_iff_eq, List.map_append, List.length_append, List.length_map] at h₂ ⊢
  obtain ⟨⟨⟨⟨⟨hB, hBi⟩, hf⟩, hi⟩, hX⟩, hd⟩ := h₂
  have hlen : (repS s r).fins.length = s.fins.length := by simp [repS]
  refine ⟨⟨⟨⟨⟨hB, hBi⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · intro fw hfw
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hfw
    rcases hr : r.fin.getD i none with _ | ps
    · have hmem : (repS s r).fins[i]'(hlen ▸ hi') ∈ (repS s r).fins ++ ext :=
        List.mem_append_left _ (List.getElem_mem _)
      have := hf _ hmem
      simp only [repS, List.getElem_mapIdx] at this
      rw [hr] at this
      exact this
    · rcases hfin i hi' with h | h
      · rw [hr] at h; exact absurd h (by simp)
      · simpa [List.getD_eq_getElem?_getD, hi'] using h
  · rcases hinf with h | h
    · simpa [repS, h, repFibre] using hi
    · exact h
  · simpa [repS, repFibre_π] using hX
  · intro i hi' j hj'
    have hlen' : (List.map (·.π) (repS s r).fins).length = s.fins.length := by simp [hlen]
    have := hd i (by simp [hlen]; omega) j (by simp [hlen]; omega)
    rcases this with h | h
    · exact Or.inl h
    · right
      simp only [lget, List.getD_eq_getElem?_getD, hπ] at h
      rw [List.getElem?_append_left (by simpa using hi'),
        List.getElem?_append_left (by simpa using hj')] at h
      simpa [List.getElem?_map, hi', hj', lget, List.getD_eq_getElem?_getD] using h

/-! ## G5-D6 (amended): certificates and checks -/

/-- **G5-D6 (amended).** The non-torsion certificate (witnesses only); `rep` is new. -/
structure KCert5 where
  p : ℕ
  m : ℕ
  ext : List FibreW
  A : ℕ × ℕ
  E : Mults
  pc : PCert
  gw : GoodW
  L : List (List ℚ)
  rep : SRep
deriving Inhabited

/-- **G5-D6 (amended).** The torsion certificate: `m·D = (a)`; `rep` is new. -/
structure TCert5 where
  m : ℕ
  ext : List FibreW
  pc : PCert
  rep : SRep
deriving Inhabited

/-- **G5-D6 (amended). The non-torsion check.** As before, on `s′ = extS (repS inp.s c.rep) c.ext`,
with the new first conjunct `checkRepOld` (with `checkPrin`'s `checkSupp s′` it gives
`checkSupp inp.s`: the witnesses the meaning reads are checked). -/
def checkK5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPt w).1
    let yA := (ratPt w).2
    let d := degE s' c.E
    checkRepOld inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p xA yA s' c.E &&
    1 ≤ d && notDA c.E c.A &&
    checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext)) (xMults c.E c.A d) c.pc &&
    leftInvP c.p c.L (taylorM inp.C.n f xA yA d.toNat) d.toNat

/-- **G5-D6 (amended). The torsion check:** `checkRepOld`, `m ≥ 1` and `m·D = 0 + (a)` on
`s′ = extS (repS inp.s c.rep) c.ext`. -/
def checkTor5 (inp : TorInput5) (c : TCert5) : Bool :=
  let s' := extS (repS inp.s c.rep) c.ext
  checkRepOld inp.C inp.B inp.Bi inp.s c.rep &&
  1 ≤ c.m &&
  checkPrin inp.C inp.B inp.mc inp.Bi inp.mci s' (scaleM c.m (extD inp.D c.ext))
    (scaleM 0 (extD inp.D c.ext)) c.pc

/-! ## G5-D7, G5-D8: text unchanged (restated for the new types) -/

structure Bounds5 where
  maxP : ℕ
deriving Inhabited

inductive G5Refuse
  | outOfScope
  | noCertificate (b : Bounds5)

inductive G5Result
  | nonTorsion (c : KCert5)
  | torsion (c : TCert5)
  | refused (r : G5Refuse)

abbrev Prod5 := TorInput5 → ℕ → Option (KCert5 ⊕ TCert5)

def stepG5 (prod : Prod5) (inp : TorInput5) (p : ℕ) : Option G5Result :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5 inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5 inp t then some (.torsion t) else none
  | none => none

def searchG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : Option G5Result :=
  ((List.range (b.maxP + 1)).filterMap (stepG5 prod inp)).head?

def rischG5 (prod : Prod5) (inp : TorInput5) (b : Bounds5) : G5Result :=
  if !inScope5 inp.C then .refused .outOfScope
  else match searchG5 prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

section Meaning

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-D8 (unchanged).** The meaning reads `inp.s`, never the certificate's support. -/
def G5Result.Holds : G5Result → Prop
  | .nonTorsion _ => PessTorsion inp.C inp.s inp.D
  | .torsion c => ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

/-- **G5-D6 (amended).** The disc and rank part of `checkK5`, with `checkSupp` of `s′`. -/
def discRank5 (inp : TorInput5) (c : KCert5) : Bool :=
  match superF inp.C with
  | none => false
  | some f =>
    let s' := extS (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degE s' c.E
    checkSupp inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5 c.p inp.C.n f c.gw && baseOK c.p s' c.A &&
    checkMults s' c.E && discAll c.p (ratPt w).1 (ratPt w).2 s' c.E && 1 ≤ d && notDA c.E c.A &&
    leftInvP c.p c.L (taylorM inp.C.n f (ratPt w).1 (ratPt w).2 d.toNat) d.toNat

/-- The base point's witness (proof side; `s′` amended). -/
def baseW (inp : TorInput5) (c : KCert5) : PlaceW :=
  ((extS (repS inp.s c.rep) c.ext).fins.getD c.A.1 default).places.getD c.A.2 default

/-! ## C4-D1: precision -/

/-- **C4-D1.** Every place witness of `s`, finite and at infinity, has at least `N₀` coefficients
of `y`. -/
def precAtLeast (s : WSupp) (N₀ : ℕ) : Bool :=
  s.fins.all (fun fw => fw.places.all fun w => N₀ ≤ w.ys.length) &&
  s.inf.places.all fun w => N₀ ≤ w.ys.length

/-! ## C5-D1: the enumeration producer (L-1 (i)) -/

/-- **C5-D1 (v2, review L-1).** The enumeration producer over a decoder `dec`: at prime `p`, the
first of the certificates `dec k`, `k < K`, whose check passes (a non-torsion one only with
`c.p = p`). Computable and fixed once `dec` is; impractical. It is the producer G5c's totality is
stated for; the practical producer (F-4) is a separate, open problem. -/
def enumProd (dec : ℕ → Option (KCert5 ⊕ TCert5)) (K : ℕ) : Prod5 := fun inp p =>
  (List.range K).findSome? fun k =>
    match dec k with
    | some (.inl c) => if c.p == p && checkK5 inp c then some (.inl c) else none
    | some (.inr t) => if checkTor5 inp t then some (.inr t) else none
    | none => none

/-! ## C5-D2: the degree of a witnessed divisor (v2, review H-1) -/

/-- **C5-D2.** `Σ_w D(w)·deg μ_w` over the listed places, finite and at infinity (`deg μ_w` is the
place's degree `[κ(w) : ℚ]`). -/
def degW (s : WSupp) (D : Mults) : ℤ :=
  degE s D + ((s.inf.places.zip D.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-! ## Statements -/

section C0

/-- **C0-S1 (identification).** A fibre re-witnessed with the old `π` and `sep` that passes
`checkFibre` lists the same places in the same order. Stated for any curve with a basis
checked at the fibre (`checkMaxAt`), so it serves `C` and `C.atInf` alike. -/
theorem rep_placeIs {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (hB : checkMaxAt C B mc = true) (fw : FibreW) (ps : List PlaceW)
    (h₁ : checkFibre C B fw = true) (h₂ : checkFibre C B (repFibre fw (some ps)) = true) :
    ∃ hlen : ps.length = fw.places.length, ∀ (k : Fin ps.length) (P : Ideal (OC C)),
      PlaceIs C (ps.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by
  sorry

/-- **C0-S2 (the divisor is unchanged).** If `s` and its replacement both pass `checkSupp`, every
multiplicity vector denotes the same divisor on both. -/
theorem wdivFun_repS {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (r : SRep) (m : Mults)
    (hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true) :
    wdivFun C (repS s r) m = wdivFun C s m := by
  sorry

/-- **C0-S3 (witnesses at every precision).** A checked support can be re-witnessed, keeping
`π` and `sep`, with every place witness at least `N₀` long. -/
theorem exists_rep {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert)
    (Bi : OrderBasis) (mci : MaxCert) (s : WSupp) (hs : checkSupp C B mc Bi mci s = true) (N₀ : ℕ) :
    ∃ r : SRep, checkSupp C B mc Bi mci (repS s r) = true ∧ precAtLeast (repS s r) N₀ = true := by
  sorry

end C0

section C4

/-- **C4-S1 (`checkPrin` complete at sufficient precision).** If `D = E + (a)` on a checked
support (and `mc.one` has at most `n` entries, v3: `checkPrin` compares lengths, `checkMax` does
not), then past some precision `N₀` every checked re-witnessing of the support has a
principal-divisor certificate that `checkPrin` accepts. (With C0-S3 such re-witnessings exist
for every `N₀`.) -/
theorem checkPrin_complete {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : SRep, checkSupp C B mc Bi mci (repS s r) = true →
      precAtLeast (repS s r) N₀ = true → ∃ pc : PCert, checkPrin C B mc Bi mci (repS s r) mD mE pc = true := by
  sorry

/-- **C4-S2 (`checkTor5` complete).** On a checked `inp.s`, if `m·D` is principal (`m ≥ 1`), some
torsion certificate with that `m` passes. With G5-S4, `checkTor5` decides "`m·D` is principal". -/
theorem checkTor5_complete (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (m : ℕ) (hm : 1 ≤ m) (E : Divisor inp.C) (a : FF inp.C)
    (hE : ⇑E = fun P => (m : ℤ) * wdivFun inp.C inp.s inp.D P) (ha : PrincipalRel inp.C E 0 a) :
    ∃ t : TCert5, t.m = m ∧ checkTor5 inp t = true := by
  sorry

end C4

section C5

/-- **C5-S1 (G5c's target; stated now, proved at a later milestone).** Totality of the run for the
enumeration producer, over any surjective decoder of the certificates (v2, review L-1): on a
checked support, for a `D` of degree 0 (v2, review H-1), with a rational affine non-branch base
point that is not a Weierstrass point (`nonWeier5`), some code bound `K` and prime bound make the
run answer. Not `ImplDecides` for the practical producer. -/
theorem rischG5_total_enum (dec : ℕ → Option (KCert5 ⊕ TCert5))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5)
    [Fact (Irreducible inp.C.toPolyK)] (f : PQ) (hf : superF inp.C = some f)
    (hscope : inScope5 inp.C = true)
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (hdeg : degW inp.s inp.D = 0)
    (xA yA : ℚ) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5 inp.C.n f xA yA = true) :
    ∃ (K : ℕ) (b : Bounds5), ∀ r, rischG5 (enumProd dec K) inp b ≠ .refused r := by
  sorry

end C5

/-! ## G5-S1–S9 and P4 on the amended definitions (S1, P4: `s′` amended; the rest verbatim) -/

section Statements

variable (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]

/-- **G5-S1 (amended text: `s′`).** -/
theorem kprime5 (c : KCert5) (h : discRank5 inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
        (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P) ∧ PrincipalRel inp.C Y 0 a := by
  sorry

/-- **G5-S2.** -/
theorem checkK5_discRank (c : KCert5) (h : checkK5 inp c = true) : discRank5 inp c = true := by
  sorry

/-- **G5-S3.** -/
theorem checkK5_sound (c : KCert5) (h : checkK5 inp c = true) : PessTorsion inp.C inp.s inp.D := by
  sorry

/-- **G5-S4.** -/
theorem checkTor5_sound (c : TCert5) (h : checkTor5 inp c = true) :
    ∃ (E : Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * wdivFun inp.C inp.s inp.D P) ∧ PrincipalRel inp.C E 0 a := by
  sorry

/-- **G5-S5.** -/
theorem checkK5_checkTor5 (c : KCert5) (t : TCert5) :
    ¬ (checkK5 inp c = true ∧ checkTor5 inp t = true) := by
  sorry

/-- **G5-S6.** -/
theorem rischG5_sound (prod : Prod5) (b : Bounds5) : (rischG5 prod inp b).Holds inp := by
  sorry

/-- **G5-S7.** -/
theorem rischG5_src (prod : Prod5) (b : Bounds5) :
    (∀ c, rischG5 prod inp b = .nonTorsion c →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5 inp c = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (∀ t, rischG5 prod inp b = .torsion t →
      inScope5 inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5 inp t = true ∧ ∀ q < p, stepG5 prod inp q = none) ∧
    (rischG5 prod inp b = .refused .outOfScope ↔ inScope5 inp.C = false) ∧
    (rischG5 prod inp b = .refused (.noCertificate b) ↔
      inScope5 inp.C = true ∧ ∀ p ≤ b.maxP, stepG5 prod inp p = none) := by
  sorry

end Statements

/-- **G5-S8.** -/
theorem checkK5_nonvacuous : ∃ (inp : TorInput5) (c : KCert5), checkK5 inp c = true := by
  sorry

/-- **G5-S9.** -/
theorem checkTor5_nonvacuous : ∃ (inp : TorInput5) (c : TCert5), checkTor5 inp c = true := by
  sorry

section Internal

open IsDedekindDomain

variable {p : ℕ} [Fact p.Prime]

/-- **P4 (amended text: `s′`).** -/
theorem lemmaS5 (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)] (c : KCert5) (f : PQ)
    (hf : superF inp.C = some f)
    (hsupp : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci (extS (repS inp.s c.rep) c.ext) = true)
    (hgcd : Nat.gcd inp.C.n f.natDegree = 1) (hp : goodRed5 c.p inp.C.n f c.gw = true)
    (hA : baseOK c.p (extS (repS inp.s c.rep) c.ext) c.A = true)
    (hE : checkMults (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hdisc : discAll c.p (ratPt (baseW inp c)).1 (ratPt (baseW inp c)).2 (extS (repS inp.s c.rep) c.ext) c.E = true)
    (hd : 1 ≤ degE (extS (repS inp.s c.rep) c.ext) c.E) (hDA : notDA c.E c.A = true)
    (N : ℕ) (hN : 1 ≤ N) (Y : Divisor inp.C) (φ : FF inp.C)
    (hY : ⇑Y = fun P => (N : ℤ) * wdivFun inp.C (extS (repS inp.s c.rep) c.ext)
      (xMults c.E c.A (degE (extS (repS inp.s c.rep) c.ext) c.E)) P)
    (hφ : PrincipalRel inp.C Y 0 φ) :
    ∃ (c₀ : ℚ) (b : Fin inp.C.n → Polynomial ℚ), c₀ ≠ 0 ∧
      InR inp.C ((xF inp.C - algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C (ratPt (baseW inp c)).1)) ^
        (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat) * φ * algebraMap (RatFunc ℚ) (FF inp.C) (RatFunc.C c₀⁻¹)) b ∧
      (∀ j i, pInt c.p ((b j).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) = 0 → ∀ i, pZero c.p ((b j -
        (Polynomial.X - Polynomial.C (ratPt (baseW inp c)).1) ^
          (N * (degE (extS (repS inp.s c.rep) c.ext) c.E).toNat)).coeff i) = true) ∧
      (∀ j : Fin inp.C.n, (j : ℕ) ≠ 0 → ∀ i, pZero c.p ((b j).coeff i) = true) := by
  sorry

end Internal

end Risch.G5C
```

## Appendix B: the tests (`~/scratch/adr38c/Tests.lean`, verbatim)

Data files (not reproduced): `~/scratch/review-adr38/draft/prod/E31Data.lean` (ADR 0038's),
`~/scratch/adr38c/Data48.lean` (place witnesses at `N = 48`, ADR 0029's producer with `NYS = 48`),
`~/scratch/adr38c/Data96.lean` (`N = 96` and `PC_h1`–`PC_h8`, from the scoping),
`~/scratch/adr38/prod/G5Data.lean` (ADR 0038's `C_g5f`), the review's `Q4Data.lean` and
`E31N25.lean`. Then the review's `RevC.lean` (`~/scratch/review-adr38C/a/RevC.lean`, verbatim; in
the review note).

```lean
/-! # ADR 0038 amendment C tests (appended after `Draft.lean`, `E31Data.lean`, `Data48.lean`,
`Data96.lean`, `G5Data.lean`)

`y² = x³ + 1` (`C_e31`, `E(ℚ) ≅ ℤ/6`): `S_e31` (fibres `x`, `x − 2`, `∞`) at `N = 24` (ADR 0029's
producer, the reviewer's data), `P48_*` the same places at `N = 48` (same producer, `NYS = 48`),
`L96_*` the finite places at `N = 96` (the scoping's `genw.py`; byte-identical to the producer at
`N = 24`). `D = (2, 3) − (0, 1)` (`iE6`) has order 6, `h^k = div(6k·D)` (`PC_hk`).
`C_g5f` (`y³ = x⁴ − 7x³ + 1`): ADR 0038's honest `P − A` certificate. -/

namespace Risch.G5C

open Risch.GC Risch.G5 CompPoly

def PC_e3 : PCert := ⟨[ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ)]], [3, 0], [ofList [(2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-2 : ℚ)]], [3, 0]⟩
def iE3 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 1], [0, 0]], [0]⟩⟩
def iE6 : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[-1, 0], [1, 0]], [0]⟩⟩

/-! ## Replacements -/

def r48 : SRep := ⟨[some [P48_u01, P48_u0m], some [P48_u23, P48_u2m]], some [P48_uinf]⟩
def r96 : SRep := ⟨[some [L96_u01, L96_u0m], some [L96_u23, L96_u2m]], none⟩
/-- fibre `x − 2` only (index 1). -/
def r48b : SRep := ⟨[none, some [P48_u23, P48_u2m]], none⟩
/-- infinity only. -/
def r48i : SRep := ⟨[], some [P48_uinf]⟩
/-- the identity replacement (the same witnesses). -/
def rId : SRep := ⟨[some [PW_e31_u01, PW_e31_u0m], some [PW_e31_u23, PW_e31_u2m]], some [PW_e31_uinf]⟩

def lens (s : WSupp) : List (List ℕ) × List ℕ :=
  (s.fins.map fun fw => fw.places.map (·.ys.length), s.inf.places.map (·.ys.length))

-- C0-D1: `repS` replaces places only, by index; `π` and `sep` are kept
#guard lens (repS S_e31 default) == ([[24, 24], [24, 24]], [24])
#guard lens (repS S_e31 r48) == ([[48, 48], [48, 48]], [48])
#guard lens (repS S_e31 r48b) == ([[24, 24], [48, 48]], [24])
#guard lens (repS S_e31 r48i) == ([[24, 24], [24, 24]], [48])
#guard lens (repS S_e31 r96) == ([[96, 96], [96, 96]], [24])
#guard (repS S_e31 r48).fins.map (·.π) == S_e31.fins.map (·.π) && (repS S_e31 r48).inf.π == S_e31.inf.π
#guard (repS S_e31 r48).fins.map (·.sep) == S_e31.fins.map (·.sep) && (repS S_e31 r48).inf.sep == S_e31.inf.sep
-- entries past the last fibre are ignored
#guard lens (repS S_e31 ⟨[none, none, some [P48_u01]], none⟩) == ([[24, 24], [24, 24]], [24])

-- C4-D1
#guard precAtLeast S_e31 24 && !precAtLeast S_e31 25
#guard precAtLeast (repS S_e31 r48) 48 && !precAtLeast (repS S_e31 r48) 49
#guard !precAtLeast (repS S_e31 r48b) 48 && !precAtLeast (repS S_e31 r96) 48
#guard precAtLeast ⟨[], ⟨pX, [], []⟩⟩ 1000
-- one finite fibre short, the rest (infinity included) long enough
#guard !precAtLeast (repS S_e31 ⟨[none, some [P48_u23, P48_u2m]], some [P48_uinf]⟩) 48

/-! ## Honest replacements pass `checkSupp`; the H-1 case is now certified -/

#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 r48)
#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 r96)
#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 r48i)
#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 rId)

-- RevPrec (ADR 0038 H-1) with an empty replacement: unchanged
#guard checkTor5 iE6 ⟨18, [], PC_h3, default⟩ && !checkTor5 iE6 ⟨24, [], PC_h4, default⟩
-- with the `N = 48` witnesses: `24·D` and `42·D` certified, `48·D` needs `N > 48`
#guard checkTor5 iE6 ⟨24, [], PC_h4, r48⟩ && checkTor5 iE6 ⟨42, [], PC_h7, r48⟩
#guard !checkTor5 iE6 ⟨48, [], PC_h8, r48⟩ && checkTor5 iE6 ⟨48, [], PC_h8, r96⟩
-- infinity alone does not bind here (H-1's refusal is at the finite places)
#guard !checkTor5 iE6 ⟨24, [], PC_h4, r48i⟩ && checkTor5 iE6 ⟨24, [], PC_h4, ⟨r48.fin, none⟩⟩
-- the identity replacement changes nothing
#guard checkTor5 iE6 ⟨18, [], PC_h3, rId⟩ && !checkTor5 iE6 ⟨24, [], PC_h4, rId⟩
-- the wrong multiple is still refused at any precision
#guard !checkTor5 iE6 ⟨24, [], PC_h3, r48⟩ && !checkTor5 iE6 ⟨3, [], PC_e3, r48⟩
-- `m = 0` refused
#guard !checkTor5 iE6 ⟨0, [], PC_h4, r48⟩
-- degenerate: `D = 0` with `a = 1` on the replaced support (a constant is certified at any precision)
def PC_1e : PCert := ⟨[1, 0], [0, 0], [1, 0], [0, 0]⟩
#guard checkTor5 { iE6 with D := ⟨[[0, 0], [0, 0]], [0]⟩ } ⟨1, [], PC_1e, r48⟩
#guard !checkTor5 iE6 ⟨1, [], PC_1e, r48⟩

/-! ## Forgeries (rule 9b) -/

-- (F1) a swapped replacement: each witness passes `checkPlace` (on the fibre's own `π`), but the old
-- separators refuse the order; with a fresh separator for the new order the same fibre passes, so
-- the old `sep` is what identifies the places (and `SRep` cannot carry a `sep`)
def swapX : SRep := ⟨[some [P48_u0m, P48_u01], none], none⟩
#guard checkPlace C_e31 B_e31 (S_e31.fins.getD 0 default).π P48_u0m && checkPlace C_e31 B_e31 (S_e31.fins.getD 0 default).π P48_u01
#guard !checkFibre C_e31 B_e31 ((repS S_e31 swapX).fins.getD 0 default)
#guard checkFibre C_e31 B_e31 ⟨ofList [(0 : ℚ), (1 : ℚ)], [P48_u0m, P48_u01], [[ofList [(1 : ℚ)], ofList [(1 : ℚ)]]]⟩
#guard !checkTor5 iE6 ⟨24, [], PC_h4, swapX⟩
-- on `iE3` (`D = (0, −1) − (0, 1)`, order 3) the swap would present `−D`, certified by `a⁻¹`
#guard checkTor5 iE3 ⟨3, [], PC_e3, default⟩
#guard !checkTor5 iE3 ⟨3, [], ⟨PC_e3.u', PC_e3.aexp', PC_e3.u, PC_e3.aexp⟩, swapX⟩
#guard !checkTor5 iE6 ⟨24, [], PC_h4, ⟨[none, some [P48_u2m, P48_u23]], none⟩⟩
-- (F2) a witness of another fibre (`(2, 3)` put into the fibre over `x`)
#guard !checkTor5 iE6 ⟨24, [], PC_h4, ⟨[some [P48_u23, P48_u0m], none], none⟩⟩
-- (F3) the wrong number of places
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 ⟨[some [P48_u01], none], none⟩)
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 ⟨[some [], none], none⟩)
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 ⟨[some [P48_u01, P48_u0m, P48_u01], none], none⟩)
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 ⟨[], some []⟩)
-- (F4) a finite place's witness at infinity
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS S_e31 ⟨[], some [P48_u01]⟩)
-- (F5) an unchecked old support: `inp.s`'s witness for `(0, 1)` is broken (wrong Hensel root `z0`;
-- it denotes no place, so `wdivFun inp.s` drops `(0, 1)`), and the replacement supplies the true
-- one. Everything but the new conjunct passes; without it `3·D` would be certified for `D` read as
-- `(0, −1)` alone, which is not principal (degree 3).
def PWbad : PlaceW := { PW_e31_u01 with z0 := ofList [(5 : ℚ)] }
def Sbad : WSupp := ⟨[⟨FW_e310.π, [PWbad, PW_e31_u0m], FW_e310.sep⟩, FW_e311], FWi_e31⟩
def iE3bad : TorInput5 := { iE3 with s := Sbad }
def rFix : SRep := ⟨[some [PW_e31_u01, PW_e31_u0m], none], none⟩
#guard !checkPlace C_e31 B_e31 FW_e310.π PWbad
#guard !checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 Sbad
#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS Sbad rFix)
#guard checkPrin C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (extS (repS Sbad rFix) []) (scaleM 3 (extD iE3bad.D []))
  (scaleM 0 (extD iE3bad.D [])) PC_e3
#guard !checkTor5 iE3bad ⟨3, [], PC_e3, rFix⟩
-- (F5∞, v2) the same at infinity: `D = (0, 1) − ∞` has order 3 (`3·D = div(y − 1)`); `inp.s`'s
-- witness at infinity is broken (wrong `z0`), the replacement supplies it. `checkPrin` on `s′`
-- passes; the claim on `inp.s` would be "`3·(0, 1)` is principal" (degree 3, false)
def iInf : TorInput5 := ⟨C_e31, B_e31, MC_e31, Bi_e31, MCi_e31, S_e31, ⟨[[1, 0], [0, 0]], [-1]⟩⟩
def PC_y1 : PCert := ⟨[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]], [0, 0], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], [3, 0]⟩
#guard checkTor5 iInf ⟨3, [], PC_y1, default⟩ && !checkTor5 iInf ⟨1, [], PC_y1, default⟩
def PWbadInf : PlaceW := { PW_e31_uinf with z0 := ofList [(5 : ℚ)] }
def SbadI : WSupp := ⟨S_e31.fins, ⟨FWi_e31.π, [PWbadInf], FWi_e31.sep⟩⟩
def rFixI : SRep := ⟨[], some [PW_e31_uinf]⟩
#guard !checkPlace C_e31.atInf Bi_e31 pX PWbadInf
#guard checkSupp C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (repS SbadI rFixI)
#guard checkPrin C_e31 B_e31 MC_e31 Bi_e31 MCi_e31 (extS (repS SbadI rFixI) []) (scaleM 3 (extD iInf.D []))
  (scaleM 0 (extD iInf.D [])) PC_y1
#guard !checkTor5 { iInf with s := SbadI } ⟨3, [], PC_y1, rFixI⟩
-- (F6, v2) a broken witness in a fibre the replacement does not touch: `checkSupp s′` refuses it,
-- so `checkRepOld` need not read it (and does not)
#guard checkRepOld C_e31 B_e31 Bi_e31 Sbad ⟨[none, some [P48_u23, P48_u2m]], none⟩
#guard !checkTor5 iE3bad ⟨3, [], PC_e3, ⟨[none, some [P48_u23, P48_u2m]], none⟩⟩
-- `checkRepOld` with the empty replacement reads nothing
#guard checkRepOld C_e31 B_e31 Bi_e31 Sbad default && checkRepOld C_e31 B_e31 Bi_e31 SbadI default
#guard !checkRepOld C_e31 B_e31 Bi_e31 Sbad rFix && !checkRepOld C_e31 B_e31 Bi_e31 SbadI rFixI

/-! ## `mc.one`'s length (v3, the lead on C-T3): C4-S1, C4-S2 and C5-S1 need it. `checkMax` reads
`mc.one` only through `lget`, so a trailing entry passes `checkMax` and `checkSupp`; `checkPrin`'s
`leqN` then fails for every certificate. -/

def MCx : MaxCert := { MC_e31 with one := MC_e31.one ++ [0] }
def iE6x : TorInput5 := { iE6 with mc := MCx }
#guard MC_e31.one.length ≤ C_e31.n && !(MCx.one.length ≤ C_e31.n)
#guard checkMax C_e31 B_e31 MCx && checkSupp C_e31 B_e31 MCx Bi_e31 MCi_e31 S_e31
#guard checkTor5 iE6 ⟨18, [], PC_h3, default⟩ && !checkTor5 iE6x ⟨18, [], PC_h3, default⟩
#guard !checkTor5 iE6x ⟨24, [], PC_h4, r48⟩

/-! ## C5-D2: `degW` (v2, review H-1) -/

#guard degW S_e31 iE6.D == 0 && degW S_e31 iE3.D == 0 && degW S_e31 iInf.D == 0
#guard degW S_e31 ⟨[[0, 0], [1, 0]], [0]⟩ == 1 && degW S_e31 ⟨[[0, 0], [0, 0]], [1]⟩ == 1
#guard degW (repS S_e31 r48) iE6.D == 0
-- `degW` weights each place by `deg μ` at infinity too: a synthetic (unchecked) support with a
-- degree-2 witness at infinity (in scope the place at infinity is rational, so this is arithmetic only)
#guard degW ⟨[], ⟨pX, [{ PW_e31_uinf with μ := ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)] }], []⟩⟩ ⟨[], [1]⟩ == 2

/-! ## `checkK5` on `C_g5f` (ADR 0038's honest `P − A`) -/

def fG : PQ := ofList [1, 0, 0, -7, 1]
def GW_g5f : GoodW := ⟨ofList [(1 : ℚ), (0 : ℚ), (-2352/64571 : ℚ)], ofList [(-112/64571 : ℚ), (-21545/64571 : ℚ), (-1029/64571 : ℚ), (588/64571 : ℚ)]⟩
/-- `a = 1 + 7g = (y + 7x − 50)/(y − 1)`, `div a = Z − 3A`; `a⁻¹ = (y − 1)/(y + 7x − 50)`. -/
def PC_F : PCert := ⟨[ofList [(-49 : ℚ), (7 : ℚ), (0 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)], ofList [(-49 : ℚ), (7 : ℚ)]], [3, 1, 0], [ofList [(-2499 : ℚ), (700 : ℚ), (-49 : ℚ), (-7 : ℚ), (1 : ℚ)], ofList [(2450 : ℚ), (-693 : ℚ), (49 : ℚ)], ofList [(49 : ℚ), (-7 : ℚ)]], [0, 1, 1]⟩
/-- `a = 1`. -/
def PC_1 : PCert := ⟨[1, 0, 0], [0, 0, 0], [1, 0, 0], [0, 0, 0]⟩
def mk (fin : List (List ℤ)) : Mults := ⟨fin, [0]⟩
def inpOf (D : Mults) : TorInput5 := ⟨C_g5f, B_g5f, MC_g5f, Bi_g5f, MCi_g5f, S_g5f, D⟩
def iPA := inpOf (mk [[-1, 0], [1, 0], [0, 0]])
def L1 : List (List ℚ) := [[1, 0, 0]]
def cPA : KCert5 := ⟨7, 1, [], (0, 0), mk [[0, 0], [1, 0], [0, 0]], PC_1, GW_g5f, L1, default⟩
def rIdG : SRep := ⟨[some [PW_g5f_q01, PW_g5f_q0w], some [PW_g5f_q71, PW_g5f_q7w]], some [PW_g5f_qinf]⟩

#guard checkK5 iPA cPA && discRank5 iPA cPA
#guard checkK5 iPA { cPA with rep := rIdG }
-- swapped places over `x` (`A` and `(0, ζ)`): refused
#guard !checkK5 iPA { cPA with rep := ⟨[some [PW_g5f_q0w, PW_g5f_q01]], none⟩ }
-- (F5) for `checkK5`: `inp.s`'s witness of `A` broken, the replacement supplies it; every conjunct
-- of `discRank5` and `checkPrin` pass, only `checkSupp inp.s` refuses
def PWbadA : PlaceW := { PW_g5f_q01 with z0 := ofList [(5 : ℚ)] }
def iPAbad : TorInput5 := { iPA with s := ⟨[⟨FW_g5f0.π, [PWbadA, PW_g5f_q0w], FW_g5f0.sep⟩, FW_g5f1, FW_g5f2], FWi_g5f⟩ }
def cPAfix : KCert5 := { cPA with rep := ⟨[some [PW_g5f_q01, PW_g5f_q0w]], none⟩ }
#guard !checkSupp C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f iPAbad.s
#guard discRank5 iPAbad cPAfix
#guard checkPrin C_g5f B_g5f MC_g5f Bi_g5f MCi_g5f (extS (repS iPAbad.s cPAfix.rep) []) (scaleM 1 (extD iPAbad.D []))
  (xMults cPAfix.E cPAfix.A 1) PC_1
#guard !checkK5 iPAbad cPAfix

/-! ## The run (G5-D7, unchanged text) -/

def prodT (t : TCert5) : Prod5 := fun _ _ => some (.inr t)
def tag : G5Result → String
  | .nonTorsion c => s!"nonTorsion/{c.p}/{c.m}"
  | .torsion t => s!"torsion/{t.m}"
  | .refused .outOfScope => "outOfScope"
  | .refused (.noCertificate b) => s!"noCertificate/{b.maxP}"
#guard tag (rischG5 (prodT ⟨24, [], PC_h4, default⟩) iE6 ⟨3⟩) == "noCertificate/3"
#guard tag (rischG5 (prodT ⟨24, [], PC_h4, r48⟩) iE6 ⟨3⟩) == "torsion/24"
#guard tag (rischG5 (prodT ⟨24, [], PC_h4, swapX⟩) iE6 ⟨3⟩) == "noCertificate/3"
#guard tag (rischG5 (fun _ p => if p = 7 then some (.inl cPA) else none) iPA ⟨10⟩) == "nonTorsion/7/1"

/-! ## C5-D1: the enumeration producer, on a toy decoder (v2, review L-1: a lawful partial decoder,
no instance) -/

def toyCodes : List (KCert5 ⊕ TCert5) :=
  [.inr ⟨24, [], PC_h4, default⟩, .inr ⟨24, [], PC_h4, r48⟩, .inl { cPA with m := 0 }, .inl cPA]
def toyDec (k : ℕ) : Option (KCert5 ⊕ TCert5) := toyCodes[k]?
#guard tag (rischG5 (enumProd toyDec 1) iE6 ⟨3⟩) == "noCertificate/3"
#guard tag (rischG5 (enumProd toyDec 2) iE6 ⟨3⟩) == "torsion/24"
#guard tag (rischG5 (enumProd toyDec 4) iPA ⟨6⟩) == "noCertificate/6"
#guard tag (rischG5 (enumProd toyDec 3) iPA ⟨7⟩) == "noCertificate/7"
#guard tag (rischG5 (enumProd toyDec 4) iPA ⟨7⟩) == "nonTorsion/7/1"
-- the producer itself: it returns only passing certificates, a non-torsion one only at its prime
#guard (enumProd toyDec 1 iE6 0).isNone && (enumProd toyDec 4 iPA 6).isNone
#guard match enumProd toyDec 4 iPA 7 with | some (.inl c) => c.m == 1 | _ => false

end Risch.G5C
```
