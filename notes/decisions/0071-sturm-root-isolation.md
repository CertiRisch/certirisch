# ADR 0071: F3, Sturm's theorem and verified real root isolation

Status: design, for sign-off (2026-12-17). Nothing built. Owner: the analytic-model session; branch `adr69-f3`
(`~/scratch/wt-f3`).

Context: ADR 0069 §30 (completeness on real intervals) and its decisions §30.9. F3 is the programme's first stage. It
was drafted as ADR 0069 §32, and moved here at the lead's decision (2026-12-17): a standalone library piece and a
possible upstream target.

The first stage of ADR 0069 §30.9's programme. It gives, **proved**, the number of distinct real roots of a real polynomial in
an interval, and a computable, complete isolation of the real roots of a rational polynomial. F2 (maximal intervals),
rational completeness (Rat-D, its roots and signs) and every later class use it (ADR 0069 §30.1 item 3).

## 1. What exists, and the source

**Mathlib** (on our pin; read, not yet `#check`ed: the gate of `adr69-g0k` holds this session's compiles, so every
name below is checked by a draft before the sign-off request):
- `Polynomial.sturmSeq p q` (`Mathlib/Algebra/Polynomial/Sturm/Sequence.lean`): `[p, q, -(p % q), …]`, with
  `sturmSeq_cons`, `zero_notMem_sturmSeq`, `dvd_of_mem_sturmSeq`, `sturmSeq_mul_left` and the induction principle
  `sturmSeq.induct`. Its own docstring states Sturm's theorem as the intended use; **the theorem is not there**.
- `List.signVariations` (`Mathlib/Data/List/SignVariations.lean`): sign changes after deleting zeros, with
  `signVariations_map` (invariance under sign-preserving maps) and the cons lemmas.
- Descartes' rule of signs (`Mathlib/Algebra/Polynomial/RuleOfSigns.lean`), an upper bound only.
- `IsRealClosed` (`Mathlib/FieldTheory/IsRealClosed/Basic.lean`), but **no intermediate value theorem for polynomials
  over a real closed field**. Over `ℝ` the topological one applies.
- `Polynomial.map_mod`, `Polynomial.derivative_map`, `Polynomial.rootSet`.

**CompPoly:** `CPolynomial.mod`, `CPolynomial.derivative` with `derivative_toPoly`, and
`mod_toPoly_eq_smul_mod : (p.mod q).toPoly = q.leadingCoeff⁻¹ • (p.toPoly % q.toPoly)`.
- **A trap:** CompPoly's `mod` is Mathlib's `%` *scaled by `q.leadingCoeff⁻¹`*. When that coefficient is negative,
  the signs flip.
- So a Sturm sequence built from `mod` directly counts sign variations of a different sequence, which is wrong. The
  computable step must rescale: `-(C q.leadingCoeff * p.mod q)`, which is exactly `-(p % q)`.

**Source:** Cohen, *A Course in Computational Algebraic Number Theory*, Theorem 4.1.10 (Sturm), printed pp. 153–154
(`~/sources-local/`, checked against the text). It is stated for squarefree `T` and counts the roots in `]a, b]` as
`s(a) − s(b)`, and the roots in `ℝ` from the leading coefficients. Its proof is the one planned below. Mathlib's file
cites Basu–Pollack–Roy §2.2.2 and Li's AFP entry; **neither is in `sources/`** (unverified here). The general,
non-squarefree form planned below is derived from Cohen's argument (the gcd factors out, `sturmSeq_mul_left`) and is
not cited from a source.

## 2. Files and the upstream boundary

- `Risch/Sturm/Theorem.lean`: imports **only Mathlib**, namespace `Polynomial`, written in Mathlib's style: module
  docstring, `variable`s, no `Risch` names, no `decide +kernel`. This is the file proposed for upstreaming later.
- `Risch/Sturm/Computable.lean`: CompPoly's computable sequence, `sturmSeqC`, and its agreement with Mathlib's.
- `Risch/Sturm/Isolate.lean`: the root bound, bisection, and `isolate` with its completeness theorem.

**Generality.**
- The counting step (how the sign variations jump at a root of one entry) holds over any linearly ordered field, and
  is stated so.
- The step from "no root of any entry in a cell" to "constant signs in the cell" is the intermediate value theorem,
  so the headline is over `ℝ`.
- A real closed version needs the polynomial IVT for `IsRealClosed`, which Mathlib lacks (about 300–600 lines more).
  ADR 0069 §30.9 asked for generality "where that costs nothing". This does not, so it is left for the upstream submission.

## 3. Definitions for sign-off

| id | definition |
|---|---|
| D-SV `sturmVar l x` | `(l.map fun q => q.eval x).signVariations`, for `l : List ℝ[X]`, `x : ℝ` (a Mathlib-style abbreviation; it may stay inline) |
| D-SVinf `sturmVarTop l`, `sturmVarBot l` | `(l.map leadingCoeff).signVariations` and `(l.map fun q => (-1) ^ q.natDegree * q.leadingCoeff).signVariations` (the signs at `±∞`) |
| D-SC `sturmSeqC p q` | computable, on `CPolynomial ℚ`: `p :: sturmSeqC q (-(C q.leadingCoeff * p.mod q))` while `p ≠ 0`, by the same measure as Mathlib's |
| D-CELL `Cell` | `pt (r : ℚ)` or `ivl (l u : ℚ)`; `Cell.set : Cell → Set ℝ`: `{r}` or `Ioo l u` |
| D-ISOI `isolateIcc p a b` | computable, `CPolynomial ℚ → ℚ → ℚ → List Cell`: the real roots of `p` in `[a, b]`, by bisection (below) to the least depth at which every open cell has at most one root by `sturmSeqC`'s count (`Nat.find`; existence from finitely many roots) |
| D-ISO `isolate p` | `isolateIcc p (−B) B`, with `B` Cauchy's root bound `1 + max |aᵢ/aₙ|` (rational; every root has `|x| < B`) |

**Roots at subdivision points** (the lead, 2026-12-17). Every point the procedure compares against is rational: the
ends `a`, `b` and every midpoint. Whether `p` vanishes there is decided exactly over `ℚ`. Then:
- **a root at a subdivision point is recorded exactly** as a point cell `pt r`;
- the bisection continues on the two open halves on either side of `r`, so `r` is never inside an open cell and never
  an open cell's end with a nonzero count across it;
- the ends `a` and `b` are tested the same way, so a root at `a` or `b` is a `pt` cell too;
- open cells are `ivl l u` with `p(l) ≠ 0` and `p(u) ≠ 0`, so F3-S applies to them as stated.

**How a cell with a root at its end is counted.** F3-S needs both ends nonzero, and for a general `p` the count at
a root is unreliable: at a multiple root, every entry of the sequence vanishes. So `isolateIcc` works with the
squarefree part `r = p / last(sturmSeq p p′)`.
- The last entry is `gcd(p, p′)` up to a unit, so no separate gcd is computed.
- `r` has the same distinct roots as `p`.
- For squarefree `r`, the count holds for **any** ends: the roots in `(l, u)` number
  `V(l) − V(u) − [r(u) = 0]`. At a root `x` of `r`, `V(x) = V(x⁺)`, since the vanishing first entry is dropped and
  `r′(x)` has the sign `r` takes just to the right.
- This count is a proof-internal lemma, not pinned.

**Termination.** The bisection is adaptive, with fuel:
- `bisectF r n l u : Option (List Cell)` drops cells with count 0;
- it keeps `ivl l u` when the count is 1 **and** `r(l) ≠ 0`, `r(u) ≠ 0`;
- otherwise it splits at the midpoint, emitting `pt m` if `r(m) = 0`;
- it answers `none` if the fuel runs out first.

`isolateIcc` takes the least fuel `n` with `(bisectF r n a b).isSome` (`Nat.find`). That predicate is decidable by
running the procedure itself. A sufficient `n` exists, `log₂(width / minimal root gap) + 2`, which proves `Nat.find`'s
hypothesis without computing the gap. A cell whose end is a root and which also holds an interior root is split
further, until the interior root's cell no longer touches that end. So clause (iv) holds.

So F3-I's completeness clause (ii) covers subdivision-point roots by construction. They are the `pt` cells, and the
proof's partition of `[a, b]` is into the `pt` cells and the open cells between consecutive subdivision points.

The Cauchy index, the jump lemma and the depth predicate are proof-internal helpers, not pinned.

## 4. Statements for sign-off

Write `pℝ = (toPoly p).map (algebraMap ℚ ℝ)`.

| id | statement |
|---|---|
| **F3-S `Polynomial.card_roots_Ioo_eq_sturmVar`** | `p : ℝ[X]`, `p ≠ 0`, `a < b`, `p.eval a ≠ 0`, `p.eval b ≠ 0`: `((p.roots.toFinset.filter (· ∈ Set.Ioo a b)).card : ℤ) = sturmVar (sturmSeq p (derivative p)) a − sturmVar (sturmSeq p (derivative p)) b` |
| **F3-S′ `Polynomial.card_roots_Ioc_eq_sturmVar`** | as F3-S, with `p.eval b ≠ 0` dropped and `Ioc a b` (Cohen's `]a, b]`) |
| **F3-S∞ `Polynomial.card_roots_eq_sturmVarBot_sub_sturmVarTop`** | `p ≠ 0`: `(p.roots.toFinset.card : ℤ) = sturmVarBot (sturmSeq p p′) − sturmVarTop (sturmSeq p p′)` |
| **F3-C `sturmSeqC_toPoly`** | `(sturmSeqC p q).map toPoly = sturmSeq (toPoly p) (toPoly q)`, and its `map (algebraMap ℚ ℝ)`: `= sturmSeq pℝ qℝ` (by `map_mod`) |
| **F3-II `isolateIcc_spec`** | `p ≠ 0` (no order on `a`, `b`: for `b < a`, `Icc a b = ∅` and the output must be `[]` by (o) and (i)): (o) every cell's set lies in `Icc a b`; (i) each cell holds exactly one real root of `pℝ` (`∃! x ∈ c.set, pℝ.eval x = 0`); (ii) every real root of `pℝ` in `Icc a b` lies in a cell, **including roots at `a`, at `b` and at any subdivision point** (those are `pt` cells); (iii) the cells are sorted and pairwise disjoint (`l < u` for `ivl`, and `List.Chain'` of "lies strictly left of"); (iv) every `ivl l u` has `pℝ.eval l ≠ 0` and `pℝ.eval u ≠ 0` |
| **F3-I `isolate_spec`** | `p ≠ 0`: (i), (iii), (iv) as F3-II, and (ii) every real root of `pℝ` lies in a cell (F3-II on `[−B, B]` and the root bound) |
| F3-I′ `isolate_length` | `p ≠ 0`: `(isolate p).length = pℝ.roots.toFinset.card` (a corollary of F3-I) |

**Rule 9c.**
- No witnesses and no producer anywhere: `isolate` is a deterministic, verified procedure.
- Its output is a function of `p` alone. So F3-I is of form (a), canonical answers; there are no checked answers to
  depend on.
- Later users (F2, Rat-D) cite cells computed by `isolate` from `f`, never chosen ones.

## 5. Proof plan

1. **Jump lemma** (any linearly ordered field, algebraic):
   - consecutive entries of `sturmSeq p q` have no common root unless it divides `gcd(p, q)`;
   - at a root `x` of an interior entry `Sᵢ` that is not a root of `gcd`, the neighbours `Sᵢ₋₁(x)` and `Sᵢ₊₁(x)`
     have opposite signs (`Sᵢ₊₁ = −(Sᵢ₋₁ % Sᵢ)`);
   - so the variation count is locally unchanged there.
   This is Cohen's "no `+,0,+`" step.
2. **Local constancy** (`ℝ`): on an interval free of roots of every entry, every entry has a constant sign (IVT), so
   `sturmVar` is constant.
3. **At a root of `p`** (squarefree case): `p′(x) ≠ 0`, and `p·p′ < 0` just left of `x` and `> 0` just right. So the
   first pair loses exactly one variation (Cohen's `i = 0` case). Finitely many roots of the entries: induction along
   the sorted list of them in `[a, b]`.
4. **General `p`:**
   - `g = gcd(p, p′)` divides every entry (`dvd_of_mem_sturmSeq`), and `sturmSeq_mul_left` writes the sequence as
     `g·(reduced sequence)`;
   - off `g`'s roots, `signVariations_map` removes `g`;
   - the reduced sequence starts `p/g, p′/g`, and `p·p′/g² ` has the same sign behaviour at a root of `p/g` as in
     step 3 (`p′/p ~ m/(t − x)`);
   - at a root of `g` (a multiple root of `p`, also a simple root of `p/g`) the count is read through the reduced
     sequence.
   Distinct roots are counted, hence `toFinset`.
5. **F3-S′:** apply F3-S on `(a, b − ε)` with `ε` below the distance to the nearest root. F3-S∞ applies it on
   `(−R, R)` beyond every root of every entry, where signs are the leading coefficients'.
6. **F3-C:** by `sturmSeq.induct`; the rescaled step equals `-(p % q)` by `mod_toPoly_eq_smul_mod`.
7. **F3-I:**
   - roots lie in `(−B, B)` (Cauchy's bound, proved);
   - the count of a cell is F3-S on `sturmSeqC`'s cast;
   - a bisection depth exists at which every cell has ≤ 1 root (cells shorter than the minimal root gap);
   - completeness by the partition of `(−B, B)` into the cells and their shared rational endpoints, each endpoint
     either a root (a `pt` cell) or not.

## 6. Controls (rule 9, checklist 12)

| control | why it is a genuine change |
|---|---|
| F3-S without `p.eval a ≠ 0` | false. `p = X² − X`, `(a, b) = (0, 1)`: no roots inside, but the sequence `[X² − X, 2X − 1, 1/4]` has `sturmVar` 1 at 0 and 0 at 1. To be proved in the test |
| F3-S with `b < a` allowed | false. `p = X`, `(a, b) = (1, −1)`: count 0, difference `−1`. To be proved |
| F3-S counting with multiplicity (`(p.roots.filter …).card`) | false. `p = X²`, `(−1, 1)`: two with multiplicity, Sturm gives 1. To be proved |
| F3-C with CompPoly's unscaled `mod` | false. `p = X² + 1`, `q = −2X` (`q.leadingCoeff = −2`): the unscaled sequence differs from Mathlib's in the sign of its third entry. A `#guard` and a proof |
| F3-I without `p ≠ 0` | false. `isolate 0` is a finite list, but every real is a root of `0`. To be proved |
| F3-I without clause (ii) | a different statement (`isolate p = []` meets the rest). Its control: the probe that `isolate (X² − 2)` has length 2 |
| D-SVinf with `(-1) ^ natDegree` dropped | a different definition. `X² − 1` then gets count 0. A `#guard` and a proof |

## 7. Probes

Every probe is a compiled `#guard` against the expected cells (equality with a literal list, or a match on the
cells' shape and endpoints), never an `#eval`, so each can fail (lead, 2026-12-17).

| probe | test |
|---|---|
| `p` constant (nonzero) | no roots; `isolate` is `[]`; F3-S's difference 0 |
| `p = 0` | refused by every hypothesis; `sturmSeq 0 _ = []` |
| repeated roots | `(X − 1)²(X + 1)`: 2 distinct roots, `isolate` gives 2 cells |
| a root at a bisection midpoint | `X(X − 1)` and `X`: `pt` cells, exact |
| **roots at successive midpoints** (the lead, 2026-12-17) | `(X − 1)(X − 1/2)` on `[0, 2]`: the first midpoint `1` is a root (`pt 1`), the next midpoint of `(0, 1)`, `1/2`, is a root (`pt 1/2`); the result is `[pt (1/2), pt 1]` (a compiled `#guard`), and F3-II's clauses for it are proved by `decide`-free evaluation |
| `b < a` and `a = b` | `isolateIcc p 1 0 = []`; `isolateIcc (X − 1) 1 1 = [pt 1]`, `isolateIcc X 1 1 = []` |
| a root at an end | `isolateIcc (X − 1) 1 2 = [pt 1]`, and `isolateIcc (X − 1) 0 1 = [pt 1]` |
| roots at the root bound's scale | `X − 100`, and `X² − 10⁶` |
| close roots | `(X − 1)(X − 1 − 1/1000)`: depth about 11 |
| irrational roots | `X² − 2`: two `ivl` cells, `√2` in the second (by `decide`-free proof: the cell's endpoints' squares bracket 2) |
| degree 10 | `∏_{k=1}^{10} (X − k)`: 10 cells; compiled timing recorded |
| interval endpoints at roots | F3-S′ with `b` a root: `X` on `(−1, 0]` counts 1 |
| a trivial-output mutation | `isolate := fun _ => []` passes (i), (iii), (iv): the `X² − 2` length `#guard` catches it |

## 8. Checklist

1. Rule 9c table: §4; no inputs but `p`.
2. Degenerate settings:
   - `p = 0` (control);
   - `p` constant (probe);
   - repeated roots (probe);
   - `a = b` (F3-S needs `a < b`; F3-S′ gives 0 on the empty `Ioc`); `isolateIcc` with `b ≤ a` (probes, no
     hypothesis needed);
   - the characteristic is 0 throughout.
3. Honest inputs: every probe with roots is an accepted, nontrivial case.
4. Every stage stated: F3-S, F3-S′, F3-S∞, F3-C, F3-II, F3-I, F3-I′.
5. Path coverage: `isolate` → `isolateIcc` → bisection → `sturmSeqC` → F3-C → F3-S. The `X² − 2` probe flows through
   all of it; the `(X − 1)(X − 1/2)` probe through the point-cell branch.
6. No stand-ins.
7. Failure sites:

   | failure site | excluded by |
   |---|---|
   | wrong sign at a cell endpoint | F3-I (iv) |
   | a missed root | F3-I (ii) |
   | a root at a subdivision point lost or double-counted | F3-II (ii), (i), (iii) |
   | two roots in a cell | F3-I (i) |
   | a CompPoly sign flip | F3-C |
   | non-termination | `Nat.find`'s existence lemma |

8. Mutation spec `mutants-f3.json`:
   - the unscaled `mod`;
   - `sturmVarBot` without `(-1)^deg`;
   - bisection keeping only the left half;
   - the root bound halved.
9. Corpus reach: none directly. F3 has no route of its own; its reach is F2's.
10. Non-vacuity: the probes exhibit polynomials with roots, and F3-I's cells.
11. No routing change.
12. Controls non-vacuous: each falsity row above is a concrete instance.
13. Not applicable (no level questions).
14. Statement check: a new `Test/Adr69StatementsF3.lean` with its script, joined to `ci.yml`'s statement step and
    `fullsuite.sh` in the same merge.

## 9. Size and stop rule

| piece | lines |
|---|---|
| jump lemma and local constancy | 300–500 |
| F3-S (squarefree, then general via the gcd), F3-S′, F3-S∞ | 500–900 |
| `sturmSeqC` and F3-C | 150–300 |
| root bound, bisection, `isolate`, F3-I, F3-I′ | 400–700 |
| tests (controls, probes) | 250–400 |
| statement check and script | 120–180 |
| **total** | **1,720–2,980** |

ADR 0069 §30's estimate for F2 + F3 was 1,600–3,100, with F2's `maxIntervals` (200–400) still to come. I propose the stop rule
**3,200**.

## 10. Questions for sign-off: answered (lead, 2026-12-17, verbatim)

> Answers to §32.10: (1) ℝ-only headline now; real closed fields only with
> a future Mathlib submission. (2) Distinct roots, yes. (3) Give F3 its
> own ADR number (standalone library piece, upstream target). (4) Correct:
> no Mathlib PR in this stage; whether and when to submit is my decision.
>
> Add a probe: a root exactly at a bisection midpoint, e.g.
> (x − 1)(x − 1/2) on [0, 2]. Say how isolate handles a root at a
> subdivision point (point cell, or exact recording) and make sure F3-I's
> completeness statement covers it. Then type-check the statements-only
> draft after your gate and send it for sign-off.

(§32.10 is ADR 0069's numbering; it is §10 here.) Done in this version:
- the probe (§7);
- the handling of subdivision-point roots (§3): exact, as `pt` cells;
- F3-II, the interval form, whose clause (ii) names them; F3-I is its instance on `[−B, B]`.

## 11. The statements-only draft (type-checked 2026-12-17, after the `adr69-g0k` gate)

`~/scratch/f3/DraftF3.lean` (183 lines, sha256 `2c2d545693a907f6…`), checked with `lake env lean -DautoImplicit=false` on the
pinned toolchain: **no errors**. Its `sorry`s are the proofs, the two termination arguments and `exists_fuel`.
- **Part 1** (imports only Mathlib, namespace `Polynomial`): D-SV `sturmVar`, D-SVinf `sturmVarTop`/`sturmVarBot`,
  F3-S `card_roots_Ioo_eq_sturmVar`, F3-S′ `card_roots_Ioc_eq_sturmVar`, F3-S∞
  `card_roots_eq_sturmVarBot_sub_sturmVarTop`.
- **Part 2** (`Risch.Sturm`, CompPoly): D-SC `sturmSeqC`, F3-C `sturmSeqC_toPoly` and `sturmSeqC_toR`, D-CELL
  `Cell`/`Cell.set`, the helpers `varC`, `sqfr`, `cntC`, `bisectF`, D-ISOI `isolateIcc`, `rootBound`, D-ISO `isolate`,
  F3-II `isolateIcc_spec`, F3-I `isolate_spec`, F3-I′ `isolate_length`.
- **The draft's one correction:** clause (iv) casts the cell ends, `(toR p).eval (l : ℝ)`.
- **Compiled `#guard`s, all passing:**
  - the lead's probe `isolateIcc ((X − 1)(X − 1/2)) 0 2 = [pt (1/2), pt 1]`;
  - `X² − 2`: two ordered `ivl` cells bracketing `∓√2`;
  - roots at an end, `[1, 2]` and `[0, 1]`, each giving `[pt 1]`;
  - `b < a` gives `[]`, and `a = b` gives `[pt 1]`;
  - a constant gives `[]`;
  - `(X − 1)²(X + 1)` gives 2 cells;
  - the unscaled-`mod` control: `sturmSeqC`'s third entry on `X² + 1`, `−2X` is `−1` (Mathlib's), the unscaled
    sequence's is `1/2`.
- **Negative control:** the guard with the wrong expected cells, `= [pt 1]`, fails ("did not evaluate to `true`"), so
  the guards run and can fail. They are not vacuous under the `sorry`'d `exists_fuel`: `Nat.find` runs the search.

## 12. Sign-off (lead, 2026-12-17, verbatim)

> Signed off: ADR 0071 (545dd9ea): the definitions sturmVar, sturmVarTop,
> sturmVarBot, sturmSeqC, Cell, isolateIcc, isolate; statements F3-S,
> F3-S′, F3-S∞, F3-C, F3-II, F3-I, F3-I′; probes as guards; stop rule
> 3,200 lines. Keep Risch/Sturm/Theorem.lean importing only Mathlib, in
> Mathlib style, for a possible later submission. Build it.

## 13. F3-S′ as signed is false at a multiple root (found at the build, 2026-12-17; reported, amendment proposed)

**Counterexample.** `p = X²(X − 2)`, `a = −3`, `b = 0`.
- `sturmSeq p p′ = [X³ − 2X², 3X² − 4X, (8/9)X]`.
- `sturmVar` is 2 at `−3` (signs `−, +, −`) and 0 at `0`, where every entry vanishes.
- So the difference is 2, but `(−3, 0]` holds one distinct root.

The signed statement drops F3-S's `p.eval b ≠ 0` with no replacement. Cohen's Theorem 4.1.10 assumes `T` squarefree,
and the draft's generalization missed that the whole sequence vanishes at a multiple root, since the gcd divides
every entry.

**Numerical check** (`notes/research/analytic-model/adr71/check_sturm.py`, exact rationals, 3,000 random polynomials
with multiplicities 1–3 and an optional `X² + 1` factor; endpoints on a grid of step 1/4 in `[−5, 5]`, plus the roots):

| statement | failures |
|---|---|
| signed F3-S′ (`p.eval a ≠ 0` only) | 57,253 |
| F3-S (both ends non-roots) | 0 |
| F3-S∞ | 0 |
| F3-S′ amended with "`b` is not a multiple root" | 0 of 2,229,264 |

**Proposed amendment** (for the lead's decision):
- **(A)** add `(hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0)`, i.e. `b` is not a multiple root. It contains F3-S's case
  and simple roots at `b`.
- **(B)** add `Squarefree p` (Cohen's hypothesis exactly). This is weaker in reach.

Under (A), the proof's reduction holds as planned: `gcd(p, p′)` divides `p′`, so it is nonzero at `b`, and the reduced
sequence's count applies. The original statement becomes a permanent false control (this counterexample).

**Nothing else is affected:**
- F3-S, F3-S∞, F3-C;
- F3-II and F3-I, whose procedure counts with the squarefree part `r`, for which any ends are allowed.

F3-S′ is used by none of them.

### 13.1 Amendment signed off (lead, 2026-12-17, verbatim)

> F3-S′: option (A). Add the hypothesis "b is not a multiple root"
> (p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0); record the amendment and
> this sign-off verbatim in ADR 0071 §13; make p = X²(X − 2) on (−3, 0]
> a permanent false control for the unamended statement. Keep the
> numerical script with the ADR. The other statements stand as signed.
> Build F3. Excellent catch, and testing statements numerically before
> proving them is a habit worth keeping for every stage.

**The amended F3-S′:**

`card_roots_Ioc_eq_sturmVar (hp : p ≠ 0) (hab : a < b) (ha : p.eval a ≠ 0)
(hb : p.eval b ≠ 0 ∨ (derivative p).eval b ≠ 0)`, with the conclusion unchanged.

The false control is `ctl_Ioc_multiple_root`, the unamended statement refuted at `X²(X − 2)` on `(−3, 0]`.

## 14. Build log (branch `adr69-f3`, 2026-12-17)

**Built as signed** (§3, §4), with F3-S′ amended (§13.1). Every declaration is proved, and each depends only on
`propext`, `Classical.choice` and `Quot.sound` (`#print axioms` on F3-S, F3-S′, F3-S∞, F3-C, F3-II, F3-I, F3-I′).

| file | lines | content |
|---|---|---|
| `Risch/Sturm/Theorem.lean` | 640 | Mathlib only, namespace `Polynomial`, no warnings: the jump lemma on admissible sign patterns (any linearly ordered field), the last entry of a Sturm sequence divides both arguments, local analysis on `ℝ`, the reduction `sturmSeq p p' = g • sturmSeq p₁ q₁` (last entry `1`), the reduced polynomial's simple roots, the constant `sturmVar + #roots ≤ t`; F3-S, F3-S′ (amended), F3-S∞ |
| `Risch/Sturm/Computable.lean` | 119 | D-SC `sturmSeqC`, F3-C `sturmSeqC_toPoly`, its cast to `ℝ`; `Risch.Sturm` aliases of the three Sturm theorems (below) |
| `Risch/Sturm/Isolate.lean` | 635 | D-CELL, `varC`, `sqfr`, `cntC` (counts at any ends), `bisectF` and its correctness, root separation and `exists_fuel`, D-ISOI, `rootBound` (bounded through Mathlib's `cauchyBound`), D-ISO; F3-II, F3-I, F3-I′ |

**Two changes to signed text, for the lead's confirmation:**
1. **`isolateIcc`'s body passes `exists_fuel` its hypotheses.**
   - The signed draft (§11) called `Nat.find (exists_fuel p a b)` with no hypotheses.
   - That lemma is false for `p = 0` (the count is `−1` forever) and for `b < a` (a reversed interval whose end is a
     root never stops), so the draft's body cannot be built.
   - The built body uses `if h : p = 0 ∨ b < a` and `if hab : a = b`, passing `p ≠ 0` and `a < b` from those branches.
     Its output is unchanged on every input.
   - The statement check pins the built body.
2. **`Risch.Sturm` aliases.**
   - `scripts/check_lemma_map.py` requires a signed statement's proof to cite a `_root_.Risch.…` lemma, and
     Theorem.lean is in `Polynomial` for upstreaming.
   - So `Risch.Sturm.card_roots_Ioo_eq_sturmVar`, `…Ioc…` and `…eq_sturmVarBot_sub_sturmVarTop` restate the three
     theorems, each proved by the original.
   - The statement check cites the aliases and compares each copy's type with **both** the alias and the
     `Polynomial` original, with `rfl` and `#same_binders`.
   - The checker's logic is unchanged.

**One test instance corrected** (not a signed statement):
- §6's control "F3-S without `p.eval a ≠ 0`" used `X² − X` on `(0, 1)`. That instance violates the remaining
  hypothesis `p.eval b ≠ 0`, and at a simple root `a` the formula still holds.
- The proved control uses a multiple root at `a`: `X²(X − 2)` on `(0, 1)`, with no roots but a difference of `0 − 1`.

**Controls** (`Test/Adr71Sturm.lean`; all proved false, by `decide +kernel` on the computable sequence through F3-C):

| control | instance |
|---|---|
| `ctl_Ioc_multiple_root` (F3-S′ unamended, the permanent control) | `X²(X − 2)` on `(−3, 0]` |
| `ctl_Ioo_without_ha` | `X²(X − 2)` on `(0, 1)` |
| `ctl_Ioo_without_lt` | `X` on `(1, −1)` |
| `ctl_Ioo_multiplicity` | `X²` on `(−1, 1)` |
| `ctl_bot_without_sign` | any `p` with a root, e.g. `X² − 1` |
| `ctl_isolate_zero` | `isolate 0 = []` |
| `ctl_unscaled_mod` | `X² + 1`, `−2X` |

**Probes** (§7), compiled `#guard`s against the expected cells, all passing. A deliberately wrong expectation
(`= [pt 1]` for the midpoint probe) fails, so the guards run.

| probe | result |
|---|---|
| the lead's midpoint probe | `isolateIcc ((X − 1)(X − 1/2)) 0 2 = [pt (1/2), pt 1]` |
| `X(X − 1)` | `[pt 0, pt 1]` |
| `X` | `[ivl (−1) 1]` |
| `X² − 2` | `[ivl (−3) 0, ivl 0 3]` |
| roots at an end | `[pt 1]` |
| `b < a` | `[]` |
| `a = b` | `[pt 1]`, or `[]` at a non-root |
| a constant, and `0` | `[]` |
| `(X − 1)²(X + 1)` | `[ivl (−2) 0, ivl 0 2]` |
| `X − 100`, `X² − 10⁶` | 1 and 2 cells |
| close roots `1`, `1 + 1/1000` | 2 cells |
| degree 10, `∏(X − k)` | 10 cells |
| F3-S′ with `b` a root | `probe_Ioc_root`, a theorem |
| non-vacuity | `probe_isolate_sqrt2`: F3-I's completeness puts `√2` in a cell |

**Statement check:** `Test/Adr71Statements.lean` and `scripts/test_adr71_statements.py`.
- Contents: definition pins, the seven statements, 12 controls (7 false statements, 4 different definitions, 1 binder
  change), 14 path pins and 2 path controls.
- Result: passes in 27 s.
- Joined to `ci.yml`'s statement step and `fullsuite.sh` in this branch (rule 14).

**Mutation** (`python3 scripts/mutate_common.py notes/research/analytic-model/adr71/mutants-f3.json --root
~/scratch/wt-f3 --strict-listings`, proofs-on mode; `mut-f3.out`; exit 0):

| mutant | result |
|---|---|
| P1 `sturmSeqC` with the unscaled `mod` | caught (1 `#guard`, 4 errors) |
| P2 `sturmVarBot` without `(-1)^deg` | caught (1) |
| P3 the bisection keeping only the left half | caught (7 `#guard`s, 2 errors) |
| P4 the root bound halved | caught (4 `#guard`s, 4 errors) |

**Measurements** (outside the container):

| file | time | peak |
|---|---|---|
| `Test/Adr71Sturm.lean` | 3.9 s | 2.9 GB |
| `Test/Adr71Statements.lean` | 2.0 s | 2.8 GB |

**Lemma map:** RISCH-0071-1 (Sturm's theorem, Cohen Theorem 4.1.10), RISCH-0071-2 (F3-C), RISCH-0071-3 (isolation).

**Size:** 1,984 lines against the stop rule of 3,200 (estimate 1,720–2,980).

| piece | lines |
|---|---|
| library | 1,394 |
| tests | 255 |
| statement check | 158 + 177 |

### 14.1 The two signed-text changes confirmed (lead, 2026-12-17, verbatim)

> Confirmed: (1) isolateIcc's body with the dependent ifs passing p ≠ 0
> and a < b, given identical output on every input; make sure the
> single-point probe (a = b at a root → [pt 1]) still passes. (2) The
> Risch.Sturm aliases, kept outside the Mathlib-only Theorem.lean, with
> their types checked against the Polynomial originals. Record both in
> ADR 0071 with this confirmation, and gate adr69-f3.

**Checked before the gate:**
- The single-point probes pass: `isolateIcc (X − 1) 1 1 = [pt 1]` and `isolateIcc X 1 1 = []` (`Test/Adr71Sturm.lean`;
  the file compiles with no error).
- The aliases are in `Risch/Sturm/Computable.lean`. `Risch/Sturm/Theorem.lean` contains no `Risch` name.
- `Test/Adr71Statements.lean` compares each copy's type with both the alias and the `Polynomial` original.

**Before the gate:**
- `lake build`: success, 12,223 jobs.
- `scripts/ci_local/preflight.sh`: passed.
- After the `ci.yml` and `fullsuite.sh` change, these self-tests passed: `test_ci_local.sh`, `test_docs_only.sh`,
  `test_gate_merge.sh`, `test_preflight.sh`, `test_fullsuite.sh`, `test_run_tests.py` and `test_run_selftests.py`.

### 14.2 Gate history

- **`a7f011e9`, FAILED** at the lemma-map step. RISCH-0071-1 had a backticked namespace mention, `Risch.Sturm`, which
  the full check reads as a declaration. Fixed in that row.
- **`a0c77308`, FAILED** in the parallel test phase, on one file, `Test/Adr70URNotice.lean`: the case
  `tty-ctrl-c: no 'Stopped.' line`. Every other step and file passed. That test is ADR 0070's, not this branch's.
- **The re-gate is unchanged, as a one-off exception** (lead, 2026-12-18, verbatim):

  > Re-gate adr69-f3 unchanged, as a one-off exception: the failure is a
  > known Ctrl-C race in UR part 1's code (main session), already fixed on
  > its part-2 branch, unrelated to your changes. Note the exception and
  > this reason in the record or ADR 0071. If it fails the same way again,
  > stop and report rather than rerunning.

  The branch's code is unchanged since `a0c77308`; only this note was added.
