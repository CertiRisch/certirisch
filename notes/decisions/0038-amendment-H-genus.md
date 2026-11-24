# ADR 0038 amendment H: genus `≥ 5` in G5's scope (G5-D1 without `genus ≤ 4`)

**Status:** signed off by the lead (2026-11-23) as v2, after a targeted review
(`notes/reviews/2026-11-23-adr38h.md`); v1 was `84c05aa8`.

## The lead's request (2026-11-23), verbatim

> After the gate and status note: lift the genus bound. Draft the
> signed-off change to G5-D1 (drop supGenus C.n f.natDegree ≤ 4 from
> inScope5) as an amendment to ADR 0038, with ADR 0054's scope updated
> to match; re-check every pin mentioning inScope5 (expect no proof
> changes; report any). Add tests in genus ≥ 5 (e.g. y² = x¹¹ + 1,
> genus 5; y³ = x⁷ + 1; a torsion case and both answer kinds), with
> timings, using the slow tier if needed; record the cost growth in
> notes/known-debt.md beside entry 15. Short targeted review of the
> amendment, then the gate. Then the status note's proposal for the
> next stage.

## Why the bound can go

ADR 0038's design list, item 6, says: "The checker has no genus conjunct; `inScope5` (genus 1–4) is
the run's. Theorem K′ holds in any genus (§The mathematics); genus `≥ 5` is excluded because nothing
was tested there (the lead)." The out-of-scope table's "genus `≥ 5`" row agrees: the checker omits
the conjunct "because Theorem K′'s proof does not use it". Stop trigger T8 ("a proof needs … genus
`≥ 5`") never fired.

## The change (G5-D1)

```lean
-- before (signed off 2026-11-17)
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree &&
      supGenus C.n f.natDegree ≤ 4
  | none => false

-- after (this amendment)
def inScope5 (C : Curve) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ supGenus C.n f.natDegree
  | none => false
```

`superM1` (ADR 0054 M1-D1) is `inScope5 C && sqfreeQ T`, so ADR 0054's scopes `S₁⁰`, `S₁` and `S1b`
widen with it. No other definition changes.

## The proofs (the lead: "expect no proof changes; report any")

**No proof used the bound.** 17 proof sites changed (v1 said 16; review N-1), all for the conjunction's shape alone: with
one conjunct fewer, `inScope5`'s unfolded form is `gcd = 1 ∧ 1 ≤ g` instead of
`(gcd = 1 ∧ 1 ≤ g) ∧ g ≤ 4`. Each site either discarded the third component or extracted the
gcd by projection:
- `obtain ⟨⟨_, hg1⟩, _⟩` → `obtain ⟨_, hg1⟩`: `Risch/AlgC/M1/P1.lean` (`checkEis_eisOf`, M1-S1);
- `obtain ⟨⟨hcop0, hg10⟩, -⟩` → `obtain ⟨hcop0, hg10⟩`: `Risch/G5/GoodPrime.lean`;
- `obtain ⟨⟨hgcd, hg1⟩, -⟩` → `obtain ⟨hgcd, hg1⟩`: `Risch/AlgC/M1/P3.lean` (`infData_facts`);
- `h.1.1` → `h.1` (the gcd from `inScope5`): `Risch/G5/WFinal.lean`, `Risch/G5/CompFS2.lean`,
  `Risch/AlgC/M1/PrimeB.lean`, `Risch/AlgC/M1/TorB.lean`, `Risch/AlgC/M1/RunNEMain.lean`;
- `h'.1.1.1` → `h'.1.1` (the gcd through `superM1`): `Risch/AlgC/M1/OrdRedMain.lean`,
  `OrdRedVal.lean` (2), `OrdRedFib.lean` (2), `OrdRedGeoC.lean` (2), `OrdRedComplete.lean` (2).

No statement changed. `lake build`: `Build completed successfully (5030 jobs)` (run twice, the
second on unchanged sources).

## The pins mentioning `inScope5` (re-checked)

- `Test/Adr38Statements.lean`: G5-S10 (`rischG5_spec`: `outOfScope ↔ inScope5 = false`), G5-S7's
  `hs`, C5's `hscope` (twice). They compile unchanged, and `scripts/test_adr38_statements.py`
  passes: `Adr38Statements negative control passed (2 positive, 56 negative controls)`.
- `Test/Adr54Statements.lean` (`superM1`'s body, `superM1_C`, pinned by `rfl`). It compiles
  unchanged, and `scripts/test_adr54_statements.py` passes: `Adr54Statements negative control passed
  (2 positive, 78 negative controls; 80 compiles, 4 at a time)`.
- `inScope5`'s own body: in v1 no statement check pinned it (`superM1_C` calls it by name). After
  review L-2 (signed off), `Test/Adr38Statements.lean` pins it by an `rfl` copy (`DefsH.inScope5`).
  `scripts/test_adr38_statements.py` gains a row restoring the bound, which must fail. Result:
  `Adr38Statements negative control passed (2 positive, 57 negative controls)`.

## Changed test expectations (rule 14; no flip between `integral` and `notElementary`)

| test | before | after | why |
|---|---|---|---|
| `Test/Adr38Tests.lean`: `inScope5` on `y² = x¹¹ + 1` (genus 5) | `false` | `true` | the bound is lifted |
| `Test/Adr38Tests.lean`: `inScope5` on `y³ = x⁷ + 1` (genus 6) | `false` | `true` | the bound is lifted |
| `Test/Adr54.lean`: `superM1` on `y² = x¹¹ + 1` | `false` | `true` | the bound is lifted |
| `Test/Adr38Tests.lean`: `rischG5` with `iPA`'s data on `y² = x¹¹ + 1` | `outOfScope` | `noCertificate/10` | the curve is in scope, so `iPA`'s data (for another curve) reach the checker, which does not take them |

The last test was a run-level scope refusal. A new guard keeps one: `rischG5` on `y² = x⁴ + 1`
(`gcd(n, deg f) = 2`) answers `outOfScope`.

## Tests in genus `≥ 5` (the run `integrateM1`, ADR 0054)

| file | curve (genus) | inputs → answers | time, peak |
|---|---|---|---|
| `Test/Adr38HGenus.lean` | `y² = x¹¹ + 1` (5) | `∫ dx/y` → `notElementary`; `y′` → `integral`, 0 logs; `(y − 1)′/(y − 1)` (torsion: `div(y − 1) = 11·(0, 1) − 11·∞`) → `integral`, 2 logs; `+ 1/y` → `notElementary` (case (c)) | 59 s, 4.3 GB |
| | `y³ = x⁷ + 1` (6) | `∫ dx/y` → `notElementary`; `y′` → `integral`, 0 logs; `basePt = none` (its `(0, 1)` is a Weierstrass point, its Taylor matrix singular: orders `{0, 1, 2, 3, 7, 8}`; the other candidates are non-cubes or `T = 0`; review L-1), so the residue branch refuses: outside `S1b` | (in the above) |
| `Test/Adr38HGenus6.lean` | `y³ = x⁷ + x + 1` (6), `basePt = (0, 1)` | `(y − 1)′/(y − 1)` → `integral`, 2 logs | 57 s, 4.5 GB |
| `Test/Adr38HGenus6b.lean` | the same | `(y − 1)′/(y − 1) + 1/y` → `notElementary` (case (c)) | 58 s, 4.4 GB |
| `Test/Adr38HScope.lean` | — | `inScope5`: genus 5, 6, 21 in; genus 0, `gcd ≠ 1`, non-superelliptic out | 2 s |
| `Test/Adr38HG5.lean` (review M-2) | `y² = x¹¹ + 1` (5); `y² = x¹¹ − 7¹⁰·x + 1` (5) | G5's own run `rischG5`: the torsion certificate `m = 11`, `u = y − 1` for `(0, 1) − ∞` (`torsion/11`); a K′ non-torsion certificate for `(7, 1) − (0, 1)` at `p = 7` (`nonTorsion/7/1`); 7 negative controls refused | 4.4 s, 4.1 GB |

Each file is under `run_tests.py`'s 300 s default. The genus-6 pair is split in two to keep
headroom under the gate's parallel load. So no `BUDGET` entry is added and `run_tests.py` is
unchanged. No slow tier exists. The daily full run (`scripts/ci_local/daily_full.sh`, cron 03:30,
installed 2026-11-21) runs the gates' suite with every path rule forced to always. So a test in it is
a test in every gate. v1 said "no nightly run exists", which was wrong (the lead's correction).

**G5's checker paths in genus `≥ 5` are tested** (review M-2): `Test/Adr38HG5.lean` above. The
curve data come from ADR 0038's untrusted producer (`~/scratch/adr38/prod/prod.py`), with `g5h` and
`g5k` entries added in `~/scratch/adr38h/prod/`. Lean checks them (`checkSupp` is in every check).

**Cost growth:** recorded beside known-debt entry 15 ("Growth with the genus"):

| curve (genus) | residue-free | torsion | case (c) |
|---|---|---|---|
| genus 1 | < 0.1 s | 0.45 s | 0.45 s |
| genus 5 | 3.3 s | 21 s | 21 s |
| genus 6 | 3.3 s | 52 s | 52 s |

**The dominant term past genus about 9 (review M-1): `detQ`'s `g!`.** `basePt` calls `nonWeier5`
(up to 5 candidates), which evaluates G5-D4's `detQ`, a Laplace expansion over lists with no
pivoting: `g!` products. The reviewer measured `nonWeier5 2 (x^(2g+1) + x + 1) 0 1` (interpreted):

| genus | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|
| ms | 2 | 4 | 17 | 112 | 966 | 9410 |

That is about ×10 per genus step: genus 11 about 100 s, genus 12 about 20 min. **The residue branch is
impractical past genus about 11.** The residue-free branch never calls `basePt`. This is a cost, not
a correctness defect: the run never answers wrongly. The fix is known debt 19: Bareiss as an
`@[csimp]` fast version of `detQ`, proved equal, with no change to G5-D4.

The other files that import G5 or ADR 0054's run all compile unchanged. They are: `Adr38CTests`,
`Adr38DTests`, `Adr38ETests`, `Adr38FTests`, `Adr38GTests`, `Adr38RevPrec`, `Adr54`, `Adr54Cex`,
`Adr54Dex`, `Adr54E`, `Adr54F`, `Adr54Prin`, `Adr54ResDiv`, `M1OrdRed`, `M1Run`, `Adr52`,
`Adr52Statements`, `Adr56`, `Adr56Quick` and `Adr56Statements`. The kernel tests `G5NonVacK` and
`G5NonVacTor` use `checkK5`/`checkTor5`, which have no genus conjunct. They are left to the gate.

## Mutation table

`python3 scripts/mutate_common.py notes/decisions/0038H-mutants.json --root . --strict-listings`
(draft `Risch/G5/Defs.lean`; tests `Test/Adr38HScope.lean`; H6 and H7 added after review L-3):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (2.5 s, peak 4836 MB)
H1 the genus bound restored (genus <= 4): 3 #guard failures, 0 other errors -> caught
H2 a looser bound (genus <= 5): 2 #guard failures, 0 other errors -> caught
H3 a bound past both test curves (genus <= 20): 1 #guard failures, 0 other errors -> caught
H4 the gcd conjunct dropped: 1 #guard failures, 0 other errors -> caught
H5 genus 0 admitted: 1 #guard failures, 0 other errors -> caught
H6 a non-superelliptic curve admitted (none => true): 1 #guard failures, 0 other errors -> caught
H7 genus 1 excluded (2 <= genus): 1 #guard failures, 0 other errors -> caught
summary: 7 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

## ADR 0054

M1-D1's `superM1` is `inScope5 C && sqfreeQ T`, so `S₁⁰`, `S₁` and `S1b` widen with it. No ADR 0054
statement or proof changed beyond the projections above (`P1`, `P3`, `PrimeB`, `TorB`, `OrdRed*`,
`RunNEMain`). A status line at the top of ADR 0054 records this. Its Appendix A text (M1-D1's
docstring "genus `1 … 4`") is left as signed off. The library docstring now says "genus `≥ 1`".

## Checklist (short form)

- **Rule 9c:** no witnesses or problem data; a scope predicate on the input.
- **Degenerate settings:**
  - genus 0 stays out (`Test/Adr38HScope.lean`, H5);
  - `gcd(n, deg f) ≠ 1` stays out (H4; the run's guard on `y² = x⁴ + 1`);
  - large genus is in (genus 21 guard; H3).
- **No new statements;** the signed-off statements hold as before (both negative controls pass).
- **Path coverage:** both answer kinds and the residue branch (torsion, case (c)) in genus 5 and 6.
  Case (b) (`prinOf = none`) has no fast example in any genus (known debt 15).

**Size:** about 30 changed lines in `Risch/` (the definition and the 16 shape sites), about 120
lines of tests.
