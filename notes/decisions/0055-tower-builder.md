# ADR 0055: the complete Lean tower builder

**Status (2026-11-29): complete.** Signed off 2026-11-25 as draft v5 (merged `8161b77f`); built in stages, every stage merged. TB-S9 (`towerBuilderFQ`, merged `b81c55eb`) completes it.

| stage | content | state |
|---|---|---|
| 1 | the checker, the builder, the interface; TB-S0–S5, S10, S10a, S11, the guard | signed off and merged (`ce79a4ce`, 2026-11-27) |
| 2a | `buildFQ_ne_internal` (TB-S6's `internal` clause); TB-S7, TB-S12a–c, TB-S12 | signed off and merged (`5076e01f`, 2026-11-28) |
| 2b-i | TB-D5 changes (re-basing fallback, witness rule, option (A′)); the specialization before the first witness generator | signed off and merged (`6487ad4d`, 2026-11-28) |
| 2b-ii-a | argument (i), L3, L4, L2's abstract purity; `buildFQ_undefined` (TB-S6's `undefined` clause) | signed off and merged (`719164ef`, 2026-11-29) |
| 2b-ii-a′ | (Sat), L5; TB-S6 (`buildFQ_refused_meaning`) proved; TB-S6 and TB-S8a as theorem checks | signed off and merged (`82d74a67`, record `57feb27d`, 2026-11-29) |
| 2b-ii-b | the after-witness specialization; TB-S8 (`buildFQ_complete`) | signed off and merged (`d01fc6bf`, record `a8c0c227`, 2026-11-29) |
| TB-S9 | the interface instance `towerBuilderFQ` (completing ADR 0055) | signed off and merged (`b81c55eb`, record `70494896`, 2026-11-29); the first gate failed (record `f2cd96a9`, below) |
| amendment S | `opsFQ`'s `logRel`/`logIndep` also try a searched point (from ADR 0051 v3.8) | the lead's decision 2026-11-30; built on `adr55-amendS`, not merged; the statement check's pins and negative control changed; **signed off** (the lead, 2026-11-30); gated after ADR 0051's re-review (the lead: "gate adr55-amendS now") |
| amendment F | `expVecs`' coprime-base fuel from the size (R-1); `opsFQ`'s `logRel`/`logIndep` lazy, with the same answers (R-7) (from ADR 0051 v3.2's re-review) | the lead's decision 2026-11-30; built on `adr55-amendF`; the statement check's pins and negative control changed; **signed off** (the lead, 2026-12-01, after ADR 0051 v3.3's re-review); merged (`fb4695fb`, record `5a2fa49d`, 2026-12-01) |
| amendment S′ | `searchPt` completed by `Nat.find` over ADR 0051's C-S9c after amendment S's fuel-64 search (form (a)); the point layer split to `Point.lean` | the lead's decision 2026-12-01; built on `adr55-amendSp` with C-S9c a `sorry` (its proof is ADR 0051's S2b-P; lands with it); the statement check's pins, a new statement and six perturbations; **signed off** (the lead, 2026-12-01); merges only with S2b-P's proof of C-S9c |

This status line is kept current at each gate (the lead, 2026-11-29).

**Design history.** Draft v5 (2026-11-24) followed the lead's decision on v4's confirmation (TB-S12);
v4, v3, v2 and v1 are below where not superseded. v0.1 (prose,
the measurements R-T1–R-T3, the decisions) was answered by the lead (below); v1 adds the Lean draft
(`~/scratch/adr55/Draft.lean`, Appendix A: definitions, statements with `sorry`), its tests
(Appendix B) and the full pre-sign-off checklist (`--strict-listings`).

Branch `adr55-tower-builder` (`~/scratch/wt-adr55`). Scoping: `~/scratch/tb-scope/SCOPE.md`.
Measurements: `~/scratch/tb-scope/rt/`. Reserved on `main` at `4921932f`.

## Amendment S (2026-11-30): the searched point

**The lead's decision (2026-11-30, on ADR 0051 v3.8 item 5), verbatim:**

> Decision: amend ADR 0055 (Interface.lean's relation/independence
> definition) so the builder also uses the searched point, record it as
> an ADR 0055 amendment (no TB proof depends on the fixed points;
> confirm by rebuilding and re-running ADR 0055's statement check), and
> add the log 2·log(c₀+1)·log(2c₀+2) inputs as guards. Keep the scope
> input-only (reject "the builder's ledger is free"). For S2b-P's
> existence of a good point, check Risch/NumField/Schur.lean's K0-P1
> (Schur: a nonconstant integer polynomial has prime divisors past any
> bound) before proving anything new. Push v3.x; then the re-review
> starts.

**Why** (ADR 0051 v3.3, v3.8 item 5). `FQOps.points` holds two fixed points (`c ↦ 3 + 2i`,
`c ↦ 7 + 5i`). At them:
- `log 2` and `log(c₀+1)` are never certified independent, since `c₀ + 1` is `4` and `8`;
- the relation `2c₀ + 2 = 2·(c₀ + 1)` is missed, since `2, 4, 8` and `2, 8, 16` have extra
  relations, so `relAt`'s candidate fails the exact check.

So the builder gave a non-free ledger in ADR 0051's input-only scope (`log 2·log(c₀+1)·e^{x²}`,
`log 2·log(c₀+1)·log(2c₀+2)·e^{x²}`).

**The change** (`Risch/TB/Interface.lean`, definitions only):
- `zz`, `ptComp`, `ptEnum`: an enumeration of the finitely supported integer points.
- `searchFuel := 64`.
- `searchPt`: the first enumerated point at which `κ` is certified independent of `bs` (`indepAt`)
  or given a relation that passes `relAt`'s exact check. It is untrusted, and every use re-checks it.
- `pointsFor := points ++ searchPt`.
- `opsFQ`'s `logRel` and `logIndep` read `pointsFor` instead of `points`. The fixed points stay
  first, so an answer they gave before is unchanged.

**No TB proof depends on the fixed points.**
- Only `Interface.lean`'s two `opsFQ` fields mention `points` (checked by grep).
- `lake build`: rc 0, 5,319 jobs, every TB module rebuilt with no proof change.
- `Test/Adr55Build1.lean` and `Test/Adr55WitSign.lean`: rc 0, no expectation changed.
- TB-S10a (`logIndepFQ_sound`) takes the certifying point from the list whatever the list is.
- `relAt`'s candidates are still checked exactly by the builder.

**The statement check (trust base: for the lead's sign-off).** `Test/Adr55Statements.lean` pins
every definition of `Interface.lean`, so:
- it gains copies and pins of the six new definitions, and `opsFQ_C` reads `pointsFor`;
- `scripts/test_adr55_statements.py` gains two perturbations: `searchPt` without the relation test,
  and `pointsFor` without the fixed points.
- **Run:** "Adr55Statements negative control passed (2 positive controls; 60 perturbed copies
  rejected by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder
  rejected at complete only; 63 compiles, 3 at a time)", rc 0. Before the two perturbations: 58
  and 61, rc 0.

**The lead's sign-off of the statement check (2026-11-30), verbatim:**

> To the integrator: amendment S's statement check signed off (the six
> new pinned definitions, opsFQ's new text, the two perturbations); gate
> adr55-amendS after the re-review reports. C-S2 offered with S′ and
> C-S9c as its named dependency is the right form. The re-review is
> starting against wt-adr55amS.

The gate (`gate_merge.sh adr55-amendS`) waits until ADR 0051's re-review has reported.

**The lead, after ADR 0051's re-review (2026-11-30), verbatim (the part on amendment S):**

> Signed off: ADR 0055 amendment S's statement check; gate
> adr55-amendS now.

The same message asks for two further ADR 0055 amendments, to be recorded separately with ADR 0051
v3.3: R-1 (bound `cbase`'s fuel in `expVecs`) and R-7 (make `pointsFor` lazy, with the same answers).

**What it does not do.** The search has fuel (64 points), so it is sound but not complete. ADR 0051
guards an input (`gE`) whose arguments are `1` at both fixed points and at every point the search
tries. Completeness needs `Nat.find` over ADR 0051's C-S9c (S2b-P). That is a further amendment
(S′), made once C-S9c is proved, because a `sorry` cannot merge.

**Answers changed (rule 14).** No test's expected answer changed. No corpus was re-run for this
amendment. Answers can change only where the fixed points failed: from `notFree` to `ranGen` or
`ranAbs`, never between `integral` and `notElementary`.


## Amendment F (2026-11-30): `expVecs`' fuel from the size; the search lazy

**The lead's decision (2026-11-30, on ADR 0051 v3.2's re-review), verbatim (the parts on ADR 0055):**

> For ADR 0051 v3.3: R-1 an ADR 0055 amendment bounding
> cbase's fuel in expVecs by Nat.log 2 (Π ns) + 1 (trust base: expVecs
> is pinned), with log 2·log 6¹⁴⁰·e^{x²} and log 2·log 2¹⁴⁰·e^{x²} as
> guards, lgF as C-S9d's guard, a perturbation in ADR 0055's statement
> check, and known-debt until it lands; also sweep Risch/TB and the S2b
> draft for other fuels bounded by a count where the work grows with
> size, and report them together. […] R-7 make pointsFor lazy (same
> answers).

**R-1, why** (ADR 0051 v3.2 re-review, R-1). `expVecs` built its coprime base with
`cbase (8·n² + 8)`, `n` the number of numerators and denominators: a count. Each `refineStep` peels one
common factor, so `[2, 6ᵏ]` needs about `k` steps, and past 136 steps (two rationals) `cop` failed and
`expVecs` was `none`. Then `indepAt` was false and `relAt` `none` **at every point** (the entries are
constants), so `log 2·log 6¹⁴⁰·e^{x²}` got an uncertified ledger (S2b refused it `notFree` with every
proposer), and `log 2·log 2¹⁴⁰·e^{x²}` missed its relation. `integrateC` gave a false `notFree` on
both. No point search can help.

**R-1, the change** (`Risch/TB/Interface.lean`, `expVecs`): `cbase (Nat.log 2 ns.prod + 1) ns`.
Each successful `refineStep` replaces `a, b` by `g, a/g, b/g` with `g ≥ 2` (ones dropped), dividing
the list's product by `g`; the product stays `≥ 1`, so at most `log₂ (Π ns)` steps succeed, and the
next call finds no pair and returns the (pairwise coprime) list. Where the old fuel sufficed, both
reach the same fixed point (the refinement is deterministic), so answers change only where the old
`expVecs` was `none`. `multB`'s fuel (`Nat.log 2 n + 1`) was already size-bound; TB-S10a's proof
does not depend on the fuel (`expVecs_spec` reads the checks `ok` and `cop`).

**R-7, the change** (`opsFQ`): `logRel` tries the fixed points, and only if they give nothing the
searched point (`Option.orElse`); `logIndep` is `points.any … || (searchPt …).any …` (`||`
short-circuits). Amendment S's `pointsFor` stays as the specification:
`logRel_eq_pointsFor` and `logIndep_eq_pointsFor` (proved) say the lazy fields give `pointsFor`'s
answers. TB-S10a's proof rewrites by the second (one line); its statement is unchanged.

**Guards** (`Test/Adr55Build1.lean`): `expVecs [2, 6¹⁴⁰]` and `expVecs [2, 2¹⁴⁰]` are `some`; the
count-bound fuel does not reach a coprime base of `[2, 6¹⁴⁰]` and the size bound does;
`log 2·log 6¹⁴⁰·e^{x²}` has two log entries, certified free (`ledgerFreeB`); `log 2·log 2¹⁴⁰·e^{x²}`
is re-based to one entry. ADR 0051's draft adds them through `integrateE` and `lgF` as C-S9d's guard.

**Checks** (worktree `~/scratch/wt-adr55amF`, under the 16 GB scope):
- `lake build`: "Build completed successfully (5319 jobs)", rc 0;
- `Test/Adr55Build1.lean` and `Test/Adr55WitSign.lean`: rc 0, 0 errors (no expectation changed; the
  new guards pass);
- **the statement check (trust base: for the lead's sign-off).** `expVecs_C` and `opsFQ_C` take the
  new text; two perturbations are added: `expVecs`' fuel a count again (R-1), and the lazy `logIndep`
  without the searched point (R-7). Run: "Adr55Statements negative control passed (2 positive
  controls; 62 perturbed copies rejected by Lean; 10 perturbed texts rejected by the text check; the
  refuse-everything builder rejected at complete only; 65 compiles, 3 at a time)", rc 0 (before: 60
  and 63).

**The sweep** (the lead: fuels bounded by a count where the work grows with size), `Risch/TB` and
ADR 0051's draft:

| fuel | bound | the work it bounds | verdict |
|---|---|---|---|
| `cbase` in `expVecs` | was `8·n² + 8` (count) | refinement steps, up to `log₂ Π` (size) | **R-1: fixed by this amendment** |
| `searchFuel` (amendment S) | 64 (constant) | points until one decides `κ` (no bound from the input) | **known**: ADR 0051's `gE`, `gF`; amendment S′ replaces it by `Nat.find` over ADR 0051's C-S9c |
| `fuelOf e₀ = 2·nEL e₀ + 1` (`loopA`) | count | passes: one plus one restart per charged pair, at most `2·nEL e₀` (`charged_le`) | count-bound work; sufficient, proved (TB-S12 `fuelOf_sufficient`) |
| `multB` | `Nat.log 2 n + 1` | divisions of `n` by `f ≥ 2` | size-bound |
| `npowBGo` (`npowB`) | `Nat.log 2 n + 1` | binary digits of `n` | size-bound (`npowBGo_eq`) |
| `Builder.lean`'s rescaling search `(List.range q).find?` | `q`, a denominator | residues mod `q` | exhaustive, size-bound |
| ADR 0051's `natRootExact` | `Nat.log 2 a + 2` | binary search on `[0, a]` | size-bound |
| ADR 0051's `ptFuel F` | `F` | the guards' search only (the headline's `ptDyn` is `Nat.find`) | test instance, not a headline component |

Outside the sweep's scope but beneath `Risch/TB`: `Risch/FF/Poly.lean`'s `SP.gcd`/`divExact` use the
constant `SP.fuel = 4096`, a count-free constant where the work grows with degree. An exhausted run
returns `none` or `1`, which the field's checks read as "no simplification" (ADR 0047: "Nothing
about them is proved or needed"), so it costs canonical forms, not answers. Reported, not changed.

**Known debt** until this lands: `notes/known-debt.md` entry "`expVecs`' coprime-base fuel is a
count" (R-1).

Rule 14: no `integral`/`notElementary` flip; every change is from a refusal.

**The lead's sign-off (2026-12-01), verbatim (the part on amendment F):**

> Signed off: ADR 0055 amendment F (expVecs' fuel Nat.log 2 (Π ns) + 1;
> the lazy logRel/logIndep with their answers-unchanged lemmas; the
> statement check's perturbations). Gate adr55-amendF.

The re-review that preceded it is `notes/reviews/2026-12-01-adr51v4.md` (ADR 0051's branch): it
found amendment F sound (§1 there: the fuel argument, a 300-list sweep, the from-source rebuild).

## Amendment S′ (2026-12-01): the search completed by `Nat.find` over C-S9c, after amendment S's

**The lead's decision (2026-12-01, on ADR 0051 v3.3's re-review), verbatim (the parts on ADR 0055):**

> Signed off: ADR 0055 amendment F (expVecs' fuel Nat.log 2 (Π ns) + 1;
> the lazy logRel/logIndep with their answers-unchanged lemmas; the
> statement check's perturbations). Gate adr55-amendF. […] Then amendment
> S′ as an ADR 0055 amendment in form (a): amendment S's fuel-64
> whole-list search first, then Nat.find over C-S9c (per entry), with
> log 2·log(c₀+1)·log 5·x through integrateC as a conservativity guard
> and a statement-check perturbation dropping the first stage. […] V-3:
> record in known debt that integrateC refuses
> log 2·log(c₀+1)·log 3·e^{x²} (only S2b's ptDyn answers it), with fix
> (b), a per-entry logIndep in the builder, as the possible remedy.

**Why.** Amendment S's search has fuel (64 points), so it is sound but not complete. ADR 0051's `gE`
and `gF` have arguments that are `1` or `2` at both fixed points and at every point the search tries,
so the builder left their ledgers uncertified (`integrateC`: `notFree`). Completing it by `Nat.find`
over ADR 0051's C-S9c alone (S′ as ADR 0051 v3.10 designed it) loses some of amendment S's
certifications (the v3.3 re-review, V-1, simulated): the per-entry `Nat.find` can stop at a point
where the builder's whole-list `indepAt` fails. On `log 2·log(c₀+1)·log 5·x`, `integrateC` would
change from `gen integral` to `notFree` (and on two more inputs). Form (a) keeps amendment S's
search first, so its answers stay.

**The change** (branch `adr55-amendSp`, worktree `~/scratch/wt-adr55amSp`, commits `2fa12867`, `f2a91a4d`,
`7444a1df`, from amendment F):
- **The point layer moves** from `Risch/TB/Interface.lean` to a new module `Risch/TB/Point.lean`,
  verbatim: `FQRep`, `rep?`, `evalSP`/`evalTs`, `evalAt`, `points`, `refineStep`, `cbase`, `multB`,
  `expVecs`, `indepAt`, `relAt`, `zz`, `ptComp`, `ptEnum`, `searchFuel`. Names are unchanged
  (`Risch.TB.FQOps.*`). Two definitions are added there, from ADR 0051 v3.3 (R-2): `outSpanAt`
  (`κ`'s exponent vector outside the `ℚ`-span of `bs`'s at a point; says nothing about `bs` itself)
  and `decEntry` (`outSpanAt || (relAt …).isSome`, the per-entry stop condition).
- **C-S9c** is stated in a new module `Risch/TB/PointExists.lean`, below `Interface.lean`:
  `exists_decPt (rep) (bs) (κ) (h : ∀ b ∈ bs ++ [κ], b ≠ 0 ∧ (rep? rep b).isSome) : ∃ n, decEntry rep
  (ptEnum n) bs κ = true`. **Its proof is a `sorry`**: it is ADR 0051's stage S2b-P (P4–P6, Schur).
  **This amendment lands on `main` only with that proof** (no `sorry` on `main`); until then the
  branch is the design, built and tested.
- **`searchPt`** (form (a)): amendment S's fuel-64 whole-list search first; if it finds nothing,
  and C-S9c's hypotheses hold (decided), `ptEnum (Nat.find (exists_decPt rep bs κ h))`; otherwise
  `none`. `opsFQ`, `pointsFor` and TB-S10a are unchanged (the builder re-checks every point with
  `indepAt`/`relAt`, so soundness does not depend on the search).
- **Executable.** `Nat.find` is computable; `#guard`s evaluate through it (a proof is erased at run
  time). Checked: a `#guard` through `Nat.find` over a `sorry`'d existence passes when true and fails
  when false (`~/scratch/adr51/spprime/T.lean`).

**Guards** (`Test/Adr55Build1.lean`, the amendment S′ block, and `Test/Adr55Point.lean`):
- **conservativity (checklist item 11; the lead's guard):** `integrateC` on `log 2·log(c₀+1)·log 5·x`
  is `gen integral`, on `…·log 7·x` `gen integral`, on `…·log 5·e^{x²}` `toS2b`; each ledger has three
  log entries, certified free (amendment S's point `c₀ = 2`);
- **the fuel-64 gap closed:** amendment S's 64 points take `−4 ≤ c₀ ≤ 3`; `gE` and `gF` go to S2b
  (`toS2b`, was `notFree`) with two log entries certified free (`gF` re-based: `2f = 2·f` found); the
  first stage finds nothing for `log fE` against `[2]`, and the second stage's point is `c₀ = −5`;
- **the per-entry stop condition** (in its own file, `Test/Adr55Point.lean`, which imports only
  `Risch/TB/Point.lean`: a `decEntry` that never decides a dependent entry makes the builder's
  `Nat.find` diverge, and a diverging file reports nothing): after the dependent prefix `[2, 4]`, `3`
  is decided at `ptEnum 0` where the whole-list `indepAt` fails; a dependent entry (`4` against
  `[2]`) is never `outSpanAt` at 200 points and is decided by `relAt`; `3` against `[2]` is
  `outSpanAt`;
- **degenerate settings:** a zero entry (in `bs` or as `κ`) and a representative that never checks
  (`repZ`) give `none` (C-S9c's hypothesis fails, `Nat.find` is not reached); the honest control `2`
  against `[]` gives a point;
- **known debt (V-3):** `log 2·log(c₀+1)·log 3·e^{x²}` is still `notFree` (below).

**Answers changed** (rule 14: none between `integral` and `notElementary`; each from a refusal):

| input | before (amendment F) | after (S′) |
|---|---|---|
| `gE = log 2·log fE·e^{x²}` (`integrateC`) | `notFree` | `toS2b` |
| `gF = log 2·log fT·log(2fT)·e^{x²}` (`integrateC`) | `notFree` | `toS2b` |
| the same through ADR 0051's S2b (`ptNone`) | `refused notFree` | gen `notElementary` |

**Checks** (worktree `~/scratch/wt-adr55amSp`, under the 16 GB scope):
- `lake build Risch`: "Build completed successfully (5321 jobs)", rc 0;
- `python3 scripts/check_imports.py`: "Import check passed (1317 files under Risch/, all imported)";
- `Test/Adr55Build1.lean` (40.0 s), `Test/Adr55Point.lean` (2.2 s, new), `Test/Adr55WitSign.lean`
  (87.1 s): rc 0, 0 errors; the 9 other
  test files that use the builder (`Adr26Statements`, `Adr37`, `Adr37Path`, `Adr37Statements`, `Adr49`,
  `Adr49Statements`, `ConstChecks`, `IntervalChecks`, `Kernel/Adr49K1`): rc 0, 0 errors each;
- **the statement check (trust base: for the lead's sign-off).** `Point.lean` is added to the pinned
  files; `outSpanAt_C` and `decEntry_C` are pinned; `searchPt_C` takes the new text; `exists_decPt`
  is pinned as a new statement (`#same_type`, `#same_binders`, frozen text). Six perturbations are
  added: `searchPt` without its first stage (the lead's), without its second stage, `decEntry` without
  `relAt`, `decEntry` with the whole-list `indepAt`, `outSpanAt` without the span test, and
  `exists_decPt` without the representative check. Run: "Adr55Statements negative control passed (2
  positive controls; 68 perturbed copies rejected by Lean; 10 perturbed texts rejected by the text
  check; the refuse-everything builder rejected at complete only; 71 compiles, 3 at a time)", rc 0
  (before: 62 and 65).
- **Library mutants** (ADR 0051's M41–M43 moved here with the definitions, and the lead's "first
  stage dropped" as a behaviour test, not only a pin): each applied to the library in a detached
  worktree at `2fa12867`, rebuilt, then ADR 0051's v3.4 draft with its tests,
  `Test/Adr55Build1.lean` and `Test/Adr55Point.lean` compiled (`~/scratch/adr51/spprime/libmut3.py`;
  each compile under the 16 GB scope with a 600 s limit):

  ```
  M41L outSpanAt: the span test dropped: draft: 9 #guard failures, 1 other errors, rc=1; Build1: 3 #guard failures, 0 other errors, rc=1; Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  M42L decEntry: relAt ignored: draft: 0 #guard failures, 0 other errors, rc=124 (TIMEOUT); Build1: 0 #guard failures, 0 other errors, rc=124 (TIMEOUT); Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  M43L decEntry: the whole-list indepAt: draft: 3 #guard failures, 0 other errors, rc=1; Build1: 1 #guard failures, 0 other errors, rc=1; Point: 1 #guard failures, 0 other errors, rc=1 -> caught
  S1L searchPt: the first stage dropped (S′ as first designed; V-1): draft: 1 #guard failures, 0 other errors, rc=1; Build1: 3 #guard failures, 0 other errors, rc=1; Point: 0 #guard failures, 0 other errors, rc=0 -> caught
  restored clean
  (exit 0)
  ```

**Known debt (V-3).** `log 2·log(c₀+1)·log 3·e^{x²}`: amendment S's 64 points take `c₀ ∈ {−4, …,
3}`, where `[2, c₀+1, 3]` is dependent or has a zero or unit value; the second stage stops at
`c₀ = 0`, where `3` is outside the span of `[2, 1]` but the whole-list `indepAt` fails (`1`'s vector is
`0`). So the ledger stays uncertified and `integrateC` answers `notFree`. Only ADR 0051's `ptDyn`
(per entry) answers it. Recorded as `notes/known-debt.md` entry 33 (`bd33df0c`, merged documentation-only to main); the possible
remedy is the re-review's fix (b), a per-entry `logIndep` in the builder, which needs TB-S10a
re-proved from the builder's invariant that `bs` is already independent.

**Estimate.** ADR 0051 v3.10 put S′ at 120–260 lines. Built (`git diff --stat` from amendment F: 364
insertions, 127 deletions): `Point.lean` 160 lines (106 moved from `Interface.lean`, 54 new: the
header, `outSpanAt`, `decEntry`), `PointExists.lean` 27, `Interface.lean` +13 besides the move
(`searchPt`'s second stage and docstring, the import), guards +93 (`Adr55Build1` +62, `Adr55Point`
31), pins +42, perturbations +35. Moved lines aside, about 265: at the top of the estimate. The proof of C-S9c is S2b-P's (ADR 0051), not counted here.

**Status:** built on `adr55-amendSp` with C-S9c a `sorry`; the trust-base change (the pins, the new
statement, the six perturbations) is for the lead's sign-off. It is gated with S2b-P's proof.

**The lead's sign-off (2026-12-01), verbatim (the part on amendment S′):**

> […] and ADR 0055 amendment S′'s trust-base changes (form
> (a); the statement check with 68 perturbations including the
> first-stage drop; exists_decPt pinned; Test/Adr55Point.lean). S′
> merges only together with S2b-P's proof of C-S9c.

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

## The lead's decisions on the completeness spike (2026-11-23), verbatim

"Decisions on the completeness spike: (1) unbounded symbols (tooMany removed), revising FQ(k+3);
(2) log arguments split into a squarefree coprime base, with the certificate annotation; (3)
restarts refused with a reason only if its meaning (outside the class) is proved; otherwise an
honest out-of-scope refusal; settle CE4 in the review; (4) TB-S8′: ValidC ∧ InTransClass ∧ (SF ∨
independence hypothesis) ⇒ built. Fix the side finding: symbols chosen to avoid every known
relation (log constants over a coprime multiplicative base of their arguments, logs of distinct
primes being provably ℚ-independent; exp constants over a ℚ-basis of exponents), so the
independence hypothesis is never refuted by a known relation; state and prove that, with CE1b as
a control. Measure how many of the 1,551 built entries are SF (unconditional) versus conditional.
Write v2 of ADR 0055 with the full checklist; re-estimate; stop for my review brief."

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

## Stage 1 build (2026-11-25, in progress on branch `adr55-build1`)

### The lead's instruction (2026-11-25), verbatim

> Carry on with stage 1 without waiting for me: TB-S1, TB-S2/TB-S2a,
> then CertInA (TB-S7), TB-S10a, TB-S10, TB-S11, buildC_checked,
> integrateC_sound, integrateC_viaP, absorbed_nonvacuous, and the
> undefined/internal clauses of buildFQ_refused_meaning. Pin stage 2's
> statements as stated propositions in the statement check, and record
> in the ADR that TowerBuilderFQ's completeness field is instantiated
> only at stage 2. Stop only on a stop trigger (including 14,625
> lines), or before the gate for the trust-base sign-off.

### Where it stands

`Risch/TB/` (imported from `Risch.lean`; `lake build Risch` passes; no `sorry`): 4,669 lines against
stage 1's trigger of 14,625. The signed-off definitions are moved verbatim (`Check`, `Builder`,
`Interface`, `Guard`). Proved, each statement character-for-character the signed-off draft's
(`0055-draft/signed/Draft.lean`), each depending only on `propext`, `Classical.choice`, `Quot.sound`:

| statement | name | module |
|---|---|---|
| TB-S0a, TB-S0b | `FQL.liftFn_hom`, `LvlK.mapF_hom` | `Check` |
| TB-S1 | `repOfC_sound` | `Sound1` (walk: `Walk`) |
| TB-S2a | `walk_specialize` | `Spec2` (ADR 0026's `LocalSpec.extend` along the walk) |
| TB-S2 | `repOfC_specialize` | `Spec2b` (`mapF` commutes with the derivations; K10 over `T₀`) |
| TB-S3 | `integrateC_sound` | `Sound3` |
| TB-S4, TB-S5 | `integrateC_viaP`, `buildC_checked` | `Run1` |
| TB-S11 | `ledgerFree_values` | `Ledger` |
| guard | `cS_div`, `cS_real`, `exists_realK`, `x_in_class`, `builder_builds_x` | `Guard` (proved in the draft) |

**`TowerBuilderFQ`'s completeness field is instantiated only at stage 2.** The interface instance
`towerBuilderFQ` needs `buildFQ_complete` (TB-S8) and the full `buildFQ_refused_meaning` (TB-S6,
whose `rootOverLog` clause is L5): stage 2's. Stage 1 lands the structure `TowerBuilderFQ` and the
proved control `builder_builds_x`, not an instance. Stage 2's statements (TB-S8, TB-S8a, TB-S12a–c,
TB-S12, TB-S6) are pinned in the statement check as stated propositions (not yet written: below).

### Stopped for decisions (2026-11-25)

1. **TB-S7 (`absorbed_nonvacuous`) is false as signed off.** It quantifies over every certificate the
   checker accepts with a descent, but `repOfC` checks the ledger only with `ledgerOK` (indices,
   `c ≠ 0`, `b ≠ 0`, length): an entry the walk never uses may mention a symbol. Probe
   (`0055-draft/build1/Probe.lean`, output `Probe.out`): `e₀ = exp(0)` (`Defined` at once), visits
   `(0, plain)`, `(1, rwE [] [])`, ledger `[logK 0 1 σ₀]`, descent `(0, base, 1)`: **accepted**
   (and the `exp x` variant with a generator). `LedgerDefined` then needs `σ₀ = ι b₀`, false (argued:
   `toFrac σ₀` is the variable `X 1`; `ι`'s image lies in fractions of polynomials in `X 0`). Options:
   the checker checks that the ledger's data lift from `K₀` (a TB-D4 change), or TB-S7 is restated
   for the builder's certificates.
2. **TB-S10a (`logIndepFQ_sound`) needs a multiplicatively independent base.** `indepAt`'s exponent
   vectors are taken over `cbase`'s output, which is pairwise coprime only when refinement finishes
   within its fuel (`8n²+8`); it can run out (2^1000 and 2^999 take about 1000 steps against 136) and
   then returns a non-coprime list. In that example the reconstruction check then fails (safe), but no
   proof is known that it always does. Options: a pairwise-coprimality check in `expVecs` (a TB-D8
   change), or such a proof. TB-S10's log half rests on TB-S10a.
3. **TB-S6's `undefined` and `internal` clauses are larger than stage 1 assumed.** `internal` never
   includes `checker: …` (the builder's certificate failing its own re-check) and the builder's
   `solveZ`/`spanQS` completeness (`genE: ledger`, `split: still not in span`, …): the re-check passing
   is stage 2's L7. `undefined ↦ ¬ ValidC` needs TB-S2a's specialization on the builder's partial walk
   at real values, i.e. `CertInA`/`LedgerDefined` for the builder's certificates: TB-S7's corrected
   form (item 1).

The statement check (`Test/Adr55Statements.lean`, its negative-control script, their `ci.yml` and
`fullsuite.sh` registration; trust base) waits for these decisions, so it is written once.

### The lead's decisions on the stop (2026-11-25), verbatim

> Decisions (ADR 0055 amendment, stage 1): (1) TB-D4: ledgerOK also
> requires every ledger entry's data to be symbol-free (in ι(K₀)), so
> TB-S7 holds for every checked certificate; the exp(0) / [logK 0 1 σ₀]
> probe and its exp x variant as permanent negative controls. (2) TB-D8:
> expVecs checks the base's pairwise coprimality itself, so TB-S10a's
> soundness doesn't rest on cbase's fuel; 2¹⁰⁰⁰ / 2⁹⁹⁹ as a guard.
> (3) TB-S6's internal and undefined clauses move to stage 2, pinned as
> stated propositions. Record all three in the ADR with the reasons.
> Draft the amended texts, prove TB-S7 and TB-S10a on them, then stop
> for a short confirmation of (1) and (2) before writing the statement
> check.

### Amendment (stage 1): status of the three decisions

**(3) TB-S6's `internal` and `undefined` clauses move to stage 2.** Reasons as recorded above:
`internal` never includes the builder's certificate passing its own re-check (L7) and its
`solveZ`/`spanQS` completeness; `undefined ↦ ¬ ValidC` needs `CertInA`/`LedgerDefined` for the builder's
certificates at real values. Both are pinned in the statement check as stated propositions.

**(2) TB-D8: `expVecs` checks the base itself** (drafted on the branch): after the reconstruction
check, `cop := ps.all (· > 1) && decide (ps.Pairwise Nat.Coprime)`; `none` unless both hold. Guard
(`0055-draft/build1/Guard2.lean`): `cbase 136 [2^1000, 1, 2^999, 1]` has 2 elements, not pairwise
coprime; `expVecs [2^1000, 2^999]` is `none`; `expVecs [2, 3, 12]` is `some`. TB-S10a's proof is not yet
written (plan: evaluation at the point by cross-multiplication in `ℤ[c]`, valuations over the coprime
base, `spanQS_spec` for the vectors' independence).

**(1) TB-D4 as worded is not drafted: it would change answers (stop trigger 2), and it does not make
TB-S7 true.**
- *Answers.* The builder's ledger data are not always symbol-free: nested constants give data that
  are symbols. Probe (`0055-draft/build1/LedgerProbe.lean`, the builder through `buildFQ` with the
  test representative): `exp(exp(1/2))`, `exp(exp(1/2))·x`, `exp(log 2 · log 3)`, `log(log 2)·x`,
  `exp(x)·exp(exp(1/2))`, and four cancelling variants are built (`gen`, no descent) with a symbol
  among the ledger's data; under the worded `ledgerOK` the checker rejects these certificates, so the
  builder's re-check fails and each answer becomes `internal`. In every probed case the symbol data
  come without a descent; with a descent the data were symbol-free (`exp(x + exp(1/2))`,
  `x^n·log(2x^n)`).
- *TB-S7 still fails.* `LedgerDefined` also needs each log entry's `b` in `P` at the reading. An unused
  symbol-free entry `logK 0 1 (−1)` with `exp(0)` and descent `(0, base, 1)` is **accepted** by the
  checker (`Probe.lean`, `report₂`); `−1 ∉ P` in `cS r` (its log would be `iπ`, not in the domain).
  Symbol-freeness does not exclude it.
- *Proposed instead, for the lead:* scope the new check to certificates **with a descent** (only
  TB-S7 and TB-S2 read the ledger with a descent), and make it **witness-based** (rule 9c): the
  descent carries the ledger over `K₀` (`DescentC.ledger₀`, which the builder already keeps as its
  `K₀` mirror `L0`) and the checker requires `c.ledger = ledger₀.map ι`. For the `b ∈ P` clause, either
  require every log entry to be used by a visit (so that `b` is a product of values in `P`), or
  restate TB-S7's `LedgerDefined` for the entries the walk uses (TB-D7, `LedgerDefined`). Which of these
  is the lead's decision.

### The lead's revised decision (1) (2026-11-25), verbatim

> Decision (1), revised per your proposal: the ledger check applies only
> to certificates with a descent; the descent carries the ledger's
> preimages over K₀, and the checker requires the ledger to equal their
> image under ι (rule 9c). For b ∈ P: first verify, on the 200-entry
> sample and the generated families, that the builder never emits an
> unused log entry; if so, the checker requires every log entry to be
> used by some visit; if not, restate LedgerDefined (TB-D7) for the
> entries the walk uses instead. Keep the exp(0) / logK 0 1 (−1) probe
> and the symbol-carrying variants as permanent negative controls, and
> the eight nested-constant gen inputs as guards that they still build
> gen. Then prove TB-S7 and TB-S10a, and stop for the short
> confirmation of (1) and (2).

### Status (2026-11-25, branch `adr55-build1`)

**Drafted and proved.**
- (1), the symbol part: `DescentC.ledger₀` (the ledger's preimages over `K₀`, a witness); in the
  descent branch `repOfC` requires `c.ledger = ledger₀.map (LedgerE.map ι)`; the builder's `BSt.cert`
  supplies its `K₀` mirror `L0` (and keeps the descent only when the mirror maps onto the ledger).
  The symbol-carrying probes (`exp(0)` and `exp x` with `[logK 0 1 σ₀]`) are now **rejected**
  ("descent: the ledger is not over K₀").
- (2): `expVecs` checks pairwise coprimality; **TB-S10a (`logIndepFQ_sound`) proved** on it
  (`Risch/TB/Indep.lean`, statement verbatim, axioms `propext`, `Classical.choice`, `Quot.sound`).

**Measured on the amended code** (`build1/runs/`: the 200-entry sample at 900 s, and the review's two
generated families, 1,593 entries, through the branch's `Risch/TB`):

| | sample (163 built, 145 `abs`) | families (1,558 built, 307 `abs`) |
|---|---|---|
| answers changed vs v5 / the review's run | none (`S-E-3.1.4-694` builds `gen` at 900 s, as v5's own 900 s re-run) | none (all 1,593 identical) |
| a log entry no visit uses | 0 | 0 |
| ledger data with a symbol, with a descent | 0 | 0 |
| a shift neither in `K₀` nor a `K₀`-multiple of one symbol | 0 | 0 |
| a log entry no `rwL` uses **alone with coefficient ±1** | 132 (all `abs`) | 46 (all `abs`) |

**Not drafted: the `b ∈ P` part, for the lead.** The builder never emits an unused log entry, so the
decision's first branch applies, but "used by some visit" does not give `b ∈ P`:
- the builder's log relations are found modulo `±1` (`κ^{2N} = (Π bᵢ^{mᵢ})²`), so its rewrites use log
  entries with **even** coefficients, e.g. `rwL N=2 k=[] m=[2]` (review family G entries 42, 72, 138,
  `build1/runs/ShowG.lean`); such a visit fixes only `b²`, and the checker accepts it for `b = −2`
  and `log 2` as well, with `−2 ∉ P`;
- a visit using several log entries fixes only their product.

So TB-S7 is not yet provable, and neither variant of the decision closes it as stated. What the
walk's algebra (TB-S2a) actually needs: `E(a) = b` exactly for an entry used with an odd
coefficient, `E(2a) = b²` for one used only with even coefficients. Options: (a) restate the log
entries' meaning by squares throughout (TB-D7: `LedgerDefined` with `(κ b)² ∈ P`, `LedgerValues` with
`2c·s = Lg(b²)`, `LedgerConsistent` likewise) and have the checker require even log coefficients
(which changes the builder's introduction visit, `m = eᵢ`, to `N`·2, `m = 2eᵢ`: a TB-D5 change, to be
re-measured); (b) keep exact meanings and have the checker require, per log entry, a visit using it
alone with an odd coefficient (fails on 132 + 46 builder certificates today: the builder would have
to emit such a visit). A further gap of the same kind, **shifts**: a `genL` shift is not checked; the
probe `log x + (−log x)` with shift `1/σ₀` and a descent is accepted (`Probe.lean`, `report₃`), and
`CertInA` needs the shifts in the symbols' subring. Every builder shift is in `K₀` or a `K₀`-multiple
of one symbol (table), so a witness check of that shape (the descent carrying each shift's
coefficients) changes no answer.

### The lead's decisions on `b ∈ P` and the shifts (2026-11-26), verbatim

> Decisions: b ∈ P via option (a): log entries mean b² throughout
> (LedgerDefined, LedgerValues, LedgerConsistent restated, TB-D7), the
> checker requires even log coefficients, and the builder's introducing
> visit becomes m = 2eᵢ with 2N (TB-D5). The shift check signed off: a
> witness check that each genL shift lies in K₀ or is a K₀-multiple of
> one symbol; the log x + (−log x) with shift 1/σ₀ probe as a permanent
> negative control. Re-measure on the 200-entry sample and both
> families before proving anything: if any answer changes, stop.
> Otherwise prove TB-S7, make the probes and the eight nested-constant
> gen inputs as guards permanent tests, and stop for the short
> confirmation of (1) and (2) with these changes included.

### Re-measurement of option (a): answers change (stopped, 2026-11-26)

Drafted as decided (`build1/optionA.patch`: TB-D7 by squares, `evenLog` in the checker's witness test
for `genE`/`rwE`/`rwL`, the introducing visit doubled, the descent's shift witnesses and `shiftsOK`).
The re-measurement was stopped at the first changes: the sample's first four built entries
(`S-E-3.1.4-95`, `-66`, `S-E-3.5-158`, `S-E-3.1.4-422`) went from `abs n=2 L=1` to `gen n=2 L=1`, and
the families' `G 10` from `abs n=1 L=1` to `internal` (and `G 42`, `72`, `138`, `168`, `870`:
`internal`, `build1/runs/DiagOptionA.lean`). Cause: the builder reads log entries with **odd**
coefficients in its **exp** visits as well, e.g. `genE d=1 c=[] m=[1]` on a log entry (`G 42`), for
exp arguments whose constant is a log constant (`exp(½·log 2 + …)`): the evenness check rejects the
builder's own walk ("witness length": `internal`), or pass 2 fails and pass 1's certificate (no
descent) is used (`gen`). Doubling the introducing `rwL` does not reach these. Under the squares
meaning an odd use in an exp visit reads `E(a)` with `E(2a) = b²`, i.e. `±b`: the sign is not fixed by
the entry. The branch is left at the last building commit; the patch is kept for the decision.

### The lead's decision on `b ∈ P` (2026-11-26, second), verbatim

> Decision: keep the exact meaning (E(a) = b) and the shift witness
> check. Measure first, on the 200-entry sample and both families: does
> every descent certificate have, for each log entry, some visit (rwL,
> rwE or genE) using it alone among log entries with an odd
> coefficient? If every one does and no answer changes, make that the
> checker requirement and prove TB-S7 (bⁿ ∈ P, n odd, b real ⇒ b > 0
> in cS); otherwise stop and report how many certificates lack one and
> their shapes. Either way, keep the shift witness check (it changes no
> answers). Then the permanent tests and the short confirmation, as
> before.

### Measurement (2026-11-26): 3 descent certificates lack one; stopped

On the code with the shift witness check (`DescentC.shifts₀`, `shiftsOK`, the builder's witnesses
through `back`; committed) and without the even-coefficient check (`build1/runs/`):

| | sample (164 built, 146 `abs`) | families (1,558 built, 307 `abs`) |
|---|---|---|
| answers changed (built answers vs v5 / the review) | none | none (all 1,593 identical) |
| timeout differences vs v5 | `S-A-1.2.3.4-337` (v5 timeout, now `abs n=3 L=1`), `S-E-3.1.4-694` (as v5's 900 s re-run) | — |
| shifts without a witness | 0 | 0 |
| descent certificates with a log entry no visit uses alone with an odd coefficient | **3** | 0 |

The three (`p_tbdraft_odd3.jsonl`, shapes printed by the runner): `S-A-1.2.3.4-337`
(`(f*x)^m*(d + e*x^n)/(a + b*x^n + c*x^(2*n))^3`), `S-A-1.1.3.6-50`
(`(e*x)^m*(a + b*x^n)^4*(A + B*x^n)/(c + d*x^n)`), `S-A-1.1.3.4-1442`
(`(e*x)^m/((a + b*x^n)^2*(c + d*x^n))`). Same shape in each: a power `(c·x)^m = exp(m·log(c·x))` of a
parameter `c` times `x`; the ledger's one log entry is `log c`, used only by `rwL N=2 k=[2, 0] m=[2]`
(the builder's relation `(c·x)² = c²·x²`, found modulo `±1`), and with coefficient 0 elsewhere. The
certificate fixes `b² = c²` only; the sign of the parameter `c` is not fixed by it.

### The lead's decision on the flag (2026-11-26, third), verbatim

> Decision: a per-entry flag on log entries. Exact entries mean log b and must have a visit (rwL,
> rwE or genE) using them alone among log entries with an odd coefficient; absolute entries mean
> log |b| (½ log b²) and the checker requires every use of them to have an even coefficient. The
> builder sets the flag from its own visits (exact if it has an odd lone use, else absolute).
> Restate LedgerDefined, LedgerValues and LedgerConsistent per flag (TB-D7). Measure first on the
> 200-entry sample and both families: if any answer changes, stop. Otherwise prove TB-S7 (exact:
> b ∈ P by the odd-n argument; absolute: b² ∈ P for real b ≠ 0), add the three S-A certificates as
> guards that they now get absolute entries, make the probes and the eight nested-constant gen
> guards permanent, and stop for the short confirmation (now also covering the flag).

### The flag: drafted, measured, proved (2026-11-26, commit `2cd73f79`)

- **TB-D2/TB-D4.** `LedgerE.logK i c b ab` (`ab`: absolute). `absOK`/`absEven`: a coefficient on an
  absolute entry is even, checked in every rwL/rwE/genE visit's length check (`lenOK`). `oddLone`/
  `exactOK`: every exact entry has a visit (rwL, rwE or genE) giving it an odd coefficient and every
  other log entry coefficient 0; `repOfC` checks it after `ledgerOK` ("an exact log entry has no odd
  lone use").
- **TB-D5.** `setFlags`: at certificate time the builder marks an entry exact iff it has an odd lone
  use among its own visits, else absolute; applied to the ledger and to its `K₀` mirror `L0` (same
  indices), so the descent's ledger check is unchanged.
- **TB-D7.** Per flag: `LedgerConsistent` `E(2a) = b²` for an absolute entry (else `E(a) = b`);
  `LedgerDefined` `b² ∈ P` (else `b ∈ P`); `LedgerValues` `2c·s = Lg(b²)` (else `c·s = Lg b`).
- **Proofs.** TB-S1 (`ledger_comb` through `FlagId`/`flagId_pow`, the evenness from `lenOK`), TB-S2a
  (`ledger_combP`, the walk's ledger identities per flag), TB-S11 restated (below). `lake build Risch`
  passes; no `sorry`.
- **Measured** (900 s sample; the review's families, through the branch's `Risch/TB`):

| | sample (200) | families (1,593) |
|---|---|---|
| answers changed vs the previous run | none | none (all identical) |
| timing differences | `S-E-3.1.5-123`: timeout in every earlier run, now `abs` at 899.2 s (limit 900) | — |
| certificates with an absolute entry | 3: `S-A-1.2.3.4-337`, `S-A-1.1.3.6-50`, `S-A-1.1.3.4-1442` (`ledger=[logK 0 abs]`) | 0 |

- **TB-S11 restated** (`ledgerFree_values`): its signed-off form read `Lg b` for every log argument,
  which is junk for an absolute entry (`b` may be outside `P`). It now reads `Lg (b²)` for every log
  entry: every entry has `b² ∈ P` (an exact one's `b² = E(2 Lg b)`), and for an exact entry
  `Lg (b²) = 2 Lg b`, so independence is unchanged. Confirmed by the lead (below).
- **Permanent tests** (`Test/Adr55Build1.lean`, commit `dc6dbab5`; 14 `#guard`s, `lake env lean` rc 0,
  a few seconds): the symbol-carrying probes (`exp x`, `exp 0` with `[logK 0 1 σ₀]`: exact rejected
  by the exact-flag check, absolute by the descent's ledger check), the unused `logK 0 1 (−1)` (exact
  rejected; absolute accepted, `b² = 1 ∈ P`), the shift probe `log x + (−log x)` with `genL 1/σ₀`
  (rejected under both witness forms); honest controls (shift `σ₀` with witness `(1, some 0)`; `log 2`
  exact with an odd lone use; absolute with an even use `rwL 2 [] [2]`, accepted; with an odd one,
  rejected); the nested-constant inputs build `gen` (nine, reconstructed from this ADR's list in
  decision (1)'s status: the original probe output is lost; the lead's decision says eight).
- **The three S-A absolute-flag checks run only in the corpus runner** (lead, 2026-11-26): they take
  129–516 s compiled each and over 20 min interpreted, too slow for the gate. A trimmed `(c·x)^m`
  builds with no log entry at all, so it is no substitute.

### TB-S7: a gap in the odd-n argument (stopped, 2026-11-26)

The argument reads a visit's relation at real values, and the values come from the walk's
specialization (TB-S2a), which assumes `LedgerDefined`, the thing to prove. An induction along the
walk establishing signs as it goes would avoid the circularity, but the checker as amended defeats it
twice. **Order:** an exact entry may be used oddly together with other entries before its odd lone
use (and a symbol enters the values additively through a genL shift `ι h₀·σᵢ`, which the shift
check allows, before any rwL of that entry). **Visit kind:** only an rwL lone use forces `b > 0`
(the log argument's value is in `P`, and a negative real constant is not in `Pc`); in rwE or genE,
`b < 0` flips the sign of the walk's value and gives no contradiction. Proposed: each exact entry's
first use in walk order is an rwL visit with an odd coefficient on it alone.

### The lead's conditional sign-off (2026-11-26), verbatim

> Conditionally signed off: the checker rule that each exact log
> entry's first use in walk order is an rwL visit with an odd
> coefficient on that entry alone, provided the running measurement
> shows every builder certificate on the sample and both families
> satisfies it and no answer changes; then prove TB-S7 on it. If any
> certificate fails it, stop and report their shapes. Record in the ADR
> that the three S-A absolute-flag checks run only in the corpus runner
> (too slow for the gate). Please also resend the message describing
> the TB-S7 gap; it didn't reach me.

> Confirmed: TB-S11 restated with Lg (b²) for every log entry
> (2·Lg b for exact entries, so independence is unchanged); record it
> in the ADR. The conditional sign-off on the first-use rule stands:
> if the measurement shows every builder certificate satisfies it with
> no answer change, make it the checker rule and prove TB-S7 along the
> walk; otherwise stop and report the failing shapes.

### Measurement of the first-use rule (2026-11-26): fails; not adopted, stopped

The runner's `firstUseBad` (the exact log entries whose first rwL/rwE/genE use is not an rwL with an
odd coefficient on it alone), on the flag code (`2cd73f79`; no code change since the flag run), the
200-entry sample at 900 s and the review's two families (`build1/runs/firstuse/`:
`p_tbdraft_s200first.jsonl`, family logs). The condition was already decided at 137 of 200 (95 of 120
built failing); the full runs:

| | sample (200) | families (1,593) |
|---|---|---|
| answers changed vs the flag run | none | none (all 1,593 identical) |
| timing differences | `S-E-3.1.5-123`: `abs` at 899.2 s in the flag run, timeout again (limit 900) | — |
| built certificates | 164 (146 `abs`, 18 `gen`) | 1,558 (307 with a descent, 1,251 without) |
| failing the rule | **130**, all `abs` | **46**, all with a descent (G families; F families 0) |

**Sample shapes** (the 130; non-`plain` visits):

| count | ledger | visits |
|---|---|---|
| 106 | `[logK 0]` | `genL ; genE d=1 c=[0] m=[-1] ; rwL N=1 k=[0, 1] m=[0]` |
| 9 | `[logK 0]` | `genL ; genE d=1 c=[0] m=[0] ; genE d=1 c=[0, 0] m=[-1] ; rwL N=1 k=[0, 0, 1] m=[0]` |
| 7 | `[logK 0]` | `genL ; genE d=1 c=[0] m=[-1] ; rwL N=1 k=[0, 1] m=[0] ; genL` |
| 7 | `[logK 0]` | `genL ; genE d=1 c=[0] m=[-1] ; rwL N=1 k=[0, 1] m=[0] ; genE d=1 c=[0, 0] m=[0]` |
| 1 | `[logK 0]` | `genL ; genE d=1 c=[0] m=[0] ; rwE k=[1, 1] m=[0] ; genE d=1 c=[0, 0] m=[-1] ; rwL N=1 k=[0, 0, 1] m=[0]` |

All are `log(c·xⁿ)` inputs (e.g. `S-E-3.5-158` `Log[d*(a + b*x + c*x^2)^n]`, `S-E-3.1.4-66`
`(a + b*Log[c*x^n])/(x^4*(d + e*x))`, `S-E-2.3-953` `F^(f*(a + b*Log[c*(d + e*x)^n]^2))/…`). The
builder takes `log x` (genL), then the exp generator `t = c·xⁿ` (genE: `xⁿ = t·c⁻¹`, the entry `log c`
with coefficient −1), then rewrites `log(c·xⁿ)` as `log t` (rwL, coefficient 0). The entry's only odd
lone use is the genE; no rwL uses it. Its sign is still forced, through the generator: `t`'s value is
the log argument's value, in `P`.

**Family shapes** (the 46; printed by `firstuse/ShowFail.lean`, output `firstuse/showfail.out`):

| count | visits |
|---|---|
| 10 | `genL ; rwL N=2 k=[0] m=[2] ; rwE k=[1] m=[1]` |
| 6 | `rwL N=2 k=[] m=[2] ; genE d=1 c=[] m=[1]` |
| 6 | `genL ; rwL N=2 k=[0] m=[2] ; genE d=1 c=[0] m=[1]` |
| 6 | `rwL N=2 k=[] m=[2] ; genE d=1 c=[] m=[1] ; genL` |
| 6 | `genL ; rwL N=2 k=[0] m=[2] ; rwE k=[1] m=[1] ; genE d=1 c=[0] m=[0]` |
| 2 each | `rwL N=2 k=[] m=[2] ; genE … m=[1] ; rwE k=[1] m=[0]`; `rwL N=2 k=[] m=[2] ; genE … m=[1] ; genE d=1 c=[0] m=[0]`; `genL ; rwL N=1 k=[2] m=[0] ; rwL N=2 k=[0] m=[2] ; rwE k=[2] m=[1]`; `genL ; rwL N=2 k=[0] m=[2] ; rwE k=[1] m=[1] ; rwL N=2 k=[1] m=[0]`; `genL ; genL ; rwL N=2 k=[0, 0] m=[2] ; rwE k=[0, 1] m=[1]`; `genL ; rwL N=2 k=[0] m=[2] ; rwE k=[1] m=[1] ; genL` |

Inputs such as `exp(x + log c)`, `exp(x·x + log c)`, `exp((x + c) + log c)`,
`exp(log(x·x) + log c) + exp x`. The entry's first use is the even `rwL N=2 m=[2]` (the log node of
the constant, found modulo `±1`, as in the three S-A certificates); its odd lone use comes later, in
an rwE or genE (the exp of the sum). So the family failures are of the rule's first clause (order and
visit kind) and the sample's of its visit kind. Either way, a rule TB-S7 can be proved on has to fix
an exact entry's sign along a route these certificates take (through a generator the entry entered,
whose value a later rwL puts in `P`, or through the log node of the constant itself), or the builder
has to change which visit carries the entry.

### The lead's decisions on the first-use measurement (2026-11-27), verbatim

> Decisions: (1) move TB-S7 (absorbed_nonvacuous) to stage 2, pinned as
> a stated proposition with the other stage-2 statements; it is a
> non-vacuity claim, not part of the builder's soundness. Do not adopt
> the first-use rule. Record in the ADR why (the 130 sample and 46
> family failures, both shapes) and that the sign is in every measured
> case forced by some input log argument lying in P. (2) For stage 2,
> design a positivity witness: for each exact log entry, the
> certificate names the input node whose log argument forces b's sign,
> and the checker verifies that node's value is b^(odd) times factors
> already known positive; measure on the sample and both families
> before adopting. Then finish stage 1: the statement check
> (Test/Adr55Statements.lean with stage-2 statements pinned as
> propositions, its negative-control script, ci.yml/fullsuite.sh
> registration), and stop for trust-base sign-off before the gate.

### (1) TB-S7 moves to stage 2; the first-use rule is not adopted

**TB-S7 (`absorbed_nonvacuous`) is a stage-2 statement**, pinned in the statement check as a stated
proposition (its v3 text with the flag's TB-D7), with TB-S6, TB-S8, TB-S8a and TB-S12a–c. It is
checklist item 10's non-vacuity claim; the builder's soundness (TB-S1–S5, TB-S11) does not rest on
it.

**Why the first-use rule is not adopted** (measurement above, commit `6c55ad27`): 130 of the
sample's 164 built certificates and 46 of the families' 1,558 fail it, with no answer changed. Two
shapes:

- *sample* (`log(c·xⁿ)` inputs): the entry is never used by an rwL. Its only odd lone use is the
  genE of the exp generator `t = c·xⁿ`; the log node is rewritten as `log t` with coefficient 0 on
  the entry;
- *families* (`exp(x + log c)` and similar): the entry's first use is the even `rwL N=2 m=[2]` of the
  constant's log node (found modulo `±1`); its odd lone use comes later, in the rwE or genE of the
  exponential.

In every measured case the sign of `b` is still forced, by an input log argument lying in `P`: in
the sample `log(c·xⁿ)`'s argument, `c` times an exp; in the families `log c`'s argument, `c` itself.
(The lead's reading; machine-checked by the positivity-witness measurement below, which finds such a
node for every exact entry or reports it.)

### (2) The positivity witness (stage 2 design; measured 2026-11-27, not adopted)

**Design.** For each exact log entry `logK i c b ab` (flag false) whose `b` has a `K₀` preimage
`b₀`, the certificate names a `log a` subterm `p` of the input `e₀` and an odd `n`. The checker
computes `flatP a = (C, atoms)`: `a` as a constant times atoms with integer exponents, through
`mul`, `inv`, `zpow`, `neg` and `cst`. It then checks that

- every atom with a nonzero net exponent is an `exp` subterm of `e₀` or a `log` subterm's argument;
- `C / b₀ⁿ` is a positive rational.

The witness is `(p, n)` only. The checker computes the atoms and the quotient from `e₀` and the
ledger (rule 9c).

**Proof route (for TB-S7).** `Defined` puts every log argument's value in `S.P` and every exp
argument's value in `S.A`, so every listed atom's value is in `P`. `P` is a multiplicative group
(`E_add`, `E_Lg`, `Lg_mem`), so `eval(a) ∈ P` and the atoms in `P` give `κ(b₀)ⁿ · q ∈ P`, and so
`κ(b₀)ⁿ ∈ P`. With `n` odd and `b₀` real, `not_neg_mem_P` gives `b₀ > 0`, so `b₀ ∈ P`.

**How it differs from the lead's wording.** The lead's decision says the checker verifies *the
node's value*. The design uses the input expression's values (`e₀`'s subterms under `Defined`), not
the walk's value at that node. The walk's value would need TB-S2's specialization to reach `P`, and
the specialization is what TB-S7 is used to justify. That is TB-S7's circularity, and using `e₀`
avoids it. The certificate still names a node: the subterm index `p`.

**Measurement** (scratch code only; nothing in `Risch/` changed). `posWit` in `Scripts/SpecCorpus.lean`
(diff `0055-draft/build1/runs/poswit/SpecCorpus.poswit.diff`) searches `p` over `e₀`'s subterms and
`n ∈ {±1, ±3, ±5, ±7}`. It reports `posWitBad`: the exact entries with no witness, including any
without a `K₀` preimage. The family probes print the same fields.

**Controls** (`runs/poswit/PosCtl.lean`, 12 `#guard`s, rc 0):

- honest: `log 2` with `b = 2`; `log(2eˣ)`; `log(c·eˣ)`; `log(c³x)` with `log x` present, `n = 3`;
  `log(1/c)`, `n = −1`;
- refused: `b = −2`; `log(−2eˣ)`; `log(2x)` without `log x` (the atom `x` is not known positive);
  `log(c²)` (even only); no log node; `b = 0`; `log(−(c·eˣ))`.

**Results** (runs in `runs/poswit/`):

| run | certificates built | exact entries | witnessed | unwitnessed | `n` |
|---|---|---|---|---|---|
| sample (`p_tbdraft_s200pos.jsonl`; 36 timeouts, as before) | 164 (146 abs, 18 gen) | 159 | 159 | 0 | 151 × `1`, 8 × `−1` |
| families F0–F2, G0–G5 (`fam/*.log`) | 1,558 | 1,351 | 1,218 | 133 | 1,083 × `1`, 135 × `−1` |

- All 133 unwitnessed family entries lie in `gen` certificates with `symFree=false`, none with
  `descent=true`. Their ledger carries a symbol, so `b` has no `K₀` preimage. TB-S7 (over `K₀`)
  says nothing about them.
- Every entry the first-use rule failed is witnessed: the sample's 130 certificates and the
  families' 46.
- No answer changed. The sample's statuses and answers, minus the new `posWit*` fields, equal the
  first-use run's (`p_tbdraft_s200first.jsonl`) in all 200 entries. Every family log, minus those
  fields, equals its first-use log line for line.
- No witness needs `|n| > 1`.

**Not adopted.** Per the lead's decision, this is a stage-2 design measured before adoption. The
certificate format, the checker and TB-S7's statement are unchanged in stage 1.

### Stage 1 finished (2026-11-27): TB-S10 and the statement check; stopped for the trust-base sign-off

**TB-S10 (`ledgerFreeB_sound`) proved** (commit `2a2e2bee`, `Risch/TB/Free.lean`, statement verbatim;
axioms `propext`, `Classical.choice`, `Quot.sound`). It was on the lead's stage-1 list (2026-11-25)
and had not been built. The log half is TB-S10a on the last prefix, the whole list; the exponent half
is `spanQS_spec`'s completeness on each prefix, by induction on the support
(`qindep_of_spanQS_none`).

**Stage 1's statements, as built.** Proved: TB-S0a, TB-S0b, TB-S1, TB-S2a, TB-S2, TB-S3, TB-S4, TB-S5,
TB-S10a, TB-S10, TB-S11 (restated) and the guard. Stage 2, pinned as stated propositions: TB-S6,
TB-S7, TB-S8, TB-S8a, TB-S12a–c, TB-S12. TB-S9 (`towerBuilderFQ`) needs TB-S6 and TB-S8, so it is
stage 2's too; its structure `TowerBuilderFQ` is pinned.

**The statement check** (commit `477bc75b`): `Test/Adr55Statements.lean`, generated by
`0055-draft/build1/stmt/gen_stmt.py` (regenerating it reproduces the file), with
`scripts/test_adr55_statements.py` registered in `ci.yml`'s trust-base self-tests and in
`fullsuite.sh`, and the lemma-map row RISCH-0055-1. Contents:

- **21 stage-1 theorems**, each copied from the signed-off draft (TB-S11: the restated text), proved
  by the repository's theorem of the same name, and compared by `#same_type` (types equal,
  universe parameters identified; a `type_of%` `rfl` fails on `Type*` statements) and
  `#same_binders`;
- **8 stage-2 propositions** `<name>_P : Prop := ∀ binders, conclusion`. They compile against the
  repository's definitions, and the script compares their text with the draft's;
- **138 definition pins**: every definition, structure and inductive of `Risch/TB/Check.lean`,
  `Builder.lean` and `Interface.lean`, copied as `<name>_C` (the copy's body refers to the
  repository's names, so each copy pins one body). Definitions are compared with `rfl`, or pointwise
  with the original's equation lemma if recursive (`bpass`'s `let rec go` by induction). Structures
  and inductives go through `#same_inductive` (parameters, indices, constructor names, binder kinds
  and types), and the 12 field defaults through `rfl`.

The copies pin the repository's bodies, not the draft's. These differ from the draft by the stage-1
amendments, so the sign-off approves them:

| definition | change from the signed-off draft | decision |
|---|---|---|
| `LedgerE`; `LedgerE.a`, `LedgerE.b`, `ledgerOK`, `logBs`, `ledgerFreeB`, `logConstAnn`, `bstep` | the flag `ab` (patterns take one more field; the builder's new entries are exact) | the flag (2026-11-26) |
| `absOK`, `absEven`, `isLogAt`, `oddLone`, `exactOK` (new); `visitC`'s `lenOK` adds `absEven`; `repOfC` adds the `exactOK` check | the flag's checks | the flag |
| `setFlags` (new); `BSt.cert` flags the ledger and its mirror | the builder sets the flag from its visits | the flag |
| `LedgerConsistent`, `LedgerDefined`, `LedgerValues` | TB-D7 per flag | the flag |
| `DescentC.ledger₀`, `LedgerE.map` (new); `repOfC`'s ledger-over-`K₀` check; `BSt.cert` keeps the descent only when the mirror maps onto the ledger | the ledger over `K₀` | decision (1), 2026-11-25 |
| `DescentC.shifts₀`, `shiftsOK` (new); `repOfC`'s shift check; `BSt.cert`'s witnesses | the shift witness check | 2026-11-26 |
| `expVecs` | pairwise coprimality checked | decision (2), 2026-11-25 |
| `liftFrac`, `Frac.mapRingHom` (new) | proof helpers of TB-S0a, TB-S0b (noncomputable; no statement mentions them) | — |

The draft's `towerBuilderFQ` is not in the repository (stage 2).

**Checks run** (branch `adr55-build1` at `477bc75b`):

```
$ lake env lean Test/Adr55Statements.lean          # rc 0, 7 s, no warnings
$ python3 scripts/test_adr55_statements.py --jobs 3
Adr55Statements negative control passed (2 positive controls; 27 perturbed copies rejected by Lean; 5 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete only; 30 compiles, 3 at a time)
$ scripts/ci_local/preflight.sh                     # preflight: passed
$ python3 scripts/check_lemma_map.py
lemma-map check passed (330 proved rows, 24 superseded rows, 22 headlines checked, 938 signed-off statements checked (2 exempt), 0 warnings, 1 external names checked)
$ lake build Risch                                   # passes; no sorry
```

CI self-tests after the `ci.yml` change (CLAUDE.md rule 12): `test_ci_local.sh`, `test_gate_merge.sh`
and `test_preflight.sh` print `all cases ok`. `test_docs_only.sh` first failed with `FAIL tripwire:
scripts/test_adr55_statements.py mentions a documentation path: 'notes'`: the script read the signed
draft under `notes/`. The draft's statement texts are now frozen in the script (`SIGNED`), and
`test_docs_only.sh` prints `all cases ok`. The negative control was re-run after that change and
passes as above.

**Not done: the gate.** `Test/Adr55Statements.lean`, `scripts/test_adr55_statements.py`, their
`ci.yml` and `fullsuite.sh` registrations and RISCH-0055-1 belong to the trust base. Stage 1 waits
for the lead's sign-off before `gate_merge.sh`.

### The trust-base sign-off (the lead, 2026-11-27), verbatim

> Signed off: Test/Adr55Statements.lean, scripts/test_adr55_statements.py,
> the ci.yml and fullsuite.sh registrations, lemma-map row RISCH-0055-1.
> Run preflight.sh, then gate_merge.sh adr55-build1 on a quiet host
> (no compiling during the gate). The positivity witness is approved
> for stage 2 as designed (the input's log a node and odd n, read in
> the input expression, never the walk's value); TB-S7 is proved on it
> there. After the gate, start stage 2 under its trigger (7,800
> calibrated), stopping for trust-base sign-off before its gate.

### Stage 1 merged (2026-11-27)

Gate passed: merge `ce79a4ce`, record `0083ff47` (`notes/ci-runs/ce79a4ce0236bea21661352a17e03ecb30eb17dd.md`;
34 m 37 s).

## Stage 2 (completeness): the plan and the lead's approval (2026-11-27)

The plan (read-only, written while the gate ran), in order:

| # | piece | discharges | new work |
|---|---|---|---|
| 0 | the positivity witness (certificate field, checker clause, builder emission; the builder attaches a descent only when every exact entry is witnessed) | TB-S7 `absorbed_nonvacuous` | `not_neg_mem_P` for `cS r`; `flatP`'s evaluation; TB-S1–S5 re-proved over the amended checker |
| 1 | TB-S12c, S12b, S12a, S12 | `reached_charged_kinds`, `charged_le`, `loopStep_fresh`, `fuelOf_sufficient` | combinatorics on `Reached` |
| 2 | L1 + L7 (regularity, replay) | TB-S6 `internal ↦ False` | `constOfK` complete on a regular tower; pass 1's ledger ≤ `nEL` |
| 3 | L6 (the split) | `"split: still not in span"` unreachable | `decompLv`'s identity, coprime squarefree base |
| 4 | TB-S8a | `sfIn_towerSF` | `sfShape` against the walk |
| 5 | L2 (purity, base change) | used by 7 | `LvlK`'s multiplicative structure modulo constants |
| 6 | L3 + L4 (realization, image under SF) | used by 7, 8 | glue to `IntermediateField.adjoin` |
| 7 | L5, and `undefined ↦ ¬ValidC` | TB-S6 (all clauses) | the fractional-coefficient argument |
| 8 | TB-S8, TB-S9 | `buildFQ_complete`, the instance `towerBuilderFQ` | assembly |
| 9 | the statement check (stage-2 propositions become theorems; new definitions pinned) | | stop for the trust-base sign-off |

Risk to the 7,800-line trigger: L2 + L5 (least calibrated); TB-S6's clauses hold for every input, not
only in the class; the positivity witness is outside the estimate. Checkpoints: line counts after 2
and 5; report if more than about 4,000 calibrated lines are used before L5.

### The lead's approval (2026-11-27), verbatim

> The stage-2 plan is approved as written, including the 4,000-line
> checkpoint before L5. Pre-approved: if an internal exit or
> logConstAnn's κ₀² = 1 branch can't be ruled out on inputs outside
> sfIn, refuse outOfScope there, decided by the input (sfIn e₀ = false),
> never by the run, and record it in the ADR; completeness on sfIn is
> unaffected. Any other definition change still stops for me. Start
> once the gate passes.

The positivity witness's checker clause and certificate field are approved with the design (the
lead's trust-base sign-off above: "approved for stage 2 as designed").

### Steps 0 and 1 (2026-11-27)

- **Step 0.** Positivity witness:
  - certificate field and checker clause: `DescentC.posW`, `posOK`;
  - builder: `findPosW`; it attaches a descent only when every exact entry has a witness (`466f18ba`);
  - TB-S7 (`absorbed_nonvacuous`) proved, signed-off text (`e0915560`, `Risch/TB/Absorbed.lean`).
- **Step 1.** TB-S12b (`charged_le`) and TB-S12c (`reached_charged_kinds`) proved, signed-off texts
  (`f287c6b9`, `Risch/TB/Fuel.lean`).

### TB-S12a: the signed-off proof is out of reach; the lead's option 2 (2026-11-27)

**Why stopped.** TB-S12a's split case is syntactic. Its tower-rescale and re-basing cases (the
signed-off invariants 2 and 3) need the coefficients at `p` to stay integral in every later pass.
Each pass rebuilds the tower from scratch with different choices, so this needs differential ring
maps between the towers of successive passes. No such construction exists in the repository, and it
is outside the estimate (roughly 1,500–3,000 raw lines, uncertain). Options put to the lead:

1. prove it as signed;
2. a run-decided refusal of repeated charges;
3. a measuring spike first.

**The lead's decision (2026-11-27), verbatim:**

> Decision: option 2. loopStep refuses outOfScope when a restart would
> charge an already-charged pair. Approved despite being run-decided
> because complete stays as signed (on in-class inputs a certificate
> is built), so the refusal can't satisfy completeness; confirm with
> the refuse-everything control (it must still fail exactly at
> complete). Restate TB-S12a (by construction) and TB-S12 (fuel
> sufficient for every sfIn input under the new refusal) and re-pin
> them; TB-S8 must prove no repeated charge occurs on in-class inputs
> (tower rescales excluded via L5's argument; the re-basing step for
> the ledger's constants). Measure: no answer changes on the sample and
> families. Record the decision and why it doesn't repeat H-A in the
> ADR. Continue with L1 + L7.

**Why this does not repeat H-A.** H-A (v4 re-review) found that the interface was inhabited by a
builder that refuses everything "at the bound": an exponent cap gave a run-decided escape, so
`complete` was weakened to allow it. Here `complete` (TB-S8, `TowerBuilderFQ.complete`) is
unchanged as signed: `∃ c, build rep e₀ = .ok c` on every in-class `sfIn` input. The new refusal
`outOfScope "repeat"` therefore cannot satisfy completeness. TB-S8 must prove that it never
happens in class:

- tower rescales are excluded there by L5's argument;
- the re-basing step is shown for the ledger's constants.

The refuse-everything builder is still rejected by Lean exactly at `complete`
(`scripts/test_adr55_statements.py`, run after the change: "the refuse-everything builder rejected
at complete only"). The refusal's meaning stays `True` (`outOfScope`: claims nothing).

**The change (TB-D5, `loopStep`; `4f587da8`).** A restart must charge a nonempty list of pairs that
are new and pairwise distinct; otherwise the run refuses `outOfScope "repeat"`.

**Restated statements** (re-pinned at step 9):

- **TB-S12a** `loopStep_fresh`: the signed-off conclusion, without the `sfIn` hypothesis; proved by
  construction (`loopStep_inr`, `reached_nodup`).
- **TB-S12** `fuelOf_sufficient (rep k e₀) (hsf : sfIn e₀ = true) : buildFQ rep k e₀ ≠ .error
  (.outOfScope "fuel")`: the class hypotheses are dropped. Proof:
  - at most `2·nEL e₀` restarts (TB-S12a–c, `loopA_not_fuel`);
  - a pass never refuses `outOfScope` (`bstep_notOOS`, `bpass_notOOS`).

**Measurement (answers unchanged; at `4f587da8`).** Compared with the previous run:

- the sample: all 200 entries unchanged (statuses and answers; 36 timeouts, as before);
- the families: every log of F0–F2 and G0–G5 identical, line for line.

### L1 + L7: three exits not ruled out; the lead's `buildCT` fallback (2026-11-27)

**Why stopped.** Of the builder's 17 `internal` exits, three could not be ruled out from the code:

1. the re-check of pass 2's certificate: its ledger flags come from pass 2's visits, so an entry
   used only together with other log entries with an odd coefficient becomes absolute and fails the
   evenness check;
2. the descent tower's regularity over `K₀`, which the builder does not check;
3. `"genE: ledger"`, which needs `spanQS` on a zero target to return the zero vector.

None was observed:

- no `internal` in the sample or in the families' 1,558 certificates;
- none in a probe of 2,880 small inputs (2,749 built, 129 `undefined`, 2 `rootOverLog`;
  `~/scratch/adr55/s2/probe/`).

**The lead's decision (2026-11-27), verbatim:**

> Approved: buildCT re-checks pass 2's certificate, then pass 1's, then
> pass 1's with its descent dropped, returning the first that passes
> repOfC, internal only if all three fail. Make fallback use visible:
> the trace records which candidate was returned, and the measurement
> runs and corpus runner report every input that used a fallback
> (expected zero today). Re-measure: no answer changes. Prove the
> spanQS lemma (zero target → zero vector) for exit 3. Record the
> decision in the ADR. Continue L1 + L7 on the reduced obligation
> (pass 1's descent-free certificate always passes).

**The change (`ca766d75`).**

- TB-D5 `pickC` re-checks the candidates in order and returns the first that passes `repOfC`. The
  refusal is `internal` only if every candidate fails; its reason is the first failure's.
- `buildCT`'s result has a third component: the number of candidates skipped (`fallbackC`; `0`
  means no fallback).
- Fallback use is visible in three places:
  - the measurement runner prints every input that used a fallback;
  - the family probes print `fallback=` on every line;
  - `Test/Adr55Build1.lean` guards that the fallback is unused on its inputs.
- No repository corpus runner calls the tower builder yet (it is not routed), so the measurement
  runner is the one that reports.
- Proofs updated:
  - TB-S5 (`buildC_checked`) re-proved through `pickC_ok`;
  - TB-S12 through `pickC_ne_oos`.
- The statement check was regenerated; its negative controls pass, including the refuse-everything
  builder, still rejected at `complete` only.

**Exit 3.** Proved (`Risch/TB/L17.lean`):

- `spanQS_zero`: a zero target gives the zero vector, through P6's `solve` (`solve_zero`,
  `solveArr_eq`);
- `solveZ_zero`: pass 1 has no shifts, so `genE`'s second try always succeeds.

**The reduced L7 obligation:** pass 1's certificate without its descent always passes `repOfC`.
Its log entries are all exact by construction: each is created at a visit where it is the only log
entry with an odd coefficient.

**Re-measurement at `ca766d75` (done).** No answer changed and no input used a fallback (`fallback used: 0`):

- the sample: all 200 entries equal the previous run's (146 `abs`, 18 `gen`, 36 timeouts);
- the families: every log of F0–F2 and G0–G5 identical line for line, with `fallback=0` throughout.

### The line-count checkpoint and the split of stage 2 (2026-11-27)

**Status at the checkpoint.** Stage 2 had added 2,863 Lean lines:

- `Risch/TB/Absorbed.lean` 750: TB-S7 on the positivity witness;
- `Risch/TB/Fuel.lean` 689: TB-S12a–c and TB-S12 restated;
- `Risch/TB/L17.lean` 1,123: the reduced L7 obligation `pass1_cert_ok`, `spanQS_zero`, and the pass-1
  invariants;
- definitions and tests.

**Projection** (raw lines):

| piece | projected |
|---|---|
| L1 + L7 remainder (the per-branch `internal` exits of pass 1) | 800–1,200 |
| L6 | 400–800 |
| TB-S8a | about 400 |
| L2 | about 1,200 |
| L3 + L4 | about 500 |
| L5 | about 600 |
| TB-S8 and the statement check | about 600 |

This puts the 4,000-line checkpoint at about 4,500–5,000 lines before L5, and stage 2's total at
about 7,000–8,500 against the 7,800 trigger.

**The lead's decision (2026-11-27), verbatim:**

> Decision: split stage 2. Stage 2a: the L1 + L7 remainder, L6 and
> TB-S8a, plus what's proved (TB-S7, TB-S12a–c and TB-S12, the L7
> obligation pass1_cert_ok, the fallback, spanQS_zero); its own
> statement check and gate. Stage 2b: L2, L3 + L4, L5 and TB-S8's
> assembly, with its own stop trigger at 4,500 lines. The pinned
> stage-2 propositions are split accordingly (those 2b proves stay
> pinned as propositions through 2a's gate). Record the split and the
> projection in the ADR. Continue 2a; stop for trust-base sign-off
> before its gate.

**The pinned stage-2 statements, by sub-stage.**

| statement | sub-stage | note |
|---|---|---|
| TB-S7 `absorbed_nonvacuous` | 2a | proved |
| TB-S12a `loopStep_fresh` | 2a | proved, restated |
| TB-S12b `charged_le` | 2a | proved |
| TB-S12c `reached_charged_kinds` | 2a | proved |
| TB-S12 `fuelOf_sufficient` | 2a | proved, restated |
| TB-S8a `sfIn_towerSF` | 2b (moved from 2a by the lead, 2026-11-28) | stays a stated proposition through 2a's gate |
| TB-S6 `buildFQ_refused_meaning` | 2b | stays a stated proposition through 2a's gate |
| TB-S8 `buildFQ_complete` | 2b | stays a stated proposition through 2a's gate |

TB-S6's `internal ↦ False` clause is 2a's work: L1 + L7 and L6, proved as a separate lemma. Its
`undefined` and `rootOverLog` clauses need L3–L5 and are 2b's. Stage 2b's trigger is 4,500 lines (the lead). The lead set no separate trigger for stage 2a; until the lead says otherwise, stage 2's original 7,800 applies to it (an assumption, recorded as such).

**L6's size, and the lead's decision (2026-11-27).** After `buildFQ_ne_internal` was assembled with
one `sorry` (L6: after the split's witness pushes the log argument is in span), L6 was re-estimated
at 1,200–2,000 raw lines (the plan: 400–800), putting 2a at about 5,800–6,500 lines. Two options
went to the lead: prove L6 in 2a, or a builder fallback (push the argument itself as a log
generator where it is still not in span; a definition change). The lead's decision, verbatim:

> Decision: option 1, prove L6 in 2a (decompLv's factorization with
> Yun's specification; insertF/splitIn's coprime refinement over
> gcdMonic; the base-coverage invariant; pieceLW's evaluation), written
> so 2b's L2 can reuse the coprime-base facts. Stage 2a's trigger:
> 7,800 lines. Then TB-S8a and 2a's statement check; stop for trust-base
> sign-off before its gate.

Stage 2a's trigger is therefore 7,800 lines, set by the lead (no longer an assumption).

**L6 done; TB-S8a's size, and the lead's decision (2026-11-28).** L6 is proved (commits
`964a9757`..`0f40c592`; `Risch/TB/Base.lean`, 1,608 lines, and the split's leaf in `L17.lean`):
`buildFQ_ne_internal` (TB-S6's `internal` clause) has no `sorry`, and its axioms are `propext`,
`Classical.choice` and `Quot.sound`. Stage 2 then stood at 5,913 Lean lines against the merge base.
TB-S8a was re-estimated at 1,300–1,800 raw lines (the plan: about 400): besides the walk induction over
`sfShape`'s classes (about 400), it needs a builder fact (an `x`-free `exp` or `log` gets a
zero-exponent rewrite, about 250) and, the bulk, that the split's witness generators are symbol-free
(Yun's factors, `gcdMonic` and the reduced-fraction form commute with the base-field embedding and
with constant scaling), which is L2's base change. That projected 2a at about 7,400–7,900 against
7,800. Two options went to the lead: move TB-S8a to 2b, or keep it in 2a with a raised trigger. The
lead's decision, verbatim:

> Decision: option 1, move TB-S8a to 2b, pinned as a proposition
> through 2a's gate. Stage 2b's trigger becomes 6,300 lines, with a
> checkpoint report at ~3,500. Close 2a now: its statement check (the
> proved stage-2a statements as theorems, the rest still pinned as
> propositions, new definitions pinned, negative controls), and stop
> for trust-base sign-off before its gate.

So TB-S8a `sfIn_towerSF` moves to 2b (the table above: its row's sub-stage is now 2b), stage 2b's
trigger is 6,300 lines with a checkpoint report at about 3,500, and 2a closes with its statement check.

**Stage 2a's statement check (2026-11-28; awaiting the trust-base sign-off).** `Test/Adr55Statements.lean`
regenerated by `0055-draft/build1/stmt/gen_stmt.py` (2,398 lines):

| statement | pinned as | text |
|---|---|---|
| TB-S7 `absorbed_nonvacuous` | theorem (`#same_type`, `#same_binders`) | the signed-off draft's |
| TB-S12b `charged_le`, TB-S12c `reached_charged_kinds` | theorems | the signed-off draft's |
| TB-S12a `loopStep_fresh`, TB-S12 `fuelOf_sufficient` | theorems | restated (the lead, 2026-11-27, option 2), from the repository |
| `buildFQ_ne_internal` (TB-S6's `internal` clause) | theorem | **new**, from the repository: `buildFQ rep k e₀ ≠ .error (.internal m)` for every `rep k e₀ m` |
| TB-S6 `buildFQ_refused_meaning`, TB-S8 `buildFQ_complete`, TB-S8a `sfIn_towerSF` | stated propositions (stage 2b) | the signed-off draft's |

The definitions stage 2a changed or added are pinned with the rest of `Check`, `Builder` and
`Interface` (already regenerated at `4f587da8` and `ca766d75`): `DescentC.posW`, `flatP`, `posAtom`,
`posWitOK`, `posOK` and `repOfC`'s positivity check; `loopStep`'s `"repeat"` refusal; `pickC`, `buildCT`
and `fallbackC`; the builder's untrusted `ratOfK` and `findPosW`. The new files `Absorbed`, `Fuel`,
`L17` and `Base` hold only proofs and proof-side definitions (none is read by a statement).

The trust-base changes, for the sign-off: the generator (`gen_thms.py`: stage 2a's theorems, the
restated texts, the new pin; `gen_stmt.py`'s header; `header.lean`'s imports) and the
negative-control script `scripts/test_adr55_statements.py`:

- `STAGE2A` text-checked against frozen texts (`RESTATED` adds TB-S12a and TB-S12; `NEW` holds
  `buildFQ_ne_internal`); `STAGE2` is now TB-S6, TB-S8, TB-S8a;
- 16 new compile controls: TB-S7 and TB-S12a weakened, TB-S12a and TB-S12 in their signed-off texts,
  `buildFQ_ne_internal` for one reason only and with `m` implicit; `repOfC` without the positivity
  check, `posWitOK` accepting an even exponent or `q ≤ 0`, `posOK` and `posAtom` accepting everything,
  `DescentC` without `posW`, `loopStep` without the repeat refusal or without `Nodup`, `pickC`
  returning a failing candidate, `buildCT` preferring pass 1's certificate;
- the text controls: TB-S7's and TB-S12a's (now theorems, so compile controls above) are replaced by
  TB-S8a without `hsf`, `buildFQ_ne_internal` for one reason, and TB-S12 without `hsf`.

Results (2026-11-28):

- `python3 scripts/test_adr55_statements.py --jobs 3`: "Adr55Statements negative control passed (2
  positive controls; 43 perturbed copies rejected by Lean; 6 perturbed texts rejected by the text
  check; the refuse-everything builder rejected at complete only; 46 compiles, 3 at a time)", exit 0;
- `lake env lean Test/Adr55Statements.lean`: exit 0, no errors;
- `lake build Risch`: success; `scripts/check_axioms.sh`: "axiom audit passed (30072 declarations,
  25 CompPoly bridge declarations)";
- `check_lemma_map.py`: passed (row RISCH-0055-2 added); `check_imports.py`: passed.

Stage 2a closes at 5,980 Lean lines against the merge base (`git diff --stat`, insertions), under
its 7,800 trigger.

**The lead's sign-off (2026-11-28), verbatim:**

> Signed off: buildFQ_ne_internal's pinned text; the generator
> (gen_thms.py, gen_stmt.py's header, header.lean's three imports);
> scripts/test_adr55_statements.py with its 16 new perturbations and
> three new text controls; lemma-map row RISCH-0055-2. Run preflight.sh,
> then gate stage 2a on a quiet host with nothing compiling. After it
> passes, start 2b (L2 with TB-S8a's base change, L3 + L4, L5, TB-S8's
> assembly), trigger 6,300 lines with the checkpoint report at ~3,500.

**Stage 2a merged** (2026-11-28): `5076e01`, record `7c763229` (local CI passed, 36 min).

### Stage 2b: the plan's realization step fails at split pieces (stopped, 2026-11-28)

**Why stopped (stop trigger 5, read for L3/L5).** TB-S8's paper proof (`b5-spike.md` §4.2) needs, at
every builder state, a realization (I3): a differential ring hom `φ` from the state's level to
`M(r)` sending each value to its germ (`RealizationK`: a hom on the whole level, `M(r)`'s constants
`ℂ`). L5 (the fractional case, which excludes `rootOverLog` and the tower rescales, hence `"repeat"`)
and the `undefined` exits both use it. It does not exist when a split piece vanishes or has a pole at
`r`: a witness generator `θ_u = log u` needs a primitive of `φ(u)′/φ(u)` in `M(r)`, which has residue
`ord_r φ(u)`, and meromorphic germs at `r` have no `log (x − r)`.

This happens on in-class `sfIn` inputs, because `decompLv` normalizes level by level (numerator made
monic, leading coefficient recursed downward), and even coprime pieces can vanish together:

- `a = ((x − 1)·eˣ + 1)²`, `e₀ = exp(½·log a)`, `r = 1` (`a(1) = 1 > 0`): the split's pieces are
  `x − 1` (a zero at 1) and `t + 1/(x − 1)` (a pole at 1), both with exponent 2 (from `decompLv`'s
  definition, `Builder.lean:100`);
- `a = ((eˣ − 1)/x)²`, `r = 0`: the pieces `t − 1` and `x` both vanish at 0, so no normalization of
  the pieces avoids this.

TB-S8's conclusion holds on both inputs (after the split the exponent is integral, `rwE`). What fails
is the proof route: a later fractional case on the same run needs `φ` on a level that contains
these `θ_u`.

**Repairs** (each outside the plan):

1. Realize into `L₁ = M(r)(ℓ)` with `ℓ′ = 1/(x − r)`, a transcendental primitive. Every nonzero germ
   is `(x − r)ᵐ·h` with `h(r) ≠ 0`, so it has a log in `L₁`. Needs: the derivation on `RatFunc (M r)`
   and `L₁`'s constants `= ℂ` (residues: `1/(x − r)` is not a derivative in `M(r)`), and logs of
   nonvanishing analytic germs. ChainTrans is still used in `M(r) ⊂ L₁`.
2. Move to a nearby point `r′` where all the pieces are analytic and nonzero: an injective
   differential hom from the germs meromorphic on a common disk to `M(r′)` (identity theorem), and
   the class's values transported.
3. A statement change (for example the class at a generic point), which changes the signed-off TB-S8
   and the interface's `complete`.

**Re-estimate of 2b with repair 1** (raw):

| piece | lines |
|---|---|
| `L₁`, constants and logs | 700–1,200 |
| the realization of partial states, witness generators included | 500–1,000 |
| L2 (purity, base change) | 600–1,200 |
| L5 | 300–600 |
| `undefined`, including `κ₀² = 1` (the partial ledger's positivity) | 300–600 |
| the `"repeat"` exclusion (splits syntactic; the re-basing across passes) | 300–900 |
| TB-S8a | 1,300–1,800 |
| assembly and statement check | 400–700 |
| **total** | **4,400–8,000** |

Against 6,300.

**The lead's decision (2026-11-28), verbatim:**

> First, machine-check the gap: run the builder compiled (or evaluate
> decompLv directly) on exp(½·log a), a = ((x − 1)eˣ + 1)², r = 1, and
> on a = ((eˣ − 1)/x)², r = 0, confirming pieces vanishing or with a pole
> at r. If confirmed: repair 1: realize into M(r)(ℓ) with ℓ′ = 1/(x − r)
> (the derivation on RatFunc (M r), constants still ℂ by a residue
> argument, logs of germs analytic and nonzero at r, ChainTrans
> transferred), keeping TB-S8 and complete as signed. Stage 2b's trigger
> rises to 8,000 lines, checkpoint still at ~3,500: if the realization
> extension alone is using most of the budget by then, stop so we can
> split 2b. If the gap is not confirmed, stop and report.

**The machine check (2026-11-28; `0055-draft/s2b/Probe2.lean`, `#eval` of `decompLv` over `ℚ`).**

- `a = ((x − 1)·t + 1)²`: the pieces are `t + 1/(x − 1)` (level 1, exponent 2; at `r = 1` it has a
  pole, as `eˣ + 1/(x − 1)`) and `x − 1` (level 0, exponent 2; it vanishes at 1); the constant is 1.
- `a = ((t − 1)/x)²`: the pieces are `t − 1` (level 1, exponent 2; `eˣ − 1` vanishes at 0) and `x`
  (level 0, exponent −2); the constant is 1.

The first gap is confirmed. Repair 1's parts mostly exist already:

- `MonomialExt (M r) (C (1/(x − r)))` is `RatFunc` with `ℓ′ = 1/(x − r)`
  (`Risch/DifferentialAlgebra/MonomialExt.lean`);
- `modelNoNewConstants_of_primitive` (Bronstein Thm 5.1.1) gives constants `ℂ` once `1/(x − r)` is
  not a derivative in `M(r)`, which is a circle-integral argument;
- `exists_primitive_germ` gives the logs of germs analytic at `r`.

### A second gap: after a split, the realization's image is larger than `F_p` (stopped, 2026-11-28)

**Why stopped (stop trigger 5, L5).** The spike's (I4) says that `φ(level)·ℂ` generates `F_p`
(`F_p` is `ℂ` with `x` and the earlier subterms' values adjoined). L5 uses it:

1. at a fractional exp node, `ŷ^{M′} = c·Π φ(ρⱼ)^{M′rⱼ}`;
2. `ŷ` is algebraic over `F_p`;
3. `ChainTrans` gives `ŷ ∈ F_p`;
4. purity in the image gives the contradiction.

(I4) is false once the split refines the base. The witness generators are logs of base pieces, and
the base is finer than the log arguments (`insertF`'s gcds). Machine-checked: `splitIn` on
`A₁ = (x(x+1))²`, then `A₂ = (x(x+2))²`, pushes `x² + x`, then `x` and `x + 2`; the base has 3
pieces (`Probe2.lean`). Both splits happen on an in-class input with `exp(½·log A₁)` and
`exp(½·log A₂)` (values `±x(x+1)`, `±x(x+2)` in `F_p`). The image then contains `log x`, but `F_p`
contains only `log A₁` and `log A₂`, and `log x` is transcendental over `F_p`: `log x`, `log(x+1)` and
`log(x+2)` are algebraically independent over `ℂ(x)` (standard; not checked in Lean).

Step 2 then fails whenever a fractional exponent falls on a piece whose image is not in `F_p`.
Level-0 pieces are rational functions, in `F_p`. A piece at a higher level may involve a witness
generator `θ_u` on its own.

**Possible repairs** (none in the repository):

- (a) Prove that every base piece's image lies in `F_p`. The pieces of value elements stay in the
  value subfield: gcd and Yun's algorithm commute with field extension (L2's and TB-S8a's base
  change), together with a linear change of the log coordinates through the tower's levels. Then
  L5 holds as planned. New algebra, about 1,000–2,000 lines, uncertain.
- (b) A Kolchin–Ostrowski-type theorem over the realization field (an exponential algebraic over
  `F_p(logs)`): it needs derivations on algebraic extensions, which Mathlib does not have; about
  1,500–3,000 lines.
- (c) A builder change (a definition change), so that the witness generators span only the log
  arguments' values; no design yet.

**The lead's decision (2026-11-28), verbatim:**

> Decision: repair (a) for the second gap (each base piece's image lies
> in F_p, via gcd/Yun commuting with field extension, the L2/TB-S8a
> base-change machinery, plus the linear change of log coordinates
> through the levels). First write its paper argument case by case and
> record it in the ADR; if any case fails, stop. Split 2b now: 2b-i
> (repair 1's M(r)(ℓ) realization, L2, TB-S8a, repair (a)'s base-piece
> lemma) and 2b-ii (L3 + L4, L5 on the repaired invariant, TB-S8's
> assembly), each with its own trigger at its calibrated upper estimate
> and a midpoint checkpoint. Record in the ADR that TB-S8's proof route
> has now needed four repairs, and that a further gap in 2b-i's paper
> argument should prompt reconsidering the statement before more is
> built. Then start 2b-i.

**TB-S8's proof route has needed two repairs** (corrected 2026-11-28; first recorded as four):

1. the `"repeat"` refusal (TB-S12a, option 2);
2. the `buildCT` fallback (L1 + L7's three exits).

Repair 1 (the realization in `M(r)(ℓ)`) and repair (a) (the base-piece lemma) answered gap reports
whose inputs are outside `sfIn` (see "Correction" below), so they are not repairs of TB-S8's
route. **Lesson:** a counterexample is checked against the statement's hypotheses (here `sfIn`)
before it is reported as a gap.

The lead's instruction: a further gap in 2b's paper argument should prompt reconsidering the
statement before more is built.

### Repair (a): the base-piece lemma, the paper argument (2026-11-28)

**Setting.** Take a pass-1 state at an exp or log node `p` on an in-class `sfIn` input.

- In class no pass rescales the tower, by L5 at the earlier passes' states (the induction is over
  the run). So every `genE` has `d = 1` and `cv = []`, and pass 1 has no shifts. Re-basings
  (`rescaleE`) change only the ledger's constants.
- By TB-S8a the tower is symbol-free. We realize the `K₀` mirror,
  `φ : LvlK K₀ n →+* L`, with `L ⊆ M(r)(ℓ)⁺`, a field with constants `ℂ` (repair 1, iterated once
  per witness generator if needed).
- The generators and their images:
  - `x ↦ X`;
  - an exp generator `t ↦ ŷ_q·c` (the exp value up to a constant);
  - an unsplit log generator `θ ↦ v̂_q` (shift `0`);
  - a witness generator `θ_u ↦` a primitive of `φ(u)′/φ(u)`.
- By `RealizationK.algebraicIndependent` (regular tower, constants `ℂ`), the images of `x`, all
  `t`'s and all `θ`'s are algebraically independent over `ℂ`.
- Write `Φ_j = ℂ(φ(level j))`. Let `Θ` be the `ℚ`-span of the log-type generators and `Θ_{≤j}` its
  part at levels `≤ j`.

**Step 0 (the shape of `F_p`).** Let `S = {λ ∈ Θ : φ(λ) ∈ F_p}`, a `ℚ`-subspace. Then
`F_p = ℂ(X, φ(t)'s, φ(S))`.

- (⊇) The `t`'s images are exp values up to constants, and `φ(S) ⊆ F_p` by definition.
- (⊆) By induction on the visits, each value lies in the right side:
  - an exp value (`rwE`) is a constant times `Π t^k·Π ρ^k`, where `ρ` ranges over log arguments
    (values) and base pieces (in `F_p` by this lemma at earlier states: an induction in time);
  - a log value (`rwL`) is `(Σ_{log} kθ)/N + (Σ_{exp} k·v_exp)/N + const`, with the exp
    arguments `v_exp` values, so its `θ`-part lies in `S`;
  - the other nodes are field operations.

**Step 1 (intersections).** Take a `ℚ`-basis of `Θ` adapted to both `S` and `Θ_{≤j}`: a basis of
`S ∩ Θ_{≤j}`, extended to bases of `S` and of `Θ_{≤j}`, then to all of `Θ`. Rational forms
independent over `ℚ` stay independent over `ℂ`, so their images are coordinates, algebraically
independent together with `X` and the `t`'s. For purely transcendental extensions,
`ℂ(A)(Y_I) ∩ ℂ(A)(Y_J) = ℂ(A)(Y_{I∩J})`. Hence
`F_p ∩ Φ_j = ℂ(X, t_{≤j}, φ(S ∩ Θ_{≤j})) =: W_j`.

**Step 2 (the pieces, by the kind of level `j`'s variable `g_j`).** A level-`j` piece of an element
`v` with `φ(v) ∈ W_j` is a squarefree factor, over `Φ_{j−1}`, of `v`'s reduced numerator or
denominator as a polynomial in `g_j`, made monic. Its leading coefficient recurses to level `j − 1`.

- **(i) `j = 0`, `g_0 = x`.** `W_0 = ℂ(X)`, and every piece is a polynomial in `x` over `K₀`, so its
  image is in `ℂ(X) ⊆ F_p`. ✓
- **(ii) `g_j = t`, an exp generator.** `Θ_{≤j} = Θ_{<j}` and `φ(t) ∈ F_p`, so `W_j = W_{j−1}(t)`.
  Write `φ(v) = N(t)/D(t)` with `N` and `D` coprime over `W_{j−1}` and `D` monic.
  - Coprimality, monicity and Yun's decomposition (gcds and the `t`-derivative) are unchanged by the
    field extension `W_{j−1} ⊆ Φ_{j−1}`. So the reduced form over `Φ_{j−1}` is the same, and the
    pieces lie in `W_{j−1}[t]`.
  - The leading coefficient `lc(N)` lies in `W_{j−1}`, which is (i)–(iv) at `j − 1`. ✓
- **(iii) `g_j = θ`, an unsplit log generator.** `φ(θ) ∈ F_p`, so `θ ∈ S` and
  `S ∩ Θ_{≤j} = (S ∩ Θ_{<j}) ⊕ ℚθ` (the modular law), so `W_j = W_{j−1}(θ)`. Then as in (ii). ✓
- **(iv) `g_j = θ_u`, a witness generator.** `Θ_{≤j}/Θ_{<j}` is one-dimensional, so
  `S ∩ Θ_{≤j} = (S ∩ Θ_{<j})`, or `(S ∩ Θ_{<j}) ⊕ ℚλ₀` with `λ₀ = θ_u + μ` and `μ ∈ Θ_{<j}` (not
  necessarily in `S`).
  - *No extra direction:* `W_j = W_{j−1} ⊆ Φ_{j−1}`, so `v` has degree 0 in `θ_u`. It has no level-`j`
    pieces (`sqfPieces` drops degree 0), and its leading coefficient `v` recurses to `j − 1`. ✓
  - *An extra direction:* `W_j = W_{j−1}(λ₀)`, so `φ(v) = N(θ_u + μ)/D(θ_u + μ)` with `N` and `D` in
    `W_{j−1}[Y]`, coprime, `D` monic. The substitution `Y ↦ θ_u + μ` is a `Φ_{j−1}`-automorphism
    of `Φ_{j−1}[θ_u]`. It keeps degree, leading coefficient, coprimality and the `θ_u`-derivative,
    so Yun's output commutes with it. The pieces are `Pᵢ(θ_u + μ)`, where the `Pᵢ` are Yun's
    factors of `N` or `D` over `W_{j−1}`, with images `Pᵢ(φ(λ₀)) ∈ F_p`. `lc` is in `W_{j−1}`. ✓
- **(v) The exp generator's own piece** (`X` at its level, `Builder.lean`'s `b.base ++ [(X, true)]`):
  its image `φ(t) ∈ F_p`. ✓
- **(vi) `insertF`'s refinement** (`gcdMonic q p`, `q/g`, `p/g`). At level `j`, both `q` and `p`
  have images in `W_j`. A polynomial in `g_j` whose value lies in `W_{j−1}(γ)` (with `γ = t`, `θ`
  or `λ₀`, transcendental over `Φ_{j−1}`) is `Q(γ)` with `Q ∈ W_{j−1}[Y]`: its reduced form over
  `W_{j−1}` stays reduced over `Φ_{j−1}`, and a polynomial has denominator 1. In case (iv), every
  level-`j` piece is translated by the same `μ`, since `λ₀` is unique up to scaling. The monic gcd
  and exact quotients commute with the extension and with the translation, so `g`, `q/g` and `p/g`
  are `G(γ)` with `G ∈ W_{j−1}[Y]`. ✓
- **(vii) The single-piece split** (`[(_, 1)], [_]`): the argument itself becomes an unsplit
  generator, case (iii). ✓

**Monotonicity in time.** A piece formed at a split before `p` has its image in `F_{p′} ⊆ F_p`.
Level `j`'s variable is fixed once created, and `S` only grows. ✓

**Conclusion.** Every base piece's image lies in `F_p`. So in L5 (2b-ii),
`ŷ^{M′} = c·Π φ(ρⱼ)^{M′rⱼ}` has every `φ(ρⱼ) ∈ F_p`, `ŷ` is algebraic over `F_p`, `ChainTrans`
gives `ŷ ∈ F_p ⊆ Φ`, and purity in `Φ` (L2) gives the contradiction. No case fails.

**Its Lean dependencies.**

- gcd and Yun's algorithm commute with field homs (`gcdMonic_toPoly_eq_normalize_gcd`, mapped) and
  with `Y ↦ Y + μ`;
- the intersection of purely transcendental subfields generated by subsets of independent
  elements;
- the adapted basis;
- Step 0's induction over the walk.

**Not covered here, for 2b-ii.** Excluding `"repeat"` at a re-basing (`(1, p)` charged twice) needs
the ledger's exp-constant coordinates to stay integral across passes. This has no paper argument
yet; it is a risk for 2b-ii.

### Stage 2b split (the lead, 2026-11-28)

Raw estimates, with the triggers at the calibrated (×1.5) upper end:

| sub-stage | pieces | raw | trigger | midpoint checkpoint |
|---|---|---|---|---|
| **2b-i** | `M(r)(ℓ)` and its constants, logs: 300–600; the realization of partial states, witness generators included: 500–1,000; L2 (purity) with the base change (gcd, Yun under field homs and translations): 600–1,200; repair (a) beyond the base change (Step 0, the adapted basis, the intersections): 800–1,500; TB-S8a's walk induction and builder fact (its part (c) is the base change, counted once): 650–900 | 2,850–5,200 | **7,800** | ~3,900 |
| **2b-ii** | L3 + L4: 300–600; L5: 300–600; `undefined` and `κ₀² = 1`: 300–600; the `"repeat"` exclusion: 300–900; TB-S8's assembly and the statement check: 400–700 | 1,600–3,400 | **5,100** | ~2,550 |

2b-i is built on branch `adr55-stage2b`.

### Correction (2026-11-28): neither gap arises on `sfIn` inputs (stopped)

**My error.** Both gap reports said the failing inputs were in class. Neither report checked
`sfIn`, which TB-S8 assumes (`hsf`). Machine-checked (`0055-draft/s2b/Probe3.lean`, `#eval` over
`ℚ`):

- `sfIn` is `false` on both gap-1 examples. `((x − 1)eˣ + 1)²` and `((eˣ − 1)/x)²` add an exp value
  to a rational function, which is class `T`.
- `sfIn` is `true` on gap 2's example (`exp(½·log A₁) + exp(½·log A₂)`).

**Why neither gap arises in `sfIn`.** `sfShape` restricts the shapes:

- `P` is the rational functions of `x` over `K₀`;
- `F` is products and powers of `P`, `F` (exp values) and `C` (`x`-free constants);
- an exp's argument is `P`, `S` or `C`;
- a log's argument is `P`, `F` or `C`.

So by induction over the walk:

1. **Every log argument's value is `c·R(x)·Π t_j^{k_j}`:**
   - `c` is a `K′`-constant;
   - `R` is a rational function over `K₀`;
   - the `t_j` are exp generators.

   An exp value is `genE`'s `t`, or `rwE`'s `e^q·Π t^k·Π a^k`, where the `a` are log generators'
   arguments, which have this shape again, or level-0 pieces.
2. **Hence `decompLv`'s pieces are level-0 polynomials** (Yun's factors of `R`'s numerator and
   denominator) and, at exp levels, the radical `X` (with multiplicity). A log level has degree 0.
   `insertF`'s refinement keeps both kinds: gcds of level-0 polynomials, and `X` against the base's
   covered `X`. So every witness generator is `log u` for a squarefree `u ∈ K₀[x]`.
3. **Gap 1 does not arise.** Where `a` is defined at `r`, `a(r)` is finite and nonzero, and each `t`
   is analytic and nonzero there (exp of an analytic germ), so `R(r)` is finite and nonzero.
   `R`'s numerator and denominator are coprime over `ℂ`, because gcd commutes with `κ`. So no piece
   vanishes at `r`, and gcds of pieces don't either. `log u` has a primitive in `M(r)`
   (`exists_primitive_germ`), and the realization goes into `M(r)` itself, as planned.
4. **Gap 2 does not arise.** Each piece's image is in `ℂ(X) ⊆ F_p` (level 0) or is `φ(t) ∈ F_p`. The
   image can still be larger than `F_p` (gap 2's example creates `log x`), but L5 needs only
   `F_p ⊆ ℂ(φ(level))` and the pieces in `F_p`, and both hold. Repair (a)'s general argument
   (above) is correct but not needed in `sfIn`: there, it is item 1's shape lemma.

**Consequences.**

- Repair 1 (`M(r)(ℓ)`, `Risch/TB/LogExt.lean`, 193 lines, `e9c38e33`) is not needed.
- Repair (a) shrinks to the shape lemma, which is part of TB-S8a's walk induction.
- The "four repairs" recorded above should read two: the `"repeat"` refusal and the `buildCT`
  fallback.
- The 2b split and its triggers were set on the wrong premise; a re-estimate is below.

**Re-estimate of 2b** (raw):

| piece | lines |
|---|---|
| TB-S8a: the walk's shape invariant, with item 1 and the `x`-free builder fact; its part (c) reduces to level-0 pieces of symbol-free `R` | 800–1,300 |
| the realization of pass-1 states in `M(r)`, witness generators included | 500–1,000 |
| L2 (purity in `ℂ(φ(level))`, the base change to `ℂ`) | 500–1,000 |
| L3 + L4, L5 | 600–1,200 |
| `undefined` and `κ₀² = 1` | 300–600 |
| the `"repeat"` exclusion at re-basings (no paper argument yet) | 300–900 |
| assembly and the statement check | 400–700 |
| **total** | **3,400–6,700** |

**The lead's decisions (2026-11-28), verbatim:**

> Decisions: (1) return to the original 2b plan (realization into M(r);
> the sfIn shape lemma inside TB-S8a's walk induction), un-split, one
> trigger at 7,000 lines with the ~3,500 checkpoint. First write and
> record in the ADR the paper arguments for (i) no piece vanishing at r
> for sfIn inputs and (ii) excluding "repeat" at re-basings on in-class
> inputs; if either fails, stop. (2) Move LogExt.lean off the build
> branch into 0055-draft/ as a recorded artifact for the sfIn-widening
> follow-up. (3) Correct the ADR's "four repairs" to two (the "repeat"
> refusal and the buildCT fallback), recording that the earlier gap
> reports used inputs outside sfIn, with the lesson: counterexamples
> are checked against the statement's hypotheses (here sfIn) before
> being reported as gaps.

Done:

- (2) `LogExt.lean` is now `0055-draft/s2b/LogExt.lean`, a recorded artifact for the `sfIn`-widening
  follow-up, and is no longer imported;
- (3) the repair count is corrected above, with the lesson.

#### (i) No piece vanishes at `r` on `sfIn` inputs (the paper argument; holds)

Fix `κ`, `r` and a log subterm `log a` of an `sfIn` input defined in `cS r`.

1. **Shape** (induction over the walk, `sfShape`). `a`'s value is `c·R(x)·Π t_j^{k_j}`:
   - `c` is a `K′`-constant;
   - `R` is a rational function over `K₀`, since `P` values are rational functions of `x` over `K₀`
     and `C` values are `K′`-constants;
   - the `t_j` are exp generators;
   - an `rwE` value is `e^q·Π t^k·Π a′^k`, where the `a′` are log generators' arguments of the same
     shape or level-0 pieces, so the shape is preserved.
2. **Pieces.** `decompLv` at a log level sees degree 0 (no pieces). At an exp level it sees the
   monomial `t^m`, and Yun gives the piece `X` with multiplicity `|m|`. At level 0 it sees `c′·R`,
   and the pieces are Yun's factors of `R`'s numerator and denominator, made monic, so in
   `K₀[x]`. `insertLv` at an exp level meets the base's covered `X` (the gcd is `X`, no witness).
   At level 0 it produces gcds and exact quotients of level-0 pieces, which divide them. So every
   base piece is `X` at an exp level, or a divisor in `K₀[x]` of `R`'s numerator or denominator
   for some log argument.
3. **Nonvanishing.** `a`'s value `â` lies in `(cS r).P = E(A)`, so it is analytic and nonzero at
   `r`. Each `t_j`'s value is the exp of an argument in `A`, also analytic and nonzero. So
   `ĉ·κ(R) = â/Π t̂^k` is analytic and nonzero at `r`, with `ĉ ≠ 0`. `κ(R) = κ(N)/κ(D)` with `N`
   and `D` coprime over `ℂ`, because gcd commutes with the field hom `κ`. So `κ(N)(r) ≠ 0`, and
   `κ(D)(r) ≠ 0`: otherwise `κ(N)(r) = 0` too, a common root. Every divisor of `N` or `D` is
   therefore nonzero at `r`, and `X`'s image `t̂` is nonzero at `r`.

So every witness generator `log u` has `u`'s image analytic and nonzero at `r`, and
`exists_primitive_germ` gives its primitive in `M(r)`. ✓

#### (ii) Excluding `"repeat"` at re-basings on in-class inputs: FAILS (stopped)

**Counterexample, machine-checked** (`0055-draft/s2b/Probe4.lean`, `#eval` of `buildFQ` over
`FQ 1`, where `γ` is variable 1):

`e₀ = exp(L + γ) + exp(γ/2) + exp(½·L)`, with `L = log(e·x²)` and `e = exp(1)`. Results:

- `sfIn e₀ = true`;
- `buildFQ repT 1 e₀ = .error (.outOfScope "repeat")`;
- `passesC = (3, 2)`.

**The run** (traced by hand, consistent with `passesC`):

1. **Pass 1.**
   - `exp(1)`: a new entry `E₀`, `a = 1`. `L`: an unsplit `genL θ`.
   - `exp(L + γ)`: `Q = γ` is not in span, so a new entry `f`, `a = γ`.
   - `exp(γ/2)`: `Q = ½·a_f`, fractional on the exp entry `f` only, so a re-basing: `(1, p″)`
     is charged and `f`'s divisor becomes 2.
2. **Pass 2.**
   - `a_f = γ/2`; `exp(γ/2)` is `rwE`.
   - `exp(½·L)`: the coefficient `½` on the unsplit `θ` requests the split of `L`: `(2, ℓ)`.
3. **Pass 3.**
   - `L` is split: `L = 2θ_x + a_{E₀}`, since `κ = e` is `σ_{E₀}`.
   - So `exp(L + γ)` has `Q = 1 + γ`, a new `f` with `a_f = (1 + γ)/2` (divisor 2).
   - `exp(γ/2)`: `Q = γ/2 = a_f − ½·a_{E₀}`, fractional on the exp entry `E₀` only, so a re-basing
     at `p″` again: `"repeat"`.

**Mechanism.** A split shifts an exp node's constant by an integer multiple of another exp entry's
exponent. The entry that node created was divided at an earlier re-basing, so the shift becomes
fractional at the node that asked for the division.

**In class** (paper; `Defined` and `ChainTrans` are not machine-checked). Take `r > 0` and any `κ`
with `RealK`, where `γ` and `e·x²` are real. Every subterm is defined (`e·x² > 0` near `r`). The
exp and log values are `e`, `e^{γ/2}` (constants), `Lg(e·x²)` (transcendental), `e^{1+γ}·x²` and
`√e·x`, all in `F_p`, so `ChainTrans` holds.

**Consequence.** On an in-class `sfIn` input the builder refuses `outOfScope "repeat"`, so TB-S8
(`buildFQ_complete`) is false as stated. The refusal of option 2 was approved on the premise that
TB-S8 would show it never happens in class (the lead, 2026-11-27, "TB-S12a").

Without the refusal, by hand: a fourth pass divides `E₀` by 2, and then every coordinate at
`exp(γ/2)` is integral (`a_f − a_{E₀}`). So the signed-off `loopStep` would build this input in 4
passes, but it would charge `(1, p″)` twice, which is what the signed-off TB-S12a's invariant 3
excluded. This is not machine-checked: the pre-option-2 builder was not re-run.

Decisions for the lead (a definition or statement change). For example:

- charge a re-basing per ledger entry divided (the entry's creating position), not per requesting
  position, and re-prove the fuel bound;
- or bound re-basings differently;
- or exclude this case from the class.

**The lead's decision (2026-11-28), verbatim:**

> Decision: direction 1, made concrete. Re-basings are charged to (ledger
> entry, prime factor of the new divisor); prove the total is bounded by
> an input-computable measure (each divisor that can arise divides a
> denominator computed from e₀, e.g. the lcm of the walk's possible
> rational coefficients), and fuelOf grows by that measure, decided by
> the input, never the run. First: the paper argument in the ADR,
> including why Probe4's input now builds; record that the original
> signed TB-S12a invariant 3 was also false on this input. Then measure
> on the sample, both families and Probe4 (no answer change except
> Probe4 now building). Then restate TB-S12a/TB-S12, fuelOf and
> loopStep's charging as Lean texts, and stop for a short confirmation
> before building on them.

**The signed-off TB-S12a invariant 3 is also false on Probe4's input.** It said: "a re-basing at
`p` makes `p`'s exp-constant coordinates integral; later re-basings multiply an entry's divisor,
splits add only log-constant coordinates (`fr` unchanged)". In Probe4's pass 3, the split of `L`
adds `a_{E₀}` (an exp-entry coordinate, from `splitSym`'s `nE`) to `exp(L + γ)`'s constant. So
`exp(γ/2)`'s coordinates become `(−½, 1)` over `[a_{E₀}, a_f]`, and `(1, p″)` is charged a second
time. (By hand; the pre-option-2 builder was not re-run.)

#### The paper argument for the scheme as decided: not found (stopped before building)

1. **`(entry, prime)` without multiplicity repeats in class.** Take
   `e₀ = exp(γ) + exp(γ/2) + exp(γ/4)`: every subterm is `x`-free, so `sfIn` holds and the input is
   in class (constants). By hand:
   - pass 1: `exp(γ)` creates `f` (`a = γ`), and `exp(γ/2)` (`½` on `f`) divides `f` by 2;
   - pass 2: `a_f = γ/2`, and `exp(γ/4)` (`½` on `f`) divides `f` by 2 again.

   So `(f, 2)` is charged twice. (The current builder charges `(1, p)` per requesting position and
   builds this input.)
2. **With multiplicity** (`(entry, k)` for the `k`-th prime factor of the entry's divisor), the
   fuel needs a bound `d_{p′} | D(e₀)`. A divisor is a product of denominators of coordinates of the
   walk's constants `Q_p` over the greedy basis of entries. The `Q_p` change across passes in two
   ways:
   - by Probe4's mechanism (a split adds `nE·a_e`, integral, which the entry's divisor makes
     fractional);
   - by `genE`'s `try1`/`try2` choice, which can flip once entries are divided: a log value's
     constant then shifts by `m/N` (`rwL`'s `N`).

   A bound computable from `e₀` would need a lattice-index bound over all of these: no short
   argument, and a long Lean proof.

#### A proposal instead (a TB-D5 change; the lead's decision): re-basing never repeats, it falls back

When a re-basing at `p` was already charged, take `newE` instead (a new exp entry for `e^Q`), as the
builder already does when a constant is fractional on a log entry.

- The ledger is then not free. `ranGen` is gated on `ledgerFreeB`, so that certificate's generic
  answer claims nothing (decision 1).
- Nothing is refused.

The text (`Builder.lean`, `bstep`'s re-basing branch):

```lean
              else if !(fr.any (fun j => match L.getD j.1 (.expK 0 0) with
                  | .logK .. => true | _ => false)) && !(rn.charged.contains (1, p)) then
                .rescaleE (fr.map fun j => (b.epos.getD j.1 0, (rr j).den)) p b
              else
                newE
```

**Paper argument.**

- **Re-basing is fresh by construction.** `bstep` requests `.rescaleE … p` only when `(1, p)` is
  not charged, so `loopStep`'s `fresh [(1, p)]` holds and the `"repeat"` branch for re-basings is
  unreachable on every input.
- **The statements are unchanged.** The charged list keeps its kinds and positions, so TB-S12a,
  TB-S12b, TB-S12c, TB-S12 and `fuelOf` keep their current texts. The proofs need one more case:
  `bstep`'s new condition gives freshness (`loopStep_inr`'s re-basing case).
- **TB-S8 loses this obligation.** `"repeat"` remains possible only at a tower rescale `(0, p)` and
  a split `(2, ·)`:
  - splits are fresh by construction: `rescaleS` lists unsplit positions, deduplicated, and
    `(2, g)` is charged exactly when `g` joins `splitAt` (a syntactic invariant of `Reached`);
  - tower rescales do not happen in class (L5, 2b's plan).
- **Probe4's input builds.** Passes 1 and 2 are as before. In pass 3, at `exp(γ/2)`, `(1, p″)` is
  charged, so the builder takes `newE`: a new entry `e^{γ/2}`, and the walk ends. That gives a
  certificate with a non-free ledger, so its generic answer claims nothing.
- **Expected measurement.** No answer change on the sample and families. Adding the refusal
  (`4f587da8`) changed no answer, so no sample input reaches a second re-basing at a position, and
  the fallback replaces only that case. Probe4 changes from `outOfScope "repeat"` to a built
  certificate. The measurement is not run until the lead chooses.

**The lead's decision (2026-11-28), verbatim:**

> Adopt the fallback: in bstep's re-basing branch, a second re-basing
> request at the same position takes newE (a new exp entry) instead of
> restarting (TB-D5 changes; no statement does). Record: TB-S12a's
> signed invariant 3 was false on Probe4 (splits can add an exp-entry
> coordinate); the (entry, prime) scheme was set aside because it
> repeats in class without multiplicity (exp(γ) + exp(γ/2) + exp(γ/4))
> and has no divisor bound with it; inputs taking the fallback get a
> non-free ledger, so their generic answer claims nothing: a known
> answer-level limitation for S2b, in notes/known-debt.md. Measure on
> the sample, both families and Probe4: no answer change except Probe4
> now building, and report how many inputs take the fallback. Then
> continue 2b (TB-S12a/TB-S12's extra case, TB-S8a, L2, L3 + L4, L5,
> TB-S8) under the 7,000 trigger and 3,500 checkpoint.

**Recorded, as the lead asked:**

- TB-S12a's signed invariant 3 was false on Probe4's input, because a split can add an exp-entry
  coordinate (above);
- the `(entry, prime)` scheme was set aside: it repeats in class without multiplicity
  (`exp(γ) + exp(γ/2) + exp(γ/4)`), and with multiplicity it has no divisor bound (above);
- inputs that take the fallback get a non-free ledger, so their generic answer claims nothing. This
  is a known answer-level limitation for S2b: `notes/known-debt.md` § 27 (renumbered from 26 at the merge with main, where 26 was taken).

**The change (TB-D5, `bstep`).** The re-basing branch's condition gains
`&& !(rn.charged.contains (1, p))`; otherwise it takes `newE`. The existing proofs (L17, Fuel,
Absorbed, Run1) build unchanged, and `lake build Risch` passes. The statement check is regenerated
(the `bstep` pin), with one new negative control: the condition removed must not compile.

**Measured (2026-11-28).** The families F0–F2 and G0–G5 have every log identical to the previous run
(diff 0). Probe4's input now builds (`ok`, 4 passes, 3 charges; `0055-draft/s2b/Probe4_fallback.out`).
The 200-entry sample is still running (`p_tbdraft_s2bfb.jsonl`). In the previous sample runs
(`s2fb`, `s2rep`), no entry refused `"repeat"`, so no completed entry is expected to take the
fallback.

### Stage 2b progress, and TB-S8 is false on a sign (stopped, 2026-11-28)

**Proved since the split decision** (branch `adr55-stage2b`; no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound`; `lake build Risch` passes; 1,956 Lean lines against the merge base):

- `Fuel.lean`: re-basings and splits never refuse `"repeat"` (`loopStep_rescaleE`,
  `loopStep_rescaleS`, `reached_split`); only a tower rescale can;
- `BaseChange.lean`: gcd, Yun, `decompLv` and `splitIn` commute with field homs (`yun_polyMapF`,
  `decompLv_mapF`, `decompLv_cst_mul`, `splitIn_lifts`, `decompLv_lifts`);
- `SF.lean`: **TB-S8a**, `Risch.TB.sfIn_towerSF`, in the signed-off text. The proof uses:
  - `TLift`: the derivation and the `w`'s commute with the coefficient map;
  - the walk invariant `ValOK`/`SInv` by `sfShape` class, kept by every visit and every builder step
    (`visit_SInv`, `bstep_go_sinv`, `bpass_go_sinv`);
  - `towEq` for descent certificates and `pass1_replay` for descent-free ones.

**Why stopped.** The remaining TB-S8 work needs actual values tied exactly to formal ones (the
`undefined` exits). Checking that first found a counterexample. Machine-checked
(`0055-draft/s2b/Probe5.lean`, `#eval` over `FQ 0`):

`e₀ = inv(exp(½·log(x²)) − x)`. Results:

- `sfIn e₀ = true`;
- `buildFQ` returns `ok` on `exp(½·log(x²))` alone, and `.error .undefined` on `e₀`;
- `passesC = (2, 1)`.

**What happens.** The coefficient `½` on `log(x²)`'s generator requests the split, so
`log(x²) = 2·θ_x` with the witness generator `θ_x = log x`. The exp then has the formal value `x`,
so `exp(½·log(x²)) − x` is formally 0, and `inv` refuses `undefined`.

**In class** (paper; `Defined` and `ChainTrans` are not machine-checked). Take `r = −1`. Then `x²` is
positive near `r`, so `log(x²)` is defined, and its value `Lg(x²)` is transcendental over `ℂ(X)`. Its
half lies in `A`, and `exp(½·Lg(x²)) = |x| = −x` lies in `ℂ(X)`. So `exp(½·log(x²)) − x = −2x ≠ 0`
near `r`, `inv` is defined, and `ChainTrans` holds. The builder therefore refuses `undefined` on an
in-class `sfIn` input:

- **TB-S8 is false** (no certificate);
- **TB-S6's `undefined` clause is false** too: its meaning is "defined in no `cS r` at real
  parameter values", and this input is defined at `r = −1`.

**Cause.** The split's witness generators are logs of pieces (`log x`). At real points where a piece
is negative they do not exist in `cS r`, and `log(x²) = 2·log|x|`, not `2·log x`. The formal values
then lose a sign (`exp(½·log(x²))` is `|x|`, not `x`), so a formal zero need not be an actual zero.
This is the same sign issue the ledger's absolute flags handle for log constants (`Lg(b²)`), with no
counterpart for witness generators. The soundness theorems exclude witness generators (`hW`), which
is why it surfaced only now.

**Options for the lead** (each a definition or statement change). For example:

- the witness generators read as `log|u|`, with sign bookkeeping as for absolute ledger entries,
  which TB-S1's walk would need to cover;
- `undefined` refused only without witness generators, else `outOfScope` (TB-S8 still fails on
  this input);
- or the class restricted (for example to points where every split piece is positive), a statement
  change to TB-S8 and the interface's `complete`.

**The lead's request (2026-11-28), verbatim:**

> Before deciding, a short design spike (no library changes): option 1
> made concrete: witness generators realized as log|u| (same derivative
> u′/u, so the tower's algebra is unchanged), with exp(k·θ_u) =
> (ε_u·u)^k for a formal sign constant ε_u (value ±1 fixed by the
> realization point), recorded as a ledger entry of a new kind. Report:
> (1) the paper argument that TB-S8 and TB-S6's undefined clause then
> hold, including Probe5 building; (2) how ε's relation ε² = 1 is used
> (at realization only, or also by the builder); (3) measured on the
> sample and families: how many inputs would gain sign entries and so
> get non-free ledgers (answers claiming nothing), versus today;
> (4) any alternative you find cheaper. Then stop for my decision.

#### Design spike: signs of witness generators (2026-11-28; no library changes)

**(1) Option 1: the paper argument.**

- **The change.**
  - A witness push for a piece `u` becomes the step `log(σ_j·u)`: `σ_j` is a fresh symbol, and a
    ledger entry of a new kind says `σ_j² = 1`.
  - The derivative is unchanged (`(σu)′/(σu) = u′/u`), so the tower's algebra is unchanged. But the
    radical is now `σ_j·u`, so every exp rewrite gives `exp(k·θ_u) = (σ_j·u)^k` with no change to
    `rwE`.
  - At a real point `r`, `u` is real, analytic and nonzero (argument (i); `κ` is real), so it has a
    sign `ε_u`. The realization sends `θ_u ↦ Lg(ε_u·u)` (`ε_u·u ∈ P`) and `σ_j ↦ ε_u`.
- **Exactness.** Every formal value then maps to its actual value:
  - `E(θ_u) = ε_u·u`, which is the image of the radical;
  - the log values `Lg(a) = Σ eᵢ·Lg(εᵢ·uᵢ) + Lg|c|` are principal real logs of positive germs, so
    they are additive, and the absolute flags handle the constant;
  - the specialization is the partial walk's (`LocalSpec`, as TB-S2a), extended by the witness steps
    (`extend_log`, with `τ = Lg(ε·u)`).
- **The `undefined` exits.** A formal zero at an `inv`, `zpow` or `log` argument specializes to an
  actual zero, which `Defined` excludes. So:
  - TB-S8 has no `undefined` exit on in-class inputs;
  - TB-S6's meaning ("defined at no real point") holds, since the formal zero is a zero at every
    point.

  The `κ₀² = 1` branch is as before (`not_neg_mem_P`).
- **Probe5 builds.** The witness push for `x` gives the step `log(σx)`, so `log(x²) = 2θ + λ`, where
  `λ` is a log entry for `κ₀ = σ⁻²`. Then `exp(½·log(x²))` has the value `σ·x` up to `E(λ/2)`, and
  `inv(σx − x)` is formally nonzero. At `r = −1`, with `σ ↦ −1`, the value is `−x`, which is right.
- **The cost.** One symbol per witness generator. `J = nEL e₀` has one slot per exp/log position, and
  one split can produce several pieces, so `J` must grow, by a bound computable from the input (for
  example the `x`-degree of the log arguments). `J` appears in the signed statements' types
  (`FQ (k + nEL e₀)` in TB-S6, S7, S8, S8a and `TowerBuilderFQ`), so this is an interface and
  statement change. The other changes are a TB-D3/TB-D4 change (the `genW` annotation carries the
  sign symbol's index; `visitC` pushes `log(σ·u)`) and a new ledger kind.

**(2) Where `ε² = 1` is used.** Only at realization (`σ ↦ ±1`). The builder cannot use it: `K′` is a
field, and in a field `σ² = 1` forces `σ = ±1`, a sign the builder cannot know. So `σ` stays a free
symbol in the builder, and expressions such as `κ₀ = σ⁻²` get ordinary log entries (still one per
log position). The cost of the relation is the new ledger kind's meaning, read only by the
realization.

**(3) Measured** (the families: the spike's runner files under `~/scratch/adr55/s2b/spike/`, at
`96e3628c`; the sample: the runner's `nW` field in the last full run, `p_tbdraft_s2fb.jsonl`, and in the
current one so far).

| | inputs | built | with a witness generator | would gain a sign entry (an odd exponent on a witness generator) | of those, free ledgers today |
|---|---|---|---|---|---|
| families (F0–F2, G0–G5) | 1,593 | 1,558 | 15 | 14 | 8 |
| sample | 200 | 164 | 0 | 0 | 0 |

Every input with a witness generator is already answered `withW` (`integrateC`), whose meaning is
`True`: it claims nothing whatever its ledger. **So neither option changes any answer's claim**;
only the 8 family certificates' ledger-freedom flag would change.

**(4) A cheaper alternative: branch entries, no new symbols.**

- **The change.** Realize a witness generator as a complex logarithm of `u` near `r` (any analytic
  branch; `u` is analytic and nonzero at `r`, argument (i)). Then `exp(θ_u) = u` exactly: no sign
  symbol, and `exp(k·θ_u) = u^k` with complex exp.
- **What it costs.** The branch shows up only in log rewrites that use a witness generator, as an
  offset in `2πiℤ` (`Lg(x⁴) = 4·θ_x − 4πi` at `r < 0`). The rule (a TB-D5 change in `logConstAnn`):
  a log rewrite whose exponent vector touches a witness generator always gets its own fresh log
  entry for its `κ₀`, even `κ₀ = 1`. That entry's symbol stands for some logarithm of `κ₀` (the
  branch offset included), read only by the realization. It is at most one entry per log position,
  so it fits `J = nEL e₀`.
- **Probe5 builds.**
  - `log(x²) = 2θ_x + λ` (`λ` a fresh entry, `κ₀ = 1`);
  - `exp(½·log(x²))` has `Q = λ/2`, fractional on a log entry, so `newE` gives `σₑ = E(λ/2)`, and
    the value is `σₑ·x`;
  - `inv(σₑx − x)` is formally nonzero;
  - at `r = −1`: `λ ↦ −2πi` and `σₑ ↦ −1`, so the value is `−x`.
- **The `undefined` exits** are as in (1): exact specialization, with complex exp and log on germs
  in place of `S.E` and `S.Lg` for the witness parts.
- **Unchanged:** no signed statement, interface, `J`, checker or ledger kind changes. The entry's
  relaxed meaning matters only for certificates with a witness generator, which claim nothing
  (`withW`); TB-S1, S2, S7 and S10–S11 exclude them (`hW`).
- **Answers:** none changes. The same 15 family inputs (at most) gain an entry (`b = 1` is torsion,
  so `ledgerFreeB` turns false); they already claim nothing.
- **To check before building:** that `logConstAnn`'s other branches (`logRel`, `κ₀² = 1`) are bypassed
  for these rewrites, which needs a paper check of TB-S12's charging (none expected: no restart is
  added); and that the realization's complex-exp bookkeeping for `rwE` matches `combB`'s constants.

**Recommendation: (4).** It removes the counterexample with one builder change (TB-D5), no
statement or interface change, and changes no answer.

**The lead's decision (2026-11-28), verbatim:**

> Decision: alternative (4): witness generators realized as complex
> logarithms of u near r (exp(θ_u) = u exactly); in logConstAnn, a log
> rewrite using a witness generator always gets its own fresh log entry
> standing for some logarithm, branch offset included (TB-D5; at most
> one per log position, J unchanged; no statement, interface, checker
> or ledger-kind change). First, on paper in the ADR: (a) the new
> entries add no restarts (TB-S12's charging unaffected); (b) the
> complex-exp bookkeeping for exp rewrites matches the ledger's
> constants; if either fails, stop. Then build it, Probe5 as a guard
> (it builds, and σₑ ↦ −1 at r = −1), measure (no answer change; report
> the families' ledger flags), and continue 2b under the 7,000 trigger.

**The rule (TB-D5, `logConstAnn`).** If the rewrite's exponent vector `k` has a nonzero coordinate
on a witness generator, the builder appends a fresh entry `logK i 1 κ false` (`i = L.length`,
`κ = vᴺ / Π ρ^k`, the whole constant, with no `splitSym` or `logRel`), and the rewrite is
`rwL N k (unitV … i 1)`. Otherwise everything is unchanged. A generator's kind is read from the
visits (the `j`-th pushing annotation is the `j`-th generator).

#### (a) The new entries add no restarts (holds)

A restart comes from one of three requests: a tower rescale, a split or a re-basing.

- **Tower rescales and splits** are decided by the coefficients of `D v` over the tower's `w`'s at
  an exp node (`spanQS T.w (T.D v)`). The ledger does not enter:
  - the tower's steps change only by constants (`genE`'s `q`, chosen through `solveZ` over the
    ledger, has derivative 0);
  - every value's derivative is unchanged.

  So these requests are the same as before.
- **Re-basings** are decided by the coordinates of an exp node's constant `Q` over the ledger
  (`spanQS` over the entries' exponents; `rescaleE` only when every fractional coordinate is on an
  exp entry). Compare the runs with and without the rule: the fresh entries' symbols `λ` occur only
  in their own entries and, linearly (`Q` is additive in the log values), in later constants and in
  the exp entries made from them. Sending every `λ ↦ 0` is a `ℚ`-linear map from the new run's
  constants and entries to the old run's. So:
  - `Q` is in the new span iff it is in the old span, so `newE` versus "in span" is unchanged;
  - the exp entries' coordinates are the old ones (`spanQS`'s solution is the pivoted one, and each
    `λ` column is independent: its symbol is fresh);
  - a `λ` coordinate can only add a fractional coordinate on a log entry, and that sends the node
    to `newE`, which is not a restart.

  So a re-basing request either stays as it was or becomes `newE`; no restart is added.

The fuel argument (TB-S12) is structural: fresh charges, each bounded by its kind and position. It
does not depend on these choices. The ledger stays within `J = nEL e₀`: one entry at most per exp or
log position, as before (`bstep_go_grow`).

#### (b) The complex-exp bookkeeping for exp rewrites matches the ledger's constants (holds)

**The realization at a real point** (no `S.E` or `S.Lg` on the witness parts):

- a witness generator `θ_u ↦ ℓ_u`, an analytic logarithm of `u` near `r` (`u` is analytic and nonzero
  at `r` by argument (i), so `cexp(ℓ_u) = u`);
- an unsplit log generator `↦ Lg(â)` (principal: `â ∈ P`);
- an exp generator `↦ E(v̂)`;
- a fresh entry's symbol `↦ λ̂ := (N·v̂_log − Σ kⱼ·θ̂ⱼ)`, the log node's actual value against the
  rewrite (with `c = 1`). By construction `cexp(λ̂) = κ̂ = b̂`.

**An exp rewrite's value.** The formal value is `radProdK k rad · cst(combB σ L m)`, from the
identity `v = combZ k θ + Q` with `Q = combA σ L m − shK k` (pass 1: no shifts). The actual value is
`S.E(v̂)` with `v̂ ∈ A` (`Defined`), and `S.E = cexp` on `A`. Since `cexp` is a homomorphism
`(germs, +) → (germs, ×)` with no branch condition,

`cexp(v̂) = Π cexp(θ̂ⱼ)^{kⱼ} · Π cexp(âᵢ)^{mᵢ}`.

**Each factor is the image of the formal one:**

- `cexp(θ̂ⱼ)` is the radical's image:
  - an exp generator: `cexp(arg) = t̂`;
  - an unsplit log generator: `cexp(Lg â) = â`;
  - a witness generator: `cexp(ℓ_u) = u`;
- `cexp(âᵢ)` is the entry's `b`-side, which is what `combB` multiplies:
  - an exp entry: `σ = E(a)`;
  - a principal log entry: `cexp(c·Lg(b)/c) = b`;
  - a fresh entry: `cexp(λ̂) = κ̂`;
  - an absolute entry: `Lg(b²)/2` with `cexp = ±b`. The flag's existing rule (`absEven`: even
    coefficients only) makes the sign disappear, as before.

So the formal value specializes to the actual value exactly. The log rewrites hold by the choice of
`λ̂`, and their other entries are as before. The only new ingredient is complex exp and log on germs
for the witness parts. It is used only by TB-S8/TB-S6's realization, since certificates with a
witness generator claim nothing (`withW`).

Both checks hold; building.

**Built (`d614f7c7`).**

- **The rule:** `logConstAnn`'s new first branch; its copy `logConstAnn'` and the L17 lemmas are
  updated (`loneAt_unit`, `unitV_last`, `combB_zeros`). `lake build Risch` passes.
- **Probe5 builds.** It is a permanent guard in `Test/Adr55Build1.lean`, with ledger
  `[logK 0 1 1, expK 1 σ₀/2]`: the fresh entry `σ₀` for `κ = 1`, and `σ₁ = E(σ₀/2)`. At `r = −1`,
  `σ₀ ↦ −2πi` and `σ₁ ↦ −1` (paper).
- **The statement check** is regenerated (the `logConstAnn` pin), with a new negative control (the
  rule removed). `scripts/test_adr55_statements.py` passes: 45 perturbed copies and 6 texts rejected,
  and the refuse-everything builder rejected at `complete` only.

**Measured (the families, against the spike's run at `96e3628c`; runner files under
`~/scratch/adr55/s2b/spike2/`).** Of 1,593 entries, 1,584 are identical. The 9 that differ are
exactly the entries where the rule fires, all with a witness generator:

| family entry | before | after |
|---|---|---|
| G0 144, G0 462, G1 763, G3 441, G2 602 | `abs n=1 L=0`, free | `gen n=1 L=2`, not free |
| G3 897 | `abs n=2 L=0`, free | `gen n=2 L=2`, not free |
| G5 899 | `abs n=1 L=0`, free | `gen n=1 L=3`, not free |
| G0 588 | `gen n=1 L=1`, free | `gen n=1 L=3`, not free |
| G2 902 | `gen n=1 L=2`, free | `gen n=1 L=4`, not free |

- **Ledger flags:** all 9 go from a free ledger to a non-free one (the fresh entry's `b = 1` is
  torsion), and 7 lose their descent. A plausible cause: the positivity witness (`findPosW`) finds
  none for the exact entry with `b = 1`, so the descent is dropped; not investigated.
- **Answers:** none changes. All 9 have a witness generator, so `integrateC` answers `withW` (meaning
  `True`) before and after; no `integral`/`notElementary` flip.
- **Sample:** no answered entry has a witness generator (`nW = 0` in all 164 of the last full run), so
  the rule cannot fire there.

#### Exact specialization under alternative (4): one gap in the rule (stopped, 2026-11-28)

**Why it matters.** TB-S8's `undefined` exits need a formal zero to be an actual zero. The route is an
exact specialization of pass states: the formal values map to the actual germs, the symbols included.
Under alternative (4) this holds for every rewrite the rule covers ((b) above), but not for one other
kind of rewrite.

**The gap.** A log rewrite that does not touch a witness generator can still pick up, through
`splitSym`, an exp entry made from a fresh branch entry. Example: the input contains
`exp(½·log(x²))`, which creates the branch entry `λ` and then the exp entry `σₑ = E(λ/2)`, and also
`A₁ = log(exp(½·log(x²))·(−1)·x⁻¹)`.

- `A₁`'s argument is formally `−σₑ`, a constant, so its rewrite has `k = 0`, and the rule does not
  fire. `splitSym` gives `κ₀ = −1` with exponent 1 on `σₑ`, and a witness generator is present, so
  the `κ₀² = 1` branch applies, and the formal value is `a_{σₑ} = λ/2`.
- At `r = −1`, `λ ↦ −2πi` (forced by `exp(½·log(x²)) = −x`), so the formal value maps to `−πi`. The
  actual value is `Lg(1) = 0`. No choice of symbol values makes both `exp(½·log(x²))` and `A₁` exact.

**Machine-checked** (`0055-draft/s2b/Probe6.lean`, `#eval` over `FQ 0`):

`e₁ = inv(exp(½·log(x²))·x⁻¹ − exp(A₁))`. Results:

- `sfIn e₁ = true` and `buildFQ` returns `ok`;
- the ledger is `[logK 0 1 1, expK 1 σ₀/2, expK 2 σ₀/2]`: `λ`, then `σₑ = E(λ/2)`, then a fresh
  `σ_f = E(λ/2)` for `exp(A₁)`;
- `A₁`'s rewrite adds no entry: it reuses `σₑ`, so its formal value is `λ/2`.

So the two exp values are formally `σₑ` and `σ_f`, distinct, and no formal zero forms. At `r = −1`
their actual values are `−1` and `1`.

**No counterexample found.** A wrong `undefined` needs a formal zero whose actual value is nonzero,
so a second value with the formal part `λ/2` and a different offset. In the cases I tried, that
second value always got a fresh symbol, because:

- a rewrite touching a witness generator gets a fresh entry (the rule);
- an exp node whose constant is an odd multiple of `λ/2` gets a fresh `newE`: `spanQS`'s pivot is the
  earlier entry `λ`, with a fractional coordinate;
- an even multiple `n·(λ/2)` reads `λ`'s entry, whose `b = 1`, so its value is 1, which is exact.

So TB-S8 may well hold, but the exact-specialization proof does not go through. A refined invariant
(values exact up to an offset determined by the run) would be new, uncalibrated work.

**A fix (a TB-D5 extension of the same rule, for the lead).** Once the run has a witness generator,
every log rewrite gets its own fresh entry for its whole `κ`:

- no `splitSym`, `logRel` or `κ₀² = 1` branch after the first witness generator;
- before it, everything is unchanged.

Then:

- every log entry after the first witness generator stands for the actual offset at its own node;
- every earlier entry is principal, with a positive `κ₀` as before;
- the specialization is exact, and the `κ₀² = 1` branch is reached only without witness
  generators, where the existing `not_neg_mem_P` argument applies;
- it fits `J` (at most one entry per log position);
- it changes no answer: it fires only on runs with a witness generator, and those certificates are
  `withW` and claim nothing.

The measurement is expected to show the same family entries (at most the 15 with a witness
generator) gaining entries.

**Stage 2b stands at about 2,130 Lean lines.**

#### The lead's decision on the gap (2026-11-28), verbatim

> Decision: the extended rule: once a run has a witness generator, every log rewrite gets its own
> fresh entry for its whole constant (TB-D5; before the first witness generator nothing changes,
> keeping the κ₀² = 1 branch's not_neg_mem_P argument). Prove the exact specialization on it; keep
> Probe6 as a guard. Check why the 7 family entries lost their descent (confirm or correct the
> positivity-witness guess) and record it. Measure again: no answer change. Continue 2b under the
> 7,000 trigger and the 3,500 checkpoint.

**Built (`71a8a620`).**

- **The rule.** `logConstAnn`'s first branch now fires whenever the run's annotations contain a
  `genW`, not only when the rewrite itself uses one. The copy `logConstAnn'` in `L17.lean` has the
  same change, and its lemmas still close. `lake build Risch` passes.
- **Probe6 is a permanent guard** in `Test/Adr55Build1.lean`: `sfIn`, it builds, and the ledger has
  two log entries (`A₁` gets its own entry).
- **The statement check** is regenerated (the `logConstAnn` pin). The rule's negative control now
  replaces the condition together with the `if L.length < cf.J then` line after it, because the
  condition's text also occurs in the `κ₀² = 1` branch. `scripts/test_adr55_statements.py` passes:
  45 perturbed copies and 6 texts rejected, and the refuse-everything builder rejected at `complete`
  only.

**Why 7 family entries lost their descent under alternative (4).** This was diagnosed with `#eval` on
each entry against `71a8a620` (`~/scratch/adr55/s2b/diag/`). In every case the fresh entry has
`b = 1`, the mirror `m0` exists, and the tower matches (`towEq`). The guess is **confirmed for 6
entries and corrected for 1**:

| family entries | cause |
|---|---|
| G0 144, G0 462, G2 602, G3 441, G3 897 | **No positivity witness.** The one exact log entry (`b = 1`) has no witness. The ratio condition holds: the log argument's constant is 1, and `q = 1 > 0` for every odd `n` tried. The atom condition fails: the argument's atoms are `x` (repeated), and `posAtom` accepts a non-`exp` atom `t` only when `log t` is a subterm, which `log x` is not here. |
| G1 763 | **No positivity witness**, for the same reason; the failing atoms are sums (`add`). |
| G5 899 | **Not positivity.** Both exact log entries have witnesses (`posOK` holds). The mirror check fails instead: the ledgers differ at the exp entry, whose argument in the main pass is the mirror's plus `σ₀/2`, where `σ₀` is the fresh log entry's symbol. This is Probe5's shape (`σ₁ = E(σ₀/2)`). The mirror over `K₀` has no symbols, so it cannot carry `σ₀`. The ledger comparison and the top-value comparison both fail. |

Before alternative (4), all 7 had `L = 0`: the log of a constant-1 argument made no entry, so there
was nothing to witness and nothing for the mirror to miss. In every case the descent is lost for
want of a check the checker requires (`posOK`, or the mirror's equality); no check is weakened.
The answers are unaffected (`withW`).

#### The exact specialization needs symbol values in creation order (2026-11-28)

TB-S8 and TB-S6's `undefined` clause both need the same thing. Take a `loopA` pass that refuses
`undefined`, and suppose the input is `Defined` at some `(κ, r)`. A specialization of the pass's
prefix must send every visited value to the actual germ. The formal zero then becomes an actual
zero, which contradicts `Defined`. (TB-S6's clause, `¬ ValidC e₀`, is claimed for every input, not
only `sfIn` ones.)

Two facts from reading the builder:

- **Only `loopA`'s passes refuse `undefined`.** Each pass starts with an empty ledger and zero shifts
  (`bpass … [] [] (some [])`, and `loopA` never sets `rn.shift`). The shifts pass (pass 2) starts
  from pass 1's whole ledger with nonzero shifts, but `buildCT` falls back to `c1` whenever it fails.
  So inside a refusing pass, ledger entries and their symbols are created in order, and every
  generator's shift is `0`.
- **A ledger entry's constant can involve earlier entries' symbols, even without a witness
  generator.** This was machine-checked (`0055-draft/s2b/Probe7.lean`): `x·log(1 + exp 2)` is
  `sfIn`, builds with no `genW`, and has the ledger `[expK 0 2, logK 1 1 (1 + σ₀)]`. Probe5's
  `expK 1 σ₀/2` is the same shape under alternative (4).

So `walk_specInv`'s hypothesis `LedgerDefined` (every entry's constants come from `ι(K₀)`) fails on
in-class inputs. The stage-2b plan relied on it ("the Spec2 `walk_specInv` pattern"). The symbol
values have to be defined in creation order instead: `s₀ = E(2)`, then `s₁ = Lg(1 + s₀)`. Under
alternative (4), a fresh entry's value is the actual offset at its node, computed from the
generators' values so far.

That is well defined only if each entry's constants, and each visit's annotation constants, lie in
`Fₜ`, the subfield generated by `ι(K₀)` and the symbols already created, `σ_{<t}`. Then `ψ` on them
depends only on `s_{<t}`. Proving this needs a **support invariant on pass states**: every value,
tower datum and ledger constant lifts along the inclusion `Fₜ → K'`, where `t` is the current ledger
length. This is a lifting argument, like TB-S8a's (`SInv`, `TLift`), but for every value rather than
only the symbol-free shapes, and along a field that grows with the ledger. BaseChange.lean's lemmas
(gcd, Yun, `decompLv` and `splitIn` commute with field homs) apply to the inclusion directly.

**Estimate.** The support invariant: 800–1,200 lines. The triangular construction of `P0`: about 300.
The specialization invariant (cS r for the values, `expAn` on `AnG` for the identities; the `genW`
case; the `rwL` cases): about 700. The `undefined` exits, including `κ₀² = 1`: about 300. That is
2,100–2,500 for this part. With L3 + L4, L5 and the assembly (2,000–2,500), stage 2b would end at
6,300–7,200 lines, against the 7,000 trigger. Stage 2b stands at about 2,200 lines.

#### The lead's decision (2026-11-28), verbatim

> Go: the support invariant on pass states (each pass's ledger and
> shifts built only from K₀ and the symbols created so far), symbol
> values defined in creation order; Probe7 as a guard. Trigger stays at
> 7,000; report at the ~3,500 checkpoint with a re-projection. Compare
> the family re-measurement with the earlier run when it finishes
> (answers and ledger flags) and report with the fallback sample run.

#### The support invariant: built (`f7ce46f0`, `cdf9e886`)

- **Probe7 is a permanent guard** (`2802f35f`, `Test/Adr55Build1.lean`): it is `sfIn`, builds with
  no `genW`, and has the ledger `[expK 0 2, logK 1 1 (1 + σ₀)]`. A negative control (`b = 1 + 2σ₀`)
  fails the guard.
- **`Risch/TB/Support.lean`** (about 900 lines, within the 800–1,200 estimate), along any field hom
  `φ : F →+* K`:
  - `SupS`: the tower and the visited values are images, and the shifts are in `φ`'s range;
  - `LedC`: each entry's own constants (`c` and `b` of a log entry, `a` of an exp entry) are in
    range, and its index equals its position;
  - `SymF`: the first `n` symbols are in range.

  The theorems:
  - **`bstep_sup`**: every builder step's carried state keeps `LedC` using the old symbols alone, and
    is supported once its own symbols are. New constants come from three places: `constOfK` of
    lifted data (`cst_mem_range`, `constOfK_mem_range`), `splitSym`'s checked `κ₀ = κ / Πσⱼ^{nⱼ}`
    (`logConstAnn_sup`), and the visits' own checks (`q − shK = combA`).
  - **`bpass_go_pinv`**: for a family of subfields `Fs t`, a state with at most `t` entries is
    supported along `Fs t`, and entry `i`'s constants lie in `Fs i`. A pass either ends in such a
    state, or its result is a step from one (the refusing step).

  Axioms: `propext`, `Classical.choice`, `Quot.sound`. `lake build Risch` passes.

#### Family re-measurement under the extended rule (`71a8a620`)

All nine family logs (`~/scratch/adr55/s2b/spike3/logs/`) are **byte-identical** to the
alternative-(4) run at `d614f7c7` (`spike2`). Compared with the run before alternative (4)
(`spike`), the same 9 entries differ as recorded above.

- **Ledger flags:** unchanged from alternative (4). The 9 entries are not free. 7 have no descent, for
  the reasons diagnosed above.
- **Answers:** the runner records the certificate's shape (`abs`/`gen`, `n`, `L`, `nW`, `free`), not
  the integrator's answer. The rule fires only on runs with a witness generator, and those answer
  `withW` before and after. So no answer changes, and there is no `integral`/`notElementary` flip.

#### A gap in the proof route: TB-S6's `undefined` clause off `sfIn` after a witness generator (2026-11-28)

**What the specialization needs at a `genW` visit.** The witness generator's value is an analytic
log of its piece's value `û` at `r`. That exists only if `û` is analytic and nonzero at `r`.
Argument (i) proves this for `sfIn` inputs: its step 1 uses `sfShape`, and step 3 uses the shapes'
consequence that every piece is a divisor in `K₀[x]` of a log argument's numerator or denominator, or
`X` at an exp level.

**TB-S6's `undefined` clause is claimed for every input** (`¬ ValidC e₀`). Off `sfIn`, after the
split pushes a witness generator, a piece can vanish at `r` while the log argument stays in `P`. For
example, two pieces whose zeros cancel once the symbols are specialized. The exact specialization
then stops at that `genW`. A later formal zero (`inv`, `zpow`, `log` of formal `0`) has no proof
route.

**This is not a counterexample.** Mathematically the clause is still likely true: the identity holds
at nearby points where the pieces don't vanish, and it carries over by continuation. But that route
(the semantics of `cS` near `r`, and the identity theorem) is new work, estimated at 800–1,500 lines.

**The same visits, in class.** Argument (i)'s step 2 (in class, every piece is in `K₀[x]` or is `X`
at an exp level) also makes the witness generators' values canonical: they are a polynomial over
`κ(K₀)` evaluated at `X`, or the exp generator's own value. That fixes the fresh symbols' values in
creation order. Step 2 is not part of TB-S8a, which shows only that pieces lift along `ι`. It needs
its own proof, estimated at 300–500 lines.

**Options for the off-`sfIn` case** (the lead's decision):

- **(A) Definition change (TB-D5)**, like v5's rule for `rootOverLog`: off `sfIn`, a formal-zero
  refusal after a witness generator answers `outOfScope "not sfIn"`, which claims nothing. Measured:
  no sample or family entry refuses `undefined` (0 of 169 sample entries so far, 0 family entries),
  so no answer changes. Cost: small.
- **(B)** Prove the continuation route: 800–1,500 lines.
- **(C)** Restrict TB-S6's `undefined` clause to `sfIn` inputs (a statement change).

Recommended: (A).

**Re-projection (under (A)).** Stage 2b stands at **2,976** Lean lines under `Risch/`. Remaining:

| part | lines |
|---|---|
| specialization before the first witness generator (reuse `SpecInvC.visit` with `S = cS r` and principal symbol values) | ~400 |
| symbol values in creation order, and `P0` (`exists_psi`) | ~300 |
| after the first witness generator: complex identities, the `genW` case, fresh `rwL`, step 2's shapes, argument (i)'s nonvanishing, and the values' agreement in creation order | 1,200–1,600 |
| the `undefined` exits, including `κ₀² = 1` | ~300 |
| L3 + L4, L5, TB-S8's assembly | 2,000–2,500 |

That gives **7,200–8,100**, over the 7,000 trigger. Under (B), add 800–1,500.

#### The lead's decisions (2026-11-28), verbatim

> Decisions: (A): TB-D5: off sfIn, a formal-zero refusal after a
> witness generator answers outOfScope "not sfIn" (decided by the
> input; claims nothing); record it with the v5 rootOverLog precedent.
> Split 2b: 2b-i = the specialization before and after the first
> witness generator, symbol values in creation order, argument (i)'s
> shape claim (pieces are K₀[x] polynomials or X, proved on its own),
> and the undefined exits, completing TB-S6; its own statement check
> and gate, trigger at the current projection's top for this part
> (~5,100 total for 2b-i). 2b-ii = L3 + L4, L5, TB-S8's assembly, own
> trigger at 3,500 lines. Measure (A): no answer change. Continue 2b-i.

#### Option (A), built

**The rule (TB-D5, `buildCT`).** It extends v5's `rootOverLog` rule (review of v4, L-2). That rule
claims `rootOverLog` only on `sfIn` inputs and answers `outOfScope "not sfIn"` off them. Now the same
holds for an `undefined` refusal whose state has a witness generator among its pass's annotations:

```lean
(.error (if (w = .rootOverLog ∨ (w = .undefined ∧
    b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false))) ∧ sfIn e₀ = false
  then .outOfScope "not sfIn" else w), b, 0)
```

- **Why.** Off `sfIn`, the meaning of `undefined` (`¬ ValidC e₀`) has no proof route after a witness
  generator. Argument (i) holds only on `sfIn` inputs.
- **What it claims.** Nothing: `outOfScope` means `True`.
- **What it touches.** `sfIn` is decided on the input, as in v5's rule. Whether a witness generator
  occurred is read from the refusing pass's state.
- **Proofs.** All existing proofs go through unchanged, `buildFQ_ne_internal` included.
  `lake build Risch` passes.
- **Statement check.** Regenerated: the `buildCT` pin is the only change. A new negative control
  removes the rule.

**Measured (option (A)).** The families were run against `1a76aee8` in the detached worktree
`~/scratch/wt-adr55s2bA` (logs in `~/scratch/adr55/s2b/spike4/logs/`). All nine logs are
byte-identical to the extended rule's run (`spike3`), and all nine files exit 0. The rule only
rewrites the reason of an `undefined` refusal. No family or sample entry refuses `undefined`, so
no answer changes.

#### Two probes on option (A) and argument (i) (`0055-draft/s2b/Probe8.lean`, `Probe9.lean`)

- **Probe8.** `inv(exp(½·log(x²)) − x)` is `sfIn` and now builds (`ok`). The builder before
  alternative (4) (`96e3628c`) refused it `undefined`, although the input is defined at `r < 0`;
  this is the sign issue that alternative (4) fixed. `inv(x − x)` is `sfIn` and still refuses
  `undefined` (an honest control). Off-`sfIn` inputs built around `log(x + eˣ)` did not finish within
  900 s, so there is no machine-checked guard yet for (A)'s new exit.
- **Probe9, a check of argument (i)'s step 1.** Step 1 says a log argument has only exp generators.
  The candidate was `exp(½·log((x − 1)/log x))`, whose log argument involves the log generator
  `log x`. The split then pushes witness generators for both `x − 1` and `log x`, and both vanish at
  `r = 1`. But the input is **not** `sfIn` (`sfIn = false`; the run answers
  `outOfScope "not sfIn"`), so it is no counterexample. This matches step 1: a log generator's value
  is `S`-shaped (symbol-free plus a constant), its inverse makes the product `T`-shaped, and `log` of
  a `T` value is outside `sfIn`. The lesson on checking `sfIn` first was applied before anything was
  reported.

#### Re-projection of 2b-i (2026-11-28) and the lead's decision (A′)

**Why 2b-i was re-projected.** After the first witness generator, a fresh entry's value is
`N·Lg(b̂) − Σ kⱼθ̂ⱼ`. The specialization is only shown to exist, so the generators' values are not
determined by the earlier symbols. Fixing them needs a constructed specialization and a proof that
it agrees on earlier constants, about 600–1,000 lines. With it, 2b-i projected to 6,100–6,800
lines against its 5,100 trigger.

> Decision: (A′): an undefined refusal after a witness generator
> answers outOfScope (claims nothing) for every input; approved as
> run-decided because TB-S8 must still show it never occurs in class,
> so it cannot satisfy complete (record with the "repeat" precedent;
> the refuse-everything control must still fail exactly at complete).
> 2b-i keeps only the specialization before the first witness
> generator and the undefined exits, completing TB-S6; trigger stays
> 5,100. 2b-ii now also carries the after-witness specialization
> (showing the exit is unreachable in class, via ChainTrans and the
> descent if possible); its trigger rises to 4,500 lines, checkpoint at
> ~2,500. Measure (A′): no answer change. Continue 2b-i.

**Built (TB-D5, `buildCT`).** (A′) replaces (A)'s off-`sfIn` condition. The `rootOverLog` rule of
v5 is unchanged:

```lean
(.error (if w = .rootOverLog ∧ sfIn e₀ = false then .outOfScope "not sfIn"
  else if w = .undefined ∧
    b.anns.any (fun pa => match pa.2 with | .genW .. => true | _ => false) then
    .outOfScope "undefined after a witness generator"
  else w), b, 0)
```

- **Precedent.** Like `"repeat"`, this refusal is decided by the run and claims nothing
  (`outOfScope` means `True`). TB-S8 must show it never happens on in-class inputs, which is now
  2b-ii's work. So a builder that refuses everything still cannot satisfy TB-S8: the statement
  check's refuse-everything control must fail exactly at `complete`.
- **Proofs.** `buildC_undefined` now states that the refusing pass has no witness generator, for
  every input. Two proofs that split on the refusal mapping (`fuelOf_sufficient`,
  `buildFQ_ne_internal`) were adjusted to the extra branch; their statements are unchanged.
  `lake build Risch` passes.
- **Statement check.** Regenerated: only the `buildCT` pin changes. The rule's negative control now
  removes (A′). `scripts/test_adr55_statements.py` passes: 46 perturbed copies and 6 texts rejected,
  and the refuse-everything builder rejected at `complete` only, as the decision requires (49
  compiles).

**Measured (option (A′)).** The families were run against `64b0a29a` in the detached worktree
`~/scratch/wt-adr55s2bA2` (logs in `~/scratch/adr55/s2b/spike5/logs/`). All nine logs are
byte-identical to the option-(A) run (`spike4`), and all nine files exit 0. (A′) only rewrites the
reason of an `undefined` refusal, and no family or sample entry refuses `undefined`, so no answer
changes.

> Raise 2b-i's trigger to 5,500 lines. Finish the bstep branches, the
> symbol values in creation order, the undefined exits (including
> κ₀ = −1) and TB-S6's undefined assembly; then 2b-i's statement check
> and stop for trust-base sign-off before its gate. Report the G
> families' (A′) measurement when it finishes.

(the lead, 2026-11-28, verbatim)

> Raise 2b-i's trigger to 5,700 lines. Finish the symbol values in
> creation order, the pass walk, the undefined exits (κ₀ = −1 included)
> and TB-S6's undefined assembly; then 2b-i's statement check and stop
> for trust-base sign-off before its gate. The gate-lock rule for heavy
> runs is now in CLAUDE.md (at most 8 concurrent jobs); align your
> memory note with its wording.

(the lead, 2026-11-28, verbatim)

#### 2b-i status at the 5,700 trigger (2026-11-28)

2b stands at **5,564** committed Lean lines under `Risch/` (`11462bf3`). Built and proved, all in
`Risch/TB/Walk0.lean`, `Spec3.lean`, `Exact.lean` and `Real.lean`, with the standard axioms only:

- **The shadow.** Generator values and the new entries' constants, computed from the actual values
  and the earlier symbols.
- **The walk invariant** `WInv` and its step closers, and the dispatcher `apply_W`.
- **The `bstep` branches** (`newE_W`, `logRw_W`, `bstep_W`).
- **The chain:** `lastGo`, `chain_prefix`.
- **The walk** `walk_W` along a pass, with the symbols' values given by the rule `Gsym`; the
  fixpoint lemma `exists_fix` shows values satisfying the rule exist.
- **The `κ₀ = −1` exit** (`logRw_undef_W`).

**Not done:**

- **`bstep_undef_W`**, the `undefined` exits at the `bstep` level. Formal zeros at `inv`, `zpow` and
  `log` reduce to the input's definedness; the log rewrite goes through `logRw_undef_W`; after a
  split, the pushes fail only `internal` or push nothing. A partial draft is in
  `~/scratch/adr55/s2b/sup/Walk0_draft_bstep_undef.lean`. Estimate: about 60 lines.
- **TB-S6's `undefined` assembly.** From `buildC_undefined`, `bpass_go_last` and `walk_W`, with `P0`
  built from the symbol values (`exists_psi`, `exists_locSpec`), the initial invariant
  (`SpecInvR.init`), `cS r`'s facts (`cS_div`, `compat_cS`, `defined_iff`), and `exists_fix` applied
  to `Gsym`. Estimate: about 150 lines.
- **2b-i's statement check.**

Projection: 2b-i ends at about **5,780** lines, plus the statement check.

> Raise 2b-i's trigger to 5,800 lines, as the final raise: if 2b-i is
> not done by then, stop and reassess rather than raise again. Finish
> bstep_undef_W, TB-S6's undefined assembly and 2b-i's statement
> check; stop for trust-base sign-off before the gate. Record in the
> ADR that 2b-i's estimates ran ~15% low (triggers 5,100 → 5,800), as
> calibration evidence for 2b-ii

(the lead, 2026-11-28, verbatim)

**Calibration for 2b-ii.** 2b-i's estimates ran about 15% low: its trigger went 5,100 → 5,500 →
5,700 → 5,800. Most of the excess was glue that was not in the estimate, namely:

- exposing the generator values from the visit lemma;
- the shadow's prefix and agreement lemmas;
- the chain's prefix facts.

2b-ii's estimates should carry a similar allowance for glue.

#### 2b-i stopped at the final trigger (5,800) to reassess (2026-11-28)

**Where 2b-i stands.** `bstep_undef_W` is proved: no `undefined` refusal is possible at an invariant
state before the first witness generator. It passes its single-file check. Its commit waits for a
green `lake build`, which waits for a gate to release the lock. With it, 2b stands at **5,672**
lines.

**The gap found while planning the assembly.** The base specialization (`exists_locSpec`) reads
`K'` with the zero derivation, so every symbol's value must be a **constant**. The rule `Gsym` gives
values `E(â)` or `Lg(κ̂)` built from the shadow's germ formulas. Those are constant only because of
the run's own identities (for example `b̂′ = Σ kⱼθ̂ⱼ′` from the `spanQS` check), and the walk proves
those identities only under a base specialization that already needs the values to be constant. So
the argument is circular as it stands.

**The fix.** Induct over the entries: entry `t`'s value is constant by a walk whose base
specialization uses `s_{<t}` (constant by induction) and zeros above it. `walk_W` and `Gsym_agree`
already have the shape this needs.

**Remaining:**

| part | lines |
|---|---|
| the constancy induction | 150–200 |
| a failing step only extends the annotations | ~30 |
| the TB-S6 `undefined` assembly | ~150 |
| 2b-i's statement check | — |

That is about **330–380** more, so 2b-i would end at about 6,000–6,050 lines. Per the lead's
instruction this is the final trigger, so 2b-i is stopped here to reassess.

> Decision: option (2). Close 2b-i with what's proved (the walk before
> the first witness generator, the undefined exits, bstep_undef_W once
> committed after a green build with the lock free); TB-S6's undefined
> clause stays pinned as a proposition through 2b-i's gate. Write 2b-i's
> statement check and stop for trust-base sign-off before its gate.
> Move the constancy induction (entry by entry, base specialization
> from s_{<t}, zeros above t), the failing-step extension lemma and
> TB-S6's undefined assembly to 2b-ii. 2b-ii's trigger becomes 5,000
> lines, checkpoint at ~2,500, with its estimates scaled by 2b-i's ~15%
> calibration; write the constancy induction's paper argument in the
> ADR before any Lean.

(the lead, 2026-11-28, verbatim)

#### The constancy induction (2b-ii; paper argument, before any Lean)

**Setting.** Fix an input `e₀` defined at `(κ, r)` (`RealK κ`), the configuration `cf = cfFQ rep k J`,
a refusing pass at reached choices with no shifts, and its last `go` state `F = lastGo …`, which has no
witness generator (`buildC_undefined`, `bpass_go_last`). Let `N = F.L.length`, `L = M(r)`,
`S = cS r`, and write `G_t(s) = Gsym … F t s` for the rule. Write `s^{(t)}` for `s` truncated below `t`,
padded with zeros.

**Claim.** There is a vector `s` with these two properties:

- (a) `s_t = G_t(s)` for every `t < N`;
- (b) every `s_t` is a constant of `L` (`s_t′ = 0`).

**Construction.** Define `s` by recursion on `t`: `s_t := G_t(s^{(t)})`. This is the recursion of
`exists_fix`. By `Gsym_agree`, `G_t` depends only on `s` below `t`, so (a) holds.

**Proof of (b), by strong induction on `t < N`.** Assume `s_0, …, s_{t−1}` are constants.

1. **The base specialization.** The vector `σ := s^{(t)}` has constant entries: the first `t` by the
   induction hypothesis, and zeros above. So `exists_psi` (with values in `L`) and `exists_locSpec`
   give a base specialization `P0_t` of `K'` with `ι c₀ ↦ κ'' c₀` and `σᵢ ↦ σ_i`. Its derivative
   condition holds because every generator of the subring has a constant image.
2. **The walk up to entry `t`'s creation.** Let `b_t` be the chain state just before the visit that
   creates entry `t` (so `b_t.L.length = t`), and `b'_t` the state after it. From `P0_t`,
   `SpecInvR.init` gives the initial invariant. The walk (`walk_W` with `bstep_W`) reaches `b_t`, and
   then the creating step. Along the way the symbol rule is needed only for entries `< t`, where
   `σ` agrees with `s`, so the rule holds: `σ_i = s_i = G_i(s) = G_i(σ)`, the last step by
   `Gsym_agree` since `σ` and `s` agree below `i`.
   - **Needed change.** `walk_W` currently asks for the rule at every entry of the final state. It
     must be restated to walk only up to a given ledger length (here `t`). The creating step itself
     needs the rule at `t` only for its new entry's *symbol*. For constancy we need the entry's
     *constant* `â_t` or `κ̂_t`, which the step produces without that rule.
3. **The constant is a constant.** At the creating visit, the invariant at `b_t` (with `P0_t`) gives
   the new entry's constant as a specialized value:
   - for an exp entry, `F P (cst a_t) = â_t`, the shadow's `(b̂ − Σkⱼθ̂ⱼ)/d` computed with `σ`;
   - for a log entry, `F P (cst κ₀) = κ̂_t`, the shadow's `b̂ᴺ/(Πρ̂ᵏ·ΠB̂ᵐ)`.

   A value of `cst c` under a `D`-compatible local specialization has derivative
   `F P (D (cst c)) = F P 0 = 0`. So `â_t′ = 0`, and `κ̂_t′ = 0`.
4. **The symbol's value is a constant.** `s_t = G_t(σ)` is `S.E(â_t)` or `S.Lg(κ̂_t)`. By
   `deriv_E`, `S.E(â)′ = â′ · S.E(â) = 0`. By `deriv_Lg`, `S.Lg(κ̂)′ = κ̂′/κ̂ = 0`, with `κ̂_t ∈ S.P`
   (positivity, as in `logRw_W`). So `s_t` is a constant.

**Then the TB-S6 assembly** builds `P0` from the full `s`, whose entries are all constants by (b).
The full walk (`walk_W`) reaches `F` with the invariant, the rule holding by (a). The refusing step is
`bstep F p = .fail .undefined bf` with `hasW bf = false`, and `bstep_undef_W` refutes it. So
`¬ ValidC e₀` holds whenever the run refuses `undefined`.

**What the steps above rely on:**

- the shadow's value at `t` is computed from the prefix only;
- every entry `< t` is in the shadow at `b_t`.

Both are by construction (`fold_agree`, `fold_ent_prefix`), and no new definition is needed. The
failing-step extension lemma (a failing step's carried state extends `F`'s annotations) supplies
`hasW F = false` from `hasW bf = false`.

**Estimate, scaled by the +15% calibration:**

| part | lines |
|---|---|
| restating `walk_W` up to a ledger length | ~60 |
| the induction | ~110 |
| the failing-step lemma | ~35 |
| the assembly | ~175 |
| **total** | **~380** |

> For 2b-i's statement check: don't pin the three statements phrased in
> Walk0.lean's proof devices (WInv, shadow, lastGo, hasW, Gsym); pins
> are for signed statements in signed vocabulary. Keep TB-S6's undefined
> clause pinned as a proposition (signed text). Only if one of the three
> is needed as an interface 2b-ii builds on, pin it together with the
> bodies of the definitions it names, and say which in the sign-off
> request.

(the lead, 2026-11-28, verbatim)

#### 2b-i closed: the statement check, for the trust-base sign-off (2026-11-28)

**What 2b-i proved** (branch `adr55-stage2b`, up to `ed9a869c`; 2b at 5,672 Lean lines under
`Risch/`; axioms `propext`, `Classical.choice`, `Quot.sound` only):

- **The run level.** `buildC_undefined`: an `undefined` refusal is one pass's, at reached choices with
  no shifts and no witness generator in the refusing state, by option (A′).
- **The exact specialization with complex identities.** `CExp`, `SpecInvR` and its visit lemmas. On
  germs: `cexpAn`, `compat_cS`.
- **Before the first witness generator.** The shadow, the walk invariant `WInv`, the step lemmas
  (`apply_W`, `newE_W`, `logRw_W`, `bstep_W`), the chain (`lastGo`, `chain_prefix`), the walk
  `walk_W` with the symbol rule `Gsym` and `exists_fix`, and the `undefined` exits: `logRw_undef_W`
  (`κ₀ = −1`) and `bstep_undef_W`.

**What moves to 2b-ii** (the lead's decision): the constancy induction (paper argument above), the
failing-step extension lemma, and TB-S6's `undefined` assembly.

**The statement check** (`Test/Adr55Statements.lean`, regenerated by `gen_stmt.py`):

- **Statements.** No new statement pins. TB-S6 (`buildFQ_refused_meaning`, every clause, `undefined`
  included) stays a stated proposition with its signed text. Following the lead's instruction, the
  three 2b-i statements phrased in `Walk0.lean`'s proof devices are not pinned. None of them is
  needed as a pinned interface: 2b-ii builds on the Lean lemmas themselves (`walk_W`,
  `bstep_undef_W`, `buildC_undefined`), not on pins.
- **Definitions.** The definition pins cover `Risch/TB/{Check,Builder,Interface}.lean` with their
  current bodies, which include stage 2b's three TB-D5 changes:
  - the re-basing fallback in `bstep` (a second re-basing request at the same position takes `newE`);
  - the witness rule in `logConstAnn` (alternative (4), extended: once the run has a witness
    generator, every log rewrite gets its own fresh entry);
  - option (A′) in `buildCT` (an `undefined` after a witness generator answers `outOfScope`).

  Each has a negative control removing it. The only change since the controls last passed is the
  generator header's documentation comment, which now lists these changes.
- **Controls** (`scripts/test_adr55_statements.py --jobs 3`, run with the gate lock free): passes,
  with 2 positive controls, 46 perturbed copies and 6 perturbed texts rejected, and the
  refuse-everything builder rejected at `complete` only (49 compiles).

**For sign-off** (trust base):

- the regenerated `Test/Adr55Statements.lean`;
- `gen_stmt.py`'s header;
- the three TB-D5 negative controls added in stage 2b (the fallback, the extended witness rule, (A′)).

Then the gate (`preflight.sh`, then `gate_merge.sh adr55-stage2b`, with the lock free).

> Signed off: the regenerated Test/Adr55Statements.lean, gen_stmt.py's
> header, and stage 2b's three negative controls (re-basing fallback,
> extended witness rule, option (A′)). Run preflight.sh, then
> gate_merge.sh adr55-stage2b once the lock is free, compiling nothing
> while it runs. After it passes, start 2b-ii: the constancy induction
> first (from the ADR's paper argument), then the failing-step lemma,
> TB-S6's undefined assembly, L3 + L4, L5, the after-witness
> specialization and TB-S8's assembly; trigger 5,000, checkpoint at
> ~2,500; if the constancy induction turns up a second layer, stop.

(the lead, 2026-11-28, verbatim: 2b-i's trust-base sign-off)

#### The re-basing fallback's sample run (finished)

This is the 200-entry sample (seed 55; `p2s_s2b.py`, `--no-lock` correctness mode) on the fallback
builder `96e3628c`, compared with the run before the fallback (`p_tbdraft_s2fb.jsonl`):

- **No entry takes the fallback** (`fallback = 0` on all 200).
- **The certificate shapes are identical on all 200**: the ledger, `free`, `n`, `nW`, the charges and
  the passes.
- **One status differs:** S-E-3.1.5-123 timed out at 900 s before and now finishes at 862 s. The
  times are not measurements (`--no-lock`), so this is timing noise near the limit.
- So no answer changes.


#### 2b-ii progress (2026-11-29, branch `adr55-stage2bii`)

Overnight instruction (the lead, 2026-11-28, verbatim):

> Overnight: after 2b-i's gate passes, work through 2b-ii without
> waiting for me: the constancy induction first, then the failing-step
> lemma, TB-S6's undefined assembly, L3 + L4, L5, the after-witness
> specialization, TB-S8's assembly. Stop only on: a failed gate; the
> constancy induction turning up a second layer; any definition or
> statement change; the 2,500-line checkpoint (report and stop there);
> or the 5,000 trigger. Heavy runs only with the lock free (at most 8
> jobs, nice 19). Write a short summary of where you stopped and why.

2b-i's gate passed (merge `6487ad4`, record on `main` at `91647c2b`). Proved since then (no `sorry`;
axioms `propext`, `Classical.choice`, `Quot.sound`; `lake build Risch` passes):

- **The constancy induction** (`Risch/TB/Const2b.lean`, `d52afe90`), as in the paper argument above.
  **No second layer.** The branch lemmas (`newE_W`, `logRw_W`, `bstep_W`) were restructured (`81818d50`)
  to give the new entry's value (`NewVal`: `E` or `Lg` of a specialized constant) without the symbol
  rule. `walk_const` walks up to entry `T` with the rule below `T`; `symbols_const` proves the strong
  induction, taking the base specialization's existence as a hypothesis.
- **The failing-step lemma and TB-S6's `undefined` clause** (`Risch/TB/S6Undef.lean`):
  - `bstep_undef_anns`: a step refusing `undefined` carries a state extending the step's annotations;
  - `lastGo_len`: a pass's ledger grows by at most one entry per exp/log position, so it is within `J`;
  - `hP0_FQ`: the base specialization over `FQ` for constant symbol values;
  - `buildFQ_undefined`: `buildFQ rep k e₀ = .error .undefined → ¬ ValidC e₀`, for every `rep`, `k`, `e₀`.

  `buildFQ_refused_meaning_P` (TB-S6, pinned as a proposition) is not yet proved: its `rootOverLog`
  clause is L5's.

#### 2b-ii at the checkpoint (2026-11-29): stopped to report

**Where 2b-ii stands: 2,122 Lean lines under `Risch/`** against `origin/main` (`git diff --shortstat
origin/main -- Risch`). Everything below is built with no `sorry`; axioms `propext`,
`Classical.choice`, `Quot.sound` (`#print axioms` on each headline lemma); `lake build Risch` passes
(5,213 jobs), and every build ran with the gate lock free.

- **L3, the realization along a pass** (`Risch/TB/Real3.lean`):
  - `TLift.regular`: the descended tower `T₀` is regular when the builder's tower is.
  - `ActOK` relates each visited value to its subterm's actual value by SF class: `P` exactly, `S` up
    to an additive constant, `F` up to a constant factor, `C` a constant, `T` nothing.
  - `RI` is the invariant: a differential embedding `φ₀` of `T₀`'s level into `M z₀`, every actual
    value in `Ev φ₀ = ℂ(φ₀(level))`, every radical's image in `F_p` (`Fv`).
  - `RI.visit` keeps it at every checker visit. Generators are realized as the subterm's value
    (`Lg(b̂)`, `E(b̂)`) via `extend_stepK`; a witness generator by a given primitive. The rewrites go
    through derivatives and `M z₀`'s constants (`act_rwE`, `act_rwL`).
  - `bstep_go_ri` (every builder step of a pass without tower rescale), `walk_ri` (to the pass's last
    `go` state) and `RI.init` complete the walk.
  - **Argument (i) is a hypothesis here.** It enters as `WitOK` for the split's witnesses, through a
    predicate the steps keep.
- **L4** (`Risch/TB/Real4.lean`):
  - `Ev φ₀` is closed under the derivation, and `RI.realizationK` makes `φ₀` a `RealizationK` of
    `T₀` into it (constants `ℂ`). So `RealizationK.algebraicIndependent` and `equivModel` apply.
  - L5 groundwork: `RI.Fv_le_Ev` (`F_p ⊆ ℂ(φ₀(level))`); `pow_eq_const_mul_zprod` (`ŷ′/ŷ =
    Σ (aⱼ/N)ρⱼ′/ρⱼ` gives `ŷᴺ = c·Π ρⱼ^{aⱼ}`); `isAlgebraic_of_pow`.
- **L2, purity** (`Risch/TB/Pure.lean`):
  - one level: `const_of_pow_eq_C`, `pow_eq_C_mul_X_zpow` (by `intDegree`);
  - the base: `base_pure` (root multiplicities over an algebraically closed field);
  - the nested form: `PureAt`, `pureAt_base`, `pureAt_step`, stated over any field and its `RatFunc`;
  - not yet instantiated at the model `MO ℂ n`.

**No gap was found in the route.** The realization's values are fixed only up to constants. That is
enough for L5, because the fractional case needs only derivatives and radicals. It is **not** enough
for the after-witness specialization, the (A′) exit: a formal zero of a `T`-class value needs exact
values, as recorded at (A′)'s decision.

**Remaining for 2b-ii** (raw, then the 2b-i calibration of +15%):

| piece | raw lines |
|---|---|
| argument (i): the step-2 shape of log arguments in class (pieces are level-0 polynomials or a covered `X`), the base's level-0 pieces nonzero at `r` (kept by `insertF`'s gcds and quotients), and `WitOK` from them (`ℂ(X) ⊆ F_p`; a primitive by `exists_primitive_germ`) | 500–800 |
| L5's assembly: `PureAt` at `MO ℂ n`, `embK`'s images of `T₀`'s radicals, the transfer through `equivModel`, the bad-coordinate cases (`rootOverLog`, tower rescale), `ChainTrans` at the node | 400–700 |
| TB-S6's `rootOverLog` clause from L5 | 100–200 |
| the after-witness specialization ((A′) unreachable in class; exact values after witness generators) | 1,200–1,600 |
| TB-S8's assembly (no tower rescale over the passes, so no `"repeat"`; every refusal excluded) | 200–400 |
| statement check and ADR | about 100 |
| **total** | **2,500–3,800 raw; 2,900–4,400 calibrated** |

**Projected 2b-ii total: 5,000–6,500 lines, against the 5,000 trigger.** The after-witness
specialization is the largest and least certain part.

#### The lead's decision at the checkpoint (2026-11-29), verbatim

> Decision: split 2b-ii. 2b-ii-a: argument (i), L5's assembly, TB-S6's
> rootOverLog clause, completing TB-S6 (buildFQ_refused_meaning_P
> proved), with its statement check and gate; trigger 4,000 total for
> 2b-ii-a (current 2,122 plus the pieces, calibrated). 2b-ii-b: the
> after-witness specialization and TB-S8's assembly (ruling out the
> (A′) exit in class), its own trigger at 2,500 lines; before any Lean,
> write the after-witness specialization's paper argument in the ADR,
> and if it turns up a design question, stop. Continue with 2b-ii-a.

#### 2b-ii-a: L5's purity step needs a new invariant (2026-11-29, stopped before Lean to report)

**The gap.** L5's step 4 (`b5-spike.md` §4.2) applies purity to the radicals' group
`Γ = ⟨ρⱼ⟩·ℂ^×`. Its (I2) argues purity from "the log generators' `u`'s are a squarefree coprime base
at each level". Under the split design this premise is false. The split log generators' radicals
are base pieces **at the time they are made**, and the base refines afterwards. On the in-class pair
`A₁ = (x(x+1))²`, `A₂ = (x(x+2))²` (`Probe2.lean`, above), the radicals are `x² + x`, then `x` and
`x + 2`. These are nested, not coprime. Purity of the atoms (`base_pure`) only says that `r·M` is
integral, where `M` is the radicals' incidence matrix over the atoms. L5 needs `r` itself to be
integral, so `M`'s row lattice must be saturated.

My checkpoint report ("no gap was found in the route") was wrong on this point.

**The claim still holds, by a saturation invariant.** Fix the in-class `(κ, r)`. For a split log
generator `j`, let `ρⱼ` be its radical's level-0 polynomial (argument (i)). For `α ∈ ℂ`, let
`[α ∈ ρⱼ]` mean that `κ(ρⱼ)` vanishes at `α`. The invariant at every pass state is:

> (Sat) for every `r ∈ ℚ^{split}`: if `Σⱼ rⱼ·[α ∈ ρⱼ] ∈ ℤ` for every `α ∈ ℂ`, then every `rⱼ ∈ ℤ`.

Roots make the base's refinement invisible: refining an atom does not change any `ρⱼ` or its roots.

A new split radical `ρ` keeps (Sat) when it has a **separating functional**: an integral combination
`χ` of root indicators with `χ(ρⱼ) = 0` for every earlier radical and `χ(ρ) = 1`. Then
`Σ rⱼρⱼ + sρ` integral at every root gives `s = χ(·) ∈ ℤ`, and the earlier `r` are integral by
(Sat). The builder provides `χ` in each case:

- **a witness that is an uncovered part `a`:** `χ = [α]` for a root `α` of `κ(a)`. Every earlier
  radical is a product of covered atoms, so it is coprime to `a` and has no root in common with it.
- **a witness that is a split part `g = gcd(q, p)` of a covered atom `q`:** `χ = [α] − [β]`, with
  `α` a root of `κ(g)` and `β` a root of `κ(q/g)`. Every earlier radical was a product of the atoms
  that existed before `q` was split, so it is divisible by `q` (both roots) or coprime to it
  (neither root). This still holds when `g` is refined later in the same `splitIn`.
- **the single-piece `genL` (radical `c·p`, one witness `w ⊆ p`):** the same `χ` as for `w`.
  `χ(p) = 1` because `q/g` is coprime to `p`, since `gcd(q, p) = g` and `q` is squarefree.
- **a skipped push** (already in the ℚ-span) adds no radical. A `genE`, an unsplit `genL`, or the
  unsplit coordinates enter L5 as integral by hypothesis. A rewrite changes nothing.

L5's step 4 then reads as follows. Move the unsplit radicals to the left; their coordinates are
integral. Purity in the model at every root and at every exp variable (`base_pure`, `pureAt_step`,
restated per root) gives `N ∣ Σⱼ N rⱼ [α ∈ ρⱼ]` and integral exp coordinates. (Sat) then gives `r`
integral, which contradicts the fractional coordinate.

**Lean cost.** The invariant must be carried through `bstep`:
- "every split radical is a product of current atoms" (`insertF`'s refinement);
- the earlier-radicals dichotomy for a split part (a new fact about `insertF`/`splitIn`: each
  earlier radical is divisible by the parent `q` or coprime to it);
- the root formulation over `ℂ` (with `κ`);
- (Sat)'s maintenance.

About **600–1,000** raw lines, on top of the checkpoint's pieces. Purity per root also changes
`Pure.lean`'s `PureAt` slightly (about 50).

**New projection for 2b-ii-a** (raw, then +15%):

| piece | raw lines |
|---|---|
| argument (i) | 500–800 |
| (Sat) | 600–1,000 |
| L5's assembly | 400–700 |
| `rootOverLog` clause | 100–200 |
| statement check and ADR | about 100 |
| **total** | **1,700–2,800 raw; 1,950–3,200 calibrated** |

**Total 4,100–5,300 against the 4,000 trigger.** The other options are no better:
- a builder change cannot avoid nesting: a split part of a covered atom is always a sub-piece of an
  earlier radical, short of factoring every argument up front;
- a structure-theorem route needs derivations on algebraic extensions (repair (b) above).

#### The lead's decision on (Sat) (2026-11-29), verbatim

> Decision: proceed with (Sat); raise 2b-ii-a's trigger to 5,300 lines.
> Start argument (i) now. Before writing (Sat)'s Lean, a short
> independent review of its paper argument (the ADR section "2b-ii-a:
> L5's purity step needs a new invariant") will run; begin (Sat) only
> after it reports, and stop if it finds a gap.

#### 2b-ii-a: argument (i) done (2026-11-29)

**3,722 Lean lines under `Risch/`** (`git diff --shortstat origin/main -- Risch`), commit `4dc5cbd4`. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`
(`#print axioms` on `walk_riA` and `split_arg`). `lake build Risch.TB.ArgI` passes; every build ran
with the gate lock free.

`Risch/TB/ArgI.lean` holds argument (i):
- **The monomial shape.** `MonL` (a level-0 element times powers of the exp generators) and its
  closure lemmas. `monL_decomp`: a monomial's `decompLv` pieces above level 0 are `X` at exp levels;
  the rest are its level-0 part's pieces. `monL_descent`: the shape descends along `TLift`.
- **Nonvanishing.** `ANZ` (analytic and nonzero at the point). `num_den_ne_zero`, then `pieces_NV`:
  in class, a log argument's level-0 pieces are nonzero at the point. This uses the new field
  `RI.hexp` (an exp generator's radical is realized in `S.P`) and `S.P ⊆ ANZ`, which `ANZ.of_Pc`
  proves for `cS r`.
- **The base in class.** `PQ` holds through `splitIn` (`insertF_closed'`: nonconstant gcds and exact
  monic divisions).
- **At a split.** `split_arg`: every witness is a level-0 piece nonzero at the point, which gets
  `WitOK` (`witOK_of_NV`, a primitive by `exists_primitive_germ`), or `X` at an exp level, which is
  covered (`CovX`, `cov_X`) and never pushed.
- **The walk.** `ShOK`, `visit_ShOK` and `bstep_QA` keep the walk predicate. `walk_riA` is L3 with
  argument (i) discharged.

L3 (`Real3.lean`) changed in three places, none of them signed:
- the witness requirement is `WitOK ∨ CovX`;
- the walk predicate's lemmas may use the realization and TB-S8a's invariant;
- the split hypothesis takes the split's premises.

**Calibration.** Argument (i) took about 1,600 lines against the 500–800 estimate (about 2×). The
causes were the shape invariant along the walk, the descent to `K₀`, and the analytic nonvanishing.

**Projection for the rest of 2b-ii-a** (raw +15%):

| piece | calibrated lines |
|---|---|
| (Sat) | 690–1,150 |
| L5's assembly | 460–805 |
| `rootOverLog` | 115–230 |
| statement check | about 100 |

That gives a total of **5,090–6,010 against the 5,300 trigger**. At argument (i)'s 2× overrun, the
high end is the likelier one.

(Sat)'s Lean waits for the independent review of its paper argument, as decided.

#### The lead's decision after argument (i) (2026-11-29), verbatim

> Decision: close 2b-ii-a now with what's proved (argument (i):
> walk_riA, split_arg, ArgI.lean; L3, L4, L2's abstract purity, the
> constancy induction, buildFQ_undefined), with its statement check
> (TB-S6 still pinned as a proposition) and gate. New stage 2b-ii-a′:
> (Sat), L5's assembly, TB-S6's rootOverLog clause, completing TB-S6;
> trigger 2,500 lines. 2b-ii-b unchanged (trigger 2,500, paper argument
> first). While the (Sat) review runs, you may start L5's purity step in
> the model on 2b-ii-a′'s branch. (Sat)'s Lean waits for its review.

#### 2b-ii-a closed: the statement check, for the trust-base sign-off (2026-11-29)

The statement check (`Test/Adr55Statements.lean`, regenerated by
`0055-draft/build1/stmt/gen_stmt.py`) gains one pin: **`buildFQ_undefined`**, TB-S6's `undefined`
clause, taken from the repository.

```lean
theorem buildFQ_undefined (rep : FQRep) (k : ℕ) (e₀ : ExprK (FQ k))
    (h : buildFQ rep k e₀ = .error .undefined) : ¬ ValidC e₀
```

- It is the `undefined` case of the signed TB-S6, and is stated in signed vocabulary only.
- `Risch.TB.buildFQ_undefined` is an alias of `W0.buildFQ_undefined` (`S6Undef.lean`), so the check
  can name it at the namespace it expects.
- TB-S6 itself (`buildFQ_refused_meaning_P`) stays a stated proposition; its `rootOverLog` clause is
  2b-ii-a′'s.
- The other pins are unchanged.

`scripts/test_adr55_statements.py` gains the new text in `NEW` and four negative controls:
- concluding `¬ InTransClass` (weaker);
- `h` implicit (a binder kind);
- concluding the same for every refusal reason (false: `rootOverLog`, `outOfScope`);
- the text check on the weaker copy.

Run with the gate lock free:

```
python3 scripts/test_adr55_statements.py --jobs 4
Adr55Statements negative control passed (2 positive controls; 49 perturbed copies rejected by Lean;
7 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete
only; 52 compiles, 4 at a time)
```

`lake build Risch` passes (5,214 jobs), and the statement check compiles.

The merge of 2b-ii-a (argument (i), L3, L4, L2's abstract purity, the constancy induction,
`buildFQ_undefined`) waits for the lead's sign-off on these trust-base changes.

#### The lead's sign-off of 2b-ii-a's statement check and decision on the (Sat) review (2026-11-29), verbatim

> Signed off: 2b-ii-a's statement check (the buildFQ_undefined pin and
> its alias in S6Undef.lean; the four new negative controls; lemma-map
> row RISCH-0055-3). Run gate_merge.sh adr55-stage2bii when the lock is
> free. Copy ~/scratch/review-adr55-sat/REPORT.md into notes/reviews/
> with the provenance check and resolutions. The (Sat) review found no
> gap, so (Sat)'s Lean may start on 2b-ii-a′, with P1–P4 folded in:
> P1 state the covered invariant one way only (every split radical is a
> product of covered atoms); P2 the dichotomy per insertF recursion
> step; P3 write out the unsplit radicals' and the constant's
> contributions, and make "ŷ has no θ-dependence" explicit in PureAt's
> per-root restatement; P4 record that the root formulation needs
> sfIn (argument (i)), for the sfIn-widening follow-up. Trigger 2,500
> lines.

The review is `notes/reviews/2026-11-29-adr55-sat.md` (no gap; P1–P4 and their resolutions).

**The (Sat) review's P4: scope.** (Sat)'s root formulation needs every split radical at level 0.
That is argument (i) (`split_arg`), which holds only on `sfIn` inputs. Off `sfIn`, witnesses at
exp levels would need a different formulation of (Sat). This is not a gap for TB-S8 as stated, but
the `sfIn`-widening follow-up must reformulate (Sat).

#### 2b-ii-a′: (Sat) and L5 done; stopped short of the 2,500 trigger (2026-11-29)

**2,224 Lean lines** on `adr55-stage2bii2` (`git diff --shortstat <merge-base> -- Risch`). No
`sorry`. Axioms `propext`, `Classical.choice`, `Quot.sound` (`#print axioms` on `l5`, `bstep_SI`).
`lake build Risch.TB.L5b` passes, with the gate lock free.

The files, with the review's P1–P3 folded in:
- **`PureM.lean`:** purity in the model, per root. `mo_pure` (exponents of the level variables, the
  log levels included, so `ŷ` has no `θ`-dependence: P3) and `ord_dvd_of_pow`.
- **`Sat.lean`:** (Sat) and its maintenance.
  - Abstract form: `SatF`, `Sep`, `satF_snoc`.
  - `insertF_rs`: root sets per `insertF` recursion step (P2), with the `α`/`β` of a split part.
  - `UC`: a radical is a union of covered atoms, one way only (P1).
  - `step0`, `splitIn_sat`, `single_sep`.
- **`SatK.lean`:** the root sets of the builder's pieces (`rsK`, `QK`) and their axioms (`rsAx`).
- **`SatW.lean`:** (Sat) on pass states and its preservation.
  - `SIc`, using the generator-indexed form `SatI`.
  - The pushes (`pushF_fold_SI`), the single-piece split (`split_single_SI`), the split with pushes
    (`split_push_SI`).
  - `bstep_SI`: every builder step keeps (Sat).
- **`L5.lean`:** L5 in the model. `l5_model` writes out the unsplit radicals' and the constant's
  contributions (P3).
- **`L5b.lean`:** L5 at an exp node. `l5`: in class, at a pass state of the walk (positions `[0, p)`
  visited), an exp node whose argument's derivative has span coordinates `r`, with its unsplit log
  coordinates integral, has every coordinate integral.

Argument (i)'s `split_arg` also exports the argument pieces' class (a small change in `ArgI.lean`).

**What remains** (plumbing; raw lines):

| piece | lines |
|---|---|
| a walk carrying the realization, TB-S8a's invariant, `QA` and (Sat) to the pass's last state, with the visited positions | 60–80 |
| the pass step: a `rootOverLog` or tower-`rescale` exit gives `l5`'s hypotheses (`bad ≠ []`, `unsplit = []`), a contradiction | 80–120 |
| no tower rescale over the passes in class (`Reached` induction, `loopA_fail`) | 60–100 |
| `rootOverLog`'s meaning, then `buildFQ_refused_meaning` (TB-S6) from its four clauses | 60–90 |
| statement check (TB-S6 as a theorem) and ADR | about 50 |
| **total** | **310–440 raw** |

That gives a projected 2b-ii-a′ total of **2,530–2,660** against the 2,500 trigger. L5's mathematics
is done; what is left is the run-level plumbing.

#### The lead's decision on 2b-ii-a′'s trigger (2026-11-29), verbatim

> Raise 2b-ii-a′'s trigger to 2,700 lines, as its final raise. Finish
> the walk to the pass's last state, the rootOverLog / tower-rescale
> exit meeting l5's hypotheses, no tower rescale in class, rootOverLog's
> meaning and TB-S6 (buildFQ_refused_meaning proved), then the statement
> check (TB-S6 now a theorem); stop for trust-base sign-off before the
> gate. If it isn't done at 2,700, stop and reassess.

#### 2b-ii-a′ done: TB-S6 proved; stopped for the trust-base sign-off (2026-11-29)

**2,546 Lean lines** on `adr55-stage2bii2` (`git diff --shortstat <merge-base> -- Risch`), under the
2,700 trigger. No `sorry`. `#print axioms Risch.TB.buildFQ_refused_meaning`: `propext`,
`Classical.choice`, `Quot.sound`.

The run-level pieces, against the estimates above:

| piece | Lean | estimate |
|---|---|---|
| `walk_all` (`Pass.lean`): the walk carries `RI`, `SInv`, `BL`, regularity, `QA`, (Sat) and the visited positions to the pass's stopping state | 68 | 60–80 |
| `no_bad`, `exit_l5` (`Pass.lean`): at that state `bstep` gives neither `rootOverLog` nor a tower `rescale` (`isNR`: only `rescale` is excluded; `rescaleS`/`rescaleE` stay legitimate) | 119 | 80–120 |
| `S6Root.lean`: `pinv_start` (a pass starts in the invariant), `bpass_nr`, `reached_scale` (no tower rescale over the restarts), `loopA_ne_root`, `buildFQ_rootOverLog`, `buildFQ_refused_meaning` | 135 | 120–190 |

**How TB-S6's `rootOverLog` clause goes.** `buildCT` answers `rootOverLog` only if pass 1 refused it
and `sfIn e₀ = true` (otherwise `outOfScope "not sfIn"`), so the clause's `sfIn` part holds by
construction. For the rest, fix a real `κ` and `r` with `e₀` defined at `cS r` and `ChainTrans`.
`loopA_fail` gives reached choices `rn` whose pass refuses `rootOverLog`. By induction over `Reached`
(`reached_scale`), every reached `rn` has `scale = lc = []`. A restart that is a tower rescale would
come from a pass answering `rescale` at choices with `scale = lc = []`, and `bpass_nr` excludes that.
At such choices the pass starts in `PInv` (`pinv_start`). `walk_all` carries it to the state where
the pass stops, and there `exit_l5` excludes `rootOverLog`. With the other three clauses
(`buildFQ_undefined`, `buildFQ_ne_internal`, and `outOfScope`, which claims nothing), that is TB-S6.

**Statement check (trust base; for the lead's sign-off).**
- `Test/Adr55Statements.lean`, regenerated by `notes/decisions/0055-draft/build1/stmt/gen_stmt.py`:
  TB-S6 moves from the stated proposition `buildFQ_refused_meaning_P` to a theorem in the draft's
  text, proved by `Risch.TB.buildFQ_refused_meaning` with `#same_type` and `#same_binders`. The
  generator change: `STAGE2` drops TB-S6, `LABEL` labels it, and `header.lean` imports
  `Risch.TB.S6Root`. The regenerated file differs from main's only there and in its doc comment.
  TB-S8 and TB-S8a stay stated propositions.
- `scripts/test_adr55_statements.py`: TB-S6 moves to the theorem list (its text compared with the
  frozen signed-off text). Three new perturbed copies must fail to compile:
  - TB-S6 excusing `rootOverLog` (`why.Meaning e₀ ∨ why = .rootOverLog`, weaker);
  - `why` implicit (only `#same_binders` catches it);
  - the `rootOverLog` meaning claimed for every refusal (false at `undefined`).
- Text perturbations: the old "TB-S6 `_P` removed" is replaced by a TB-S6 copy excusing `rootOverLog`
  (rejected by the text check) and by "TB-S8 `_P` removed".
- `notes/lemma-map.md`: row RISCH-0055-4 (`Risch.TB.buildFQ_refused_meaning`, `proved`).
  - Negative control: the row naming `buildFQ_refused_meaningZZ` fails `check_lemma_map.py` ("not a
    declaration in Risch/"; and "has no `proved` row naming it" for the new pin).
  - Restored, the check passes (335 proved rows, 967 signed-off statements).

**The negative-control run** (one run for TB-S6 and TB-S8a, started 2026-11-29 10:57 once the gate
lock was free):

```
python3 scripts/test_adr55_statements.py --jobs 4
Adr55Statements negative control passed (2 positive controls; 54 perturbed copies rejected by Lean;
8 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete
only; 57 compiles, 4 at a time)
```

Against 2b-ii-a's run (49 copies, 7 texts), the five new perturbed copies (TB-S6: three; TB-S8a:
two) are all rejected. The text perturbations gain one: "TB-S6 `_P` removed" became a TB-S6 copy
excusing `rootOverLog`, "TB-S8 `_P` removed" was added, and TB-S8a's became a copy without `hsf`.
The refuse-everything builder still fails exactly at `complete`.

**Checks run.**
- `lake build` passes (5,222 jobs).
- `lake env lean Test/Adr55Statements.lean` compiles with no output.
- `check_imports.py` passes (1,222 files).
- `check_axioms.sh` passes (30,855 declarations).
- `check_lemma_map.py` passes (0 warnings).

**Not done here.**
- TB-S8 (`buildFQ_complete`) is 2b-ii-b's, unchanged.
- TB-S8a (`sfIn_towerSF`), proved in the repository (`SF.lean`), was still pinned as a stated
  proposition. The lead's sign-off below moves it to a theorem pin.

#### The lead's sign-off of 2b-ii-a′'s statement check (2026-11-29), verbatim

> Signed off, conditional on the queued negative-control run passing
> (all controls rejected, including the three new ones): the
> regenerated Test/Adr55Statements.lean with TB-S6 as a theorem, the
> new controls, lemma-map row RISCH-0055-4. Also in this change: turn
> TB-S8a (sfIn_towerSF) into a theorem check, with a perturbation
> control. Record the control output in the ADR, commit, and gate
> adr55-stage2bii2 when the lock is free. Then start 2b-ii-b (the
> after-witness specialization and TB-S8's assembly, trigger 2,500):
> write the after-witness specialization's paper argument in the ADR
> first, and stop if it raises a design question.

**TB-S8a as a theorem check.**
- The generator moves `sfIn_towerSF` from `STAGE2` to `LABEL`. The regenerated file differs from the
  TB-S6 version only in TB-S8a's pin (now a theorem in the draft's text with `#same_type` and
  `#same_binders`) and in the doc comment. The repository's statement is the signed-off text.
- Two new perturbed copies must fail to compile: TB-S8a without `hsf` (a hypothesis dropped) and
  TB-S8a with `hsf` implicit (only `#same_binders` catches it).
- The text perturbation "TB-S8a `_P` without `hsf`" becomes a copy without `hsf`, rejected by the
  text check.
- Lemma-map row RISCH-0055-5 (`Risch.TB.sfIn_towerSF`, `proved`). Negative control: the row naming
  `sfIn_towerSFZZ` fails `check_lemma_map.py` ("not a declaration in Risch/"; "has no `proved` row
  naming it"). Restored, the check passes (336 proved rows, 968 signed-off statements, 0 warnings).
- TB-S8 is the only statement left as a stated proposition.

One negative-control run covers both changes (the run queued before the sign-off had not started; it
was stopped and re-queued with TB-S8a's controls).

#### The lead's instruction on 2b-ii-b's paper argument (2026-11-29), verbatim

> Before 2b-ii-b's Lean: a short independent read-only review of the
> paper argument (~/scratch/adr55/s2biib/paper.md) will run while the
> negative-control run is queued; start the Lean only after it reports
> no gap. Meanwhile proceed as planned: record the controls' output,
> commit, gate adr55-stage2bii2, open the 2b-ii-b branch and put the
> paper argument into the ADR.

#### The lead's instruction on ADR 0055's status line (2026-11-29), verbatim

> To the integrator, with its next docs change: update ADR 0055's
> status line to the current state (stage 1, 2a, 2b-i, 2b-ii-a signed
> off and merged, with their merge commits; 2b-ii-a′ (TB-S6) and
> 2b-ii-b (TB-S8) in progress), and keep it current at each gate.

Done at the top of this ADR.

2b-ii-b's branch is `adr55-stage2biib` (worktree `~/scratch/wt-adr55s2biib`), opened from
`adr55-stage2bii2` at `abbd28d7` while that branch's gate runs. The paper argument below is the
reviewed text, verbatim. Its Lean waits for the review.

#### 2b-ii-b: the after-witness specialization, paper argument (2026-11-29, before any Lean)

**Goal (TB-S8).** On an in-class input, `buildFQ` returns a certificate. In class means: a real `κ`,
`e₀` defined at `cS r`, `ChainTrans` there, and `sfIn e₀ = true`. A refusal comes from pass 1
(`loopA`), and the fallback `pickC` never refuses (`buildFQ_ne_internal`). So TB-S8 is the claim that,
in class, pass 1 refuses nothing. The refusals pass 1 can give, and their fates in class:

| refusal | where | in class |
|---|---|---|
| `internal _` | `bstep`, `pickC` | never, on every input (`buildFQ_ne_internal`, 2a) |
| `rootOverLog` | `bstep`'s exp node | excluded (`loopA_ne_root`, 2b-ii-a′) |
| `outOfScope "not sfIn"` | `buildCT` | `sfIn e₀ = true` |
| `outOfScope "fuel"` | `loopA` | `fuelOf_sufficient` (2a) |
| `outOfScope "repeat"`, tower rescale | `loopStep` | no tower rescale in class (`reached_scale`, 2b-ii-a′) |
| `outOfScope "repeat"`, re-basing | `loopStep` | a re-basing request is never charged (`bpass_rescaleE_fresh`, 2b) |
| `outOfScope "repeat"`, split | `loopStep` | a split request lists unsplit positions (`bstep_rescaleS_fresh`); kind-2 charges are the `splitAt` positions (a `Reached` invariant, new, small) |
| `undefined`, no witness generator in the pass | `bstep`, `logConstAnn` | `buildFQ_undefined` gives `¬ ValidC e₀`; the class gives `ValidC e₀` |
| `undefined` after a witness generator: (A′)'s `outOfScope "undefined after a witness generator"` | `buildCT` | **this argument** |

**Claim.** In class, a pass at reached choices never refuses `undefined` at a state whose annotations
contain a witness generator.

**Route.** Extend 2b-i's exact specialization (`WInv`, `walk_W`, the shadow, the symbols' rule
`Gsym`) past witness generators. In class, the two values that 2b-i could not fix become determined
by the input and the earlier symbols:
- a witness generator's value;
- a fresh log entry's symbol after a witness generator (alternative (4)).

Then `bstep_undef_W`'s argument applies unchanged. Every formal zero the step refuses (`inv`, a
negative `zpow`, `log` of `0`) specializes to the subterm's actual value, which is `0`, contradicting
`LocalOK` at `r`. The `κ₀² = 1` exit of `logConstAnn` is unreachable after a witness generator: the
fresh-entry branch comes first.

**Step 1: which pieces get witness generators.** The split pushes a witness generator for a piece
`u` only if `D(u)/u` is not in the generators' span (`pushF`). By argument (i)
(`split_arg`, `QA`, 2b-ii-a), every pushed piece satisfies `PQ`: it is either
- level 0, lifting to `u₀ ∈ K₀[x]` with `κ(u₀)(r) ≠ 0` (`NV`), or
- `X` at an exp level `j`.

The second kind is never pushed. There `D(u)/u = θⱼ′` is in the span, so `pushF` skips it. So every
witness generator's piece is `u = ι(u₀)` at level 0, and its value at `r` is
`û := κ''(u₀)(X)`. That is an analytic germ, nonzero at `r`, so `û ∈ (cS r).P`.

**Step 2: the shadow's new cases.**
- *A witness generator* (`genW u _`). Its value is `θ̂ := Lg(û)` and its radical is `ρ̂ := û`. The
  invariant's generator clause holds:
  - `θ̂ ∈ A`;
  - `E(θ̂) = û`, by the `ExpLog` law on `P`;
  - `θ̂′ = û′/û`, the image of the tower's `D(θ) = D(u)/u`.

  The specialization of the extended level exists: it is 2b-i's `genL` extension with the argument
  replaced by `u`, and `F P (u) = û` because `P` maps `x ↦ X` and `ι(c₀) ↦ κ''(c₀)`.
  - The shadow needs `û` from the annotation alone. It reads `u₀` through `ι`'s injectivity (a
    noncomputable preimage, used only in proofs).
  - Off class this preimage need not exist. There the case is never used: TB-S8 assumes the class.
- *A log rewrite after a witness generator* (`rwL N k m`, with `m` the fresh entry's unit vector and
  the fresh entry `logK ℓ 1 κ false`). The tower sets the log node to `(Σ kⱼθⱼ + σ_ℓ)/N`. The
  specialization must send it to the actual value `Lg(v̂)`, where `v̂` is the argument's actual
  value, in `P` because the input is defined. So the symbol's value must be
  `ŝ_ℓ := N·Lg(v̂) − Σ kⱼθ̂ⱼ`, not 2b-i's principal `Lg(κ̂)`, which differs from it by a branch
  offset `2πi·m`. This is the point of alternative (4): the symbol absorbs the offsets. The rule
  `Gsym` reads this value for entries created after the first witness generator, and 2b-i's rule
  before it. `ŝ_ℓ` meets the ledger clause of the invariant:
  - `ŝ_ℓ ∈ A`, since `A` is an additive group containing `Lg(P)` and every `θ̂ⱼ`;
  - `E(ŝ_ℓ) = v̂ᴺ / Π ρ̂ⱼ^{kⱼ} = κ̂`, the entry's `b`, because `E` is a homomorphism and `E(θ̂ⱼ) = ρ̂ⱼ`;
  - `ŝ_ℓ` is a constant: `ŝ_ℓ′ = N·v̂′/v̂ − Σ kⱼθ̂ⱼ′`, which is the image of `N·D(v)/v − Σ kⱼD(θⱼ)`.
    That element is `0` in the tower: `spanQS` gave `D(v)/v = Σ (kⱼ/N)D(θⱼ)`, and `k = N·r`
    exactly.

  Constancy is what `symbols_const` needs, so the base specialization over `FQ` (`hP0_FQ`) still
  exists. `ŝ_ℓ` reads only generators made before entry `ℓ`, whose values read only entries below
  `ℓ`. So the rule is still a fixpoint in creation order (`exists_fix`, `Gsym_agree`).
- *Exp nodes, `genL`, `rwE`, and plain nodes after a witness generator* are 2b-i's cases unchanged.
  Their values read the shadow's `θ̂`, `ρ̂` and entries, which now include the witness generators'
  values and the fresh entries.

**Step 3: the walk.** `walk_W` drops its hypothesis `hasW (lastGo …) = false` and gains the class
(`QA` along the walk, from `walk_all`'s `PInv`, which 2b-ii-a′ carries to the same states). The
witness pushes (`pushF`'s fold) and the following `logRw` are the two new step cases. Every other
case is 2b-i's.

**Step 4: TB-S8's assembly.** Take the refusing pass that `loopA_fail` gives. By `reached_scale`
(no tower scale) and `reached_shift` (no shift), it runs at choices where both walks apply: the
class walk (`walk_all`) and the extended specialization walk. Rule out each row of the table above.

**Design check.** Nothing here changes a definition or a statement:
- the shadow, `Gsym` and `WInv` are proof-internal (`Walk0.lean`), not signed off;
- TB-D5 is untouched (alternative (4)'s fresh entry is what makes Step 2's symbol well defined);
- TB-S8's statement is the signed-off text.

Two points could have raised a design question; neither does.
- **Exp-level pieces.** A witness generator on an exp-level piece would make the tower irregular
  (`log` of an exp generator). `pushF`'s span test excludes it, and 2b-ii-a′'s regularity
  invariant already relies on that.
- **The branch of the fresh symbol.** The value `N·Lg(v̂) − Σkθ̂` is a constant in `A` with the right
  `E`, which is all the ledger's meaning (`LedgerValues`) asks.

So no design question; Lean may start.

**Estimate** (raw lines):

| piece | lines |
|---|---|
| the shadow's `genW` case and the after-witness `rwL` rule in `Gsym` (with `Gsym_agree`) | 80–120 |
| the `genW` visit under `WInv` (the `genL` extension with `u`, `û ∈ P` from `PQ`/`NV`) | 200–300 |
| the witness pushes' fold under `WInv` | 100–180 |
| `logRw` after a witness generator under `WInv` (the fresh entry: `E`-identity, `A`, constancy) | 200–300 |
| `walk_W` without `hasW`, joined with the class walk; the `undefined` exits after a witness generator | 150–250 |
| `symbols_const` for the after-witness symbols | 80–150 |
| the split charges' `Reached` invariant (`"repeat"` at a split) | 40–80 |
| TB-S8's assembly | 120–200 |
| statement check (TB-S8 a theorem) and ADR | about 80 |
| **total** | **1,050–1,660 raw** |

With 2b-ii-a′'s calibration (its pieces landed within or near their estimates), that is under the
2,500 trigger.

#### The lead's decision on the 2b-ii-b review (2026-11-29), verbatim

> The 2b-ii-b review found H-1: a witness piece can be negative at r
> (exp(⅓·log(−(x−2)³)), piece x − 2, at every admissible r), with no log
> in (cS r).A, so WInv can't hold after it. Copy the report into
> notes/reviews/ with the provenance check. Revise the paper argument
> per the reviewer's fix: the after-witness walk uses the full germ
> exponential Eb (all germs analytic at r; agrees with Ec on Ac r),
> dropping A-membership for witness-dependent values; list every 2b-i
> lemma needing an Eb version (genE's t, rwE entries, comb_read uses,
> newVal_const's fresh-symbol case via F_deriv); fold in L-1 (cite
> WInv.hled), L-2 (the shadow-step variant for several annotations at
> p), L-3 (Step 4's wording). Add eH and eA as guards. Re-estimate
> against the 2,500 trigger. If over, stop for a decision; if under,
> the same reviewer gives a short confirmation of the revised paper
> before any Lean.

The review and its resolutions: `notes/reviews/2026-11-29-adr55-s2biib.md`.

#### 2b-ii-b: the after-witness specialization, paper argument v2 (2026-11-29, after the review's H-1)

v1 (above) is superseded. The review (`notes/reviews/2026-11-29-adr55-s2biib.md`) found H-1: a
witness piece can be negative at `r`, and then it has no logarithm in `(cS r).A`. Example:
`eH = exp(⅓·log(−(x−2)³))`, whose piece `x − 2` is negative at every admissible `r`. So `WInv`
can't hold after such a witness. v2 follows the reviewer's fix and folds in M-1 and L-1 to L-3.

**Goal and refusal table.** Both are unchanged from v1, and the review confirmed every row except
(A′)'s. TB-S8 holds once, in class, pass 1 refuses nothing; the fallback `pickC` never refuses
(`buildFQ_ne_internal`).

**Claim.** In class, a pass at reached choices never refuses `undefined` at a state whose annotations
contain a witness generator.

**The exponential (H-1's fix).** The after-witness walk reads exponentials in `C = cexpAn r`
(`Risch/TB/Real.lean`), not in `S = cS r`.
- `C` is the germ exponential on **all** germs analytic at `r`: `A_C = anSub r`, `E_C = expAn r`.
  It is a `CExp`: `E_add`, `E_ne`, `deriv_E` and `div_mem` on `A_C`.
- It agrees with `S` on `S.A` (`compat_cS`: `S.A ⊆ A_C`, `E_C = S.E` there; `Ec_mk`).
- 2b-i's walk already carries `C` and `Compat S C`: `WInv.toR`, `W_set` and `led_visit` turn
  `WInv`'s `S`-clauses into `C`-clauses for the visit lemmas (`SpecInvR`, `Spec3.lean`).

Membership in `S.A` is dropped for every value that can depend on a witness. Membership in `A_C` is
what the walk needs: it is analytic at `r`.

**Step 1: the witness pieces** (v1's Step 1, corrected).
- By argument (i) (`split_arg`, `QA`), a pushed piece is level 0, `u = ι(u₀)` with
  `κ(u₀)(r) ≠ 0` (`NV`). A covered `X` at an exp level is skipped, since it is in the span
  (`pushF_fold_SI`).
- Its value `û = κ''(u₀)(X)` is a germ analytic at `r` and nonzero there. It need **not** be in
  `S.P`: the review's `neg_not_mem_Pc` case.
- It has a logarithm in `A_C`: a germ `θ̂ ∈ anSub r` with `expAn θ̂ = û`. Take a primitive `g` of
  `û′/û` (`exists_primitive_germ`). Then `expAn g / û` is a nonzero constant `c`; set
  `θ̂ = g − log c`, with `log c` any complex logarithm of `c`. That makes `θ̂′ = û′/û`.
- The shadow takes a fixed choice `lw(û)` of such a `θ̂` (classical, for nonzero analytic germs).

**Step 2: the generalized invariant.** `WInv`'s exponential clauses are restated over a `CExp`
parameter `C′` with `Compat S C′`:
- `hθ`: `F θⱼ ∈ C′.A` and `C′.E (F θⱼ) = F ρⱼ`;
- `hled` (the review's L-1: the walk's ledger clause is `WInv.hled`, `E(â) = b̂`, not
  `LedgerValues`): `F aₗ ∈ C′.A` and `C′.E (F aₗ) = F bₗ`.

There are two instances.
- `C′ = S.toCExp`, a new definition: `A = S.A`, `E = S.E`, and `div_mem` from `cS_div`'s `hdiv`.
  This is 2b-i's walk unchanged in meaning. `buildFQ_undefined` keeps it, because its `κ₀ = −1`
  exit needs `S.P` membership (`exSym_P`, `prodE_P`, `zprd_mem_P`), and those are exactly
  `C′.A`-membership at this instance.
- `C′ = cexpAn r`: the after-witness walk, used from the pass's start. Its refusing state has a
  witness, so the `κ₀ = −1` exit is unreachable (`logConstAnn_undef`: that exit fires only without a
  witness). It never needs `S.P` membership of a witness-dependent value.

**The shadow's new cases.**
- **`genW u _`:** `θ̂ = lw(û)` and `ρ̂ = û`. Here `û` is read from `u` through `ι`'s preimage of its
  constants (classical; correct in class by Step 1). The shadow gains the parameters `ι` and `lw`.
- **After-witness log rewrite** (`rwL N k m`, `m` the fresh entry's unit vector, the entry
  `logK ℓ 1 κ false`): the symbol's value is `ŝ_ℓ = N·Lg(v̂) − Σ kⱼθ̂ⱼ`, with `Lg(v̂) = S.Lg(v̂)`,
  `v̂ ∈ S.P`. The rule `Gsym` reads it for entries created after the first witness. Before the first
  witness it keeps `symVal`'s values: `C′.E(â)` for exp entries, `S.Lg(b̂)` for log entries.
  - `ŝ_ℓ ∈ A_C`: `A_C` is an additive group containing `S.A` and every `θ̂ⱼ`.
  - `E_C(ŝ_ℓ) = v̂ᴺ / Π ρ̂ⱼ^{kⱼ} = b̂`, using `E_C(θ̂ⱼ) = ρ̂ⱼ` (`hθ`) and `E_C = S.E` on `S.Lg(v̂)`.
  - `ŝ_ℓ′ = 0`: it is `F P` of `N·D(v)/v − Σ kⱼ D(θⱼ)`, which is `0` in the tower because
    `spanQS` gave `D(v)/v = Σ (kⱼ/N) D(θⱼ)` with `k = N·r` exactly. So `newVal_const`'s new case
    goes through `F_deriv` and the tower identity, not `deriv_Lg` of a constant (the review's list).
  - It reads only generators made before entry `ℓ`, so `exists_fix` and `Gsym_agree` still apply.

**The 2b-i lemmas that need the `C′` version** (H-1's list, from the code). These are `S.A`/`S.E`
uses on values that can now read a witness:
- `WInv` (`hθ`, `hled`), `WInv.toR`, `W_set` (`hent`'s `vv.1 ∈ S.A ∧ S.E vv.1 = vv.2`), `W_push`
  (`hτA`).
- `led_visit` and `combA_real`: the ledger combinations `Σ mₗâₗ` in `A`, which `apply_W` uses for
  `rwLComb`.
- `apply_W`:
  - `hthA`;
  - the **genE** case: `t = (b̂ − q̂ + Σcθ̂)/d ∈ A` via `C′.div_mem`, so `div_mem_S` goes away;
  - the `genL` case: `θ̂ = S.Lg(v̂) ∈ S.A ⊆ C′.A` and `E_C(θ̂) = v̂` by `Compat`.
- `newE_W`: the **rwE** entries, `â = (b̂ − Σkθ̂)/m ∈ A`, with symbol `C′.E(â)`.
- `NewVal` and `symVal`: exp entries read `C′.E`; the after-witness case is new.
- `comb_read`'s uses: entries' `b̂ ≠ 0` from `C′.E_ne`, not `S.P_ne_zero`.
- `logRw_W`: before a witness unchanged at `C′ = S.toCExp`. At `C′ = cexpAn r`, the before-witness
  branches read `S.P` only for actual values (`v̂`, `κ̂₀`), which stay in `S.P`. The fresh branch is
  new.
- `bstep_W`, `walk_W`: `hdiv` becomes `C′.div_mem`; `walk_W`'s `hasW = false` is dropped for the
  `cexpAn` walk.
- `Const2b`: `newVal_const` (`C′.deriv_E`; the fresh case via `F_deriv`), `walk_const`,
  `symbols_const`, `init_WInv`.
- The shadow lemmas (`shStep_len`, `fold_len`, `fold_agree`, `shadow_epos`, `shadow_step`,
  `fold_ent_prefix`, `fold_len_indep`): one new case each, for `genW`.
  - **L-2:** after the witness pushes, the `rwL` at `p` follows `genW` annotations at the same `p`.
    So `shadow_step`/`shadow_epos`, which assume no earlier annotation at `p`, get a variant for
    annotations at `p` that don't read `created`.
- `hP0_FQ` needs only constancy, so it is unaffected (the review).

**Step 3: the walk.** The `cexpAn r` walk runs the whole pass. It carries `WInv` at `C′ = cexpAn r`
together with argument (i)'s `QA` at every state (`apply_QA`, `split_push_SI`'s pieces), so that
each push has Step 1's `û`. The new step cases are:
- the `genW` visit: 2b-i's `genL` extension with argument `u` and value `lw(û)`;
- the witness pushes' fold;
- the after-witness `logRw`.

**Step 4: TB-S8's assembly** (L-3's wording). The refusals are excluded one by one:
- `"repeat"` (`loopStep`) is excluded by `reached_scale`, `bpass_rescaleE_fresh`, and the new
  `Reached` invariant that kind-2 charges are the `splitAt` positions;
- `"fuel"` (`loopA`) by `fuelOf_sufficient`;
- `"not sfIn"` by `sfIn`;
- `rootOverLog` by `loopA_ne_root`;
- `internal` by `buildFQ_ne_internal`;
- `undefined` without a witness by `buildFQ_undefined` against `ValidC`.

For the (A′) row, `loopA_fail` (with `w = undefined ≠ outOfScope`) gives reached choices whose
pass refuses `undefined` at a state with a witness. By `reached_scale` and `reached_shift`, that
pass runs at choices where the `cexpAn r` walk applies. Its formal-zero exits (`inv`, negative
`zpow`, `log` of `0`) then contradict `LocalOK` at `r`, as in `bstep_undef_W`.

**Guards** (`Test/Adr55WitSign.lean`, new):
- `eH` and `eA` are `sfIn`, build, and have exactly one witness generator each, with piece `x − 2`;
- `x − 2 ∉ (cS 1).P`, and `2πi, πi ∉ (cS 1).A`;
- controls: `exp(½·log x²)` builds with witness `x`; `inv(x − x)` refuses `undefined`; the positive
  germ `2 − x` fails `neg_not_mem_Pc`'s hypothesis.
- It compiles in 9.4 s with 4.1 GB peak RSS. Flipping two guards (`witnesses eH == []`,
  `res eA == "undefined"`) gives exactly two errors.

**Design check.**
- New or changed definitions: `S.toCExp`, the shadow's `genW` case and parameters (`ι`, `lw`),
  `lw`, `WInv` over `C′`, and the after-witness rule in `Gsym`. All are proof-internal
  (`Walk0.lean`, `Const2b.lean`; none signed off).
- TB-D5 and the statements are unchanged.

**Re-estimate (M-1)** (raw lines; "changed" lines count toward the trigger like new ones, since
the measure is `git diff --shortstat` insertions):

| piece | lines |
|---|---|
| generalizing 2b-i over `C′`: `WInv`, `W_set`, `W_push`, `led_visit`, `combA_real`, `apply_W`, `newE_W`, `NewVal`/`symVal`, `comb_read`'s uses, `logRw_W`, `bstep_W`, `walk_W`, `Const2b`; `S.toCExp` and the 2b-i instance (about 215 lines name `S.A`, `S.E`, the shadow, `WInv` or `hdiv` today) | 300–450 |
| the shadow's `genW` case through its lemmas (`ι`, `lw` parameters) | 60–120 |
| L-2's same-position variant of `shadow_step`/`shadow_epos` | 40–80 |
| `lw`: a logarithm in `anSub r` of a nonzero analytic germ (`exists_primitive_germ` plus a constant) | 60–120 |
| the `genW` visit under `WInv` at `cexpAn r` | 150–250 |
| the witness pushes' fold | 100–180 |
| the after-witness `logRw` (fresh entry: `A_C`, `E_C`-identity, `NewVal`'s new case) | 200–300 |
| `newVal_const`'s fresh case (`F_deriv`), `walk_const`/`symbols_const` after a witness | 80–150 |
| the joint walk (`WInv` at `cexpAn r` with `QA`), `û` from `PQ`/`NV` | 210–350 |
| the `undefined` exits after a witness | 60–120 |
| the split charges' `Reached` invariant | 40–80 |
| TB-S8's assembly | 120–200 |
| statement check (TB-S8 a theorem) and ADR | about 80 |
| **total** | **1,500–2,480 raw** |

**Against the 2,500 trigger.**
- The raw range is under it, but its top is within 20 lines.
- With the +15% calibration used for 2b-i and 2b-ii, the range is 1,730–2,850, and its upper part
  is over.
- 2b-ii-a′'s run-level pieces landed within their estimates (68, 119 and 135 lines against
  60–80, 80–120 and 120–190). But the generalization here is a refactor of 2,000 lines of 2b-i
  proofs, which has no calibration yet.
- So the estimate straddles the trigger.

#### The lead's decision on v2's estimate (2026-11-29), verbatim

> Decision: keep the 2,500 trigger with a checkpoint: once the short
> confirmation of v2 reports no gap, do the generalization first (the
> walk invariant over an exponential parameter, 2b-i's proofs
> generalized), then stop and re-estimate the rest with that measured
> cost. If the re-estimate exceeds 2,500, we split at that point
> (generalization + after-witness walk, then TB-S8's assembly).
> Send v2 to the reviewer for its short confirmation now.

v2 was sent to the reviewer session on 2026-11-29. The message carried facts only (rule 16): v2's
path, the lead's decision verbatim, and the commits of the review note and the guards.

#### The lead's decisions on the v2 confirmation (2026-11-29), verbatim

> v2 confirmed: copy ~/scratch/review-adr55-s2biib-v2/REPORT.md into
> notes/reviews/ with the provenance check. Fold in M-1′ (walk at
> S.toCExp up to the first witness generator, then switch to the
> cexpAn r invariant through compat_cS; walk_W's prefix split at the
> first witness; eJ as a permanent guard) and L-4 (a variant of
> exists_primitive_germ returning g analytic at r). Then, as decided:
> the generalization first (the walk invariant over an exponential
> parameter), then stop at the checkpoint and re-estimate the rest
> (including the switch); split if the re-estimate exceeds 2,500.

> Accept v3's fix for M-1′ (walk at S.toCExp up to the first witness,
> switch to cexpAn r through compat_cS, continue; eJ as a permanent
> guard) and L-4 (a variant of exists_primitive_germ returning an
> analytic primitive), without another review round: it is the
> reviewer's own proposed fix. Copy the v2 confirmation report into
> notes/reviews/ with its provenance and resolutions, put v3 into the
> ADR, and start the generalization; stop at the checkpoint after it
> and re-estimate the rest (including the switch); split if it exceeds
> 2,500.

The confirmation and its resolutions: `notes/reviews/2026-11-29-adr55-s2biib-v2.md`.

#### 2b-ii-b: paper argument v3, the changes to v2 (2026-11-29, after the confirmation's M-1′ and L-4)

The confirmation review (`notes/reviews/2026-11-29-adr55-s2biib-v2.md`) confirmed v2's fix of H-1
and found one gap.

**M-1′.** A log rewrite made before the first witness can be real-type (`rwL` with no new entry,
`κ₀ = 1`). Its visit goes through `SpecInvR.visit`'s `hrwL` left branch, which concludes
`rwLComb ∈ S.A` through `S.Lg_E`. That needs `S.A` membership of the generators' values and the
ledger exponents (`apply_W`'s `hthA`, `hzθ`, `combA_real`).

A walk over `cexpAn r` from the pass's start records only `anSub r` membership, so it can't cross
such a rewrite. The review's `eJ = log(x²) + log(x³) + eH` is `sfIn` and builds. Its last pass has
`4: rwL N=2 k=[3] m=[]` before `12: genW`.

**v3's walk** (the review's first fix):
1. Walk 2b-i's invariant at `C′ = S.toCExp` from the pass's start up to the first witness. This is
   `walk_W` as it stands, on the prefix of positions before the first `genW` push, so `hasW = false`
   holds on that prefix.
2. At the first push, convert the invariant to `C′ = cexpAn r` through `compat_cS`:
   - `S.A ⊆ anSub r`;
   - `expAn = S.E` on `S.A`;

   so `hθ` and `hled` carry over. This is the switch lemma, `WInv.toC`.
3. Walk at `C′ = cexpAn r` from there. After the first witness, every log rewrite takes the fresh
   branch, which is exact-type (`hrwL`'s right branch). No step after the switch needs `S.A`.

The first witness is pushed inside one step's fold (`pushF`), at the log position `p` itself. So
the split is:
- the prefix walk to the state before `p`'s step, at `S.toCExp`;
- the switch;
- the rest of `p`'s step at `cexpAn r`: the pushes, then `logRw` with the fresh entry;
- the walk after `p`, at `cexpAn r`.

**v3's other changes.**
- **Step 3:** "the `cexpAn r` walk runs the whole pass" becomes the prefix walk, the switch and the
  suffix walk above.
- **The lemma list:** the statement that the before-witness branches of `logRw_W` read `S.P` only
  for actual values is withdrawn. Those branches run only at `S.toCExp`. At `cexpAn r`, only the
  fresh branch is needed.
- **L-4:** `exists_primitive_germ` (`Analytic/Elementary.lean:541`) states only `∃ g, g′ = …`. Its
  proof builds an analytic germ. `lw` needs a variant that also gives `g ∈ AnG r`: a few lines,
  within `lw`'s 60–120.

**Re-estimate:**
- The switch lemma and `walk_W`'s prefix split at the first witness: 40–100.
- New total: **1,540–2,580 raw**; **1,770–2,970** with the +15% calibration.
- Against the 2,500 trigger it still straddles, a little higher than v2.
- The lead's checkpoint (the generalization first, then re-estimate with its measured cost) is
  unchanged by this: the switch lemma belongs to the after-witness walk, not the generalization.

**The guard** (`Test/Adr55WitSign.lean`, the lead: permanent): `eJ` is `sfIn` and builds `ok`, and
its pass 1 has a real-type rewrite at position 4 (`rwL N=2 k=[3] m=[]`) before the witness at 12,
whose rewrite takes the fresh entry (`rwL N=1 k=[0, 3] m=[1]`), piece `x − 2`.
- One builder run (`buildCT` gives the result and the trace together).
- The whole file compiles in 106 s with 4.2 GB peak RSS (the run_tests.py default limit is 300 s).
  Three separate runs took 278 s.
- Flipping the rewrite's `m` gives exactly one error.

#### 2b-ii-b: the generalization done; the checkpoint re-estimate (2026-11-29)

**Done** (`e044c9a6`): the walk invariant over an exponential parameter.
- `WInv`, the shadow, `symVal`, `Gsym` and `NewVal` are stated over a `CExp` `C`.
  - Exp generators' radicals and exp entries' symbols read `C.E`.
  - The invariant's generator and ledger clauses read `C.A` and `C.E`.
- These are now generic in `C`:
  - `W_set`, `W_push`, `led_visit`;
  - `combA_real`, now over any additive subgroup;
  - `newE_W`;
  - `apply_W`, where the real-type rewrite becomes a hypothesis: `C.A ⊆ S.A`, or the rewrite is
    exact.
- `logRw_W`, `bstep_W`, `walk_W` and the `undefined` exits (`exSym_P`, `logRw_undef_W`,
  `bstep_undef_W`) take `C.A ⊆ S.A`: they are 2b-i's walk, used before the first witness.
- New `expC S hdiv`, 2b-i's instance (`Compat` by `rfl`). `buildFQ_undefined` uses
  `expC (cS r)`.
- No statement changed. `lake build` passes (5,222 jobs) and `Test/Adr55Statements.lean` compiles.
  `#print axioms` on `buildFQ_undefined`, `buildFQ_refused_meaning` and `walk_W`: `propext`,
  `Classical.choice`, `Quot.sound`.

**Measured cost:** 317 lines (`git diff --shortstat abbd28d7 -- Risch`: 317 insertions, 286
deletions), against the estimate of 300–450. That is the low end, about 0.85 of the midpoint.

**The rest, re-estimated** (raw lines, from v2's table with v3's switch):

| piece | lines |
|---|---|
| the shadow's `genW` case through its lemmas | 60–120 |
| L-2's same-position variant of `shadow_step`/`shadow_epos` | 40–80 |
| `lw` with L-4's analytic primitive | 60–120 |
| the `genW` visit at `cexpAn r` | 150–250 |
| the witness pushes' fold | 100–180 |
| the after-witness `logRw` (fresh entry) | 200–300 |
| `newVal_const`'s fresh case, `walk_const`/`symbols_const` after a witness | 80–150 |
| the joint walk with `QA`, `û` from `PQ`/`NV` | 210–350 |
| v3's switch (`WInv.toC`, `walk_W`'s prefix split at the first witness) | 40–100 |
| the `undefined` exits after a witness | 60–120 |
| the split charges' `Reached` invariant | 40–80 |
| TB-S8's assembly | 120–200 |
| statement check (TB-S8 a theorem) and ADR | about 80 |
| **rest** | **1,240–2,130 raw** |

**Total for 2b-ii-b:** 317 done plus 1,240–2,130 to go, so **1,557–2,447 raw**.
- Scaling the rest by this stage's own measured ratio (about 0.85) gives about 1,370–2,130.
- With the blanket +15% calibration used for earlier stages, the total is 1,743–2,767, whose top
  is over 2,500.
- So the raw re-estimate is under the trigger at its top, by about 50 lines. Stopped at the
  checkpoint for the lead's decision.

#### The lead's decision at the checkpoint (2026-11-29), verbatim

> Decision: continue 2b-ii-b under the 2,500 trigger, no split now (the
> generalization measured at 317 lines, low end; the stage's measured
> ratio projects ~1,370–2,130 total). The trigger is firm: if crossed,
> stop and split at the after-witness walk / TB-S8 assembly boundary.
> Continue: the switch at the first witness (v3), the witness-generator
> visit, the after-witness log rewrite, the joint walk with the class
> facts, then TB-S8's assembly and the statement check; stop for
> trust-base sign-off before the gate.

#### 2b-ii-b done: TB-S8 proved; stopped for the trust-base sign-off (2026-11-29)

**1,468 Lean lines** on `adr55-stage2biib` (`git diff --shortstat abbd28d7 -- Risch`; 417 deletions),
under the firm 2,500 trigger. No `sorry`. `#print axioms` on `Risch.TB.buildFQ_complete`,
`Risch.TB.L5.bpass_undef_cls`, `Risch.TB.buildFQ_undefined`, `Risch.TB.buildFQ_refused_meaning` and
`Risch.TB.W0.walk_W`: `propext`, `Classical.choice`, `Quot.sound`. `scripts/check_axioms.sh` passes
(30,907 declarations).

**What was built, by commit** (insertions under `Risch/` per commit, `git log --shortstat`).
Later commits rewrite lines earlier ones inserted, so these sum to 2,030. The trigger's measure is
the net diff, 1,468.

| commit | content | insertions |
|---|---|---|
| `e044c9a6` | the walk invariant over an exponential parameter (the checkpoint) | 317 |
| `02357c1b` | the shadow's after-witness cases: `evW`, `lwC`, the created log entry's exact value, `E_shat` | 281 |
| `f0c3f8ab` | `W_pushW`, `push_fold_W` | 170 |
| `8ccca1f5` | the log rewrite on both sides of a witness | 83 |
| `6cffeb0f` | `bstep_W` with the push fold; `AnnR`, `shadow_real`, `WInv.real`; L-2's same-position variant | 481 |
| `be8dd79b` | the push fold as an abstract outcome; `CovX` skipped (`WalkW`) | 157 |
| `6b0207a7` | `pieceVal`, `exists_logAn` (L-4), `evC`, `nv_facts` | 85 |
| `7bb67b21` | `chain_prefix`, `bstep_go_facts` with witnesses | 34 |
| `55b4a00a` | the walk and constancy over a pass with witnesses (`Inv`, `PushOK`) | 67 |
| `cfdaaeed` | the `undefined` exits on both sides of a witness (`FoldOK`) | 62 |
| `e75b6e0e` | the class invariant `InvC`, `foldOK_cls` | 83 |
| `0f06547c` | `bpass_undef_cls`: in class no pass refuses `undefined` | 80 |
| `c4342ac4` | no repeated charge; `loopA_oos`; TB-S8 `buildFQ_complete` | 130 |

The checkpoint's re-estimate for the rest was 1,240–2,130 raw. The rest landed at 1,151 net
(1,468 − 317), below that range.

**Two changes to v3, both proof-internal.**
- **v3's switch at the first witness was not needed.** The real-type rewrite before a witness needs
  the generators' values and the ledger's `a`s in `S.A`, not `C.A ⊆ S.A`.
  - The shadow's values are in `S.A` by construction before any witness (`shadow_real`), given the
    run invariant `AnnR`: every exp annotation's position has its actual value in `A`, every log
    annotation's in `P` (`apply_AnnR`, `bstep_AnnR`).
  - So one walk at `cexpAn r` runs the whole pass, and 2b-i's `buildFQ_undefined` runs the same
    lemmas at `expC (cS r)`.
  - This replaces the switch lemma and the bridging of two exponentials' symbol rules.
- **L-4 without a primitive.** A germ analytic and nonzero at `r` has the analytic logarithm
  `log(f/f(r)) + log f(r)` (`exists_logAn`, via Mathlib's `AnalyticAt.clog`). No variant of
  `exists_primitive_germ` was needed.

**The shadow's log rule** (proof-internal). A created log entry's shadow value is the rewrite's
exact `N·Lg(v̂) − Σkθ̂ − Σmâ`, before and after a witness.
- Its `E` is the entry's `b` (`E_shat`), so the visit's exact branch applies to every created entry.
- Before a witness it is also `Lg` of that `b`, because both are logs of the same `b` in `S.A`.
- `NewVal`'s log case became "in `C.A` with `E` a constant", so constancy covers both sides.

**Statement check (trust base; for the lead's sign-off).**
- `Test/Adr55Statements.lean`, regenerated: TB-S8 moves from the stated proposition
  `buildFQ_complete_P` to a theorem in the draft's text, proved by `Risch.TB.buildFQ_complete`
  with `#same_type` and `#same_binders`.
  - No stage-2 statement remains a stated proposition.
  - The regenerated file differs from the branch's previous version only there, in the new import
    (`Risch.TB.S8`) and in the doc comment.
  - It compiles with no output.
- The generator changes: `STAGE2` is empty, `LABEL` labels TB-S8, `header.lean` imports
  `Risch.TB.S8`.
- `scripts/test_adr55_statements.py`: TB-S8 moves to the theorem list.
  - Two new perturbed copies that must fail to compile: TB-S8 without `hsf`, and TB-S8 with `hch`
    implicit.
  - The two TB-S8 `_P` text perturbations become copy perturbations: without `hsf`, and without
    `hch`.
- `notes/lemma-map.md`: row RISCH-0055-6 (`Risch.TB.buildFQ_complete`, `proved`).
  - Negative control: the row naming `buildFQ_completeZZ` fails `check_lemma_map.py` ("not a
    declaration in Risch/"; "has no `proved` row naming it").
  - Restored, the check passes (337 proved rows, 969 signed-off statements, 0 warnings).
- The guards `Test/Adr55WitSign.lean` (`eH`, `eA`, `eJ`) are unchanged.

**The negative-control run** (2026-11-29 14:15, once the gate lock was free):

```
python3 scripts/test_adr55_statements.py --jobs 4
Adr55Statements negative control passed (2 positive controls; 56 perturbed copies rejected by Lean;
8 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete
only; 59 compiles, 4 at a time)
```

Against 2b-ii-a′'s run (54 copies, 8 texts), the two new TB-S8 copies (without `hsf`; `hch`
implicit) are rejected. The two TB-S8 text perturbations replace the two `_P` ones, and both are
rejected. The refuse-everything builder still fails exactly at `complete`.

**Checks run.**
- `lake build` passes (5,224 jobs).
- `check_imports.py` passes (1,224 files).
- `check_axioms.sh` passes.
- `check_lemma_map.py` passes.

**Not done here.** TB-S9 (`towerBuilderFQ`, the interface instance) is not built. TB-S6 and TB-S8,
which it needs, are both proved now.

The merge waits for the lead's sign-off on these trust-base changes. 2b-ii-b's branch contains
2b-ii-a′'s commits, whose gate is held for main's `test_k0_wrappers.py` limit.

#### The lead's sign-off of 2b-ii-b's statement check (2026-11-29), verbatim

> Signed off: Test/Adr55Statements.lean with TB-S8 as a theorem (no
> stated propositions remain), the two new controls, the generator
> change, lemma-map row RISCH-0055-6. Gate adr55-stage2biib after the
> 2b-ii-a′ re-gate lands (merge main in first). Then build TB-S9, the
> interface instance towerBuilderFQ from TB-S6 and TB-S8, with its pin,
> completing ADR 0055; stop for trust-base sign-off before its gate.
> Update the status table at each gate.

#### TB-S9 built: the interface instance, completing ADR 0055; stopped for the trust-base sign-off (2026-11-29)

**`towerBuilderFQ`** (`Risch/TB/Instance.lean`, branch `adr55-tbs9`, cut from `adr55-stage2biib`).
- The body is the signed-off draft's text (v3) verbatim: `build` is `buildFQ`; `checked` is TB-S5
  (`buildC_checked`); `complete` is TB-S8; `refused_meaning` is TB-S6; `ledger_free` is TB-S10
  (`ledgerFreeB_sound`).
- 24 Lean lines (the file, with its header; plus the import in `Risch.lean`).
- `#print axioms Risch.TB.towerBuilderFQ`: `propext`, `Classical.choice`, `Quot.sound`.
- `lake build` passes (5,225 jobs).

**Its pin (trust base; for the lead's sign-off).**
- `Test/Adr55Statements.lean`, regenerated: the draft's definition is copied verbatim into
  `Adr55Check.T` and pinned by `example : @Adr55Check.T.towerBuilderFQ =
  @_root_.Risch.TB.towerBuilderFQ := rfl`.
  - The fields other than `build` are proofs, so the pin fixes the builder.
  - The regenerated file differs from 2b-ii-b's only there, in the import `Risch.TB.Instance` and
    in the doc comment. It compiles with no output.
- The generator: `gen_thms.py`'s new `DEFPIN` copies the draft's definitions named there and emits
  the `rfl` pin; `header.lean` imports `Risch.TB.Instance`.
- `scripts/test_adr55_statements.py`:
  - **Text check.** The copy must be the draft's text (`SIGNED_DEF`, frozen) and carry the `rfl` pin.
  - **Two new perturbed copies** that must fail to compile: the copy's `build` refusing every input,
    and the pin aimed at a builder that refuses every input.
  - **Two new text perturbations:** the copy refusing every input, and the pin removed.
  - A quick run of the text check on the regenerated file: honest, no failures; both text
    perturbations rejected.
- `notes/lemma-map.md`: row RISCH-0055-7 (`Risch.TB.towerBuilderFQ`, `proved`).
  - Negative control: the row naming `towerBuilderFQZZ` fails `check_lemma_map.py` ("not a
    declaration in Risch/").
  - Restored, the check passes (338 proved rows, 0 warnings).

**The negative-control run** (2026-11-29 15:54):

```
python3 scripts/test_adr55_statements.py --jobs 4
Adr55Statements negative control passed (2 positive controls; 58 perturbed copies rejected by Lean;
10 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete
only; 61 compiles, 4 at a time)
```

Against 2b-ii-b's run (56 copies, 8 texts), the two new TB-S9 copies and the two new TB-S9 text
perturbations are rejected. The refuse-everything builder still fails exactly at `complete`.

**ADR 0055 is complete once this and the earlier stages land.** Every signed-off statement is proved
and pinned (stage 1, 2a, 2b), and the interface instance is built.

#### The lead's sign-off of TB-S9's pin, and the gate order (2026-11-29), verbatim

> Signed off: TB-S9's pin in Test/Adr55Statements.lean, the DEFPIN
> generator change, the new controls and text check in
> scripts/test_adr55_statements.py, lemma-map row RISCH-0055-7. The
> bf12fef failure is being fixed by the general-curves session (replay
> e20a78d, plus refs/keep/ for replayed commits), gating on its own
> first. Once it is on main: merge main in, gate 2b-ii-b, then merge
> main into adr55-tbs9 and gate TB-S9. Update the status table at each
> gate; when TB-S9 merges, mark ADR 0055 complete.

2b-ii-b's first gate failed (record `06b07adf`, 2026-11-29): the host self-test
`scripts/test_preflight.sh` replays commit `bf12fef`, which no longer exists.

The fix landed on main (`5a5bcfc7`), and 2b-ii-b's re-gate passed: merge `d01fc6bf`, record
`a8c0c227`.

#### TB-S9's gates (2026-11-29): both records

1. **First gate: FAILED, record `f2cd96a9`.** It ran on the merge of `adr55-tbs9` at `3ca30456`,
   reported `Busy: no`, and pushed nothing. The only failing step was step 13, the harness
   self-test `scripts/test_proclimit.py`:
   - its `test_cpu_secs_counts_cpu_not_wall` got `('ok', 0, None, 1.009…)`: the command ran
     normally, but `run_limited_rusage` reported no CPU time;
   - the branch does not touch `scripts/proclimit.py` or its test, and the same step passed on
     `d01fc6b` 40 minutes earlier;
   - the flake is recorded as `notes/known-debt.md` § 29.
2. **The lead, verbatim:** "Go: re-gate adr55-tbs9 unchanged (the test_proclimit.py failure is a
   flake in the harness's CPU-time measurement, unrelated to TB-S9). Record both gate records. When
   TB-S9 merges, mark it merged and ADR 0055 complete in the status table."
3. **Re-gate: passed, record `70494896`.** The branch was unchanged (`3ca30456`), and main had moved
   to `dd4aaca4`. The merge `b81c55eb` and its record were pushed. The record says `Busy: yes`
   (mean 1.3, max 6.4 busy cores outside the container); every step passed.

ADR 0055 is complete. Its answer-level limitations pass to S2b (ADR 0051):
- `withW` and `notFree` claim nothing (ADR 0051 v1, decision W);
- the re-basing fallback gives a non-free ledger (`notes/known-debt.md` § 27);
- the conditional (independence-hypothesis) case of completeness is still to come.

## Signed off (2026-11-25): the confirmation of TB-S12 and the fixes before stage 2

### The lead's decision on v5's confirmation (2026-11-25), verbatim

> ADR 0055 v5 confirmation: copy ~/scratch/review-adr55v5/REPORT.md
> into notes/reviews/ with the provenance check. ADR 0055 v5 signed off
> (stage 1 and stage 2 statements as written), with the TB-S12 proof
> plan fixed before stage 2: M-1 invariant 2 restated (integral on
> every exp generator; preservation including exp-generator-set
> stability; badE in the last step), Ex2 as a permanent guard; L-1
> invariant 3 covers splits (log-constant coordinates only, fr
> unchanged) and dependent ledgers; L-2 hc stated as the fourth
> invariant of Reached, listed with TB-S12a/b. N-1 replace the control
> with the reason-free form (every TowerBuilderFQ builds x). N-2 add
> mutants dropping splitAt from unsplit and skipping mergeE's divisor
> update. Record the in-class observation. Update the three "entry 21"
> citations to entry 23 by heading. Merge the ADR docs-only under the
> lock, then start stage 1's build under its stop trigger (14,625
> calibrated), stopping for trust-base sign-off before its gate.

The report is `notes/reviews/2026-11-25-adr55v5.md` (REPORT verbatim, with its provenance check).
**The signed-off draft is `notes/decisions/0055-draft/signed/`**: v5's `Draft.lean`, `TestsBody.lean`
and `TestsEd.lean` with the changes below. v5's statements are signed off as written, with one
statement added (TB-S12c) and one proved control replaced (`builder_builds_x`). No other statement or
definition changes.

### Resolutions

| finding | resolution | where |
|---|---|---|
| M-1 TB-S12a's invariant 2 is false as stated (`Ex2`, `Ex1`) | restated: after `(0, p)`, `p`'s coefficients on every **exp** generator are integral; preservation proved including the stability of the set of exp generators; the last step cites `badE` (below). `Ex2` is a permanent guard (P4) | "TB-S12a: freshness (the proof), as signed off"; `loopStep_fresh`'s docstring; `TestsEd.lean` P4 |
| L-1 invariant 3 omits splits and dependent ledgers | both cases added (below) | the same section |
| L-2 TB-S12b's `hc` is an unstated invariant | stated as **TB-S12c**, `reached_charged_kinds` (`sorry`, stage 2), the fourth invariant of `Reached`, listed with TB-S12a/b; `fuelOf_sufficient`'s docstring cites it | `Draft.lean`; failure-site row "the fuel's measure does not decrease" |
| N-1 the control is stated for one fixed reason | replaced by the reason-free form **`builder_builds_x`** (proved): every `TowerBuilderFQ` builds `x`, for every representative. Test P3 derives from it that no builder refuses every input whatever reason it gives on each (the old control's statement, for any refusal pattern) | `Draft.lean` (Guard section); `TestsBody.lean` P3 |
| N-2 no mutant targets split or re-basing freshness | M59 (`splitAt` dropped from `unsplit`) and M60 (`mergeE` keeps the old divisor) | `signed/mutants_n2.json`; item 8 below |
| observation: in-class inputs never take the tower-rescale branch (argued) | recorded below, not relied on | "The in-class observation" |
| (the lead) the three "entry 21" citations | now cite known debt entry 23, "The tower builder's rescaled generators and large input powers are slow (performance limits)", by heading | v5's resolutions row L-3, v5 item 9, `notes/reviews/2026-11-24-adr55v4-2.md`'s row L-3 |

### TB-S12a: freshness (the proof), as signed off

Let `rn` be reached (`Reached`), and let `loopStep … rn tw = .inr (rn', tw', b)`. The new pairs are
`ps.map (2, ·)` (a split, `ps ≠ []`), `[(0, p)]` (a tower rescale at exp position `p`) or `[(1, p)]`
(a re-basing at exp position `p`). Freshness follows from three invariants of reached choices, each
by induction on `Reached`. A fourth invariant, TB-S12c, gives `charged_le`'s `hc`.

1. **Splits** (unchanged from v5). `rescaleS ps` is returned only with `ps = unsplit.eraseDups`,
   where `unsplit` lists log positions not in `rn.splitAt`, and it is non-empty (the branch's guard).
   `splitAt` only grows, and `(2, g) ∈ charged ↔ g ∈ splitAt` (the two are appended together). So
   the new `(2, g)` are fresh and pairwise distinct (`eraseDups`).
2. **Tower rescales** (restated; review of v5, M-1). Invariant: if `(0, p) ∈ rn.charged`, then in
   every pass from `rn`, position `p`'s coefficient vector `r` (the derivative of `p`'s argument in
   the tower's `w`) is integral **on every exp generator**. Its log coefficients may stay fractional:
   `Ex2`'s run after `(0, 9)` has `r = [1, 1/3]` over `gpos [1, 6]`, because `genE` uses one
   coefficient per log *position* and the absorbing exp generator (position 1) is visited before
   the log piece (position 6).
   - *It holds right after the restart that charged `(0, p)`.* `.rescale … p` is returned in two
     branches. In the `tryE` branch, every bad exp generator at `p` is rescaled (v5, H-2 (b)): the
     absorbing one by `q = (r e).den`, the others by their denominators. In the `bad ≠ []` branch,
     reached only with `badL = []`, every bad generator is an exp generator and is rescaled by its
     denominator. Rescaling an exp generator by `d` multiplies `p`'s coefficient on it by `d`.
   - *It is preserved by later restarts.* A rescale multiplies a coefficient by its `d`. A split
     replaces a log generator by witness pieces with integer multiplicities (`decompLv`), and an
     absorption adds a log combination to an exp generator's argument. Both change an exp
     generator's argument only by amounts in the log-derivative span. **The set of exp generators
     is stable:** a generator is an exp generator when its argument's derivative is not in the span
     (`spanQS` returns `none`), and adding a log-span amount does not move a rational derivative
     into or out of the log-derivative span. So no exp generator becomes a log generator or
     disappears, and `p`'s coefficients on exp generators stay integral. A re-basing changes only
     the ledger.
   - *Hence `(0, p)` is never charged again.* `.rescale … p` needs **`badE ≠ []`**, a fractional
     coefficient on an exp generator, in both branches (`badE.findSome? tryE`; and `bad = badE` in
     the second). Fractional log coefficients alone lead to `rootOverLog` (`tryE` finds no bad exp
     generator), as on `Ex2` and `Ex1`.
3. **Re-basings** (with splits and dependent ledgers; review of v5, L-1). Invariant: if
   `(1, p) ∈ rn.charged`, `p`'s coordinates over the ledger's **exp-constant** entries (`fr`'s
   coordinates) are integral. Right after the re-basing, the entries' divisors were multiplied by the
   denominators (`mergeE`). They stay integral:
   - later re-basings only multiply divisors (`mergeE` multiplies `lookD acc pd.1 1` by `pd.2`);
   - tower restarts do not change `p`'s constant part (`q = v − Σ kⱼθⱼ` is read from the value, not
     from the scales);
   - **a split** adds `k_g·λ` to `p`'s constant part, where `λ` is a log constant of the split
     content. It has coordinates only on log-constant ledger entries, which lead to `newE`, not to
     `rescaleE`. So `fr` is unchanged;
   - **dependent ledgers:** a later `newE` appends an entry (`L ++ [.expK i a]`) and does not change
     the earlier entries or their divisors, so `p`'s coordinates on the earlier entries are
     unchanged. `p`'s coordinate on the new entry is integral by construction (`unitV … i` scaled
     by `lookD rn.ediv p 1`).

   Hence `p` never returns `.rescaleE … p` again: that needs `fr ≠ []`.
4. **Positions (TB-S12c, `reached_charged_kinds`; review of v5, L-2).** Every charged pair is at a
   position of `e₀`'s subterms of its kind: `(2, p)` at a log, `(0, p)` and `(1, p)` at an exp, in
   range. `rescaleS` lists `gpos` of log generators; `.rescale`/`.rescaleE` carry the exp position
   being visited; `(e₀.mapC ι).subterms` and `e₀.subterms` agree position by position. This is
   `charged_le`'s `hc`.

So every appended pair is fresh (TB-S12a). With TB-S12c and TB-S12b, at most `2·nEL e₀` pairs are
ever charged, so at most `2·nEL e₀` restarts happen, and `fuelOf e₀ = 2·nEL e₀ + 1` passes suffice
(TB-S12, `fuelOf_sufficient`). The argument uses only `sfIn`.

### The in-class observation (the review's, argued, not machine-checked; not relied on)

Under `complete`'s hypotheses (`ChainTrans`: every exp/log value lies in `F` or is transcendental
over `F`), a tower rescale at `p` would mean `exp(v)^d ∈ F(…)` with `exp(v) ∉ F(…)`. Then `exp(v)`
is algebraic over `F` but not in it, which `ChainTrans` excludes. If so, in-class inputs never
take the tower-rescale or absorption branch, and H-2's fix matters only outside the class. Every
`(0, p)` run the review found (Ed, Ed1, Ex1, Ex2) ends in `rootOverLog`, which fits this reading.
TB-S12a still covers the case, since it assumes only `sfIn`. Stage 2 may use the observation to
simplify L5, but no statement depends on it.

### Statements (changes at sign-off)

| id | name | change |
|---|---|---|
| TB-S12a | `loopStep_fresh` | statement unchanged; docstring's plan restated (invariants 2 and 3) |
| TB-S12b | `charged_le` | unchanged |
| **TB-S12c** | `reached_charged_kinds` | **new** (`sorry`, stage 2): `charged_le`'s `hc` holds on every `Reached` choice |
| TB-S12 | `fuelOf_sufficient` | statement unchanged; docstring cites TB-S12c |
| guard | `builder_builds_x` | **new, proved**; replaces `refuseAll_not_builder` |

### Changed expectations (rule 14; no `integral`/`notElementary` flip)

None. The new guard P4 (`Ex2`: `charged = [(2, 6), (0, 9)]`, `rootOverLog`, a fractional log
coefficient at position 9 after the rescale) asserts v5's behaviour (the review's run).

### 7. Failure-site table (as signed off)

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| the descent's tower (its derivation) or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a value's denominator vanishes (v3: no coefficient is read) | `walk_specialize`, `repOfC_specialize` |
| a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1) | `repOfC_sound`, `repOfC_specialize`, `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the tower is irregular | `repOfC_sound`, `repOfC_specialize` |
| a subterm is left without a value (restored, L3) | `repOfC_sound` |
| an answer is read at dependent symbol values | `integrateC_sound`, `ledgerFreeB_sound` |
| a known relation refutes `ranGen`'s hypothesis | `ledgerFreeB_sound`, `ledgerFree_values`, `logIndepFQ_sound`, `integrateC_sound` |
| a `notElementary` answer at generic symbols read at the actual values (restored, L3) | `repOfC_specialize`, `integrateC_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class (`sfIn`) is refused, or `internal` happens | `buildFQ_complete`, `buildFQ_refused_meaning` |
| an in-class input exhausts the fuel (new, H2) | `fuelOf_sufficient` |
| a refusal's meaning is vacuous (new, H2: the trace is no longer read) | `buildFQ_refused_meaning` |
| a refusal's reason is false | `buildFQ_refused_meaning` |
| a symbol reaches a generator's derivation in the SF class (new, M1) | `sfIn_towerSF` |
| a witness generator's log is outside the value field (new, H3: such certificates claim nothing) | `integrateC_sound` |
| no realization exists | `absorbed_nonvacuous`, `cS_div`, `cS_real`, `exists_realK` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |
| an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed) | `npowB_eq`, `zpowB_eq`, `buildFQ_complete` |
| the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12) | `buildFQ_complete` |
| the fuel's measure does not decrease (v4, re-review L-1; v5: stated about the step; signed off: `hc` stated, review of v5 L-2) | `loopStep_fresh`, `charged_le`, `reached_charged_kinds`, `fuelOf_sufficient` |
| a restart charges an exp position twice (v5, review of v4 H-2) | `loopStep_fresh` |
| `complete`'s hypotheses are unsatisfiable, so a refuse-everything builder is an instance (v5, review of v4 L-1; signed off: reason-free, review of v5 N-1) | `builder_builds_x`, `exists_realK`, `x_in_class`, `exists_algIndep_reals` |
| `rootOverLog` is read as out of the class on an input outside `sfIn` (v5, review of v4 L-2) | `buildFQ_refused_meaning` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table (as signed off)" --draft notes/decisions/0055-draft/signed/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row the descent's tower (its derivation) or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a value's denominator vanishes (v3: no coefficient is read): walk_specialize, repOfC_specialize
ok   row a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1): repOfC_sound, repOfC_specialize, absorbed_nonvacuous, cS_div, cS_real
ok   row the tower is irregular: repOfC_sound, repOfC_specialize
ok   row a subterm is left without a value (restored, L3): repOfC_sound
ok   row an answer is read at dependent symbol values: integrateC_sound, ledgerFreeB_sound
ok   row a known relation refutes `ranGen`'s hypothesis: ledgerFreeB_sound, ledgerFree_values, logIndepFQ_sound, integrateC_sound
ok   row a `notElementary` answer at generic symbols read at the actual values (restored, L3): repOfC_specialize, integrateC_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class (`sfIn`) is refused, or `internal` happens: buildFQ_complete, buildFQ_refused_meaning
ok   row an in-class input exhausts the fuel (new, H2): fuelOf_sufficient
ok   row a refusal's meaning is vacuous (new, H2: the trace is no longer read): buildFQ_refused_meaning
ok   row a refusal's reason is false: buildFQ_refused_meaning
ok   row a symbol reaches a generator's derivation in the SF class (new, M1): sfIn_towerSF
ok   row a witness generator's log is outside the value field (new, H3: such certificates claim nothing): integrateC_sound
ok   row no realization exists: absorbed_nonvacuous, cS_div, cS_real, exists_realK
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
ok   row an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed): npowB_eq, zpowB_eq, buildFQ_complete
ok   row the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12): buildFQ_complete
ok   row the fuel's measure does not decrease (v4, re-review L-1; v5: stated about the step; signed off: `hc` stated, review of v5 L-2): loopStep_fresh, charged_le, reached_charged_kinds, fuelOf_sufficient
ok   row a restart charges an exp position twice (v5, review of v4 H-2): loopStep_fresh
ok   row `complete`'s hypotheses are unsatisfiable, so a refuse-everything builder is an instance (v5, review of v4 L-1; signed off: reason-free, review of v5 N-1): builder_builds_x, exists_realK, x_in_class, exists_algIndep_reals
ok   row `rootOverLog` is read as out of the class on an input outside `sfIn` (v5, review of v4 L-2): buildFQ_refused_meaning
failure-site check passed (27 rows, draft notes/decisions/0055-draft/signed/Draft.lean)
exit 0
```

### 8. Mutation table (signed-off additions)

From the shared harness (`main`'s `scripts/mutate_common.py` at `19b5f331`, after the `sorry_helper`
fix), on the signed-off draft, root `wt-adr53` at `26ee56c3` (v5's), each under the 16 GB scope at
nice 19. The helpers are v5's with `builder_builds_x` in place of `refuseAll_not_builder`.

```
$ python3 scripts/mutate_common.py notes/decisions/0055-draft/signed/mutants_n2.json \
    --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 --strict-listings
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (874.8 s, peak 4917 MB)
M59 a split re-charges split positions: splitAt dropped from unsplit (signed off, review of v5 N-2): 8 #guard failures, 0 other errors -> caught
M60 a re-basing re-charges: mergeE keeps the old divisor (signed off, review of v5 N-2): 7 #guard failures, 0 other errors -> caught
summary: 2 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
$ python3 scripts/mutate_common.py notes/decisions/0055-draft/signed/mutants_ed.json \
    --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 --strict-listings
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1059.1 s, peak 4842 MB)
M56 a tower rescale rescales one bad exp generator only (v5, review of v4 H-2): 1 #guard failures, 0 other errors -> caught
summary: 1 caught, 0 equivalent, ... (as above)
exit 0
```

| mutant | tests | `#guard` failures | |
|---|---|---|---|
| M59 `splitAt` dropped from `unsplit` (review of v5 N-2) | `TestsBody.lean` | 8 | caught |
| M60 `mergeE` keeps the old divisor (review of v5 N-2) | `TestsBody.lean` | 7 | caught |
| M56 (v5) re-run with P4 (`Ex2`) added to `TestsEd.lean` | `TestsEd.lean` | 1 | caught |

The Ed spec's BASE passing shows the new guard P4 holds on the signed-off draft. v5's other 54
mutants (item 8 of v5) are not re-run: the signed-off draft differs from v5's only in docstrings,
TB-S12c (a `sorry` statement) and the proved control, none of which the mutants or the executable
tests read. The harness does not say which guards failed, so the review's expectation (guard P1's
`Nodup` on CE2 and EP5) is not separately confirmed. Outputs: `0055-draft/signed/out/`.

### 12. Negative controls are non-vacuous (as signed off)

`builder_builds_x` (proved) replaces `refuseAll_not_builder` as the record. The signed-off draft, compiled with its proofs (`lake env lean`
on `Draft.lean` plus four `#print axioms` lines, at `wt-adr53` `26ee56c3`, the v5 root; exit 0, no
error, 19 `sorry` declarations: v5's 18 and TB-S12c):

```
'Risch.TB.builder_builds_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.TB.exists_realK' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.TB.x_in_class' depends on axioms: [propext, Classical.choice, Quot.sound]
'Risch.TB.exists_algIndep_reals' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Output: `0055-draft/signed/out/axioms.out`.

## v5 (2026-11-24): the confirmation's fixes (TB-S12)

### The lead's decision on v4's confirmation (2026-11-24), verbatim

> ADR 0055 v4 confirmation: copy both reports
> (~/scratch/review-adr55v4/REPORT.md and REPORT-2.md) into
> notes/reviews/, each with its provenance check. v5: H-1 restate
> TB-S12a about the step (a restart happened, not an equation between
> outputs). H-2 option (b): in bstep's exp branch, rescale every bad
> exp generator at once, so each exp position is charged once; prove
> freshness; add Ed (e^{2x} + e^{x²} + exp(½·log x + x + ½·x²)) as a
> guard on charged's Nodup, plus a mutant. L-1 prove ∃ κ, RealK κ (via
> FQ.evalFQ_exists) with the instance e₀ = x, and make the
> refuse-everything control a theorem (¬ its complete). L-2 refuse
> outOfScope, not rootOverLog, off sfIn. L-3 record in
> notes/known-debt.md the x-dependent rescale cost (e^{x/210}) and
> large zpow (x^1000: 912 s) as performance limits, beside item 9's
> timeouts. Push; stop for a short confirmation of TB-S12 only.

The two confirmation reports are `notes/reviews/2026-11-24-adr55v4.md` (first) and
`notes/reviews/2026-11-24-adr55v4-2.md` (second), each REPORT verbatim with its provenance check.
The draft is `~/scratch/adr55/v5/Draft.lean` (copy `0055-draft/v5/`), its tests `v5/TestsBody.lean`,
the mutation spec `v5/mutants.json`.

### Resolutions

| finding | resolution | where |
|---|---|---|
| H-1 (both reports) TB-S12a's hypothesis is an equation between outputs | `loopA`'s body is factored into **`loopStep`**: one pass and its restart decision, returning `inl` (finished or refused) or `inr` (a restart, with the new choices, whether it was a tower restart, and the state reached). `loopA` iterates it. **`Reached`** is the inductive set of choices reached from `{}` by `inr` steps. **TB-S12a (`loopStep_fresh`) is about the step:** `Reached rn → loopStep … rn tw = .inr (rn', tw', b) → ∃ new ≠ [], rn'.charged = rn.charged ++ new ∧ rn'.charged.Nodup`. The reviewer's `x` and C1 counterexamples (no restart) no longer meet the hypothesis | TB-D5 `loopStep`, `loopA`, `Reached`; TB-S12a |
| H-2 (second report) one exp position charged twice (`Ed`) | option (b): in `bstep`'s exp branch, when `tryE` absorbs the log fractions through one exp generator, the restart rescales **every** bad exp generator: the absorbing one with its log combination, the others by their denominators. So a tower rescale at `p` leaves no fractional coefficient on an exp generator at `p`, and `p` is charged once. **Freshness:** the proof below. Guard P1: `Ed`'s `charged` is ``[(2, 8), (0, 13)]``, duplicate-free (v4: `[(2, 8), (0, 13), (0, 13)]`), and its refusal is unchanged (`rootOverLog`); `chargedOf C3 = [(0, 4)]` | `bstep`; guard P1; mutants M56 (one generator only), M58 (a rescale not charged) |
| L-1 (both reports) the negative control shows only that one proof term fails | **proved in the draft:** `exists_algIndep_reals` (`n` algebraically independent reals: a transcendence basis of `ℝ` over `ℚ` is infinite, from Mathlib's `exists_isTranscendenceBasis`, `Algebra.IsAlgebraic.cardinalMk_le_max`, `Algebra.cardinalMk_adjoin_le`, `Cardinal.mk_real`); `exists_realK` (`∃ κ : FQ k →+* ℂ, RealK κ`, by `FQ`'s `evalFQ_exists` into `ℝ`, then `ℝ → ℂ`); `x_in_class` (`e₀ = x` is defined in every `cS r`, its chain transcendental, `sfIn`); and **`refuseAll_not_builder`**: `¬ ∃ T : TowerBuilderFQ k, ∀ rep e₀, T.build rep e₀ = .error why`, for every reason. Axioms: `[propext, Classical.choice, Quot.sound]` for `refuseAll_not_builder` and `exists_realK` (`#print axioms`). v4's script control (`v4/negctl/`) is kept as a second check | Guard section; test P3 |
| L-2 (second report) `rootOverLog` off `sfIn` is a refusal decided by the input | the run refuses `outOfScope "not sfIn"`, not `rootOverLog`, when the input is not `sfIn` (`buildCT`); `RefuseC.Meaning .rootOverLog` now **claims** `sfIn e₀ = true ∧ …` (not `sfIn e₀ = true → …`), so the reviewer's `gatedTB` is no longer an instance; `rootOverLog`'s docstring says so | `buildCT`; `RefuseC`; `RefuseC.Meaning`; guard P2; mutant M57 |
| L-3 (second report) rescaled `x`-dependent exps and large input powers are slow | recorded as performance limits in `notes/known-debt.md` (entry 23, "The tower builder's rescaled generators and large input powers are slow (performance limits)", merged to `main` at `1cde1d8c`), and in item 9 below, beside the sample's timeouts | known debt entry 23 (by heading, as cited); item 9 |

### TB-S12a: freshness (the proof)

Let `rn` be reached (`Reached`), and let `loopStep … rn tw = .inr (rn', tw', b)`. The new pairs are
`[(0, p)]` (a tower rescale at exp position `p`), `ps.map (2, ·)` (a split; `ps ≠ []`), or
`[(1, p)]` (a re-basing at exp position `p`). Freshness follows from three invariants of reached
choices, each proved by induction on `Reached`.

1. **Splits.** `rescaleS ps` is returned only with `ps = unsplit.eraseDups`, where `unsplit` lists
   log positions not in `rn.splitAt`, and it is non-empty (the branch's guard). `splitAt` only grows,
   and `(2, g) ∈ charged ↔ g ∈ splitAt` (the two are appended together). So the new `(2, g)` are
   fresh and pairwise distinct (`eraseDups`).
2. **Tower rescales.** Invariant: if `(0, p) ∈ rn.charged`, then in every pass from `rn`, position
   `p`'s coefficient vector `r` (the derivative of `p`'s argument in the tower's `w`) is integral on
   every exp generator and on every log generator.
   - It holds right after the restart that charged `(0, p)`. That restart rescaled every bad exp
     generator at `p` (v5): the absorbing one by `q` with the log combination `tryE` found, which
     makes the log coefficients integral, and the others by their denominators. Or, in the
     `bad ≠ []` branch with no fractional log coefficient, it rescaled all bad ones.
   - It is preserved by later restarts. A rescale multiplies a generator's scale by `d`, so the
     coefficient of `p` on it is multiplied by `d`. A split replaces a log generator by witness
     pieces, with integer multiplicities (`decompLv`), so integer coefficients stay integers. A
     re-basing changes only the ledger.
   - Hence `p` never returns `.rescale … p` again: that needs `bad ≠ []`.
3. **Re-basings.** Invariant: if `(1, p) ∈ rn.charged`, `p`'s constant coordinates over the ledger's
   exponents are integral. Right after, the entries' divisors were multiplied by the denominators
   (`mergeE`). Later re-basings multiply divisors, and tower restarts do not change `p`'s constant
   part (`q = v − Σ kⱼθⱼ` is read from the value, not from the scales). Hence `p` never returns
   `.rescaleE … p` again: that needs `fr ≠ []`.

So every appended pair is fresh. With TB-S12b (`charged_le`: at most `2·nEL e₀` pairs), at most
`2·nEL e₀` restarts happen, and `fuelOf e₀ = 2·nEL e₀ + 1` passes suffice (TB-S12). This argument
does not use the class hypotheses beyond `sfIn`. That is why TB-S12a assumes only `sfIn`: symbol-free
`w`s make the coefficient vectors rational, which `spanQS` reads exactly.

**Machine evidence** (not a proof): the second report's generated family (693 `sfIn` inputs, plus
the first report's 1,194) found no duplicate charge after the fix's pattern, apart from `Ed` itself.
v5 adds `Ed` (P1) and keeps N6.

### v5 statements (changes from v4)

| id | name | change |
|---|---|---|
| **TB-S12a** | `loopStep_fresh` (was `loopA_charged_fresh`) | about the step, from reached choices; conclusion `Nodup` |
| TB-S12b | `charged_le` | unchanged |
| TB-S6 | `buildFQ_refused_meaning` | `rootOverLog`'s meaning claims `sfIn` |
| guard | `exists_algIndep_reals`, `exists_realK`, `x_in_class`, `refuseAll_not_builder` | new, **proved** |

### v5 changed expectations (rule 14; no `integral`/`notElementary` flip)

| test | v4 | v5 | why |
|---|---|---|---|
| a would-be `rootOverLog` off `sfIn` (P2's `C4 + exp(x·log 2)`) | `rootOverLog` (not asserted in v4) | `outOfScope not sfIn` | L-2 |

No v4 guard changes its expected value.

## Pre-sign-off checklist (CLAUDE.md), v5 (changes from v4)

### 2. Degenerate settings (v5 rows)

| setting | row | result |
|---|---|---|
| a rescale with two bad exp generators and a log fraction (`Ed`) | P1 | one charge per position, duplicate-free |
| a would-be `rootOverLog` off `sfIn` | P2 | `outOfScope not sfIn` |
| the class's smallest instance (`e₀ = x`, a real `κ`) | `x_in_class`, `exists_realK` | proved |

### 6. Stand-ins

None. The tests compile with the draft with 0 errors, under the memory cap at nice 19, exit 0,
with only `declaration uses sorry` warnings:
- `v5/TestsBody.lean`: 16 min 56 s, peak 4.3 GB;
- `v5/TestsEd.lean` (the `Ed` guard alone, beside the main tests): 19 min 4 s, peak 4.3 GB.

**Why `Ed` has its own file.** Interpreted, `Ed`'s run takes about 15–20 minutes, too long for every
mutant. Even with no symbols (`J = 0`), a smaller variant with the same shape,
`e^{2x} + e^{2/x} + exp(½·log x + x + 1/x)`, took 943 s on v5 (`[(2, 9), (0, 13)]`) and 1,267 s on v4
(`[(2, 9), (0, 13), (0, 13)]`). Its cost is in the split and the rescales. `TestsEd.lean` is a second
test file: it has the tests' helpers and the `Ed` guard, and it has its own mutation spec (item 8).

### 7. Failure-site table (v5)

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| the descent's tower (its derivation) or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a value's denominator vanishes (v3: no coefficient is read) | `walk_specialize`, `repOfC_specialize` |
| a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1) | `repOfC_sound`, `repOfC_specialize`, `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the tower is irregular | `repOfC_sound`, `repOfC_specialize` |
| a subterm is left without a value (restored, L3) | `repOfC_sound` |
| an answer is read at dependent symbol values | `integrateC_sound`, `ledgerFreeB_sound` |
| a known relation refutes `ranGen`'s hypothesis | `ledgerFreeB_sound`, `ledgerFree_values`, `logIndepFQ_sound`, `integrateC_sound` |
| a `notElementary` answer at generic symbols read at the actual values (restored, L3) | `repOfC_specialize`, `integrateC_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class (`sfIn`) is refused, or `internal` happens | `buildFQ_complete`, `buildFQ_refused_meaning` |
| an in-class input exhausts the fuel (new, H2) | `fuelOf_sufficient` |
| a refusal's meaning is vacuous (new, H2: the trace is no longer read) | `buildFQ_refused_meaning` |
| a refusal's reason is false | `buildFQ_refused_meaning` |
| a symbol reaches a generator's derivation in the SF class (new, M1) | `sfIn_towerSF` |
| a witness generator's log is outside the value field (new, H3: such certificates claim nothing) | `integrateC_sound` |
| no realization exists | `absorbed_nonvacuous`, `cS_div`, `cS_real`, `exists_realK` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |
| an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed) | `npowB_eq`, `zpowB_eq`, `buildFQ_complete` |
| the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12) | `buildFQ_complete` |
| the fuel's measure does not decrease (v4, re-review L-1; v5: stated about the step) | `loopStep_fresh`, `charged_le`, `fuelOf_sufficient` |
| a restart charges an exp position twice (v5, review of v4 H-2) | `loopStep_fresh` |
| `complete`'s hypotheses are unsatisfiable, so a refuse-everything builder is an instance (v5, review of v4 L-1) | `refuseAll_not_builder`, `exists_realK`, `x_in_class`, `exists_algIndep_reals` |
| `rootOverLog` is read as out of the class on an input outside `sfIn` (v5, review of v4 L-2) | `buildFQ_refused_meaning` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table (v5)" --draft ~/scratch/adr55/v5/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row the descent's tower (its derivation) or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a value's denominator vanishes (v3: no coefficient is read): walk_specialize, repOfC_specialize
ok   row a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1): repOfC_sound, repOfC_specialize, absorbed_nonvacuous, cS_div, cS_real
ok   row the tower is irregular: repOfC_sound, repOfC_specialize
ok   row a subterm is left without a value (restored, L3): repOfC_sound
ok   row an answer is read at dependent symbol values: integrateC_sound, ledgerFreeB_sound
ok   row a known relation refutes `ranGen`'s hypothesis: ledgerFreeB_sound, ledgerFree_values, logIndepFQ_sound, integrateC_sound
ok   row a `notElementary` answer at generic symbols read at the actual values (restored, L3): repOfC_specialize, integrateC_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class (`sfIn`) is refused, or `internal` happens: buildFQ_complete, buildFQ_refused_meaning
ok   row an in-class input exhausts the fuel (new, H2): fuelOf_sufficient
ok   row a refusal's meaning is vacuous (new, H2: the trace is no longer read): buildFQ_refused_meaning
ok   row a refusal's reason is false: buildFQ_refused_meaning
ok   row a symbol reaches a generator's derivation in the SF class (new, M1): sfIn_towerSF
ok   row a witness generator's log is outside the value field (new, H3: such certificates claim nothing): integrateC_sound
ok   row no realization exists: absorbed_nonvacuous, cS_div, cS_real, exists_realK
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
ok   row an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed): npowB_eq, zpowB_eq, buildFQ_complete
ok   row the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12): buildFQ_complete
ok   row the fuel's measure does not decrease (v4, re-review L-1; v5: stated about the step): loopStep_fresh, charged_le, fuelOf_sufficient
ok   row a restart charges an exp position twice (v5, review of v4 H-2): loopStep_fresh
ok   row `complete`'s hypotheses are unsatisfiable, so a refuse-everything builder is an instance (v5, review of v4 L-1): refuseAll_not_builder, exists_realK, x_in_class, exists_algIndep_reals
ok   row `rootOverLog` is read as out of the class on an input outside `sfIn` (v5, review of v4 L-2): buildFQ_refused_meaning
failure-site check passed (27 rows, draft /home/claude/scratch/adr55/v5/Draft.lean)
exit 0
```

### 8. Mutation table (v5)

The shared harness, four round-robin shards of `v5/mutants_main.json` plus the Ed spec
`v5/mutants_ed.json`, all five concurrent, each in its own scope, from a detached worktree of
`origin/main` (`~/scratch/wt-adr53`):

```
for s in s0 s1 s2 s3 ed; do ( PYTHONUNBUFFERED=1 systemd-run --user --scope -q -p MemoryMax=16G \
  -p MemorySwapMax=0 -p OOMPolicy=continue -- nice -n 19 python3 scripts/mutate_common.py \
  ~/scratch/adr55/v5/mutants_$s.json --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 \
  --strict-listings > ~/scratch/adr55/v5/mutants_$s.out 2>&1; echo "exit $?" >> \
  ~/scratch/adr55/v5/mutants_$s.out ) & done; wait
```

The full spec `v5/mutants.json` has 55 mutants:
- v4's 52, with M41–M43, M45, M54 and M55 re-pointed at `loopStep` (their text moved there from
  `loopA`);
- 3 new: M56 (a tower rescale rescales one bad exp generator only, H-2), M57 (`rootOverLog` off
  `sfIn` not converted, L-2), M58 (a tower rescale not charged).

**Why M56 has its own spec.** Its guard is `Ed`'s `charged`, and `Ed`'s run takes 15–20 minutes
interpreted (`report Ed` 960 s). In `TestsBody.lean` that would add about that much to each of the
54 other mutants' compiles. So `Ed`'s guard is in `v5/TestsEd.lean` (the tests' header and the one
`#guard`, `chargedOfEd = [(2, 8), (0, 13)]` and `Nodup`), and `mutants_ed.json` runs M56 against it
alone, with the same draft and helpers. `mutants_main.json` is the other 54 against
`TestsBody.lean`. Both base compiles have 0 failures. Without the fix (v4's text, which M56
restores) the smaller variant `Ed1` charges `[(2, 9), (0, 13), (0, 13)]`; with it,
`[(2, 9), (0, 13)]`.

The proved helpers `npowBGo_eq`, `npowB_eq`, `zpowB_eq`, `cS_div`, `exists_algIndep_reals`,
`exists_realK`, `x_in_class` and `refuseAll_not_builder` are sorried per mutant.

**Shard 0** (`mutants_s0.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (942.6 s, peak 4986 MB)
M1 genL ignores the shift: 3 #guard failures, 0 other errors -> caught
M5 rwL constant without the shifts: 1 #guard failures, 0 other errors -> caught
M9 descent: regularity over K0 unchecked: 1 #guard failures, 0 other errors -> caught
M13 ledger: length unchecked: 1 #guard failures, 0 other errors -> caught
M17 builder: genE never drops the symbols: 1 #guard failures, 0 other errors -> caught
M24 run: ADR 0044's answers not tried first: 2 #guard failures, 0 other errors -> caught
M18 builder: one symbol fewer (exp entries): 3 #guard failures, 0 other errors -> caught
M30 builder: the decomposition drops the levels below: 1 #guard failures, 0 other errors -> caught
M34 freedom check without the exponents: 4 #guard failures, 0 other errors -> caught
M40 trace: fuel exhaustion drops the state reached: 1 #guard failures, 0 other errors -> caught
M44 re-basing: divisors replaced, not multiplied: 5 #guard failures, 0 other errors -> caught
M48 sfIn: an exp's argument unchecked: 8 #guard failures, 0 other errors -> caught
M52 sfIn: a shift times a symbol source stays a shift (v4, re-review H-B): 2 #guard failures, 0 other errors -> caught
M57 rootOverLog off sfIn not converted (v5, review of v4 L-2): 1 #guard failures, 0 other errors -> caught
summary: 14 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 1** (`mutants_s1.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (939.0 s, peak 5109 MB)
M2 genE drops the ledger check: 1 #guard failures, 0 other errors -> caught
M6 rwL accepts N = 0: 1 #guard failures, 0 other errors -> caught
M10 ledger: index unchecked: 1 #guard failures, 0 other errors -> caught
M14 builder never refuses rootOverLog: 5 #guard failures, 0 other errors -> caught
M20 checker inverts zero: 1 #guard failures, 0 other errors -> caught
M25 run: S2's run on an exp tower: 1 #guard failures, 0 other errors -> caught
M19 builder: one symbol fewer (log entries): 4 #guard failures, 0 other errors -> caught
M31 builder: fractional exp-constant coefficients ignored: 9 #guard failures, 0 other errors -> caught
M36 builder: the sign of a log constant not absorbed: 2 #guard failures, 0 other errors -> caught
M41 trace: a refusal's state dropped: 1 #guard failures, 0 other errors -> caught
M45 re-basing: an exponent cap reintroduced (v4, re-review H-A): 4 #guard failures, 0 other errors -> caught
M49 sfIn: a log's argument unchecked: 2 #guard failures, 0 other errors -> caught
M53 powers: the base not squared (v4): 6 #guard failures, 1 other errors -> caught
M58 TB-S12's measure: a tower rescale not charged (v5): 1 #guard failures, 0 other errors -> caught
summary: 14 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 2** (`mutants_s2.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (941.4 s, peak 4985 MB)
M3 genE value without the ledger factor: 3 #guard failures, 0 other errors -> caught
M7 descent: the top value unchecked: 1 #guard failures, 0 other errors -> caught
M11 ledger: c = 0 accepted: 1 #guard failures, 0 other errors -> caught
M15 builder: no pass 2: 3 #guard failures, 0 other errors -> caught
M22 checker: log 0 as a rewrite: 1 #guard failures, 0 other errors -> caught
M26 ledger exponent with the wrong sign: 18 #guard failures, 0 other errors -> caught
M28 checker: a witness generator pushed as an exp step: 7 #guard failures, 0 other errors -> caught
M32 FQ: no log-constant relation proposed: 3 #guard failures, 0 other errors -> caught
M37 fuel: one pass only (v3, H2): 21 #guard failures, 0 other errors -> caught
M42 splits: a split restart does not record its positions: 15 #guard failures, 0 other errors -> caught
M46 run: a witness certificate answers (H3): 1 #guard failures, 0 other errors -> caught
M50 sfIn: a shift times a non-constant stays a shift: 1 #guard failures, 0 other errors -> caught
M54 TB-S12's measure: a split not charged (v4, re-review L-1): 1 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 3** (`mutants_s3.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (939.2 s, peak 5003 MB)
M4 rwE constant without the shifts: 1 #guard failures, 0 other errors -> caught
M8 descent: the tower unchecked: 1 #guard failures, 0 other errors -> caught
M12 ledger: b = 0 accepted: 1 #guard failures, 0 other errors -> caught
M16 shifts: no exp-generator candidate: 3 #guard failures, 0 other errors -> caught
M23 checker: negative powers of zero: 1 #guard failures, 0 other errors -> caught
M27 checker: a subterm left unvisited: 1 #guard failures, 0 other errors -> caught
M29 builder: uncovered parts of a log argument get no witness: 13 #guard failures, 0 other errors -> caught
M33 FQ: independence always certified: 1 #guard failures, 0 other errors -> caught
M39 fuel exhaustion refused internal, not outOfScope: 1 #guard failures, 0 other errors -> caught
M43 re-basing: the new divisors not kept: 7 #guard failures, 0 other errors -> caught
M47 run: ranGen not gated on the freedom check (decision 6): 1 #guard failures, 0 other errors -> caught
M51 sfIn: an exp's value symbol-free: 2 #guard failures, 0 other errors -> caught
M55 passes: a re-basing not counted (v4, re-review L-1): 1 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**The Ed spec** (`mutants_ed.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1064.3 s, peak 4838 MB)
M56 a tower rescale rescales one bad exp generator only (v5, review of v4 H-2): 1 #guard failures, 0 other errors -> caught
summary: 1 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**55 of 55 caught**, no survivors, no stale listings, no timeouts or memory kills. M53 also has
one non-`#guard` error, as in v4 (the harness counts it caught on its six `#guard` failures).

### 9. Corpus reach (v5)

The same seeded sample, through the compiled entry point with v5's draft (`wt-tb`'s
`Risch/TBDraft.lean` = `v5/Draft.lean`; the runner patch unchanged from v4). Re-run because v5
changes the builder's rescale branch. No lock, nice 19, correctness mode, on a quiet machine.

```
cd ~/scratch/tb-scope/rt && nice -n 19 python3 p2s.py 360 8 tbdraft \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200v5
[('abs', 145), ('timeout', 38), ('gen', 17)]
exit 0
cd ~/scratch/tb-scope/rt && nice -n 19 python3 p2s.py 60 8 tbsfin \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200v5      # sfIn, all 200 entries
[('ok', 200)]
exit 0
$ python3 ~/scratch/adr55/v5/reach_v5.py
sample 200
v5 status [('abs', 145), ('timeout', 38), ('gen', 17)]
built 162
v4 (with re-runs) -> v5 [(('abs', 'abs'), 145), (('timeout', 'timeout'), 37), (('gen', 'gen'), 17), (('gen', 'timeout'), 1)]
answer changed on entries both built []
sfIn on all 200 (tbsfin) [(True, 180), (False, 20)] same as v4 True
sfIn by v5 status [(('abs', True), 143), (('timeout', True), 20), (('timeout', False), 18), (('gen', True), 17), (('abs', False), 2)]
sfIn vs trace sf on built [((True, True), 160), ((False, False), 2)]
passes used (built) [(1, 148), (2, 4), (3, 10)]
passes <= fuel True max passes/fuel (3, 9)
charged = passes - 1 (built) True [(0, 148), (1, 4), (2, 10)]
free Counter({True: 162}) nW>0 0
refusals Counter()
```

The one entry v4 built and this run timed out was re-run at 900 s (30-minute timebox):

```
cd ~/scratch/tb-scope/rt && timeout 1800 nice -n 19 python3 p2s.py 900 8 tbdraft slow1v5.json slow1v5
[('gen', 1)]
exit 0
S-E-3.1.4-694 ok 391.0 s gen sfIn=True sf=True passes=1 fuel=13   (v4: 418.9 s, gen)
```

- **Reach on the sample:** 163 built (145 `abs`, 18 `gen`), as v4, each with v4's answer. No
  refusal; 37 timeouts, as v4. Stop trigger 4 is not hit.
- **`sfIn`:** 180 of 200, the same entries as v4. Built: 161 `sfIn` with symbol-free traces, and
  the 2 known conditional entries outside it.
- **Passes and TB-S12's measure:** 1 pass for 148 + 1 builds, 2 for 4, 3 for 10, at most 3 against
  a fuel of 7–13. `|charged| = passes − 1` on every build: each restart charged exactly one pair
  here (the runner reports `charged`'s length, not its `Nodup`; `Nodup` is guard P1's and TB-S12a's).
- **Freedom:** every built ledger is certified free. **Witnesses:** none.
- **The runner record** (`0055-draft/v5/runner/`, as v4's): the outputs, the checksums, the README.

**Performance limits** (the second report's L-3; known debt entry 23, "The tower builder's rescaled generators and large input powers are slow (performance limits)"): rescaled `x`-dependent exp generators
and large input powers are slow, though in the class and never refused. The times are the review's,
through `report`, at nice 19 with other compiles alongside:

| input | result | time |
|---|---|---|
| `e^{x/6} + eˣ` | `abs n=1 L=0` | 1.7 s |
| `e^{x/30} + eˣ` | `abs n=1 L=0` | 33.9 s |
| `e^{x/210} + eˣ` | not finished | > 15 min |
| `x^10`, `x^40`, `x^160` | `abs n=0 L=0` | 18 ms, 164 ms, 4.8 s |
| `x^1000` | `abs n=0 L=0` | 912 s |

They are reach limits like the sample's timeouts. N4's large-exponent guards cover only the exp
constants.

### 12. Negative controls are non-vacuous (v5)

`refuseAll_not_builder` (proved) replaces v4's script control as the record. Its hypotheses are
satisfiable, by `exists_realK` and `x_in_class`, which is the reviewers' L-1. v4's script is kept.

## v4 (2026-11-24): the targeted re-review's fixes

### The lead's decision on the re-review of v3 (2026-11-24), verbatim

> ADR 0055 v3 re-review: copy ~/scratch/review-adr55v3/REPORT.md into
> notes/reviews/ with the provenance check. v4: H-A remove the exponent
> cap: implement the re-basing computation iteratively (no deep
> recursion), with guards on many-prime and large-exponent inputs; only
> if impractical, state the bound as a computable hypothesis on the
> input, never a run-decided refusal; the builder-refusing-everything
> probe as a permanent negative control. H-B sfShape's shifted branch
> requires the x-free factor to be symbol-free (P); guards for
> x^{log 3} and exp((x + log 2)·log 3); a mutant. Medium: state that the
> class is sfIn, a decidable subclass of SF (exp(exp x), log(log x),
> exp(x + eˣ) outside it), with widening recorded as a follow-up; state
> that this ADR's completeness is the builder's (a tower is built), and
> answer-level completeness is S2b's (CE2's withW and notFree cases
> outside the claim). Lows: TB-S12's explicit decreasing measure and the
> reach run recording passes used; TB-S2a's step 3 listing every
> inverse the checker builds; a failure-site row for any remaining
> bound. Push; stop for a short confirmation.

The re-review is `notes/reviews/2026-11-24-adr55v3.md` (REPORT.md verbatim, the provenance check,
the resolutions). The draft is `~/scratch/adr55/v4/Draft.lean` (copy `0055-draft/v4/`), its tests
`v4/TestsBody.lean`, the mutation spec `v4/mutants.json`, the negative control `v4/negctl/`.

### Resolutions

| finding | resolution | where |
|---|---|---|
| H-A the interface is inhabited by a builder that refuses everything "at the bound" | **The cap is removed**, not restated. The deep recursion was `FQpair`'s linear `npow` under `combB` (review M3 of v2). Every power whose exponent the run computes now uses repeated squaring: `npowB`, `zpowB` (`log₂ n + 1` tail-recursive steps), proved equal to `^` (TB-S0c: `npowB_eq`, `zpowB_eq`, with `npowBGo_eq`). The sites: `combB`, `genE`'s `tᵈ`, the `vᴺ` of `rwL`, `logRel`'s check, `relAt`, `splitSym`, `logConstAnn`'s `prodE`. The re-basing itself was already iterative (`loopA`, at most `fuelOf e₀` passes). `RefuseC.outOfScope`'s only reason is now the fuel; TB-S8 and `TowerBuilderFQ.complete` are `∃ c, build rep e₀ = .ok c`, with no run-decided escape. **Permanent negative control:** `negctl/run_negctl.sh` appends the refuse-everything builder (`trivialTB`) to the draft and requires Lean to reject it at `complete` and nowhere else (output below) | TB-D1b `npowB`, `zpowB`; `loopA`; TB-S8; `TowerBuilderFQ`; guards N4, N4′; mutants M45 (a cap reintroduced), M53 |
| H-B `sfIn` admits `x^{log 3}` | `sfShape`'s shifted product is `S` only when the `x`-free factor is `P` (symbol-free): `S × C` is now `T`. TB-S8a's statement is unchanged; its counterexamples are outside `sfIn` | `sfShape`; guards N1′ (`x^{log 3}`, `exp((x + log 2)·log 3)` and `exp(log x·x)` not SF; `xⁿ` SF); mutant M52 (restores `C`), M50 re-pointed |
| M-1 `sfIn` is a strict subclass of SF | **Stated:** the class is `sfIn`, a decidable subclass of SF; `exp(exp x)`, `log(log x)`, `exp(x + eˣ)` build symbol-free but lie outside it (guard N1″). **Follow-up (recorded):** widening `sfIn`. The reviewer's refinements are an exp of a `P` argument with zero constant part is `P`, and a log of a monic `P` argument is `P`. Each widening must keep TB-S8a. `sfIn` is now reported on every sample entry (item 9) | `sfIn`'s docstring; guard N1″; item 9 |
| M-2 "unconditional completeness" is the builder's | **Stated:** this ADR's completeness is the builder's (a tower is built: TB-S8, `TowerBuilderFQ.complete`). Answer-level completeness is S2b's. On `sfIn` inputs in the class the run may still claim nothing: `withW` (a witness certificate, as CE2, guard V3′), `notFree` (a non-free ledger, as `x + e^{½ log 2}`, guard V6′), `toS2b` (an exp tower: S2b's run). On the sample none of the first two occurs (item 9) | `TowerBuilderFQ`'s and TB-S8's docstrings |
| L-1 TB-S12's measure; passes used | **The measure is in the code:** `BRun.charged`, the (kind, position) each restart is charged to (`0` a tower rescale and `1` a re-basing at an exp position, `2` a split log position). TB-S12a (`loopA_charged_fresh`): each restart appends fresh pairs, so `charged` grows strictly. TB-S12b (`charged_le`): at most `2·nEL e₀` pairs. So `2·nEL e₀ − |charged|` decreases, and `fuelOf e₀ = 2·nEL e₀ + 1` passes suffice. `BRun.passes` and `passesC` report the passes used; the reach run records them | `BRun`, `loopA`, `passesC`, TB-S12a, TB-S12b; guard N6; mutants M54, M55 |
| L-2 TB-S2a's step 3 | lists every inverse the checker builds: of subterms (`Defined`), `/N`, `/d`, `combB`'s negative powers of exp symbols (units, `E(a)`) and of log entries' `b` (`b ∈ P`), `radProdK`'s negative powers of exp generators (units), a log generator's `u′/u` | TB-S2a's docstring; the plan below |
| a failure-site row for any remaining bound | the only remaining bound is the fuel (row "an in-class input exhausts the fuel", `fuelOf_sufficient`, now with TB-S12a/b). New rows: "an exp constant's power is too deep to compute" (`npowB_eq`, `zpowB_eq`, `buildFQ_complete`) and "the builder escapes completeness by a run-decided refusal" (`buildFQ_complete`, with the negative control) | item 7 |

### TB-S2a step 3 (v4, the inverses listed)

By induction along the walk every value lies in `R` and maps to the subterm's evaluation. Every
inverse the checker builds is of a unit of `R`:
- an inverse or a negative power of a subterm (`.inv`, `.zpow` with `z < 0`): its evaluation is
  nonzero (`Defined`);
- `rwL`'s `/N` and `genE`'s `/d`: integers;
- `combB`'s negative powers of exp symbols: `ψ(σₑ) = E(a)`, a unit (`E(a)·E(−a) = 1`);
- `combB`'s negative powers of log entries' `b`: `b ∈ ι(K₀)` with `κ(b) ∈ P`, nonzero
  (`P_ne_zero`);
- `radProdK`'s negative powers of exp generators, in `genE`'s correction and in `rwE`'s and `rwL`'s
  values: realized as `E(·)`, units;
- a log generator's `u′/u` (in the derivation): `u` a subterm's nonzero value.

### v4 statements (changes from v3)

| id | name | change |
|---|---|---|
| **TB-S0c** | `npowB_eq`, `zpowB_eq` (with `npowBGo_eq`) | new, **proved**: the powers by repeated squaring are `^` |
| TB-S8 | `buildFQ_complete` | `∃ c, buildFQ rep k e₀ = .ok c` (the exponent-bound disjunct removed); the builder's completeness on `sfIn` |
| TB-S9 | `towerBuilderFQ` | `complete` as TB-S8 |
| **TB-S12a** | `loopA_charged_fresh` | new: a restart appends fresh charged pairs |
| **TB-S12b** | `charged_le` | new: at most `2·nEL e₀` charged pairs |
| TB-S6 | `buildFQ_refused_meaning` | `outOfScope`'s only reason is the fuel |

### v4 changed expectations (rule 14; no `integral`/`notElementary` flip)

| test | v3 | v4 | why |
|---|---|---|---|
| N4 `e^{1/2} + e^{1/3} + e^{1/5} + e^{1/7} + e^{1/11}` | `outOfScope exp-constant exponent bound` | `gen n=0 L=1` | H-A: the cap removed |

No answer of `main`'s code changes (the draft is not on `main`).

### v4 estimate

Unchanged from v3's staged estimate. Stage 1 gains TB-S0c, already proved (about 40 lines). Stage 2's
TB-S12 row (200–500) includes TB-S12a/b. The stop triggers stay: stage 1 at 14,625 lines, stage 2
at 7,800 lines.

## Pre-sign-off checklist (CLAUDE.md), v4 (changes from v3)

### 1. Rule 9c table

Unchanged from v3. `passesC` and `charged` are measurement and proof devices computed by the run, cited
by no answer.

### 2. Degenerate settings (v4 rows)

| setting | row | result |
|---|---|---|
| twelve prime denominators (`t^{2·3·…·37}`) | N4 | `gen n=0 L=1` (v3: refused at the cap; v2: deep recursion) |
| a large exponent denominator (`e^{1/2} + e^{1/1001}`) | N4 | `gen n=0 L=1` |
| a large integer exponent (`e + e^{100000}`) | N4 | `gen n=0 L=1` |
| powers `b⁰`, negative powers | N4′ | equal to `^` (spot checks; TB-S0c proved) |
| a shift times a symbol source (`x^{log 3}`, `exp((x + log 2)·log 3)`) | N1′ | not `sfIn` |
| SF towers outside `sfIn` | N1″ | not `sfIn`; built `abs n=2 L=0` |

### 3. Honest-input controls (v4)

N1′'s `xⁿ` (`sfIn`), N4's builds, N6 (CE2: 2 passes, one charged pair; five primes: 5 passes, 4
pairs, within `fuelOf` 11).

### 4. No unstated signatures

TB-S0a–TB-S12b state every stage; TB-S0c is proved.

### 5. Path coverage (v4)

As v3, without the exponent-bound exit (removed). `outOfScope` is reached only through the fuel (N2).

### 6. Stand-ins

None. The tests (`v4/TestsBody.lean`) compile with the draft with 0 errors:
`lake env lean ~/scratch/adr55/v4/Full.lean` (draft and tests concatenated; memory cap, nice 19),
22 min 55 s (the reach run was running alongside), peak 4.4 GB, exit 0, only `declaration uses
sorry` warnings.

### 7. Failure-site table (v4)

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| the descent's tower (its derivation) or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a value's denominator vanishes (v3: no coefficient is read) | `walk_specialize`, `repOfC_specialize` |
| a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1) | `repOfC_sound`, `repOfC_specialize`, `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the tower is irregular | `repOfC_sound`, `repOfC_specialize` |
| a subterm is left without a value (restored, L3) | `repOfC_sound` |
| an answer is read at dependent symbol values | `integrateC_sound`, `ledgerFreeB_sound` |
| a known relation refutes `ranGen`'s hypothesis | `ledgerFreeB_sound`, `ledgerFree_values`, `logIndepFQ_sound`, `integrateC_sound` |
| a `notElementary` answer at generic symbols read at the actual values (restored, L3) | `repOfC_specialize`, `integrateC_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class (`sfIn`) is refused, or `internal` happens | `buildFQ_complete`, `buildFQ_refused_meaning` |
| an in-class input exhausts the fuel (new, H2) | `fuelOf_sufficient` |
| a refusal's meaning is vacuous (new, H2: the trace is no longer read) | `buildFQ_refused_meaning` |
| a refusal's reason is false | `buildFQ_refused_meaning` |
| a symbol reaches a generator's derivation in the SF class (new, M1) | `sfIn_towerSF` |
| a witness generator's log is outside the value field (new, H3: such certificates claim nothing) | `integrateC_sound` |
| no realization exists | `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |
| an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed) | `npowB_eq`, `zpowB_eq`, `buildFQ_complete` |
| the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12) | `buildFQ_complete` |
| the fuel's measure does not decrease (v4, re-review L-1) | `loopA_charged_fresh`, `charged_le`, `fuelOf_sufficient` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table (v4)" --draft ~/scratch/adr55/v4/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row the descent's tower (its derivation) or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a value's denominator vanishes (v3: no coefficient is read): walk_specialize, repOfC_specialize
ok   row a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1): repOfC_sound, repOfC_specialize, absorbed_nonvacuous, cS_div, cS_real
ok   row the tower is irregular: repOfC_sound, repOfC_specialize
ok   row a subterm is left without a value (restored, L3): repOfC_sound
ok   row an answer is read at dependent symbol values: integrateC_sound, ledgerFreeB_sound
ok   row a known relation refutes `ranGen`'s hypothesis: ledgerFreeB_sound, ledgerFree_values, logIndepFQ_sound, integrateC_sound
ok   row a `notElementary` answer at generic symbols read at the actual values (restored, L3): repOfC_specialize, integrateC_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class (`sfIn`) is refused, or `internal` happens: buildFQ_complete, buildFQ_refused_meaning
ok   row an in-class input exhausts the fuel (new, H2): fuelOf_sufficient
ok   row a refusal's meaning is vacuous (new, H2: the trace is no longer read): buildFQ_refused_meaning
ok   row a refusal's reason is false: buildFQ_refused_meaning
ok   row a symbol reaches a generator's derivation in the SF class (new, M1): sfIn_towerSF
ok   row a witness generator's log is outside the value field (new, H3: such certificates claim nothing): integrateC_sound
ok   row no realization exists: absorbed_nonvacuous, cS_div, cS_real
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
ok   row an exp constant's power is too deep to compute (v4, re-review H-A: the cap removed): npowB_eq, zpowB_eq, buildFQ_complete
ok   row the builder escapes completeness by a run-decided refusal (v4, re-review H-A; with the negative control, item 12): buildFQ_complete
ok   row the fuel's measure does not decrease (v4, re-review L-1): loopA_charged_fresh, charged_le, fuelOf_sufficient
failure-site check passed (24 rows, draft /home/claude/scratch/adr55/v4/Draft.lean)
exit 0
```

### 8. Mutation table (v4)

The shared harness, as v3 (four round-robin shards, concurrent, each in its own scope; command as
v3's with `v4/mutants_sN.json`). The spec has 52 mutants:
- v3's 48, with M26, M42, M43 and M50 re-pointed at v4's text, and M45 now "an exponent cap
  reintroduced" (caught by N4);
- 4 new: M52 (`sfShape`: a shift times a symbol source stays a shift, re-review H-B), M53
  (`npowBGo`: the base not squared), M54 (TB-S12's measure: a split not charged), M55 (a re-basing
  pass not counted).

The proved helpers `npowBGo_eq`, `npowB_eq`, `zpowB_eq` and `cS_div` are listed as `helpers`
(sorried per mutant). A first launch listed `cS_real` too and stopped at once, before any mutant:
the harness sorries only `:= by` proofs, and `cS_real` is a term. It was dropped from the list, since
no mutant touches it.

**Shard 0** (`mutants_s0.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1051.1 s, peak 5095 MB)
M1 genL ignores the shift: 3 #guard failures, 0 other errors -> caught
M5 rwL constant without the shifts: 1 #guard failures, 0 other errors -> caught
M9 descent: regularity over K0 unchecked: 1 #guard failures, 0 other errors -> caught
M13 ledger: length unchecked: 1 #guard failures, 0 other errors -> caught
M17 builder: genE never drops the symbols: 1 #guard failures, 0 other errors -> caught
M24 run: ADR 0044's answers not tried first: 2 #guard failures, 0 other errors -> caught
M18 builder: one symbol fewer (exp entries): 3 #guard failures, 0 other errors -> caught
M30 builder: the decomposition drops the levels below: 1 #guard failures, 0 other errors -> caught
M34 freedom check without the exponents: 4 #guard failures, 0 other errors -> caught
M40 trace: fuel exhaustion drops the state reached: 1 #guard failures, 0 other errors -> caught
M44 re-basing: divisors replaced, not multiplied: 4 #guard failures, 0 other errors -> caught
M48 sfIn: an exp's argument unchecked: 6 #guard failures, 0 other errors -> caught
M52 sfIn: a shift times a symbol source stays a shift (v4, re-review H-B): 2 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 1** (`mutants_s1.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1059.7 s, peak 4990 MB)
M2 genE drops the ledger check: 1 #guard failures, 0 other errors -> caught
M6 rwL accepts N = 0: 1 #guard failures, 0 other errors -> caught
M10 ledger: index unchecked: 1 #guard failures, 0 other errors -> caught
M14 builder never refuses rootOverLog: 3 #guard failures, 0 other errors -> caught
M20 checker inverts zero: 1 #guard failures, 0 other errors -> caught
M25 run: S2's run on an exp tower: 1 #guard failures, 0 other errors -> caught
M19 builder: one symbol fewer (log entries): 4 #guard failures, 0 other errors -> caught
M31 builder: fractional exp-constant coefficients ignored: 9 #guard failures, 0 other errors -> caught
M36 builder: the sign of a log constant not absorbed: 2 #guard failures, 0 other errors -> caught
M41 trace: a refusal's state dropped: 1 #guard failures, 0 other errors -> caught
M45 re-basing: an exponent cap reintroduced (v4, re-review H-A): 4 #guard failures, 0 other errors -> caught
M49 sfIn: a log's argument unchecked: 2 #guard failures, 0 other errors -> caught
M53 powers: the base not squared (v4): 6 #guard failures, 1 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 2** (`mutants_s2.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1045.9 s, peak 4963 MB)
M3 genE value without the ledger factor: 3 #guard failures, 0 other errors -> caught
M7 descent: the top value unchecked: 1 #guard failures, 0 other errors -> caught
M11 ledger: c = 0 accepted: 1 #guard failures, 0 other errors -> caught
M15 builder: no pass 2: 3 #guard failures, 0 other errors -> caught
M22 checker: log 0 as a rewrite: 1 #guard failures, 0 other errors -> caught
M26 ledger exponent with the wrong sign: 18 #guard failures, 0 other errors -> caught
M28 checker: a witness generator pushed as an exp step: 7 #guard failures, 0 other errors -> caught
M32 FQ: no log-constant relation proposed: 3 #guard failures, 0 other errors -> caught
M37 fuel: one pass only (v3, H2): 19 #guard failures, 0 other errors -> caught
M42 splits: a split restart does not record its positions: 12 #guard failures, 0 other errors -> caught
M46 run: a witness certificate answers (H3): 1 #guard failures, 0 other errors -> caught
M50 sfIn: a shift times a non-constant stays a shift: 1 #guard failures, 0 other errors -> caught
M54 TB-S12's measure: a split not charged (v4, re-review L-1): 1 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 3** (`mutants_s3.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1050.0 s, peak 5102 MB)
M4 rwE constant without the shifts: 1 #guard failures, 0 other errors -> caught
M8 descent: the tower unchecked: 1 #guard failures, 0 other errors -> caught
M12 ledger: b = 0 accepted: 1 #guard failures, 0 other errors -> caught
M16 shifts: no exp-generator candidate: 3 #guard failures, 0 other errors -> caught
M23 checker: negative powers of zero: 1 #guard failures, 0 other errors -> caught
M27 checker: a subterm left unvisited: 1 #guard failures, 0 other errors -> caught
M29 builder: uncovered parts of a log argument get no witness: 11 #guard failures, 0 other errors -> caught
M33 FQ: independence always certified: 1 #guard failures, 0 other errors -> caught
M39 fuel exhaustion refused internal, not outOfScope: 1 #guard failures, 0 other errors -> caught
M43 re-basing: the new divisors not kept: 6 #guard failures, 0 other errors -> caught
M47 run: ranGen not gated on the freedom check (decision 6): 1 #guard failures, 0 other errors -> caught
M51 sfIn: an exp's value symbol-free: 2 #guard failures, 0 other errors -> caught
M55 passes: a re-basing not counted (v4, re-review L-1): 1 #guard failures, 0 other errors -> caught
summary: 13 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Result: 52/52 caught** in one run on the final tests (13 per shard), 0 equivalent, 0 required, 0
caught by a timeout, no stale listings, every shard exit 0. Peak memory per compile about 5.1 GB.

### 9. Corpus reach and SF through the Lean entry points (v4)

The same seeded sample, through the compiled entry point with v4's draft (`wt-tb`'s
`Risch/TBDraft.lean` = `v4/Draft.lean`; the runner now also reports the passes used and TB-S12's
measure, `passesC`, and has a mode `tbsfin` that reports `sfIn` alone for every entry). No lock,
nice 19, correctness mode. The 200-entry run ran with the v4 test compile and the mutation shards
alongside.

```
cd ~/scratch/tb-scope/rt && nice -n 19 python3 p2s.py 60 8 tbsfin \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200v4      # sfIn, all 200 entries
[('ok', 200)]
cd ~/scratch/tb-scope/rt && nice -n 19 python3 p2s.py 360 8 tbdraft \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200v4
[('abs', 142), ('timeout', 45), ('gen', 13)]
exit 0
$ python3 ~/scratch/adr55/v4/reach_v4.py
sample 200
v4 status [('abs', 142), ('timeout', 45), ('gen', 13)]
built 155
v3 -> v4 [(('abs', 'abs'), 142), (('timeout', 'timeout'), 37), (('gen', 'gen'), 13), (('gen', 'timeout'), 5), (('abs', 'timeout'), 3)]
sfIn on all 200 (tbsfin) [(True, 180), (False, 20)]
sfIn by v4 status [(('abs', True), 140), (('timeout', True), 27), (('timeout', False), 18), (('gen', True), 13), (('abs', False), 2)]
sfIn vs trace sf on built [((True, True), 153), ((False, False), 2)]
v3 sfIn true, v4 false []
passes used (built) [(1, 141), (2, 4), (3, 10)]
passes <= fuel True max passes/fuel (3, 9)
free Counter({True: 155}) nW>0 0
refusals Counter()
```

**The 8 entries v3 built and this run timed out were re-run** at 900 s, inside a 30-minute timebox,
with the mutation shards still running. This run's runner called `passesC` twice per entry (each a
second full pass 1); that was fixed to one call before the re-run.

```
cd ~/scratch/tb-scope/rt && timeout 1800 nice -n 19 python3 p2s.py 900 8 tbdraft slow8v4.json slow8v4
[('gen', 5), ('abs', 3)]
exit 0
S-E-3.1.2-258 ok 239.8 s gen sfIn=True sf=True passes=1 fuel=11
S-E-3.3-1219 ok 258.5 s gen sfIn=True sf=True passes=1 fuel=11
S-E-3.3-1008 ok 264.0 s gen sfIn=True sf=True passes=1 fuel=11
S-A-1.1.3.6-50 ok 278.2 s abs sfIn=True sf=True passes=1 fuel=9
S-E-3.5-27 ok 301.4 s abs sfIn=True sf=True passes=1 fuel=9
S-A-1.1.3.2-334 ok 320.0 s gen sfIn=True sf=True passes=1 fuel=11
S-E-3.5-33 ok 328.2 s abs sfIn=True sf=True passes=1 fuel=9
S-E-3.1.4-694 ok 418.9 s gen sfIn=True sf=True passes=1 fuel=13
```

- **Reach on the sample:** 163 built (145 `abs`, 18 `gen`): the 155 of the 360 s run plus the 8
  re-run, each with v3's answer. No refusal; 37 timeouts, as v3. Stop trigger 4 is not hit.
- **`sfIn` on every entry** (the re-review's M-1): 180 of 200. Built: 161 `sfIn`, all with
  symbol-free traces, and the 2 known conditional entries outside it. Timeouts: 27 `sfIn`, 18 not.
  H-B's narrowing removed no entry from `sfIn` (`v3 sfIn true, v4 false: []`).
- **Passes used** (the re-review's L-1): 1 pass for 141 + 8 builds, 2 for 4, 3 for 10. At most 3
  passes against a fuel of 7–13 (`passes ≤ fuel` on every build).
- **Freedom:** every built ledger is certified free. **Witnesses:** none.
- **The runner record** (`0055-draft/v4/runner/`, as v3's): the patch against `bff96877`, the
  outputs, the checksums.

### 10. Non-vacuity

As v3.

### 11. Routing conservativity

As v1: TB-S4, guards H1–H2, mutant M24.

### 12. Negative controls are non-vacuous (v4 additions)

**The refuse-everything builder (re-review H-A; permanent).**
`0055-draft/v4/negctl/run_negctl.sh DRAFT ROOT` appends `trivial_tail.lean` (a `TowerBuilderFQ` whose
`build` refuses every input) to the draft. It requires that Lean rejects it, at its `complete`, and
nowhere else. At build this becomes one of the statement check's negative-control scripts. Run on
`v4/Draft.lean`:

```
/home/claude/scratch/negctl-VQo5/TrivialTB.lean:1838:54: error: Application type mismatch: The argument
  rfl
has type
  ?m.31 = ?m.31
but is expected to have type
  Except.error (RefuseC.outOfScope "fuel") = Except.ok { visit := [], ledger := [], descent := none }
in the application
  Exists.intro { visit := [], ledger := [], descent := none } rfl
lean exit 1
negative control OK: rejected at complete (line 1838), and nowhere else
script exit 0
```

The re-review's v3 probe (the same builder refusing "at the bound", with `complete := … Or.inr rfl`)
was accepted by v3 (`~/scratch/review-adr55v3/Probe1.lean`, exit 0). Against v4 there is no
disjunct to choose.

| control | near an honest input |
|---|---|
| N1′ `x^{log 3}` (not SF) | N1′ `xⁿ` (SF) |
| N4 (built, no cap) | v3's refusal of the same input |

### 13, 14. As v1

The statement check `Test/Adr55Statements.lean` (TB-S0a–TB-S12b) and the negative control above are
added at build.

## v3 (2026-11-23): the review's fixes, the SF class only

### The lead's decision on the review of v2 (2026-11-23), verbatim

> ADR 0055 review: copy ~/scratch/review-adr55/REPORT.md into
> notes/reviews/ with the provenance check. v3 narrows the scope to the
> SF class only (unconditional completeness; 156 of the 158 sample
> builds); the conditional independence case and witness certificates
> (H3, decision 1) move to a later ADR, recorded with the reviewer's
> route (realize witnesses in an extension, transfer both answers down;
> claim nothing for witness certificates until then). Fix: H1 require
> only that the specific shifts and ledger exponents lie in A (cS can
> satisfy it), with a germ-model non-vacuity guard; H2 replace the fixed
> fuel of 12 with a bound computed from the input and proved sufficient
> for in-class inputs, refusing outOfScope (not outOfClass) only beyond
> it; H4 move the proposers out of the trusted run (untrusted, output
> checked; no @[implemented_by], per R2(a)); M (R1) SF decided by a
> predicate on the input alone (or proved equal to one), and prove the
> SpecDefined step; the re-basing recursion depth bounded; ranGen gated
> on the freedom check; the missing mutants (fuel, trace, splits,
> re-basing); the three dropped failure-site rows; subterm-order
> dependence fixed or stated. Decisions 3, 5, 6 as the reviewer
> suggests. Re-estimate the narrowed scope; full checklist; stop for a
> targeted re-review.

The review is `notes/reviews/2026-11-23-adr55.md` (REPORT.md verbatim, the provenance check, the
resolutions). The draft is `~/scratch/adr55/v3/Draft.lean` (copy `0055-draft/v3/`), its tests
`v3/TestsBody.lean`, the mutation spec `v3/mutants.json`.

### Summary of v3

- **Scope: the SF class only** (unconditional completeness). SF is decided on the input alone
  (`sfIn`, rule R1), not on the run's trace. On the seeded sample `sfIn` holds for exactly the
  entries v2's trace called SF (item 9).
- **Out of scope until a later ADR** (recorded below with the reviewer's route): the conditional
  (independence) case of completeness, and certificates with witness generators. The run gives a
  witness certificate the exit `withW`, which claims nothing.
- **Every finding of the review is resolved in the draft** (the table below). Nothing in the
  checker (`visitC`, `walkC`, `repOfC`) changed.

### The review's findings and their resolution in v3

| finding | resolution | where |
|---|---|---|
| H1 `QDiv ℂ` holds in no germ model | `QDiv` removed. `CertInA` (per certificate): a specialization `ψ` of `ι(K₀)[σ]` (the symbols' values) under which the certificate's shifts and the ledger's exponents lie in `A`, and `A` closed under `/d` for the certificate's scales. `ValidC`, `InTransClass`, `RefuseC.Meaning`, TB-S7, TB-S8 are stated in ADR 0040's `cS r` at real parameter values (`RealK κ`). **Guard (proved):** `cS_div` (`cS r`'s `A` is closed under `/d`, `d > 0`) and `cS_real` (real constants lie in `A`); negative control: ADR 0040's `piI_not_mem` | TB-D7 `CertInA`, TB-D8 `RealK`, `ValidC`, `InTransClass`; Guard section |
| H2 fuel exhaustion vacuous, in the class | the fuel is `fuelOf e₀ = 2·nEL e₀ + 1` (one pass plus a restart per exp position for rescale, per log position for a split, per exp position for re-basing), proved sufficient on in-class SF inputs (TB-S12, plan below). At exhaustion: `outOfScope "fuel"` with the last state; `outOfClass` removed. The trace is total (`traceC : BSt`, a refusal or restart carries its state) and is a measurement output only: no statement reads it | `fuelOf`, `loopA`, `buildCT`, `traceC`, TB-S12 `fuelOf_sufficient`; guards N2, N3; mutants M37, M39–M41 |
| H3 witness generators: answers vacuous, multi-piece splits unrealizable in `L` | the run's exit `withW` (claims nothing) for every certificate with a witness generator; TB-S1, TB-S2 assume `c.hasW = false`; `WLogs` removed. The later ADR takes the reviewer's route (below) | TB-D6 `withW`; guard V3′; mutant M46 |
| H4 `@[implemented_by]` breaks R2(a) | option (b): the representative of `FQ` is an untrusted argument of the run (`FQRep`), every use checked (`rep?`: `FQ.mk r = x`); every statement holds for every representative. No `@[implemented_by]` in the draft; the compiled `Quot.unquot` lives with the runner (`Scripts/SpecCorpus.lean`) and the tests, outside `Risch/` | TB-D8 `FQRep`, `opsFQ rep`, `cfFQ rep`, `buildFQ rep`, `TowerBuilderFQ` |
| M1 (R1) SF on the trace, not decidable | `sfIn e₀ : Bool`, an abstract interpretation of the input (each subterm's value: symbol-free `P`, shifted `S`, scaled `F`, an `x`-free symbol source `C`, other `T`; every exp's argument `P`/`S`/`C`, every log's `P`/`F`/`C`). It is the scope predicate itself, decided on the input; TB-S8a states that the built tower is then symbol-free | TB-D8 `SFc`, `sfShape`, `sfIn`; TB-S8a `sfIn_towerSF`; guards N1; mutants M48–M51 |
| M2 "SF ⇒ unconditional" needs `SpecDefined` | `SpecDefined` removed: the specialization step is TB-S2a, proved from `Defined` by localization (below). Its v2 form (coefficients of reduced representations) was not provable: `1/(a·x + b)` with `ψ(a) = 0` | TB-S2a `walk_specialize` |
| M3 re-basing: exponents grow as the product of denominators | the exponent is bounded (`maxEDiv = 1000`): `outOfScope "exp-constant exponent bound"` beyond it, before any power is computed; the number of re-basings is bounded by the fuel. TB-S8 states this refusal as the only one on in-class SF inputs. Re-basing must multiply the divisors (relative denominators give the absolute lcm) | `maxEDiv`, `loopA`; guards N4, N5; mutants M43–M45 |
| M4 TB-S11 not "never refuted"; `ranGen` ignores `ledgerFreeB` | decision 6: `ranGen` only with a certified-free ledger, otherwise the exit `notFree` (claims nothing). TB-S11's docstring: Lindemann–Weierstrass, not Schanuel, for the rational right-hand sides | TB-D6 `notFree`; guard V6′; mutant M47 |
| M5 the estimate omits the fixes | re-estimated below | v3 estimate |
| L1 C7 and the `κ₀ = −1` branch concern undefined inputs | decision 5: `κ₀² = 1, κ₀ ≠ 1` without witness generators is refused `undefined` (`¬ValidC` provable by the review's `not_neg_mem_P`); C7 is recorded as defined nowhere | `logConstAnn`; C7, G36 changed (below) |
| L2 mutants miss the new control flow | 14 new mutants: fuel, trace, splits, re-basing, the exponent bound, the two new exits, `sfIn` | item 8 |
| L3 three v1 failure-site rows dropped | restored, with new rows for v3's sites | item 7 |
| L4 `InTransClass` depends on the subterms' order | stated: the class is the **post-order** transcendental chain (`ChainTrans`'s docstring); the builder follows the same order | TB-D8 `ChainTrans` |

The decisions 3, 5, 6 as the reviewer suggested (the lead): 3 `outOfClass` renamed `outOfScope` at
fuel exhaustion (and removed: no other exit used it); 5 above (L1); 6 above (M4).

### Moved to a later ADR (the lead: "recorded with the reviewer's route")

1. **Witness certificates** (H3). The reviewer's route: realize each witness generator `log u` in an
   extension `L' ⊇ L` where `φ(u) ∈ S.P` (a log-closed extension of the structure), run TB-S1/TB-S2
   there, and transfer both answers down to `L`: `integral` trivially (an antiderivative in `L'`
   whose terms lie in `L`'s elementary closure), `notElementary` by Liouville's theorem (an
   elementary integral over `L` gives a Liouville form over `L'`). Until then the run claims
   nothing for them (`withW`). On the sample no built certificate has a witness (item 9).
2. **The conditional (independence) case of completeness**: inputs outside `sfIn`, where a symbol
   reaches a generator's derivation, and the builder works over `K'` while the chain is about the
   actual constants. Its hypothesis (v2's `IndepRun`) and its relation to the freedom check
   (TB-S10, TB-S11, which stay: they gate `ranGen`) are the later ADR's. On the sample: 2 entries.

### TB-S2a: the specialization step, by localization (the proof plan)

The walk's values are elements of the tower over `K' = K₀(σ)`; the answer is about their values in
`L`, where the symbols have the values `s` (`LedgerValues`).

1. `σ ∪ {x, t₁, …, tₙ}` is algebraically independent over `ι(K₀)`: the symbols are fresh variables
   of `FQ (k + J)`, and the tower is regular over `K'`. So `CertInA`'s `ψ : ι(K₀)[σ] → C` extends to
   a ring hom on `A = ι(K₀)[σ][x, tⱼ, tⱼ⁻¹ (exp steps)]` sending `x ↦ X` and each generator to its
   realized value (a log generator to `Lg(ψ u) + ψ(h)`, an exp generator to `E(ψ(arg))`, defined by
   `CertInA`; realized exp values are units, `E(a)·E(−a) = 1`).
2. Let `𝔭` be its kernel (prime) and `R = A_𝔭`. The hom extends to `R` (its image is a field `L`).
   `R` is closed under the derivation: by induction on the tower, `wⱼ ∈ R` (a log's `u′/u` with
   `u` a unit of `R`; an exp's `arg′` with `arg ∈ R`), and `D(a/s) = (a′s − as′)/s²`.
3. By induction along the walk, every value lies in `R` and maps to the subterm's evaluation: a
   sum, product or negation directly; an inverse or a negative power is of a subterm whose
   evaluation is nonzero (`Defined`), so of a unit of `R`; `rwL`'s `/N` and `genE`'s `/d` are by
   integers; the ledger's data lie in `ι(K₀)` (`LedgerDefined`) and the ledger's facts hold at `s`
   (`LedgerValues`); a shift is in `ι(K₀)[σ]` (`CertInA`).
4. The derivation commutes with the hom on generators (`x′ = 1`, `t′ = w·t` or `t′ = w` and the
   realized values satisfy the same, `deriv_E`, `Lg`'s derivative), hence on `R`.

No coefficient of a reduced representation is needed. v2's `SpecDefined` asked that every such
coefficient specialize, which can fail while the value is defined: `1/(a·x + b)` with `ψ(a) = 0`,
`ψ(b) ≠ 0` (review M2). Under SF the shifts are in `ι(K₀)[σ]` (their `mm` lies in `K₀`), which is
what TB-S7 needs.

### TB-S12: the fuel suffices (the proof plan)

Each restart is charged to a position and a kind that never restart again:
- **a tower rescale** at an exp position `p` fixes all of `p`'s fractional coefficients on exp
  generators at once (`upd` is a list); later rescales multiply a generator's scale, which keeps
  integer coefficients integral, so `p` never rescales again (≤ one per exp position);
- **a split** adds at least one log position to `splitAt` (`unsplit` is non-empty), and a split
  position is never split again (≤ one per log position);
- **a re-basing** at an exp position fixes its constant coordinates; later re-basings multiply an
  entry's divisor, keeping integral coordinates integral (≤ one per exp position).

So at most `2·nEL e₀` restarts and `fuelOf e₀ = 2·nEL e₀ + 1` passes. In the class with SF a
fractional coefficient on a split log generator is L5's (`rootOverLog`), not a restart.

### v3 statements (Appendix A3; each `sorry` except the guard)

| id | name | content (changes from v2) |
|---|---|---|
| TB-S0a, S0b | `FQL.liftFn_hom`, `LvlK.mapF_hom` | as v1 |
| TB-S1 | `repOfC_sound` | `hW : c.hasW = false`; `CertInA` at `κ'` instead of `QDiv` |
| **TB-S2a** | `walk_specialize` | new: the specialization step from `Defined` (localization) |
| TB-S2 | `repOfC_specialize` | `hW : c.hasW = false`; `CertInA` instead of `QDiv` and `SpecDefined` |
| TB-S3–S5 | `integrateC_sound`, `integrateC_viaP`, `buildC_checked` | `Hyp` v3; `withW`, `notFree` claim nothing |
| TB-S6 | `buildFQ_refused_meaning` | for every representative; `undefined ↦ ¬ValidC` (in `cS`); `rootOverLog ↦` for `sfIn` inputs, not `ChainTrans`; `outOfScope ↦ True`; `internal ↦ False`; no trace |
| TB-S7 | `absorbed_nonvacuous` | in `cS r` at real parameter values, with `CertInA` |
| **TB-S8** | `buildFQ_complete` | for every representative: `RealK κ ∧ Defined (cS r) ∧ ChainTrans ∧ sfIn e₀ ⇒` built, or the exponent-bound refusal |
| **TB-S8a** | `sfIn_towerSF` | new: on `sfIn` inputs the built tower is symbol-free |
| TB-S9 | `towerBuilderFQ` | the interface (def), `build : FQRep → …` |
| TB-S10a, S10, S11 | `logIndepFQ_sound`, `ledgerFreeB_sound`, `ledgerFree_values` | for every representative; TB-S11's wording |
| **TB-S12** | `fuelOf_sufficient` | new: on in-class SF inputs, no fuel refusal |
| guard | `cS_div`, `cS_real` | **proved** (H1's non-vacuity guard) |

### v3 changed expectations (rule 14; no `integral`/`notElementary` flip)

| test | v2 | v3 | why |
|---|---|---|---|
| C7 `log x + log(−x)` | `abs n=1 L=0` (v1: `gen n=1 L=1`) | `undefined` | decision 5 (L1): `p, −p ∈ P` is impossible in any `ExpLog`, so C7 is defined nowhere |
| G36 (C7 with `logRel` declining) | `abs n=1 L=0` | `undefined` | the same |
| H-tests through `integrateC` | unchanged | unchanged | `viaP` first (TB-S4) |
| V6 `e^{½ log 2}` (through `integrateC`, as `x + e^{½ log 2}`) | `ranGen` (v2 gave it; never asserted) | `notFree` | decision 6 |

C7's run answer changes from `ranAbs` (an integral) to a refusal. That is not an
`integral`/`notElementary` flip, and the input is defined in no structure.

### v3 estimate (raw lines)

| part | raw lines |
|---|---|
| v1's parts other than B5 (scope, B1 checker and specialization, B2, nesting, tests and reach) | 3,600–6,700 |
| TB-S2a localization (`ψ` on `ι(K₀)[σ][x, t, t⁻¹]`, the localization at the kernel, its derivation, the walk induction) | 400–800 |
| L1 + L7 (regularity invariant, replay, no `internal`) | 400–800 |
| L2 purity of the base and its base change | 600–1,200 |
| L3 + L4 glue (realization, image) | 300–600 |
| TB-S8a (`sfShape`'s soundness for the walk's values) | 300–700 |
| L5 fractional case (`rootOverLog`'s meaning) | 300–600 |
| L6 the split's invariants (`decompLv`, `splitIn`) | 400–800 |
| TB-S12 (the restarts charged to positions) | 200–500 |
| TB-S10a, TB-S10, TB-S11 | 700–1,400 |
| `CertInA` in `cS` (TB-S7: `ψ` on fresh variables, shifts real) and the guard (25 lines, done) | 200–500 |
| H4 (the representative argument) and the interface | 150–350 |
| **total raw** | **7,550–14,950** |
| removed from v2: `genW` in TB-S1/TB-S2 (`WLogs`), `traceC`'s characterization | (−500–1,000, already out of the total) |

Calibrated (×1.5, as v1 and v2): **≈ 11,300–22,400**. The top passes stop trigger 1 (20,000), as the
review's M5 expected: the narrowing removes the witness realization but the fixes add TB-S2a,
TB-S8a, TB-S12 and `CertInA`. The least calibrated parts are still L2 and L5. **This is for the
lead:** the estimate's top is over the trigger before any line is written.

### The lead's estimate decision (2026-11-24), verbatim

> Estimate decision: proceed, staged: stage 1 the builder and its
> soundness (including TB-S2a and CertInA), stage 2 completeness (TB-S8,
> TB-S8a, TB-S12); each stage gets its own stop trigger at its calibrated
> upper estimate, replacing the single 20,000 trigger; record the
> decision and the calibration evidence (recent builds well under their
> calibrated estimates: F2, M1g-b, M1-S12ᵇ) in the ADR. Commit the v3
> measurement runner changes from ~/scratch/wt-tb, or record precisely
> what they were, so the reach numbers are reproducible. The targeted
> re-review is starting.

**The stages, from the v3 estimate's rows** (raw, then ×1.5 calibrated):

| stage | rows | raw | calibrated (stop trigger: its top) |
|---|---|---|---|
| **1. the builder and its soundness** | v1's parts other than B5 (the checker, TB-S1, TB-S2, the builder's code, nesting, tests, reach) 3,600–6,700; TB-S2a 400–800; TB-S10a, TB-S10, TB-S11 700–1,400; `CertInA` in `cS` (TB-S7) and the guard 200–500; H4 and the interface 150–350 | 5,050–9,750 | 7,575–**14,625** |
| **2. completeness** | L1 + L7 400–800; L2 600–1,200; L3 + L4 300–600; TB-S8a 300–700; L5 (`rootOverLog`'s meaning, TB-S6) 300–600; L6 400–800; TB-S12 200–500 | 2,500–5,200 | 3,750–**7,800** |
| total | | 7,550–14,950 | 11,325–22,425 |

TB-S6 (refusal meanings) is in stage 2 through L5, except `undefined` and `internal`, which are
stage 1's (TB-S2a's induction, `not_neg_mem_P`).

**Calibration evidence** (the lead: "recent builds well under their calibrated estimates"), from the
records on `main`:

| build | actual | calibrated estimate | ratio | record |
|---|---|---|---|---|
| F2 (ADR 0056) | 1,163 lines | 5,820–14,380 (raw 3,600–8,800) | 0.20× the lower bound; every stage under its lower bound (F2a 176/425, F2b 171/1,600, F2c 151/1,200, F2d 416/2,000, F2e 249/595) | ADR 0056, "Calibration evidence" |
| M1g-b (ADR 0054) | about 2,110 lines | re-baselined 5,300–13,700 | 0.40× the lower bound (M1-S25 with S25b–d 1,330 vs 3,900–10,600; the `notElementary` cases 540 vs 1,400–3,100); with M1g-a (1,060 vs 2,100–6,000), M1g 3,170 vs 7,400–19,700 | ADR 0054, "Calibration evidence" |
| M1-S12ᵇ (ADR 0054) | 1,698 added, 244 deleted, in 32 files | re-estimate 2,300–3,300 | 0.74× the lower bound | ADR 0054, "M1-S12ᵇ's size" |

ADR 0054's record's lesson applies to stage 1: where an estimate is dominated by a bridge factor
for reusing a certificate checker, look first for a direct argument. TB-S2a's localization is such a
direct argument for v2's coefficient-based specialization. The stage triggers stay at the
calibrated tops as the lead set them.

### v3 stop triggers

1. **(The lead, 2026-11-24: replaces the single 20,000 trigger.)** Stage 1 (the builder and its
   soundness) past 14,625 lines; stage 2 (completeness) past 7,800 lines.
2. Any existing answer changes beyond the records above (rule 14), or any `integral`/`notElementary`
   flip.
3. As v1: the defect soundness does not close in the localized ring (now TB-S2a's ring).
4. Reach through the built entry points below the v3 measurement by more than 10%.
5. L2 or L5 needs a structure theorem not in the repository.
6. `sfIn` excludes an entry the trace builds symbol-free (TB-S8a's converse is not claimed; if the
   build finds such entries on the full corpus, report them).

## Pre-sign-off checklist (CLAUDE.md), v3

### 1. Rule 9c table (v3 changes)

| input | kind | how it is checked |
|---|---|---|
| `rep : FQRep` (v3, H4) | untrusted argument (a proposer of representatives) | every use through `rep?` (`FQ.mk r = x`); every statement holds for every `rep`; the proposals made from it (`back`, `splitSym`, `logRel`) are checked by the builder as in v2; `logIndep` is sound for every `rep` (TB-S10a) |
| `cfFQ rep k J`, `J = nEL e₀`, `fuelOf e₀` | configuration computed from `e₀` | `σ.length = J` (F8); the fuel is a bound, not data |
| `sfIn e₀` | computed from `e₀` (the scope predicate, R1) | none needed: no answer cites it |
| v2's rows | as v2 | as v2 (`genW` is still checked by the checker, V7, V8; its certificates claim nothing) |

### 2. Degenerate settings (v3 rows)

| setting | row | result |
|---|---|---|
| `κ = −1` (a sign) | C7, G36 | refused `undefined` (changed: decision 5) |
| fuel 1 on an input needing a restart | N2 | `outOfScope fuel` with the state reached (5 values) |
| a refusal's trace | N3 | the state reached (2 values), never empty |
| an exponent above the bound | N4 | `outOfScope exp-constant exponent bound` |
| re-basing twice (`1/2`, then `1/4`) | N5 | one entry `E(1/4)` (divisors multiplied) |
| a witness certificate through the run | V3′ | `withW` |
| a non-free ledger through the run | V6′ | `notFree` |
| inputs outside `sfIn` | N1 | `sfIn` false: a product of logs in an exp, a log of a log plus `x`, an exp of `x` times an exp |
| v2's rows | as v2 | unchanged except C7 |

### 3. Honest-input controls (v3)

N1 (`sfIn` true on C1, C2, C3, C5, C10, CE1, CE2, CE3, G17 and `exp(3 log 2x)`), N2 (`fuelOf CE2`
passes build CE2: `go`), N4 (three primes build), G36's control (`log 2` gets its entry), and v2's.

### 4. No unstated signatures

TB-S0a–TB-S12 and TB-S2a, TB-S8a state every stage. Untrusted helpers whose outputs are checked
before use: as v2, and the representative `rep` (H4).

### 5. Path coverage (v3)

`buildFQ`'s exits: v2's, except the sign doubling (C7 is now `undefined`, G36), plus:
- fuel exhaustion (`outOfScope fuel`, N2);
- the exponent bound (N4);
- re-basing (N5, CE1).

`integrateC`'s exits: `viaP` (H1, H2), `ranGen` (H3), `toS2b` (H4), a refusal (H4), `withW` (V3′),
`notFree` (V6′). `ranAbs` still has no example (v1 decision 5).

### 6. Stand-ins

None. The tests (Appendix B3, `v3/TestsBody.lean`) compile with the draft with
0 errors: `lake env lean ~/scratch/adr55/v3/Full.lean` (draft and tests concatenated, as the
mutation harness does; under the memory cap, nice 19), 13 min 29 s, peak 4.4 GB, exit 0, only
`declaration uses sorry` warnings.

### 7. Failure-site table (v3)

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| the descent's tower (its derivation) or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a value's denominator vanishes (v3: no coefficient is read) | `walk_specialize`, `repOfC_specialize` |
| a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1) | `repOfC_sound`, `repOfC_specialize`, `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the tower is irregular | `repOfC_sound`, `repOfC_specialize` |
| a subterm is left without a value (restored, L3) | `repOfC_sound` |
| an answer is read at dependent symbol values | `integrateC_sound`, `ledgerFreeB_sound` |
| a known relation refutes `ranGen`'s hypothesis | `ledgerFreeB_sound`, `ledgerFree_values`, `logIndepFQ_sound`, `integrateC_sound` |
| a `notElementary` answer at generic symbols read at the actual values (restored, L3) | `repOfC_specialize`, `integrateC_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class (SF) is refused, or `internal` happens | `buildFQ_complete`, `buildFQ_refused_meaning` |
| an in-class input exhausts the fuel (new, H2) | `fuelOf_sufficient` |
| a refusal's meaning is vacuous (new, H2: the trace is no longer read) | `buildFQ_refused_meaning` |
| a refusal's reason is false | `buildFQ_refused_meaning` |
| a symbol reaches a generator's derivation in the SF class (new, M1) | `sfIn_towerSF` |
| a witness generator's log is outside the value field (new, H3: such certificates claim nothing) | `integrateC_sound` |
| no realization exists | `absorbed_nonvacuous`, `cS_div`, `cS_real` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table (v3)" --draft ~/scratch/adr55/v3/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row the descent's tower (its derivation) or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a value's denominator vanishes (v3: no coefficient is read): walk_specialize, repOfC_specialize
ok   row a rescaled generator's argument `/d`, or a shift, or a ledger exponent, is not in `A` (restored, L3; H1): repOfC_sound, repOfC_specialize, absorbed_nonvacuous, cS_div, cS_real
ok   row the tower is irregular: repOfC_sound, repOfC_specialize
ok   row a subterm is left without a value (restored, L3): repOfC_sound
ok   row an answer is read at dependent symbol values: integrateC_sound, ledgerFreeB_sound
ok   row a known relation refutes `ranGen`'s hypothesis: ledgerFreeB_sound, ledgerFree_values, logIndepFQ_sound, integrateC_sound
ok   row a `notElementary` answer at generic symbols read at the actual values (restored, L3): repOfC_specialize, integrateC_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class (SF) is refused, or `internal` happens: buildFQ_complete, buildFQ_refused_meaning
ok   row an in-class input exhausts the fuel (new, H2): fuelOf_sufficient
ok   row a refusal's meaning is vacuous (new, H2: the trace is no longer read): buildFQ_refused_meaning
ok   row a refusal's reason is false: buildFQ_refused_meaning
ok   row a symbol reaches a generator's derivation in the SF class (new, M1): sfIn_towerSF
ok   row a witness generator's log is outside the value field (new, H3: such certificates claim nothing): integrateC_sound
ok   row no realization exists: absorbed_nonvacuous, cS_div, cS_real
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
failure-site check passed (21 rows, draft /home/claude/scratch/adr55/v3/Draft.lean)
exit 0
```

### 8. Mutation table (v3)

Run with the shared harness (`scripts/mutate_common.py`, `wt-adr53`'s copy, main's), correctness mode
(no lock), nice 19. The spec `v3/mutants.json` has 48 mutants: v2's 34 (M15, M32, M33 re-pointed at
v3's text; M36 now caught by C7 and G36's `undefined`) and 14 new ones for v3's control flow (the
review's L2): fuel (M37, M39), trace (M40, M41), splits (M42), re-basing (M43, M44), the exponent
bound (M45), the two new exits (M46 `withW`, M47 `notFree`), and `sfIn` (M48–M51). It was split
round-robin into four shards, run concurrently, each in its own scope:

```
cd ~/scratch/wt-adr53
PYTHONUNBUFFERED=1 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr55/v3/mutants_sN.json \
  --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 --strict-listings
```

**Shard 0** (`mutants_s0.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (870.5 s, peak 4943 MB)
M1 genL ignores the shift: 3 #guard failures, 0 other errors -> caught
M5 rwL constant without the shifts: 1 #guard failures, 0 other errors -> caught
M9 descent: regularity over K0 unchecked: 1 #guard failures, 0 other errors -> caught
M13 ledger: length unchecked: 1 #guard failures, 0 other errors -> caught
M17 builder: genE never drops the symbols: 1 #guard failures, 0 other errors -> caught
M24 run: ADR 0044's answers not tried first: 2 #guard failures, 0 other errors -> caught
M18 builder: one symbol fewer (exp entries): 3 #guard failures, 0 other errors -> caught
M30 builder: the decomposition drops the levels below: 1 #guard failures, 0 other errors -> caught
M34 freedom check without the exponents: 4 #guard failures, 0 other errors -> caught
M40 trace: fuel exhaustion drops the state reached: 1 #guard failures, 0 other errors -> caught
M44 re-basing: divisors replaced, not multiplied: 2 #guard failures, 0 other errors -> caught
M48 sfIn: an exp's argument unchecked: 2 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 1** (`mutants_s1.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (882.5 s, peak 5024 MB)
M2 genE drops the ledger check: 1 #guard failures, 0 other errors -> caught
M6 rwL accepts N = 0: 1 #guard failures, 0 other errors -> caught
M10 ledger: index unchecked: 1 #guard failures, 0 other errors -> caught
M14 builder never refuses rootOverLog: 3 #guard failures, 0 other errors -> caught
M20 checker inverts zero: 1 #guard failures, 0 other errors -> caught
M25 run: S2's run on an exp tower: 1 #guard failures, 0 other errors -> caught
M19 builder: one symbol fewer (log entries): 4 #guard failures, 0 other errors -> caught
M31 builder: fractional exp-constant coefficients ignored: 6 #guard failures, 0 other errors -> caught
M36 builder: the sign of a log constant not absorbed: 2 #guard failures, 0 other errors -> caught
M41 trace: a refusal's state dropped: 1 #guard failures, 0 other errors -> caught
M45 re-basing: the exponent bound removed (M3): 1 #guard failures, 0 other errors -> caught
M49 sfIn: a log's argument unchecked: 1 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 2** (`mutants_s2.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (876.7 s, peak 4947 MB)
M3 genE value without the ledger factor: 3 #guard failures, 0 other errors -> caught
M7 descent: the top value unchecked: 1 #guard failures, 0 other errors -> caught
M11 ledger: c = 0 accepted: 1 #guard failures, 0 other errors -> caught
M15 builder: no pass 2: 3 #guard failures, 0 other errors -> caught
M22 checker: log 0 as a rewrite: 1 #guard failures, 0 other errors -> caught
M26 ledger exponent with the wrong sign: 18 #guard failures, 0 other errors -> caught
M28 checker: a witness generator pushed as an exp step: 7 #guard failures, 0 other errors -> caught
M32 FQ: no log-constant relation proposed: 3 #guard failures, 0 other errors -> caught
M37 fuel: one pass only (v3, H2): 16 #guard failures, 0 other errors -> caught
M42 splits: a split restart does not record its positions: 11 #guard failures, 0 other errors -> caught
M46 run: a witness certificate answers (H3): 1 #guard failures, 0 other errors -> caught
M50 sfIn: a shift times a non-constant stays a shift: 1 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Shard 3** (`mutants_s3.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (881.0 s, peak 5018 MB)
M4 rwE constant without the shifts: 1 #guard failures, 0 other errors -> caught
M8 descent: the tower unchecked: 1 #guard failures, 0 other errors -> caught
M12 ledger: b = 0 accepted: 1 #guard failures, 0 other errors -> caught
M16 shifts: no exp-generator candidate: 3 #guard failures, 0 other errors -> caught
M23 checker: negative powers of zero: 1 #guard failures, 0 other errors -> caught
M27 checker: a subterm left unvisited: 1 #guard failures, 0 other errors -> caught
M29 builder: uncovered parts of a log argument get no witness: 11 #guard failures, 0 other errors -> caught
M33 FQ: independence always certified: 1 #guard failures, 0 other errors -> caught
M39 fuel exhaustion refused internal, not outOfScope: 1 #guard failures, 0 other errors -> caught
M43 re-basing: the new divisors not kept: 3 #guard failures, 0 other errors -> caught
M47 run: ranGen not gated on the freedom check (decision 6): 1 #guard failures, 0 other errors -> caught
M51 sfIn: an exp's value symbol-free: 1 #guard failures, 0 other errors -> caught
summary: 12 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Result: 48/48 caught** in one run on the final tests (12 per shard), 0 equivalent, 0 required, 0
caught by a timeout, no stale listings, every shard exit 0. Peak memory per compile about 5.0 GB
(each BASE).

### 9. Corpus reach and SF through the Lean entry points (v3)

The same seeded sample (`sample200_seed55.json`), through the compiled entry point with v3's draft
(`speccorpus tbdraft`, `wt-tb`'s `Risch/TBDraft.lean` = `v3/Draft.lean`, the representative
`repR` (`Quot.unquot`) in `Scripts/SpecCorpus.lean`, outside `Risch/`). It now reports `sfIn` on the
input, `sfB` on the (total) trace, and `fuelOf`. No lock, nice 19, correctness mode, 360 s per entry
(v2's main run used 180 s, and 360 s only for its slow 10).

```
cd ~/scratch/tb-scope/rt && nice -n 19 python3 p2s.py 360 8 tbdraft \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200v3
[('abs', 145), ('timeout', 37), ('gen', 18)]
exit 0
$ python3 ~/scratch/adr55/v3/reach_v3.py
sample 200
v3 status [('abs', 145), ('timeout', 37), ('gen', 18)]
built 163
v2 -> v3 [(('abs', 'abs'), 142), (('timeout', 'timeout'), 37), (('gen', 'gen'), 16), (('timeout', 'abs'), 3), (('timeout', 'gen'), 2)]
sfIn on built [(('abs', True, True), 143), (('gen', True, True), 18), (('abs', False, False), 2)]
sfIn on all answered [(True, 161), (False, 2)]
v2 conditional ids ['S-E-2.3-953', 'S-E-2.3-1005']
free Counter({True: 163})
nW>0 0
refusals Counter()
```

- **Reach on the sample:** 163 built (145 `abs`, 18 `gen`), no refusal, 37 timeouts. Every entry
  v2 built builds with the same `abs`/`gen` (142 + 16). The 5 more come from the longer limit:
  they timed out at 180 s in v2's main run (slowest v3 build 307.8 s). Stop trigger 4 is not hit.
- **`sfIn` against v2's trace SF:** they agree on every built entry. 161 built entries are `sfIn`,
  and their traces are all symbol-free (`sfB`). The 2 that are not `sfIn` are exactly v2's two
  conditional entries, S-E-2.3-953 and S-E-2.3-1005 (`exp-arg-T`: a product of a log value with a
  non-constant inside an exp's argument). So the narrowed scope keeps 156 of v2's 158 builds
  (now 161 of 163), as the lead expected.
- **Freedom:** every built ledger is certified free, so no built entry would get `notFree`.
- **Witness generators:** none on the sample (`withW` costs nothing here).
- **Fuel and the exponent bound:** no `outOfScope` on the sample.
- **Reproducibility** (the lead, 2026-11-24): the runner is recorded, not committed, in
  `0055-draft/v3/runner/`. It holds the `SpecCorpus.lean` patch against `bff96877`, the runner
  `p2s.py`, the sample, the raw output and the checksums (the runner draft is byte-identical to
  `v3/Draft.lean`). `runner/README.md` gives the reproduction commands.

### 10. Non-vacuity

TB-S7 is stated in ADR 0040's `cS r` (the review's H1): at real parameter values every hypothesis of
`ranAbs` holds for an absorbed certificate without witness generators. Its division clause is
proved for every certificate (`cS_div`), and the real constants lie in `A` (`cS_real`). Witness
certificates claim nothing (`withW`), so need no realization in v3.

### 11. Routing conservativity

As v1: TB-S4, guards H1–H2, mutant M24.

### 12. Negative controls are non-vacuous (v3 additions)

| control | near an honest input |
|---|---|
| N1 `exp(log x·log 2x)` (not SF) | `exp(3·log 2x)` (SF) |
| N2 fuel 1 on CE2 | `fuelOf CE2` on CE2 (`go`) |
| N4 five primes (refused) | three primes (built) |
| V6′ `x + e^{½ log 2}` (`notFree`) | H3 `log n` (`ranGen`, free) |

### 13, 14. As v1

The statement check `Test/Adr55Statements.lean` (TB-S0a–TB-S12) is added at build.

## v2 (2026-11-23): the lead's decisions on the completeness spike

v2 amends v1 where they differ. Lean draft: `~/scratch/adr55/v2/Draft.lean` (Appendix A2), tests
`~/scratch/adr55/v2/TestsBody.lean` (Appendix B2), mutation spec `~/scratch/adr55/v2/mutants.json`;
copies in `0055-draft/v2/`. The completeness spike: `0055-draft/b5-spike.md`.

### v2 summary

- **Decision 1, unbounded symbols.** `buildFQ k e₀` runs over `FQ (k + nEL e₀)`, with one symbol per
  exp/log subterm. Each position adds at most one ledger entry, so the ledger never runs out, and
  `tooMany` is gone. The interface becomes `TowerBuilderFQ k`: the symbol field depends on the
  input.
- **Decision 2, log arguments split into a squarefree coprime base.** Witness annotation
  `genW (u : LW K) (h : K)`:
  - The checker evaluates `u` (an expression over `x`, the generators and constants), requires
    `u ≠ 0`, and pushes `log u`. Regularity is checked at the end; the position it serves is
    then a `rwL`.
  - The builder keeps a base of pieces (`decompLv`: Yun level by level; `splitIn`: gcd
    refinement against the covered pieces). CE2 and CE3 now build.
- **Decision 3, restarts.** Fuel exhausted on tower restarts gives `outOfClass`, with meaning
  `¬InTransClass` (under `SF ∨ IndepRun`), to be proved through L5; if L5 does not close,
  `outOfClass` becomes `outOfScope` (meaning `True`). CE4 is for the review. Constants never refuse:
  - The exp constants' re-basing restarts; when they run out, entries are added.
  - An algebraic constant (`e^{½ log 2} = √2`, in the class) becomes a new entry. The ledger is
    then not free, `ledgerFreeB` says so, and `IndepRun` is false: the answer is vacuous, never
    wrong.
- **Decision 4, TB-S8′ `buildFQ_complete`.** In a germ model with `QDiv` where `e₀` is defined
  and `ChainTrans` holds: if the trace is SF (`SFrun`) or the independence hypothesis holds
  (`IndepRun`), the builder returns a certificate. SF and independence read the run's trace
  (`traceC`: pass 1's last state, finished or refused), not the input; a statement on the input
  alone would need the canonical tower, which is the trace.
- **Symbols avoid every known relation** (TB-D7 `LedgerFree`; TB-S10a, TB-S10, TB-S11):
  - **Log constants.** The symbol part over the exp entries is split off and checked exactly
    (`splitSym`). A relation with the earlier log entries is used when the builder checks it
    exactly (`κ^{2N} = (Π bᵢ^{mᵢ})²`). The FQ proposer reads a point and uses exponent vectors
    over the primes of the values, i.e. logs of distinct primes. Otherwise there is a new entry.
  - **Exp constants.** They are kept over a `ℚ`-basis of the exponents: `spanQS`, exact; a
    fractional coefficient re-bases.
  - **Freedom.** `ledgerFreeB` certifies freedom. It is sound by TB-S10, through TB-S10a for the
    log arguments (independent exponent vectors at a point give multiplicative independence).
    TB-S11: in every structure where the log entries are defined, a free ledger has
    `ℚ`-independent logs `Lg(κ bᵢ)` and `ℚ`-independent exponents `κ aⱼ`. The remaining relations
    (between the two families, or algebraic ones) are Schanuel's, and `IndepRun` states their
    absence.
  - **Control: CE1b** (`log 2 + log 3 + log 6 + log 5`): three symbols, free. The negative
    controls are `[log 2, log 3, log 6]` and `[e¹, e²]`: not free.
- **The FQ constant operations** (`FQOps.opsFQ`) take a representative through
  `@[implemented_by]` of `Quot.unquot`, then check it (`FQ.mk r = x`, decidable) before any use.
  Every proposed split and relation is checked exactly by the builder, and `logIndep` is a check
  (TB-S10a). The opaque representative is a proposer only. No axiom: `opaque` with an `Inhabited`
  witness; `#print axioms` at build.
- **Measured** (checklist item 9, below): on a fixed seeded sample of 200 of the 1,929 entries (the lead: draft-stage measurements on a sample; the full corpus at build), at 180 s: 141 `abs`, 7 `gen`, 52 timeouts, **none refused**. With the 10 entries v1 built in 116–170 s re-run at 360 s, v2 builds exactly v1's 158, with v1's `abs`/`gen` (v2 is about 1.5× slower). **SF (unconditional) 156, conditional 2** (both `abs`: their pass-1 trace has a symbol in a derivation that pass 2's certificate does not). Every built ledger is certified free. No built entry uses a witness generator.

### v2 design changes (Appendix A2)

| item | v1 | v2 |
|---|---|---|
| symbols | `FQ (k+3)`, `tooMany` | `FQ (k + nEL e₀)`; `tooMany` removed |
| ledger search | one entry, `\|m\| ≤ 6` (CE1, CE1b) | exp: `solveZ`/`spanQS` exact over `ℚ` with integrality; log: `logConstAnn` (split over exp symbols, relation checked exactly, sign by doubling `N`) |
| log generators | `genL v` (the argument) | `genL v` when the argument is one new squarefree piece; else `genW` witnesses for the uncovered parts and split covered pieces, then `rwL` |
| restarts | 12, then `internal "restarts"` (CE4) | 12, then `outOfClass` (decision 3); constants' re-basing falls back to entries |
| refusals | `undefined`, `rootOverLog`, `tooMany`, `internal` | `undefined`, `rootOverLog`, `outOfClass`, `outOfScope`, `internal` |
| class hypothesis | `ValidC ∧ InTransClass ∧ RepWith` | a germ model with `Defined`, `ChainTrans`, and `SFrun ∨ IndepRun` (TB-S8′) |
| meaning hypotheses | `QDiv`, ledger | + `WLogs` when the certificate has witness generators (decision for the lead 1 below) |

### v2 statements (Appendix A2; each `sorry`)

| id | name | content |
|---|---|---|
| TB-S0a, S0b | `FQL.liftFn_hom`, `LvlK.mapF_hom` | as v1 |
| TB-S1 | `repOfC_sound` | as v1, plus `hW : c.hasW = false ∨ WLogs L` |
| TB-S2 | `repOfC_specialize` | as v1, plus `hW` |
| TB-S3–S5 | `integrateC_sound`, `integrateC_viaP`, `buildC_checked` | as v1 (`Hyp` carries `hW`) |
| TB-S6 | `buildFQ_refused_meaning` | `undefined ↦ ¬ValidC`; `rootOverLog`, `outOfClass ↦` not `ChainTrans` wherever `SFrun ∨ IndepRun`; `outOfScope ↦ True`; `internal ↦ False` |
| TB-S7 | `absorbed_nonvacuous` | as v1, for certificates without witness generators |
| **TB-S8′** | `buildFQ_complete` | decision 4 |
| TB-S9 | `towerBuilderFQ` | the interface (def) |
| **TB-S10a** | `logIndepFQ_sound` | the FQ independence check is sound |
| **TB-S10** | `ledgerFreeB_sound` | the freedom check is sound |
| **TB-S11** | `ledgerFree_values` | a free ledger's logs and exponents are `ℚ`-independent in every structure |

### v2 decisions for the lead

1. **`WLogs` (witness generators' logs).**
   - The problem:
     - A `genW u` generator is realized as a primitive of `φ(u)′/φ(u)`. TB-S1 and TB-S2 assume
       `WLogs L` (every nonzero element has one) when a witness generator is present.
     - Germ models do not satisfy `WLogs` globally: `x − r` has no log germ at `r`.
     - So for certificates with witnesses, the answers are vacuous in germ models as stated, and
       TB-S7 covers only witness-free certificates.
   - The precise hypothesis is per realized witness: its value has no zero or pole at the point.
     That holds for the pieces of a reduced level-0 argument, because numerator and denominator
     are coprime, but not automatically at higher levels.
   - Options:
     - (a) State it per witness through the partial realization (TB-S1's induction).
     - (b) Keep `WLogs` and use log-closed models.
     - (c) Restrict witnesses to level 0.
   - Measured: no built entry of the sample uses a witness (the split is on demand); only CE2,
     CE3 and V5 do.
2. **The trace in TB-S8′ and TB-S6.** SF and independence are properties of the run's trace, not of
   the input. A statement on the input alone would quantify over the canonical tower, which is
   what the trace is. Is the trace acceptable in a signed-off statement, or should `traceC` be
   given its own characterization (a separate lemma: the trace's tower is the greedy post-order
   basis)?
3. **`outOfClass`** (decision 3): kept with its stated meaning pending L5's proof; CE4 is for the
   review (interpreted `#eval` too slow; compiled, it is one entry).
4. **The opaque representative** in `opsFQ` (`implemented_by` `Quot.unquot`): a proposer only.
   The alternative is a proved canonical form of `FQ` (a verified multivariate gcd: not in the
   repository).
5. **Changed expectations** (rule 14; no `integral`/`notElementary` flip):
   - C7 `log x + log(−x)`: v1 gave `gen n=1 L=1` (a symbol `log(−1)`); v2 gives
     `abs n=1 L=0`. `κ = −1` is absorbed by doubling `N`, which the axioms force: `E` is
     injective on `A`.
   - D9 (four log constants): v1 gave `tooMany`; v2 gives `gen n=0 L=4`.
   - v1's CE1, CE1b, CE2 and CE3 (`tooMany`, `rootOverLog`) now build (V1–V4).
6. **`ranGen`'s hypothesis** is satisfiable only with a free ledger. `ledgerFreeB` reports it, and
   its false cases are measured in item 9.

### v2 estimate (raw lines)

| part | raw lines |
|---|---|
| v1's parts other than B5 (scope, B1 checker and specialization, B2, nesting, tests and reach) | 3,600–6,700 |
| `genW` in TB-S1/TB-S2 (the witness realization; `WLogs` or its per-witness form) | 300–600 |
| L1 + L7 (regularity invariant, replay, no `internal`) | 400–800 |
| L2 purity of the base and its base change | 600–1,200 |
| L3 + L4 glue (realization, image; SF via TB-S2's specialization) | 300–600 |
| L5 fractional case (and `outOfClass`'s meaning) | 300–600 |
| L6 the split's invariants (`decompLv`, `splitIn`: Yun's spec in the repository, `gcdMonic_toPoly_eq_normalize_gcd`) | 400–800 |
| TB-S10a (evaluation at points of checked representatives; exponent vectors; `spanQS_spec`) | 400–800 |
| TB-S10, TB-S11 | 300–600 |
| interface (`J(e₀)`), `traceC` characterization (decision 2 above) | 200–400 |
| **total raw** | **6,800–13,100** |

This compares with v1's 5,100–9,700, in which B5 (1,500–3,000) was a false statement. Calibrated
(×1.5 for new proof territory, as v1): **≈ 10,200–19,700**. The least calibrated parts are L2
(purity under the tower's levels) and L5.

### v2 stop triggers

1. Lines past 20,000.
2. Any existing answer changes beyond the five recorded above (rule 14), or any
   `integral`/`notElementary` flip.
3. As v1: the defect soundness does not close in the localized ring.
4. Reach through the built entry points below the v2 measurement by more than 10%.
5. L2 or L5 needs a structure theorem not in the repository (the spike's L-table lists what exists).
6. `WLogs` (decision 1 above) has no option the lead accepts.

## Pre-sign-off checklist (CLAUDE.md), v2

### 1. Rule 9c table (v2 additions to v1's)

| input | kind | how it is checked |
|---|---|---|
| `genW u h` | witness (an expression and a constant) | `u` evaluated by the checker at the current level; `u ≠ 0` (V7); the extended tower's regularity at the end (V7); the position it serves is a `rwL` whose identity is checked (V8) |
| the ledger of v2 (more entries, `logK` arguments split from exp symbols) | witnesses | as v1; freedom is the builder's claim (TB-S10), not the checker's |
| `cfFQ k J` | configuration: `J = nEL e₀`, computed from `e₀` | `σ.length = J` (F8) |

The opaque representative and the FQ operations are inside the builder. Their outputs are checked
before use, and nothing they produce is cited by an answer.

### 2. Degenerate settings (v2 rows)

| setting | row | result |
|---|---|---|
| `κ = −1` (a sign) | C7 | absorbed by doubling `N` (changed: decision 5) |
| a witness `0` | V7 | rejected |
| a witness already in the tower | V7 | rejected (irregular) |
| an argument with a repeated piece | V3 (`x²`), V5 | a witness for the piece |
| a squarefree argument sharing a piece with the base | V5 | split; `genL` when one new part |
| an algebraic constant | V6 | built; not free |
| dependent ledgers | V2′ | `ledgerFreeB` false |
| more constants than v1's three | D9 | built with four symbols |

### 3. Honest-input controls (v2)

V8 (an honest witness certificate passes), V3–V5 (witness builds), V2 (a free ledger certified),
`[log 2, log 3, log 5]` certified free.

### 4. No unstated signatures

TB-S0a–TB-S11 state every stage. Untrusted helpers whose outputs are checked before use:
`decompLv`, `splitIn`, `solveZ`, `logConstAnn`, `opsFQ`'s proposers. `logIndep` is stated
(TB-S10a).

### 5. Path coverage (v2)

`buildFQ`'s exits:
- `genW` (V3, V4, V5);
- `genL` after a split (V5);
- a checked log relation (V2);
- sign doubling (C7);
- an exact exp relation (V1);
- an algebraic constant (V6);
- rescale and rebase (C3, C10, C12);
- `rootOverLog` (C4, C11);
- `undefined` (D3–D5, D10).

`outOfClass` (CE4) has no test: interpreted `#eval` does not finish in an hour (decision 3).
`ranAbs` still has no example (v1 decision 5).

### 6. Stand-ins

None. The tests (Appendix B2) compile with the draft with 0 errors:
`lake env lean ~/scratch/adr55/v2/DraftTests.lean` (under the memory cap, nice 19), 14 min 40 s,
exit 0, only `declaration uses sorry` warnings.

### 7. Failure-site table (v2)

| failure site | excluded by |
|---|---|
| a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator, a witness generator) | `repOfC_sound`, `repOfC_specialize` |
| the ledger's fact `E(a) = b` is false at the reading | `repOfC_sound`, `repOfC_specialize` |
| a symbol's value does not exist (`κ ∉ P`) | `repOfC_specialize`, `absorbed_nonvacuous` |
| a witness generator's log does not exist in the structure | `repOfC_sound`, `repOfC_specialize` |
| the descent's tower or top value is not the lift | `repOfC_specialize` |
| the symbols are read where a coefficient's denominator vanishes | `repOfC_specialize`, `absorbed_nonvacuous` |
| the tower is irregular | `repOfC_sound`, `repOfC_specialize` |
| an answer is read at dependent symbol values | `integrateC_sound`, `ledgerFreeB_sound` |
| a known relation refutes the independence hypothesis | `ledgerFreeB_sound`, `ledgerFree_values`, `logIndepFQ_sound` |
| an answer changes where ADR 0044's run answers | `integrateC_viaP` |
| the builder's certificate is rejected | `buildC_checked` |
| an input in the class is refused, or `internal` happens | `buildFQ_complete`, `buildFQ_refused_meaning` |
| a refusal's reason is false | `buildFQ_refused_meaning` |
| no realization exists | `absorbed_nonvacuous` |
| the lifts are not ring homs | `FQL.liftFn_hom`, `LvlK.mapF_hom` |

Command and output (from `~/scratch/wt-adr55`):

```
$ python3 scripts/check_failure_sites.py notes/decisions/0055-tower-builder.md \
    --section "7. Failure-site table (v2)" --draft ~/scratch/adr55/v2/Draft.lean
ok   row a subterm's value is wrong in the structure (a rewrite, a shift, a rescaled or rebased generator, a witness generator): repOfC_sound, repOfC_specialize
ok   row the ledger's fact `E(a) = b` is false at the reading: repOfC_sound, repOfC_specialize
ok   row a symbol's value does not exist (`κ ∉ P`): repOfC_specialize, absorbed_nonvacuous
ok   row a witness generator's log does not exist in the structure: repOfC_sound, repOfC_specialize
ok   row the descent's tower or top value is not the lift: repOfC_specialize
ok   row the symbols are read where a coefficient's denominator vanishes: repOfC_specialize, absorbed_nonvacuous
ok   row the tower is irregular: repOfC_sound, repOfC_specialize
ok   row an answer is read at dependent symbol values: integrateC_sound, ledgerFreeB_sound
ok   row a known relation refutes the independence hypothesis: ledgerFreeB_sound, ledgerFree_values, logIndepFQ_sound
ok   row an answer changes where ADR 0044's run answers: integrateC_viaP
ok   row the builder's certificate is rejected: buildC_checked
ok   row an input in the class is refused, or `internal` happens: buildFQ_complete, buildFQ_refused_meaning
ok   row a refusal's reason is false: buildFQ_refused_meaning
ok   row no realization exists: absorbed_nonvacuous
ok   row the lifts are not ring homs: FQL.liftFn_hom, LvlK.mapF_hom
failure-site check passed (15 rows, draft /home/claude/scratch/adr55/v2/Draft.lean)
exit 0
```

### 8. Mutation table (v2)

Run with the shared harness (`scripts/mutate_common.py`, `wt-adr53`'s copy, main's), correctness
mode (no lock), nice 19, each run under its own 16 GB scope with a 12 GB cap per compile. The spec
`~/scratch/adr55/v2/mutants.json` (copied as `0055-draft/v2/mutants.json`) was split in two halves
run concurrently (the lead, 2026-11-23: "split ADR 0055 v2's mutation spec into two halves and run
them concurrently, each under its own memory cap"); an earlier single run was stopped at M7 with
its buffered output lost, so it counts for nothing.

```
cd ~/scratch/wt-adr53
PYTHONUNBUFFERED=1 systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 -p OOMPolicy=continue -- \
  nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr55/v2/mutants_X.json \
  --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 --strict-listings
```

with `X = a` (M1–M17), `b` (M18–M36), then `c` (M30 and M36 again, after the two fixes below).

**Half A** (`mutants_a.json`), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (752.9 s, peak 5112 MB)
M1 genL ignores the shift: 3 #guard failures, 0 other errors -> caught
M2 genE drops the ledger check: 1 #guard failures, 0 other errors -> caught
M3 genE value without the ledger factor: 3 #guard failures, 0 other errors -> caught
M4 rwE constant without the shifts: 1 #guard failures, 0 other errors -> caught
M5 rwL constant without the shifts: 1 #guard failures, 0 other errors -> caught
M6 rwL accepts N = 0: 1 #guard failures, 0 other errors -> caught
M7 descent: the top value unchecked: 1 #guard failures, 0 other errors -> caught
M8 descent: the tower unchecked: 1 #guard failures, 0 other errors -> caught
M9 descent: regularity over K0 unchecked: 1 #guard failures, 0 other errors -> caught
M10 ledger: index unchecked: 1 #guard failures, 0 other errors -> caught
M11 ledger: c = 0 accepted: 1 #guard failures, 0 other errors -> caught
M12 ledger: b = 0 accepted: 1 #guard failures, 0 other errors -> caught
M13 ledger: length unchecked: 1 #guard failures, 0 other errors -> caught
M14 builder never refuses rootOverLog: 3 #guard failures, 0 other errors -> caught
M15 builder: no pass 2: 3 #guard failures, 0 other errors -> caught
M16 shifts: no exp-generator candidate: 3 #guard failures, 0 other errors -> caught
M17 builder: genE never drops the symbols: 1 #guard failures, 0 other errors -> caught
summary: 17 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Half B** (`mutants_b.json`), exit 1, two survivors:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (755.5 s, peak 5117 MB)
M20 checker inverts zero: 1 #guard failures, 0 other errors -> caught
M22 checker: log 0 as a rewrite: 1 #guard failures, 0 other errors -> caught
M23 checker: negative powers of zero: 1 #guard failures, 0 other errors -> caught
M24 run: ADR 0044's answers not tried first: 2 #guard failures, 0 other errors -> caught
M25 run: S2's run on an exp tower: 1 #guard failures, 0 other errors -> caught
M26 ledger exponent with the wrong sign: 16 #guard failures, 0 other errors -> caught
M27 checker: a subterm left unvisited: 1 #guard failures, 0 other errors -> caught
M18 builder: one symbol fewer (exp entries): 3 #guard failures, 0 other errors -> caught
M19 builder: one symbol fewer (log entries): 3 #guard failures, 0 other errors -> caught
M28 checker: a witness generator pushed as an exp step: 5 #guard failures, 0 other errors -> caught
M29 builder: uncovered parts of a log argument get no witness: 9 #guard failures, 0 other errors -> caught
M30 builder: the decomposition drops the levels below: 0 #guard failures, 47 other errors -> SURVIVES
M31 builder: fractional exp-constant coefficients ignored: 2 #guard failures, 0 other errors -> caught
M32 FQ: no log-constant relation proposed: 3 #guard failures, 0 other errors -> caught
M33 FQ: independence always certified: 1 #guard failures, 0 other errors -> caught
M34 freedom check without the exponents: 3 #guard failures, 0 other errors -> caught
M36 builder: the sign of a log constant not absorbed: 0 #guard failures, 0 other errors -> SURVIVES
summary: 15 caught, 0 equivalent, 0 required by a statement, 2 unexplained survivors ['M30', 'M36'], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 1
```

**The two survivors, resolved:**
- **M30 was a broken mutant, not a survivor.** Its replacement `([], lc)` does not type-check
  (`lc` is a level-`n` element, the pair's second component is in `K`): 47 errors, no `#guard`
  failure. Fixed to what the mutant means, `([], (decompLv n lc).2)`: keep the constant below,
  drop the level-below pieces.
- **M36 was a real gap.** For `κ₀ = −1`, `opsFQ`'s `logRel` proposes the trivial relation
  (`N₂ = 1`, `m = 0`), which the builder checks and turns into exactly the annotation the
  `κ₀² = 1` branch makes; so no test saw the branch. New guard **G36**: with an ops record whose
  `logRel` always declines (`cfNoRel`), C7 (`log x + log(−x)`) must still be absorbed with no ledger
  entry (`abs n=1 L=0`); its control: `log 2` under the same ops gets its own entry
  (`gen n=0 L=1`). Both pass on the unmutated draft (run C's BASE).

**Re-check** (`mutants_c.json`: the fixed M30 and M36, with G36 in the tests), exit 0:

```
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (1037.2 s, peak 5108 MB)
M30 builder: the decomposition drops the levels below: 1 #guard failures, 0 other errors -> caught
M36 builder: the sign of a log constant not absorbed: 1 #guard failures, 0 other errors -> caught
summary: 2 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

**Result: 34/34 caught** (A: 17, B: 15, C: 2), 0 equivalent, 0 required, 0 caught by a timeout,
no stale listings. Halves A and B ran on the tests before G36; adding a guard can only add `#guard`
failures, so their verdicts stand. Peak memory per compile about 5.1 GB (each BASE).

### 9. Corpus reach and SF through the Lean entry points (v2)

**The sample** (the lead, 2026-11-23: "For draft-stage measurement, use a fixed random sample (say
200 entries, seeded) rather than the full corpus; save full-corpus reach runs for the build, where
the reach claim is recorded"): `random.seed(55); random.sample(entries, 200)` over the 1,929 entries
with an expression, saved as `~/scratch/tb-scope/rt/sample200_seed55.json`. The runner is `p2s.py`
(`p2.py` with the entry file and an output tag as arguments). No lock, nice 19, correctness mode.
`speccorpus tbdraft` runs `buildCT (cfFQ k (nEL e₀))` once, re-checks with `repOfC`, and reports
`sfB` on the trace, `ledgerFreeB`, and the witness count.

```
cd ~/scratch/tb-scope/rt && systemd-run --user --scope -q -p MemoryMax=24G -p MemorySwapMax=0 \
  -p OOMPolicy=continue nice -n 19 python3 p2s.py 180 10 tbdraft \
  /home/claude/scratch/tb-scope/rt/sample200_seed55.json s200
[('abs', 141), ('timeout', 52), ('gen', 7)]
exit 0
$ python3 ~/scratch/adr55/v2/reach_s200.py
sample 200
v2 status [('abs', 141), ('timeout', 52), ('gen', 7)]
v1 status on the same entries [('abs', 142), ('timeout', 42), ('gen', 16)]
v1 -> v2 [(('abs', 'abs'), 141), (('timeout', 'timeout'), 42), (('gen', 'timeout'), 9), (('gen', 'gen'), 7), (('abs', 'timeout'), 1)]
built 148
SF (unconditional) vs conditional, by status: [(('abs', 'SF'), 139), (('abs', 'conditional'), 2), (('gen', 'SF'), 7)]
ledger free: Counter({True: 148})
witness generators (nW>0): 0
ledger sizes: [(0, 13), (1, 129), (2, 5), (3, 1)]
J (symbols given): [(2, 3), (3, 116), (4, 27), (5, 2)]
```

The 10 entries v1 built and v2 timed out (v1 times 115.9–169.8 s; v2 is about 1.5× slower) were
re-run at 360 s (`p2s.py 360 10 tbdraft slow10.json slow10`, inside a 30-minute timebox). All 10
build (161–226 s) with v1's answers (9 `gen`, 1 `abs`), SF, free, ledgers of 1–3 entries.

- **Reach on the sample:** v2 builds the same 158 entries v1 builds, with the same `abs`/`gen`
  split (142 / 16), and refuses none; 42 time out in both. At 180 s, 10 of them fall outside the
  limit. The build re-measures on the full corpus (checklist item 9 at build) and owes a speed fix
  (the per-node freedom proposers, `logRel`, and evaluation at points; stop trigger 4).
- **SF:** 156 of 158 SF by `sfB` on the trace (TB-S8′ unconditional). 2 are conditional (both
  `abs`, S-E-2.3-953 and S-E-2.3-1005): the trace is pass 1, whose tower has a symbol in a `wⱼ`;
  pass 2's certificate does not. TB-S8′'s completeness is conditional for them; their answers need
  no independence (`ranAbs`). Reading SF on the certificate's tower instead would make them
  unconditional (decision for the lead 2 above). `sfB` is conservative: `back` may miss a
  representative.
- **Freedom:** every built ledger is certified free (148 + 10). No `ranGen` hypothesis on the
  sample is refuted by a known relation.
- **Witness generators:** none on the sample. The split is on demand: a first v2 run that split
  every new log argument timed out on 51 of v1's builds (gcds over `FQ`'s unreduced fractions);
  making it on demand removed 41 of them. That run is kept as `p_tbdraft_s200.v2a.jsonl`.
- **CE4** (`eˣ + e^{x/2} + … + e^{x/37}`, decision 3) compiled through `speccorpus` (entry file
  `~/scratch/adr55-spike/ce4.json`): `timeout 1800` expired (exit 124). **Unconfirmed**, recorded
  as such (the lead: a 30-minute timebox). Its control CE4′ was stopped unrun to rebuild the binary.


### 10. Non-vacuity

TB-S7 covers absorbed certificates without witness generators. With witnesses it is open
(decision 1 above). `ranGen`'s hypotheses are satisfiable only with a free ledger (TB-S10, TB-S11).

### 11. Routing conservativity

As v1: TB-S4, guards H1–H2, mutant M24.

### 12. Negative controls are non-vacuous (v2 additions)

| control | near an honest certificate |
|---|---|
| V7 (witness `0`) | V8's certificate with the witness replaced |
| V7 (irregular witness) | an honest `genL` certificate with a duplicate witness |
| V2′ `[log 2, log 3, log 6]` | CE1b's free ledger with one entry changed |

### 13, 14. As v1

The statement check `Test/Adr55Statements.lean` (now TB-S0a–TB-S11) is added at build.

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

- **Through the Lean draft itself** (checklist item 9: `buildC (cfFQ k)` re-checked by `repOfC`,
  compiled): **1,551 built and checked, none refused, 378 timeouts**. 1,321 have a descent (`abs`)
  and 230 are generic. 1,113 are absorbed with a constant reaching the top: the prototype's 1,115
  less 2 timeouts. The prototype's 44 `e^q` absorptions are **not** reproduced (`shiftsOf` absorbs
  log constants only), so 43 of them are generic.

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

## Pre-sign-off checklist (CLAUDE.md), v1 (superseded by v2's where they differ)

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

Spec `~/scratch/adr55/mutants.json` (copy: `0055-draft/mutants.json`): the draft, the tests, no
proved helpers, 26 mutants (M21 dropped: `StepK.log`'s proof field enforces that check), none
argued equivalent.

```
cd ~/scratch/wt-adr53 && systemd-run --user --scope -q -p MemoryMax=16G -p MemorySwapMax=0 \
  -p OOMPolicy=continue -- nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr55/mutants.json \
  --root ~/scratch/wt-adr53 --timeout 3000 --memory-max 12288 --strict-listings
memory cap (rule 13): 12288 MB per compile
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (554.4 s, peak 5075 MB)
M1 genL ignores the shift: 4 #guard failures, 0 other errors -> caught
M2 genE drops the ledger check: 1 #guard failures, 0 other errors -> caught
M3 genE value without the ledger factor: 3 #guard failures, 0 other errors -> caught
M4 rwE constant without the shifts: 1 #guard failures, 0 other errors -> caught
M5 rwL constant without the shifts: 2 #guard failures, 0 other errors -> caught
M6 rwL accepts N = 0: 1 #guard failures, 0 other errors -> caught
M7 descent: the top value unchecked: 1 #guard failures, 0 other errors -> caught
M8 descent: the tower unchecked: 1 #guard failures, 0 other errors -> caught
M9 descent: regularity over K0 unchecked: 1 #guard failures, 0 other errors -> caught
M10 ledger: index unchecked: 1 #guard failures, 0 other errors -> caught
M11 ledger: c = 0 accepted: 1 #guard failures, 0 other errors -> caught
M12 ledger: b = 0 accepted: 1 #guard failures, 0 other errors -> caught
M13 ledger: length unchecked: 1 #guard failures, 0 other errors -> caught
M14 builder never refuses rootOverLog: 3 #guard failures, 0 other errors -> caught
M15 builder: no pass 2: 3 #guard failures, 0 other errors -> caught
M16 shifts: no exp-generator candidate: 3 #guard failures, 0 other errors -> caught
M17 builder: genE never drops the symbols: 1 #guard failures, 0 other errors -> caught
M18 builder: one symbol fewer (exp entries): 1 #guard failures, 0 other errors -> caught
M19 builder: one symbol fewer (log entries): 1 #guard failures, 0 other errors -> caught
M20 checker inverts zero: 1 #guard failures, 0 other errors -> caught
M22 checker: log 0 as a rewrite: 1 #guard failures, 0 other errors -> caught
M23 checker: negative powers of zero: 1 #guard failures, 0 other errors -> caught
M24 run: ADR 0044's answers not tried first: 2 #guard failures, 0 other errors -> caught
M25 run: S2's run on an exp tower: 1 #guard failures, 0 other errors -> caught
M26 ledger exponent with the wrong sign: 12 #guard failures, 0 other errors -> caught
M27 checker: a subterm left unvisited: 1 #guard failures, 0 other errors -> caught
summary: 26 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

The first run (same command, before the fixes below) exited 1 with 3 unexplained survivors:

- **M16**: its mutation text had an unbalanced parenthesis (31 compile errors, 0 `#guard`
  failures). Fixed in the spec; now caught by 3 guards.
- **M17** (`genE` never drops the symbols) survived. After `towEq` began comparing derivations,
  the dropped constant no longer decides the descent: it fixes which constant factor the exp
  generator's value carries (generator `eˣ` with value `2t`, against generator `e^{x+σ₀}` with
  value `t`). New guard **G17** (`exp(x + log 2)`: the certificate's `genE` drops `σ₀`).
- **M18** (one symbol fewer for exp entries) survived: no test used three exp constants. New guard
  **G18** (`e + eⁿ + e^{n²}`, independent over ℤ: `gen n=0 L=3`).


### 9. Corpus reach through the Lean entry points

Command (no lock, nice 19, correctness mode: times are not measurements), on the 1,929 parametric
entries `buildS` fails on, 180 s per entry, 10 in parallel. `speccorpus tbdraft` imports a copy of the
draft (`Risch/TBDraft.lean` in the scratch worktree `wt-tb`), runs `buildC (cfFQ k)` and re-checks
the result with `repOfC`:

```
cd ~/scratch/tb-scope/rt && rm -f p_tbdraft.jsonl && systemd-run --user --scope -q -p MemoryMax=24G \
  -p MemorySwapMax=0 -p OOMPolicy=continue nice -n 19 python3 p2.py 180 10 tbdraft > p3.out 2>&1
[('abs', 1321), ('timeout', 378), ('gen', 230)]
exit 0
```

Against the prototype (v2, `p_paramproto.jsonl`), per entry (`python3 ~/scratch/adr55/reach_cmp.py`;
prototype outcome first, then the draft's):

```
draft [('abs exp', 1321), ('timeout', 378), ('gen exp', 230)]
ledger sizes [(1, 1186), (2, 200), (0, 151), (3, 14)]
1320 ('built-abs', 'abs exp')
357 ('timeout', 'timeout')
164 ('built', 'gen exp')
43 ('built-abs', 'gen exp')
23 ('timeout', 'gen exp')
20 ('built-abs', 'timeout')
1 ('built', 'timeout')
1 ('built', 'abs exp')
```

- **1,551 built and checked (80%), none refused, 378 timeouts.** Every built entry has an exp step
  (the `xⁿ` front end), so every one goes to `toS2b` in `integrateC` today. `abs` (a descent
  passes) is 1,321, `gen` 230.
- By the prototype's classes (`absorbed` with `run1_depends`: a constant reaches the top before
  absorption): of its 1,115 absorbed entries without `e^q`, the draft gives `abs` for 1,113 (2 time
  out). Of its 44 absorbed entries **with** `e^q`, the draft absorbs none: 43 are `gen` (1 times
  out). `shiftsOf` absorbs log constants only. So the draft's absorbed count is **1,113**, not
  1,159. The prototype's entries with no constant at the top give `abs` (207) or time out (17). Its
  non-absorbed entries give `gen` (164) apart from 1 `abs` and 1 timeout. 23 prototype timeouts
  are built (`gen`).
- Ledger sizes (built): 0: 151, 1: 1,186, 2: 200, 3: 14. Three symbols suffice on the corpus.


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

## B5 spike: completeness (2026-11-23, the lead's request; scratch)

A paper proof of TB-S8 with its Lean dependencies, written while the runs finished:
`0055-draft/b5-spike.md` (copy of `~/scratch/adr55-spike/SPIKE.md`). **Stop trigger 5 applies, and
more: TB-S8 and three clauses of TB-S6 are false as drafted.** Counterexamples checked in Lean
(`#eval` on the draft, `~/scratch/adr55-spike/SpikeA.lean`):

- CE1 `e + e⁷ + e⁹ + e¹¹`: `tooMany`, but a one-symbol certificate passes `repOfC`;
- CE1b `log 2 + log 3 + log 6 + log 5`: `tooMany`, but a three-symbol certificate passes;
- CE2 `exp(½ log x²)` and CE3 `eˣ + exp(x/2 + ½ log(x²eˣ))`: `rootOverLog` on inputs in
  `InTransClass`.

Beyond the bounded searches, the drafted statement is not provable as stated. The exchange
argument compares symbols that mean different constants (no field map relates them), and the
transfer from the formal builder to the analytic class needs the symbols' actual values to be
algebraically independent (Schanuel-type) unless no symbol reaches the tower's derivation (SF).
The spike proposes, for the lead's decision, a restatement with a paper proof:

- unbounded symbols (`tooMany` disappears);
- log arguments split into a squarefree coprime base (a certificate annotation);
- restarts refused as `outOfClass`;
- the class hypothesis with SF or an explicit independence hypothesis.

It also gives a re-estimate of B5 at 2,600–5,100 raw lines (the draft's 1,500–3,000 was for a
false statement).

## Appendix A: the Lean draft v1 (`~/scratch/adr55/Draft.lean`, verbatim; copy `0055-draft/Draft.lean`)

```lean
import Risch.ParamFront.SoundFQ
import Risch.FF.Span
import Risch.Analytic.Germ
import Risch.Analytic.Complex

/-!
# ADR 0055 (draft v1): the complete Lean tower builder, definitions and statements

**Draft, not signed off.** The lead's decisions on v0.1 (2026-11-22): D1 (a) a new certificate
`RepCertC` beside ADR 0018's `RepCertK` (`repOfK`, `repOfS` and their statements untouched);
D2 (a) formal constant symbols that must cancel in the top value, with a specialization theorem
for both answers (the δ-test is a measurement only); D3 (a) one ADR, completeness under its own stop
trigger; D4 `rootOverLog` refused with a proved meaning; `FQ (k + 3)`.

- TB-D1 `FQL.liftFn`, `Frac.mapF`, `LvlK.mapF`, `TowerK.mapF`: the inclusion `FQ k → FQ (k + j)`
  and its extension to the levels and towers (computable coefficient maps; their ring-hom
  properties are TB-S0a, TB-S0b).
- TB-D2 `LedgerE`, `Ledger.a`, `Ledger.b`, `Ledger.comb`: the constant symbols' ledger. A symbol
  `σᵢ` (an element of `K'`, `FQ.fvar (k+3) (k+1+i)` for `FQ`) stands for a constant of the
  structure; an entry records one fact `E(a) = b` about it: `logK i c b` (`E(c·σᵢ) = b`: `σᵢ` is
  `Lg b / c`) or `expK i a` (`σᵢ = E(a)`).
- TB-D3 `AnnC`, `RepCertC`, `DescentC`: the certificate (witnesses only, rule 9c): per position an
  annotation; the ledger; optionally a descent (the tower and the top value over the small field).
- TB-D4 `visitC`, `walkC`, `repOfC`: the checker. Every value, the tower and every identity are
  computed from `e` and the witnesses; identities are decided in `LvlK K' n`.
- TB-D5 `buildC`, `RefuseC`: the builder (untrusted where it searches, but its refusals carry
  meanings) and its typed refusals.
- TB-D6 `integrateC`, `ResultC`, `ResultC.Holds`: the run on log towers (S2b takes the exp towers)
  and what an answer means.
- TB-D7 `QDiv`, `Ledger.Consistent`, `Ledger.Defined`, `SpecDefined`: the meaning's hypotheses.
- TB-D8 `ChainTrans`, `InTransClass`, `ValidC`, `NeedsMore`, `RefuseC.Meaning`, `CompleteOnC`: the
  class, stated without the builder, and the interface (ADR 0052 decision 5).
-/

namespace Risch.TB

open Risch Risch.S2 Risch.PF Risch.Run Risch.FF Risch.M2I
open Risch.Build (ExpLog)
open scoped Differential

universe u

/-! ## TB-D1: lifts -/

namespace FQL

variable {k : ℕ}

/-- The same sparse polynomial, read with more variables. -/
def liftP (j : ℕ) (a : PolyK k) : PolyK (k + j) := ⟨a.val, a.wf, SP.varsBelow_mono (by omega) a.bd⟩

def liftPair (j : ℕ) (x : FQpair k) : FQpair (k + j) := ⟨liftP j x.n, liftP j x.d, x.hd⟩

/-- Cross-multiplication is decided on the sparse polynomials alone (`relB`), so it is the same
before and after the lift. -/
theorem liftPair_resp (j : ℕ) (x y : FQpair k) (h : (FQpair.setoid k).r x y) :
    (FQpair.setoid (k + j)).r (liftPair j x) (liftPair j y) :=
  (FQpair.relB_iff _ _).mp ((FQpair.relB_iff x y).mpr h)

/-- **TB-D1.** The inclusion `FQ k → FQ (k + j)` (the parameters keep their indices). -/
def liftFn (j : ℕ) : FQ k → FQ (k + j) := Quotient.map (liftPair j) (liftPair_resp j)

/-- **TB-S0a (statement).** The lift is a ring hom. Plan: `toFrac (liftFn j x)` is `x`'s
fraction renamed along `Fin.castLE` (`rename_denK`), a ring hom on `FractionRing`; `toFrac` is
injective (`toFrac_injective`). -/
theorem liftFn_hom (j : ℕ) :
    liftFn (k := k) j 1 = 1 ∧ (∀ x y, liftFn (k := k) j (x * y) = liftFn j x * liftFn j y) ∧
      liftFn (k := k) j 0 = 0 ∧ (∀ x y, liftFn (k := k) j (x + y) = liftFn j x + liftFn j y) := by
  sorry

end FQL

section Map

variable {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
  [CharZero K']

open CompPoly CPolynomial in
/-- Coefficient map of a computable polynomial along a function (`Σ φ(cᵢ)·Xⁱ`). -/
def polyMapF {A B : Type} [Field A] [DecidableEq A] [Field B] [DecidableEq B] (φ : A → B)
    (p : CPolynomial A) : CPolynomial B :=
  (List.range (p.natDegree + 1)).foldr (fun i acc => CPolynomial.C (φ (p.coeff i)) * CPolynomial.X ^ i + acc) 0

/-- **TB-D1.** Coefficient map of reduced fractions (numerator over denominator, in `Frac K'`). -/
def Frac.mapF (φ : K → K') (f : Frac K) : Frac K' :=
  Frac.ofP (polyMapF φ f.1.num) / Frac.ofP (polyMapF φ f.1.den)

/-- **TB-D1.** The coefficient map through the levels. -/
def LvlK.mapF (φ : K → K') : (n : ℕ) → LvlK K n → LvlK K' n
  | 0 => Frac.mapF φ
  | n + 1 => Frac.mapF (LvlK.mapF φ n)

/-- **TB-S0b (statement).** Along a ring hom, `LvlK.mapF` is a ring hom commuting with `up`, `x`,
`t` and the constants (plan: `toRF (Frac.mapF φ f) = RatFunc.map φ (toRF f)` via
`toPoly_mapRingHom` and `polyMapF = mapRingHom`; `toRF` is injective; induction on `n`). -/
theorem LvlK.mapF_hom (φ : K →+* K') (n : ℕ) :
    ∃ ψ : LvlK K n →+* LvlK K' n, ⇑ψ = LvlK.mapF φ n ∧ ψ (LvlK.x n) = LvlK.x n ∧
      ∀ c, ψ (LvlK.cst n c) = LvlK.cst n (φ c) := by
  sorry

/-- **TB-D1.** The coefficient map of a tower (a step `log u` whose image is `0` cannot occur
along a ring hom, TB-S0b; it is mapped to `exp 0`, which `towEq` then rejects). -/
def TowerK.mapF (φ : K → K') : {n : ℕ} → TowerK K n → TowerK K' n
  | 0, .base => .base
  | _, .snoc T (.log u _) =>
    let u' := LvlK.mapF φ _ u
    if h : u' = 0 then .snoc (TowerK.mapF φ T) (.exp 0)
    else .snoc (TowerK.mapF φ T) (.log u' h)
  | _, .snoc T (.exp b) => .snoc (TowerK.mapF φ T) (.exp (LvlK.mapF φ _ b))

/-- The steps' kinds (`true` for exp). -/
def stepKinds : {n : ℕ} → TowerK K' n → List Bool
  | 0, .base => []
  | _, .snoc T (.log _ _) => stepKinds T ++ [false]
  | _, .snoc T (.exp _) => stepKinds T ++ [true]

/-- **TB-D4. The descent's tower test:** the same kinds of steps and the same `wⱼ` (`u′/u` for a
log step, `b′` for an exp step), i.e. the same derivation on the levels. The steps' data
themselves may differ by constants (an exp step `exp(r·t − r·σ/n)` descends to `exp(r·t)`): a
generator is realized up to a constant anyway (TB-S2). -/
def towEq {n : ℕ} (T₀ T : TowerK K' n) : Bool :=
  stepKinds T₀ == stepKinds T && List.ofFn T₀.w == List.ofFn T.w

end Map

/-! ## TB-D2: the ledger of constant symbols -/

/-- **TB-D2.** One fact about a symbol `σᵢ` (`i < J`, the symbols supplied with the run). -/
inductive LedgerE (K : Type) where
  /-- `E(c·σᵢ) = b`, `c ≠ 0`, `b ≠ 0`: `σᵢ` stands for `Lg b / c`. -/
  | logK (i : ℕ) (c b : K)
  /-- `σᵢ = E(a)`: `σᵢ` stands for the new constant `e^a`. -/
  | expK (i : ℕ) (a : K)
  deriving DecidableEq

section Ledger

variable {K : Type} [Field K] [DecidableEq K]

/-- The exponent side `a` of an entry (`c·σᵢ` or `a`). -/
def LedgerE.a (σ : List K) : LedgerE K → K
  | .logK i c _ => c * σ.getD i 0
  | .expK _ a => a

/-- The value side `b` of an entry (`b` or `σᵢ`). -/
def LedgerE.b (σ : List K) : LedgerE K → K
  | .logK _ _ b => b
  | .expK i _ => σ.getD i 0

/-- `Σ mᵢ aᵢ` and `Π bᵢ^{mᵢ}`: an integer combination of the ledger and its exponential. -/
def combA (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => (em.2 : K) * em.1.a σ + acc) 0

def combB (σ : List K) (L : List (LedgerE K)) (m : List ℤ) : K :=
  (L.zip m).foldr (fun em acc => em.1.b σ ^ em.2 * acc) 1

/-- Well-formed ledger: each symbol has exactly one entry, in order (entry `i` is about `σᵢ`),
`c ≠ 0`, `b ≠ 0`, and at most `J` entries. So every reading of the symbols that the meaning uses is
determined by the entries (TB-S7). -/
def ledgerOK (J : ℕ) (L : List (LedgerE K)) : Bool :=
  L.length ≤ J &&
    (L.zipIdx).all fun ⟨e, i⟩ => match e with
      | .logK j c b => j == i && c != 0 && b != 0
      | .expK j _ => j == i

end Ledger

/-! ## TB-D3: the certificate -/

/-- **TB-D3.** Per position. The witnesses are integers, rationals' numerators and constants of
`K'`; none is problem data (rule 9c): each is checked against values the checker computes. -/
inductive AnnC (K : Type) where
  | plain
  /-- A new log step `log v` (`v` the child's value, computed); the node's value is `t − h`
  (`h` a constant: the generator stands for the log shifted by `h`). -/
  | genL (h : K)
  /-- A new exp step `exp((v − q + Σ cⱼθⱼ)/d)`; the node's value is `tᵈ·Πρⱼ^{−cⱼ}·Πbᵢ^{mᵢ}`.
  Checked: `d ≥ 1`, `q − Σ cⱼhⱼ = Σ mᵢaᵢ` (the constant it drops is a ledger combination). -/
  | genE (d : ℕ) (c : List ℤ) (q : K) (m : List ℤ)
  /-- (Ledger vectors `m` may be shorter than the ledger: missing entries are `0`.)
  An exp rewrite: `v = Σ kⱼθⱼ + q` (`q` computed), `q + Σ kⱼhⱼ = Σ mᵢaᵢ`; value
  `Πρⱼ^{kⱼ}·Πbᵢ^{mᵢ}`. -/
  | rwE (k : List ℤ) (m : List ℤ)
  /-- A log rewrite: `vᴺ = (Πbᵢ^{mᵢ})·Πρⱼ^{kⱼ}`, `N ≥ 1`; value
  `Σ (kⱼ/N)θⱼ + (Σ mᵢaᵢ − Σ kⱼhⱼ)/N`. -/
  | rwL (N : ℕ) (k : List ℤ) (m : List ℤ)
  deriving DecidableEq

/-- **TB-D3.** The descent witness: the tower and the top value over the small field `K₀`; the
checker compares their lifts with what it computed. -/
structure DescentC (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  n : ℕ
  T₀ : TowerK K₀ n
  top₀ : LvlK K₀ n

/-- **TB-D3.** The certificate over `K'` (symbols `σ`, supplied with the run), with an optional
descent to `K₀`. -/
structure RepCertC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] where
  visit : List (ℕ × AnnC K)
  ledger : List (LedgerE K)
  descent : Option (DescentC K₀)

/-! ## TB-D4: the checker -/

section Checker

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- The checker's state: ADR 0018's (tower, values) and each generator's shift `hⱼ` (`0` for exp
steps). -/
structure StC (K : Type) [Field K] [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  val : List (ℕ × LvlK K n)
  sh : List K

def StC.init : StC K := ⟨0, .base, [], []⟩

def StC.get (s : StC K) (p : ℕ) : Option (LvlK K s.n) := (s.val.find? (·.1 = p)).map (·.2)

def StC.getE (s : StC K) (p : ℕ) : Except String (LvlK K s.n) :=
  match s.get p with
  | some v => .ok v
  | none => .error s!"position {p} used before it is visited"

def StC.set (s : StC K) (p : ℕ) (v : LvlK K s.n) : StC K := ⟨s.n, s.T, s.val ++ [(p, v)], s.sh⟩

/-- Push a step; the position's value is `f t` at the new level. -/
def StC.push (s : StC K) (st : StepK K s.n) (p : ℕ) (h : K)
    (f : LvlK K (s.n + 1) → LvlK K (s.n + 1)) : StC K :=
  ⟨s.n + 1, s.T.snoc st, (s.val.map fun pv => (pv.1, LvlK.up pv.2)) ++ [(p, f (LvlK.t s.n))],
    s.sh ++ [h]⟩

/-- `Σ kⱼ hⱼ` over the generators. -/
def StC.shK (s : StC K) (k : List ℤ) : K :=
  (k.zip s.sh).foldr (fun kh acc => (kh.1 : K) * kh.2 + acc) 0

/-- **TB-D4. One visit.** `σ` the symbols, `L` the ledger. -/
def visitC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (s : StC K) (p : ℕ)
    (a : AnnC K) : Except String (StC K) := do
  if (s.get p).isSome then throw s!"position {p} visited twice"
  let some node := sub[p]? | throw s!"position {p} out of range"
  let ch (c : ExprK K) := s.getE (posOf sub c)
  let lenOK (k : List ℤ) (m : List ℤ) : Bool := k.length == s.n && decide (m.length ≤ L.length)
  match node, a with
  | .x, .plain => pure (s.set p (LvlK.x s.n))
  | .cst c, .plain => pure (s.set p (LvlK.cst s.n c))
  | .add b c, .plain => do pure (s.set p ((← ch b) + (← ch c)))
  | .mul b c, .plain => do pure (s.set p ((← ch b) * (← ch c)))
  | .neg b, .plain => do pure (s.set p (- (← ch b)))
  | .inv b, .plain => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: inverse of 0"
      pure (s.set p v⁻¹)
  | .zpow b z, .plain => do
      let v ← ch b
      if z < 0 ∧ v = 0 then throw s!"position {p}: negative power of 0"
      pure (s.set p (v ^ z))
  | .log b, .genL h => do
      let v ← ch b
      if hv : v = 0 then throw s!"position {p}: log 0"
      else pure (s.push (.log v hv) p h (fun t => t - LvlK.cst (s.n + 1) h))
  | .exp b, .genE d c q m => do
      let v ← ch b
      if d = 0 then throw s!"position {p}: scale 0"
      if !lenOK c m then throw s!"position {p}: witness length"
      if q - s.shK c ≠ combA σ L m then throw s!"position {p}: dropped constant not in the ledger"
      let arg := (v - LvlK.cst s.n q + combZ (vecOf c s.n) s.T.theta) / ((d : ℕ) : LvlK K s.n)
      let corr := radProdK (fun j => - vecOf c s.n j) s.T.rad * LvlK.cst s.n (combB σ L m)
      pure (s.push (.exp arg) p 0 (fun t => t ^ d * LvlK.up corr))
  | .exp b, .rwE k m => do
      let v ← ch b
      if !lenOK k m then throw s!"position {p}: witness length"
      let some q := constOfK (v - combZ (vecOf k s.n) s.T.theta)
        | throw s!"position {p}: exp identity fails"
      if q + s.shK k ≠ combA σ L m then throw s!"position {p}: exp constant not in the ledger"
      pure (s.set p (radProdK (vecOf k s.n) s.T.rad * LvlK.cst s.n (combB σ L m)))
  | .log b, .rwL N k m => do
      let v ← ch b
      if v = 0 then throw s!"position {p}: log 0"
      if N = 0 then throw s!"position {p}: N = 0"
      if !lenOK k m then throw s!"position {p}: witness length"
      if v ^ N ≠ LvlK.cst s.n (combB σ L m) * radProdK (vecOf k s.n) s.T.rad then
        throw s!"position {p}: log identity fails"
      let lam : K := (combA σ L m - s.shK k) / (N : K)
      pure (s.set p (combQK (fun j => (vecOf k s.n j : ℚ) / N) s.T.theta + LvlK.cst s.n lam))
  | _, _ => throw s!"position {p}: the witness does not fit the node"

/-- **TB-D4.** Run the visits in order. -/
def walkC (σ : List K) (L : List (LedgerE K)) (sub : List (ExprK K)) (vs : List (ℕ × AnnC K)) :
    Except String (StC K) :=
  vs.foldlM (fun s pa => visitC σ L sub s pa.1 pa.2) StC.init

/-- **TB-D4.** The checked output: the tower and values over `K'`, the ledger, and, when the
certificate's descent passes, the tower and top value over `K₀` (the symbols cancelled). -/
structure RepOutC (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K]
    [DecidableEq K] [CharZero K] where
  n : ℕ
  T : TowerK K n
  vals : List (ℕ × LvlK K n)
  sh : List K
  top : LvlK K n
  ledger : List (LedgerE K)
  descent : Option (TowerK K₀ n × LvlK K₀ n)

/-- **TB-D4. The checker.** `ι : K₀ →+* K'` the inclusion (`FQL.liftFn 3` for `FQ`), `J` the
number of symbols, `σ` the symbols. The descent is checked (lifts equal, step by step, and the top
value), and the tower over `K₀` must be regular (`regularS`); without a descent, the tower over
`K'` must be regular. -/
def repOfC (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K) :
    Except String (RepOutC K₀ K) := do
  if σ.length ≠ J then throw "symbols"
  if !ledgerOK J c.ledger then throw "the ledger is not well formed"
  let sub := e.subterms
  let s ← walkC σ c.ledger sub c.visit
  if s.val.length ≠ sub.length then throw "not every subterm is visited"
  let v ← s.getE (sub.length - 1)
  match c.descent with
  | none =>
    if !regularS s.T then throw "the tower is not regular"
    pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, none⟩
  | some d =>
    if h : d.n = s.n then
      let T₀' : TowerK K₀ s.n := h ▸ d.T₀
      let top₀ : LvlK K₀ s.n := h ▸ d.top₀
      if !towEq (TowerK.mapF ι T₀') s.T then throw "descent: the tower does not match"
      if LvlK.mapF ι s.n top₀ ≠ v then throw "descent: the top value does not match"
      if !regularS T₀' then throw "the tower is not regular"
      pure ⟨s.n, s.T, s.val, s.sh, v, c.ledger, some (T₀', top₀)⟩
    else throw "descent: level"

end Checker


/-! ## TB-D5: the builder -/

section MapE
variable {K₀ K : Type} [Field K₀] [Field K]
/-- The integrand over `K'`. -/
def _root_.Risch.M2I.ExprK.mapC (φ : K₀ → K) : ExprK K₀ → ExprK K
  | .x => .x
  | .cst c => .cst (φ c)
  | .add a b => .add (a.mapC φ) (b.mapC φ)
  | .mul a b => .mul (a.mapC φ) (b.mapC φ)
  | .neg a => .neg (a.mapC φ)
  | .inv a => .inv (a.mapC φ)
  | .zpow a z => .zpow (a.mapC φ) z
  | .exp a => .exp (a.mapC φ)
  | .log a => .log (a.mapC φ)

end MapE


/-- **TB-D5.** Typed refusals. -/
inductive RefuseC where
  /-- An inverse of `0`, a negative power of `0` or a `log 0`, in the tower. -/
  | undefined
  /-- An exp whose argument's derivative is a rational combination with a fractional coefficient on
  a log step that no rescaled or rebased exp generator absorbs: an `N`-th root of a log step's
  argument (ADR 0018's `rootOverLog`). -/
  | rootOverLog
  /-- More than `J` new constants. -/
  | tooMany
  /-- The builder's own failure (the completeness statement says it does not happen). -/
  | internal (why : String)
  deriving DecidableEq

section Builder

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D5.** The builder's configuration: the inclusion, the number of symbols, the symbols. -/
structure BCfg (K₀ K : Type) [Field K₀] [Field K] where
  ι : K₀ → K
  J : ℕ
  σ : List K

/-- One pass's choices: exp generators' scale and rebase (by position), log generators' shifts. -/
structure BRun (K : Type) where
  scale : List (ℕ × ℕ) := []
  lc : List (ℕ × List (ℕ × ℤ)) := []
  shift : List (ℕ × K) := []

/-- The mirror over `K₀`: the checker's walk with the same annotations, the symbols read as `0`
(untrusted: it only proposes the descent, which `repOfC` checks by lifting). -/
abbrev Mirror (K₀ : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] :=
  StC K₀ × List (ℕ × AnnC K₀) × List (LedgerE K₀)

/-- The builder's state. -/
structure BSt (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  s : StC K
  anns : List (ℕ × AnnC K)
  L : List (LedgerE K)
  isExp : List Bool
  gpos : List ℕ
  /-- Log-constant events `(position, relation, N, ledger entry)` (for the shifts). -/
  ev : List (ℕ × List ℚ × ℕ × ℕ)
  m0 : Option (Mirror K₀)

inductive BR (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K]
    [CharZero K] where
  | go (b : BSt K₀ K)
  | fail (why : RefuseC)
  | rescale (upd : List (ℕ × ℕ × List (ℕ × ℤ)))

def lookD {α : Type} (l : List (ℕ × α)) (p : ℕ) (d : α) : α :=
  ((l.find? (·.1 = p)).map (·.2)).getD d

/-- Integer combinations of the ledger (untrusted search: one entry, `|m| ≤ 6`). -/
def solveA (σ : List K) (L : List (LedgerE K)) (Q : K) : Option (List ℤ) :=
  if Q = 0 then some (L.map fun _ => 0) else
  (List.range L.length).findSome? fun i =>
    ([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] : List ℤ).findSome? fun z =>
      let m := (List.range L.length).map fun j => if j = i then z else 0
      if combA σ L m = Q then some m else none

def solveB (σ : List K) (L : List (LedgerE K)) (κ : K) : Option (List ℤ) :=
  if κ = 1 then some (L.map fun _ => 0) else
  (List.range L.length).findSome? fun i =>
    ([1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6] : List ℤ).findSome? fun z =>
      let m := (List.range L.length).map fun j => if j = i then z else 0
      if combB σ L m = κ then some m else none

def unitV (n i : ℕ) (z : ℤ) : List ℤ := (List.range n).map fun j => if j = i then z else 0

/-- The mirror's value at a position, read at the main walk's level (or nothing). -/
def BSt.get0 (b : BSt K₀ K) (q : ℕ) : Option (LvlK K₀ b.s.n) :=
  b.m0.bind fun m => if h : m.1.n = b.s.n then (m.1.get q).map (h ▸ ·) else none

/-- Apply the checker's own step with the builder's annotation, and the mirror's. -/
def BSt.apply (cf : BCfg K₀ K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀)) (b : BSt K₀ K)
    (p : ℕ) (a : AnnC K) (L : List (LedgerE K)) (a0 : Option (AnnC K₀ × List (LedgerE K₀)))
    (gen : Option Bool) (ev : List (ℕ × List ℚ × ℕ × ℕ)) : BR K₀ K :=
  match visitC cf.σ L sub b.s p a with
  | .ok s' =>
    let m0' : Option (Mirror K₀) := do
      let (s0, an0, _) ← b.m0
      let (a0, L0) ← a0
      match visitC (List.replicate cf.J 0) L0 sub0 s0 p a0 with
      | .ok s0' => some (s0', an0 ++ [(p, a0)], L0)
      | .error _ => none
    .go ⟨s', b.anns ++ [(p, a)], L, b.isExp ++ (gen.map ([·])).getD [],
      b.gpos ++ (gen.map fun _ => [p]).getD [], ev, m0'⟩
  | .error m => .fail (.internal m)

/-- **TB-D5. One step of the builder.** -/
def bstep (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (b : BSt K₀ K) (p : ℕ) : BR K₀ K :=
  let s := b.s
  let ch (c : ExprK K) := s.get (posOf sub c)
  let ch0 (c : ExprK K) := b.get0 (posOf sub c)
  let L := b.L
  let L0 : Option (List (LedgerE K₀)) := b.m0.map (·.2.2)
  let same (a0 : AnnC K₀) : Option (AnnC K₀ × List (LedgerE K₀)) := L0.map (a0, ·)
  match sub[p]? with
  | none => .fail (.internal "range")
  | some node =>
  match node with
  | .inv c => match ch c with
    | some v => if v = 0 then .fail .undefined
      else b.apply cf sub sub0 p .plain L (same .plain) none b.ev
    | none => .fail (.internal "child")
  | .zpow c z => match ch c with
    | some v => if z < 0 ∧ v = 0 then .fail .undefined
      else b.apply cf sub sub0 p .plain L (same .plain) none b.ev
    | none => .fail (.internal "child")
  | .exp c => match ch c with
    | none => .fail (.internal "child")
    | some v =>
      match spanQS s.T.w (s.T.D v) with
      | none =>
        let d := lookD rn.scale p 1
        let cs := lookD rn.lc p []
        let cv : List ℤ := (List.range s.n).map fun j =>
          if b.isExp.getD j false then 0 else lookD cs (b.gpos.getD j 0) 0
        -- the symbols' part of `v`: its difference from the mirror's value, when constant
        let q : K := ((ch0 c).bind fun v0 => constOfK (v - LvlK.mapF cf.ι s.n v0)).getD 0
        let try1 := (solveA cf.σ L (q - s.shK cv)).map fun m => AnnC.genE d cv q m
        let try2 := (solveA cf.σ L (0 - s.shK cv)).map fun m => AnnC.genE d cv 0 m
        match try1 <|> try2 with
        | some a =>
          let a0 : AnnC K₀ := match a with
            | .genE d cv _ m => .genE d cv 0 m
            | _ => .plain
          b.apply cf sub sub0 p a L (same a0) (some true) b.ev
        | none => .fail (.internal "genE: ledger")
      | some r =>
        let bad := (List.finRange s.n).filter fun j => (r j).den ≠ 1
        let badL := bad.filter fun j => !(b.isExp.getD j.1 false)
        let badE := bad.filter fun j => b.isExp.getD j.1 false
        if badL ≠ [] then
          let tryE (e : Fin s.n) : Option (ℕ × ℕ × List (ℕ × ℤ)) :=
            let q := (r e).den
            let pe := (r e).num
            (badL.foldr (fun l acc => acc.bind fun cl =>
              ((List.range q).find? fun (c : ℕ) => ((r l - (pe : ℚ) / q * (c : ℚ)).den = 1)).map
                fun c => (b.gpos.getD l.1 0, (c : ℤ)) :: cl) (some [])).map
              fun cl => (b.gpos.getD e.1 0, q, cl)
          match badE.findSome? tryE with
          | some u => .rescale [u]
          | none => .fail .rootOverLog
        else if bad ≠ [] then .rescale (bad.map fun j => (b.gpos.getD j.1 0, (r j).den, []))
        else
          let k : List ℤ := (List.finRange s.n).map fun j => (r j).num
          match constOfK (v - combZ (vecOf k s.n) s.T.theta) with
          | none => .fail (.internal "exp: not a constant")
          | some q =>
            let Q := q + s.shK k
            match solveA cf.σ L Q with
            | some m => b.apply cf sub sub0 p (.rwE k m) L (same (.rwE k m)) none b.ev
            | none =>
              if L.length < cf.J then
                let i := L.length
                let L' := L ++ [.expK i Q]
                let m := unitV L'.length i 1
                -- the mirror's entry: its own constant `q₀`
                let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                  let L0 ← L0
                  let v0 ← ch0 c
                  let m0 ← b.m0
                  if h : m0.1.n = s.n then
                    let q0 ← constOfK (v0 - combZ (vecOf k s.n) (h ▸ m0.1.T.theta))
                    pure (.rwE k m, L0 ++ [.expK i q0])
                  else none
                b.apply cf sub sub0 p (.rwE k m) L' a0 none b.ev
              else .fail .tooMany
  | .log c => match ch c with
    | none => .fail (.internal "child")
    | some v =>
      if v = 0 then .fail .undefined else
      match spanQS s.T.w (s.T.D v / v) with
      | none =>
        b.apply cf sub sub0 p (.genL (lookD rn.shift p 0)) L (same (.genL 0)) (some false) b.ev
      | some r =>
        let N := denL r
        let k : List ℤ := (List.finRange s.n).map fun j => ((N : ℚ) * r j).num
        match constOfK (v ^ N / radProdK (vecOf k s.n) s.T.rad) with
        | none => .fail (.internal "log: not a constant")
        | some κ =>
          match solveB cf.σ L κ with
          | some m => b.apply cf sub sub0 p (.rwL N k m) L (same (.rwL N k m)) none b.ev
          | none =>
            if L.length < cf.J then
              let i := L.length
              let L' := L ++ [.logK i 1 κ]
              let m := unitV L'.length i 1
              let a0 : Option (AnnC K₀ × List (LedgerE K₀)) := do
                let L0 ← L0
                let v0 ← ch0 c
                let m0 ← b.m0
                if h : m0.1.n = s.n then
                  let κ0 ← constOfK (v0 ^ N / radProdK (vecOf k s.n) (h ▸ m0.1.T.rad))
                  pure (.rwL N k m, L0 ++ [.logK i 1 κ0])
                else none
              b.apply cf sub sub0 p (.rwL N k m) L' a0 none (b.ev ++ [(p, List.ofFn r, N, i)])
            else .fail .tooMany
  | _ => b.apply cf sub sub0 p .plain L (same .plain) none b.ev

/-- One pass over the positions (post-order), with a starting ledger and mirror ledger. -/
def bpass (cf : BCfg K₀ K) (rn : BRun K) (sub : List (ExprK K)) (sub0 : List (ExprK K₀))
    (L : List (LedgerE K)) (L0 : Option (List (LedgerE K₀))) : BR K₀ K :=
  let rec go : List ℕ → BSt K₀ K → BR K₀ K
    | [], b => .go b
    | p :: ps, b =>
      match bstep cf rn sub sub0 b p with
      | .go b' => go ps b'
      | r => r
  go (List.range sub.length) ⟨StC.init, [], L, [], [], [], L0.map fun L0 => (StC.init, [], L0)⟩

def mergeScale (old : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    (upd : List (ℕ × ℕ × List (ℕ × ℤ))) : List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) :=
  upd.foldl (fun (sc, lc) (p, d', c') =>
    let d := lookD sc p 1
    let c := lookD lc p []
    let keys := (c.map (·.1) ++ c'.map (·.1)).eraseDups
    let cNew := keys.map fun g => (g, lookD c g 0 + (d : ℤ) * lookD c' g 0)
    ((sc.filter (·.1 ≠ p)) ++ [(p, d * d')], (lc.filter (·.1 ≠ p)) ++ [(p, cNew)])) old

/-- The log generators' shifts that absorb pass 1's log constants (the prototype's choice: a log
generator in the relation, or a log generator whose `K`-multiple is an exp generator's argument). -/
def shiftsOf (cf : BCfg K₀ K) (b : BSt K₀ K) : List (ℕ × K) :=
  b.ev.foldl (fun acc (_, r, N, i) =>
    let c := cf.σ.getD i 0
    let ws := List.ofFn b.s.T.w
    let idx := (List.range r.length).filter fun j => r.getD j 0 ≠ 0
    let cand := idx.findSome? fun j =>
      if b.isExp.getD j false then none else
      let g := b.gpos.getD j 0
      if acc.any (·.1 = g) then none else some (g, c / ((N : K) * (r.getD j 0 : K)))
    let cand := cand <|> idx.findSome? fun j =>
      if !(b.isExp.getD j false) then none else
      (List.range j).findSome? fun l =>
        if b.isExp.getD l false then none else
        let g := b.gpos.getD l 0
        if acc.any (·.1 = g) then none else
        match ws[j]?, ws[l]? with
        | some wj, some wl =>
          if wl = 0 then none else
          match constOfK (wj / wl) with
          | some mm => if mm = 0 then none else
              some (g, c / ((N : K) * (r.getD j 0 : K) * mm))
          | none => none
        | _, _ => none
    match cand with
    | some gs => acc ++ [gs]
    | none => acc) []

/-- The certificate from a finished pass; the descent is the mirror's tower and top value. -/
def BSt.cert (cf : BCfg K₀ K) (sub : List (ExprK K)) (b : BSt K₀ K) : RepCertC K₀ K :=
  let dsc : Option (DescentC K₀) := do
    let (s0, _, _) ← b.m0
    let v0 ← s0.get (sub.length - 1)
    let v ← b.s.get (sub.length - 1)
    if h : s0.n = b.s.n then
      if towEq (TowerK.mapF cf.ι (h ▸ s0.T)) b.s.T && LvlK.mapF cf.ι b.s.n (h ▸ v0) == v then
        pure ⟨s0.n, s0.T, v0⟩
      else none
    else none
  ⟨b.anns, b.L, dsc⟩

/-- **TB-D5. The builder.** Pass 1 with rescaling and rebasing restarts (at most 12); if it met
log constants, pass 2 with the shifts that absorb them (pass 1's ledgers kept); pass 2's
certificate when its mirror gives a descent, else pass 1's; the result is re-checked by `repOfC`
(a failure is `internal`, which TB-S8 says does not happen). -/
def buildC (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Except RefuseC (RepCertC K₀ K) :=
  let sub0 := e₀.subterms
  let sub := (e₀.mapC cf.ι).subterms
  let rec loopA : ℕ → List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)) →
      BR K₀ K × (List (ℕ × ℕ) × List (ℕ × List (ℕ × ℤ)))
    | 0, sc => (.fail (.internal "restarts"), sc)
    | fuel + 1, sc =>
      match bpass cf { scale := sc.1, lc := sc.2 } sub sub0 [] (some []) with
      | .rescale upd => loopA fuel (mergeScale sc upd)
      | r => (r, sc)
  let checked (c : RepCertC K₀ K) : Except RefuseC (RepCertC K₀ K) :=
    match repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c with
    | .ok _ => .ok c
    | .error m => .error (.internal s!"checker: {m}")
  match loopA 12 ([], []) with
  | (.fail w, _) => .error w
  | (.rescale _, _) => .error (.internal "rescale")
  | (.go b1, sc) =>
    let c1 := b1.cert cf sub
    if b1.ev = [] then checked c1 else
    match bpass cf { scale := sc.1, lc := sc.2, shift := shiftsOf cf b1 } sub sub0 b1.L
        (b1.m0.map (·.2.2)) with
    | .go b2 =>
      let c2 := b2.cert cf sub
      if c2.descent.isSome then checked c2 else checked c1
    | _ => checked c1

end Builder


/-! ## TB-D6: the run -/

section Run

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-D6.** The run's data: the inclusion, the builder's configuration. -/
structure RunC (K₀ K : Type) [Field K₀] [Field K] where
  cf : BCfg K₀ K

/-- **TB-D6.** The answer. -/
inductive ResultC (e₀ : ExprK K₀) (R : RunC K₀ K) where
  /-- ADR 0044's run answered (conservativity: tried first, unchanged). -/
  | viaP (r : ParamResult e₀)
  /-- The symbols cancelled: S2's run on the tower and top value over `K₀` (a log tower). -/
  | ranAbs (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
      (r : RischResultK T₀ top₀)
  /-- Not absorbed: S2's run over `K'`, the remaining symbols generic parameters (decision 1 (b)). -/
  | ranGen (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
      (hd : o.descent = none) (r : RischResultK o.T o.top)
  /-- A checked representation with an exp step: S2b's (ADR 0051). Claims nothing yet. -/
  | toS2b (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC R.cf.ι R.cf.J R.cf.σ (e₀.mapC R.cf.ι) c = .ok o)
  | refused (why : RefuseC)
  /-- The builder's certificate failed the checker (claims nothing). -/
  | unchecked (m : String)

/-- **TB-D6. The run.** ADR 0044's run first (`buildS`); on its refusal, the tower builder. -/
def integrateC (R : RunC K₀ K) (e₀ : ExprK K₀) : ResultC e₀ R :=
  match integrateP buildS e₀ with
  | .ran c o h hL r => .viaP (.ran c o h hL r)
  | .refused _ =>
    let e := e₀.mapC R.cf.ι
    match buildC R.cf e₀ with
    | .error w => .refused w
    | .ok c =>
      match h : repOfC R.cf.ι R.cf.J R.cf.σ e c with
      | .error m => .unchecked m
      | .ok o =>
        match hd : o.descent with
        | some (T₀, top₀) =>
          if logTowerB T₀ then .ranAbs c o h T₀ top₀ hd (rischK₀ PD checkTowerS T₀ top₀)
          else .toS2b c o h
        | none =>
          if logTowerB o.T then .ranGen c o h hd (rischK₀ PD checkTowerS o.T o.top)
          else .toS2b c o h

end Run


/-! ## TB-D7: what an answer means -/

section Meaning

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]
variable {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L]

/-- **TB-D7.** The structure's `A` contains the constants and is closed under division by positive
integers (true in ADR 0037/0040's germ models; a rescaled exp generator `exp(a/d)` needs it). -/
def QDiv (C : Type u) [Field C] [Algebra C L] (S : ExpLog L) : Prop :=
  (∀ c : C, algebraMap C L c ∈ S.A) ∧ ∀ a ∈ S.A, ∀ d : ℕ, 0 < d → a / (d : L) ∈ S.A

/-- **TB-D7.** A reading of `K'` agrees with the ledger: each entry's `E(a) = b` holds. -/
def LedgerConsistent (σ : List K) (Lg : List (LedgerE K)) (κ' : K →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, algebraMap C L (κ' (ent.a σ)) ∈ S.A ∧
    S.E (algebraMap C L (κ' (ent.a σ))) = algebraMap C L (κ' (ent.b σ))

/-- **TB-D7.** The ledger's data lie in `K₀` and, read by `κ`, each `log` entry's `b` lies in
`S.P` (its log is defined). -/
def LedgerDefined (ι : K₀ → K) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L) : Prop :=
  ∀ ent ∈ Lg, match ent with
    | .logK _ c b => ∃ c₀ b₀, ι c₀ = c ∧ ι b₀ = b ∧ κ c₀ ≠ 0 ∧ algebraMap C L (κ b₀) ∈ S.P
    | .expK _ a => ∃ a₀, ι a₀ = a

/-- **TB-D7.** `s` are the symbols' values the ledger determines: `sᵢ = Lg b / c` for a `log`
entry, `sᵢ = E a` for an `exp` entry; a symbol with no entry is `0`. -/
def LedgerValues (ι : K₀ → K) (J : ℕ) (Lg : List (LedgerE K)) (κ : K₀ →+* C) (S : ExpLog L)
    (s : List C) : Prop :=
  s.length = J ∧ ∀ i < J, match Lg[i]? with
    | some (.logK _ c b) => ∀ c₀ b₀, ι c₀ = c → ι b₀ = b →
        algebraMap C L (κ c₀) * algebraMap C L (s.getD i 0) = S.Lg (algebraMap C L (κ b₀))
    | some (.expK _ a) => ∀ a₀, ι a₀ = a → algebraMap C L (s.getD i 0) = S.E (algebraMap C L (κ a₀))
    | none => s.getD i 0 = 0

open CompPoly CPolynomial in
/-- Every coefficient in `K` of a level element (numerators and denominators, through the
levels). -/
def coeffsF : (n : ℕ) → LvlK K n → List K
  | 0, v => (List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff
  | n + 1, v => ((List.range (v.1.num.natDegree + 1)).map v.1.num.coeff ++
      (List.range (v.1.den.natDegree + 1)).map v.1.den.coeff).flatMap (coeffsF n)

/-- **TB-D7. Where the specialization is defined** (the lead's "or the statement says where"):
a subring `R` of `K'` with a ring hom to `C` that reads `K₀` by `κ` and the symbols as `s`, and
contains every coefficient of the walk's values, the shifts, and the ledger's data. Reduced
fractions have monic denominators, so only these coefficients' denominators can vanish. -/
def SpecDefined (ι : K₀ → K) (σ : List K) (o : RepOutC K₀ K) (κ : K₀ →+* C) (s : List C) : Prop :=
  ∃ (R : Subring K) (ψ : R →+* C),
    (∀ c₀, ∃ h : ι c₀ ∈ R, ψ ⟨_, h⟩ = κ c₀) ∧
    (∀ i < σ.length, ∃ h : σ.getD i 0 ∈ R, ψ ⟨_, h⟩ = s.getD i 0) ∧
    (∀ pv ∈ o.vals, ∀ c ∈ coeffsF o.n pv.2, c ∈ R) ∧ (∀ h ∈ o.sh, h ∈ R)

/-- **TB-D7.** The answer's claim. `κ` reads `K₀`; `κ'` reads `K'` (used by `ranGen` only). -/
def ResultC.Holds {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) (X : L) :
    ResultC e₀ R → Prop
  | .viaP r => r.Holds κ S X
  | .ranAbs _ _ _ T₀ _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK T₀
    | .unknown => True
  | .ranGen _ o _ _ r =>
    match r with
    | .integral _ _ => HasElementaryIntegral L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .notElementary => ¬ HasElementaryIntegralAnyConstants L (e₀.eval ((algebraMap C L).comp κ) S X)
    | .invalidTower _ => ¬ IsRegularTowerK o.T
    | .unknown => True
  | .toS2b .. | .refused _ | .unchecked _ => True

/-- **TB-D7. The hypotheses an answer needs, per kind** (the statement says where): `ranAbs`
needs the ledger's data defined, the symbols' values, and the specialization defined; `ranGen`
needs a reading `κ'` of `K'` extending `κ` and consistent with the ledger (the remaining symbols as
generic parameters: decision 1 (b)). -/
def ResultC.Hyp {e₀ : ExprK K₀} {R : RunC K₀ K} (κ : K₀ →+* C) (S : ExpLog L) :
    ResultC e₀ R → Prop
  | .ranAbs _ o _ _ _ _ _ => QDiv C S ∧ LedgerDefined R.cf.ι o.ledger κ S ∧
      ∃ s, LedgerValues R.cf.ι R.cf.J o.ledger κ S s ∧ SpecDefined R.cf.ι R.cf.σ o κ s
  | .ranGen _ o _ _ _ => QDiv C S ∧ ∃ κ' : K →+* C, (∀ c₀, κ' (R.cf.ι c₀) = κ c₀) ∧
      LedgerConsistent R.cf.σ o.ledger κ' S
  | _ => True

end Meaning

/-! ## TB-D8: the class (stated without the builder) and the interface -/

section Class

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

open Risch.Analytic in
/-- **TB-D8.** Valid: defined in some germ model at a real point, with a structure meeting `QDiv`
(as ADR 0053's `TanValid`). -/
def ValidC (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ))

/-- **TB-D8.** The exp/log subterms form a transcendental chain: in post-order, each exp or log
subterm's value is in the field generated over the constants by `X` and the earlier subterms'
values, or transcendental over it (never algebraic of degree `≥ 2`). -/
def ChainTrans {C L : Type} [Field C] [Field L] [Differential L] [Algebra C L]
    (σ' : K₀ →+* L) (S : ExpLog L) (X : L) (e₀ : ExprK K₀) : Prop :=
  ∀ p < e₀.subterms.length, (match e₀.subterms.getD p .x with
      | .exp _ | .log _ => True
      | _ => False) →
    let F := IntermediateField.adjoin C
      (insert X {y | ∃ q < p, y = (e₀.subterms.getD q .x).eval σ' S X})
    let v := (e₀.subterms.getD p .x).eval σ' S X
    IsAlgebraic F v → v ∈ F

open Risch.Analytic in
/-- **TB-D8. The transcendental class:** in some germ model (generic parameter values, `QDiv`)
where `e₀` is defined, its exp/log subterms form a transcendental chain. -/
def InTransClass (e₀ : ExprK K₀) : Prop :=
  ∃ (κ : K₀ →+* ℂ) (r : ℝ) (S : ExpLog (M (r : ℂ))), QDiv ℂ S ∧
    e₀.Defined ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) ∧
    ChainTrans (C := ℂ) ((algebraMap ℂ (M (r : ℂ))).comp κ) S (X (r : ℂ)) e₀

/-- **TB-D8.** Some certificate with this configuration's symbols passes the checker. -/
def RepWith (cf : BCfg K₀ K) (e₀ : ExprK K₀) : Prop :=
  ∃ c o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o

/-- **TB-D8. What a refusal claims.** `internal` claims `False`: TB-S8 says it never happens. -/
def RefuseC.Meaning (cf : BCfg K₀ K) (e₀ : ExprK K₀) : RefuseC → Prop
  | .undefined => ¬ ValidC e₀
  | .rootOverLog => ¬ InTransClass e₀
  | .tooMany => ¬ RepWith cf e₀
  | .internal _ => False

/-- **TB-D8. The interface (ADR 0052 decision 5):** a builder whose certificates pass the checker,
complete on the class (with enough symbols), and whose refusals mean what they say. -/
structure TowerBuilder (K₀ K : Type) [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
    [Field K] [DecidableEq K] [CharZero K] [ConstSpan K] where
  cf : BCfg K₀ K
  build : ExprK K₀ → Except RefuseC (RepCertC K₀ K)
  checked : ∀ e₀ c, build e₀ = .ok c → ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o
  complete : ∀ e₀, ValidC e₀ → InTransClass e₀ → RepWith cf e₀ → ∃ c, build e₀ = .ok c
  refused_meaning : ∀ e₀ why, build e₀ = .error why → why.Meaning cf e₀

end Class

/-! ## The configuration over `FQ k` -/

/-- **TB-D8.** The symbols `σᵢ = c_{k+1+i}` of `FQ (k + 3)`. -/
def symsFQ (k : ℕ) : List (FQ (k + 3)) :=
  [FQ.fvar (k + 3) ⟨k + 1, by omega⟩, FQ.fvar (k + 3) ⟨k + 2, by omega⟩,
    FQ.fvar (k + 3) ⟨k + 3, by omega⟩]

/-- **TB-D8.** The run over `FQ k` with `FQ (k + 3)` (the lead: `FQ(k+3)`). -/
def cfFQ (k : ℕ) : BCfg (FQ k) (FQ (k + 3)) := ⟨FQL.liftFn 3, 3, symsFQ k⟩

/-! ## Statements (TB-S1–TB-S9; TB-S0a, TB-S0b above). Each is `sorry` in the draft. -/

section Statements

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [ConstSpan K₀]
  [Field K] [DecidableEq K] [CharZero K] [ConstSpan K]

/-- **TB-S1. The checker, generic symbols.** Without a descent, a checked certificate gives a tower
regular over `K'`, a value for every subterm, and, for every reading `κ'` of `K'` consistent with
the ledger, in every `QDiv` structure where `e` is defined, a differential embedding sending each
subterm's value to its evaluation (ADR 0044's P-S4 with shifted log generators, rescaled and
rebased exp generators, and the ledger's constants). Plan: ADR 0018's walk induction; a shifted log
generator is realized as `Lg u + κ'(h)`; a `genE` generator as `E(ρ(arg))` (`QDiv` puts `ρ(arg)` in
`A`); `rwE`, `rwL` by `E_add`, `Lg_E`, `E` injective on `A`, and the ledger's `E(a) = b`. -/
theorem repOfC_sound (ι : K₀ → K) (J : ℕ) (σ : List K) (e : ExprK K) (c : RepCertC K₀ K)
    (o : RepOutC K₀ K) (h : repOfC ι J σ e c = .ok o) (hd : o.descent = none)
    {C L : Type u} [Field C] [Field L] [Differential L] [Algebra C L] :
    IsRegularTowerK o.T ∧ (∀ p < e.subterms.length, ∃ v, (p, v) ∈ o.vals) ∧
    ∀ (κ' : K →+* C), (∀ c, (algebraMap C L (κ' c))′ = 0) → ∀ (S : ExpLog L) (X : L), X′ = 1 →
      QDiv C S → LedgerConsistent σ o.ledger κ' S → e.Defined ((algebraMap C L).comp κ') S X →
      ∃ φ : LvlK K o.n →+* L, IsRepK ((algebraMap C L).comp κ') e.subterms o.T o.vals S X φ ∧
        φ o.top = e.eval ((algebraMap C L).comp κ') S X := by
  sorry

/-- **TB-S2. The specialization theorem (D2).** With a descent (the symbols cancel from the tower
and the top value), at the actual values: for every reading `κ` of `K₀` and every `QDiv`
structure where `e₀` is defined, with the ledger's data defined and the specialization defined
(`SpecDefined`, at the symbols' values `s` the ledger determines), the tower over `K₀` has a
differential embedding sending the top value over `K₀` to `e₀`'s evaluation. No hypothesis on the
symbols' values (independence) is needed. Plan: the walk's identities hold in `K'`; `ψ` on `R`
specializes them (reduced fractions have monic denominators; the inverted values map to the
inverted subterms' values, nonzero by `Defined`); the generators of `T₀` are realized from the
subterms' values as in TB-S1 at `s`; the descent's lifts are equal (`towEq`, TB-S0b). -/
theorem repOfC_specialize (ι : K₀ → K) (ιh : K₀ →+* K) (hι : ⇑ιh = ι) (J : ℕ) (σ : List K)
    (e₀ : ExprK K₀) (c : RepCertC K₀ K) (o : RepOutC K₀ K) (h : repOfC ι J σ (e₀.mapC ι) c = .ok o)
    (T₀ : TowerK K₀ o.n) (top₀ : LvlK K₀ o.n) (hd : o.descent = some (T₀, top₀))
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hQ : QDiv C S) (hLD : LedgerDefined ι o.ledger κ S) (s : List C)
    (hs : LedgerValues ι J o.ledger κ S s) (hsp : SpecDefined ι σ o κ s)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) :
    IsRegularTowerK T₀ ∧ ∃ ρ : LvlK K₀ o.n →+* L, (∀ a, ρ (T₀.D a) = (ρ a)′) ∧
      ρ (LvlK.x o.n) = X ∧ (∀ c, ρ (LvlK.cst o.n c) = algebraMap C L (κ c)) ∧
      ρ top₀ = e₀.eval ((algebraMap C L).comp κ) S X := by
  sorry

/-- **TB-S3. The run is sound, both answers**, under the hypotheses its kind needs (`Hyp`): ADR
0044's answers unchanged (`viaP`); an absorbed answer (`ranAbs`) at the actual values by TB-S2 and
`rischK₀_sound` (the antiderivative is over `K₀`: no symbol, so no denominator can vanish; a
`notElementary` answer is about the tower over `K₀` realized at the actual values, so no
constant-extension argument is needed); a generic answer (`ranGen`) by TB-S1 and `rischK₀_sound`
over `K'`. Plan: as ADR 0044's P-S5, with `RealizationK` built from TB-S1/TB-S2's embedding on the
field the subterms generate (`hgen`). -/
theorem integrateC_sound (R : RunC K₀ K) (ιh : K₀ →+* K) (hι : ⇑ιh = R.cf.ι) (e₀ : ExprK K₀)
    {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L] [Algebra C L]
    (κ : K₀ →+* C) (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C
      (insert X {y | ∃ s ∈ e₀.subterms, y = s.eval ((algebraMap C L).comp κ) S X}) = ⊤)
    (hdef : e₀.Defined ((algebraMap C L).comp κ) S X) (hyp : (integrateC R e₀).Hyp κ S) :
    (integrateC R e₀).Holds κ S X := by
  sorry

/-- **TB-S4. Conservativity (rule 14, checklist item 11).** Where ADR 0044's run answers, the run
answers the same. -/
theorem integrateC_viaP (R : RunC K₀ K) (e₀ : ExprK K₀) (c : RepCertK) (o : RepOutK K₀)
    (h : repOfS e₀ c = .ok o) (hL : logTowerB o.T = true) (r : RischResultK o.T o.top)
    (hP : integrateP buildS e₀ = .ran c o h hL r) :
    integrateC R e₀ = .viaP (.ran c o h hL r) := by
  sorry

/-- **TB-S5. The builder's certificates pass the checker.** Plan: `buildC` re-checks its result
(`checked`); an error is `internal`. -/
theorem buildC_checked (cf : BCfg K₀ K) (e₀ : ExprK K₀) (c : RepCertC K₀ K)
    (h : buildC cf e₀ = .ok c) : ∃ o, repOfC cf.ι cf.J cf.σ (e₀.mapC cf.ι) c = .ok o := by
  sorry

/-- **TB-S6. Refusals mean what they say** (over `FQ k`, `FQ (k + 3)`): `undefined` ↦ `e₀` is
defined in no germ model; `rootOverLog` ↦ outside the transcendental class (D4: an `N`-th root of
a log step's argument is algebraic of degree `≥ 2` over the earlier values in every model,
Cor. 9.3.1); `tooMany` ↦ no certificate with three symbols passes; `internal` never. Plan: TP-S8's
pattern; `rootOverLog` by the structure theorem `deriv_isLogDerivRadical_iffS` and the rebasing
lemma (a fractional log coefficient no exp denominator absorbs gives `xⁿ`-type roots: `u^{1/N}`
with `N ∤` the coefficient); `tooMany` needs TB-S8's exchange argument. -/
theorem buildC_refused_meaning (k : ℕ) (e₀ : ExprK (FQ k)) (why : RefuseC)
    (h : buildC (cfFQ k) e₀ = .error why) : why.Meaning (cfFQ k) e₀ := by
  sorry

/-- **TB-S7. Non-vacuity (checklist item 10).** A valid input with an absorbed certificate has a
germ model with generic parameter values in which every hypothesis of `ranAbs` holds. Plan: real
germ models at a positive point (`realS`, ADR 0037) with parameter values algebraically independent
and positive (so every ledger `b` is in `P`), avoiding the countably many values where a
coefficient's denominator vanishes at the symbols' values (TP-S7b's argument). -/
theorem absorbed_nonvacuous (k : ℕ) (e₀ : ExprK (FQ k)) (hv : ValidC e₀) (c : RepCertC (FQ k) (FQ (k + 3)))
    (o : RepOutC (FQ k) (FQ (k + 3)))
    (h : repOfC (cfFQ k).ι (cfFQ k).J (cfFQ k).σ (e₀.mapC (cfFQ k).ι) c = .ok o)
    (T₀ : TowerK (FQ k) o.n) (top₀ : LvlK (FQ k) o.n) (hd : o.descent = some (T₀, top₀)) :
    ∃ (κ : FQ k →+* ℂ) (r : ℝ) (S : ExpLog (Risch.Analytic.M (r : ℂ))), QDiv ℂ S ∧
      e₀.Defined ((algebraMap ℂ _).comp κ) S (Risch.Analytic.X (r : ℂ)) ∧
      LedgerDefined (cfFQ k).ι o.ledger κ S ∧
      ∃ s, LedgerValues (cfFQ k).ι 3 o.ledger κ S s ∧ SpecDefined (cfFQ k).ι (cfFQ k).σ o κ s := by
  sorry

/-- **TB-S8. Completeness (D3: under its own stop trigger).** A valid input in the class that some
certificate with three symbols represents gets a certificate from the builder. Plan: the exchange
argument (ADR 0055 §B5): the subterms' values have a transcendence basis among them;
`stepCheckS_spec` and `checkTowerS_regular_iff` identify it step by step in post-order; the lattice
step realizes every other exp/log value as a monomial up to a ledger constant; the rebasing loop
terminates within the fuel (each restart multiplies a denominator of the input's relations into an
exp generator); the ledger search finds the constants' combinations. -/
theorem buildC_complete (k : ℕ) (e₀ : ExprK (FQ k)) (hv : ValidC e₀) (hc : InTransClass e₀)
    (hr : RepWith (cfFQ k) e₀) : ∃ c, buildC (cfFQ k) e₀ = .ok c := by
  sorry

/-- **TB-S9. The interface (ADR 0052 decision 5):** the builder over `FQ k` is a `TowerBuilder`. -/
def towerBuilderFQ (k : ℕ) : TowerBuilder (FQ k) (FQ (k + 3)) where
  cf := cfFQ k
  build := buildC (cfFQ k)
  checked := buildC_checked (cfFQ k)
  complete := fun e₀ hv hc hr => buildC_complete k e₀ hv hc hr
  refused_meaning := fun e₀ why h => buildC_refused_meaning k e₀ why h

end Statements

end Risch.TB
```

## Appendix B: the tests v1 (`~/scratch/adr55/TestsBody.lean`, verbatim; appended to the draft)

```lean

/-! # ADR 0055 (draft v1): tests (Appendix B) -/

namespace Risch.TB.Tests

open Risch Risch.TB Risch.FF Risch.M2I Risch.S2 Risch.PF

abbrev K0 := FQ 0
abbrev K1 := FQ (0 + 3)
def cf : BCfg K0 K1 := cfFQ 0
def ι : K0 → K1 := cf.ι
def σ : List K1 := cf.σ
abbrev E := ExprK K0
def X : E := .x
/-- The parameter `n` (`c₀`). -/
def pn : E := .cst (FQ.fvar 0 0)
def q (r : ℚ) : E := .cst (r : K0)
/-- `a^b` as the front end encodes it, `exp(b·log a)`. -/
def pw (a b : E) : E := .exp (.mul b (.log a))

def refuseS : RefuseC → String
  | .undefined => "undefined" | .rootOverLog => "rootOverLog" | .tooMany => "tooMany"
  | .internal m => s!"internal {m}"

/-- The builder's outcome, re-checked: `abs` (a descent), `gen` (none), with the tower height and
the ledger's length. -/
def report (e : E) : String :=
  match buildC cf e with
  | .error w => refuseS w
  | .ok c =>
    match repOfC ι 3 σ (e.mapC ι) c with
    | .error m => s!"rejected: {m}"
    | .ok o => s!"{if o.descent.isSome then "abs" else "gen"} n={o.n} L={o.ledger.length}"

/-- The checker on a given certificate: `ok`, or the reason. -/
def chk (e : E) (c : RepCertC K0 K1) : String :=
  match repOfC ι 3 σ (e.mapC ι) c with
  | .error m => m
  | .ok o => s!"ok {o.descent.isSome}"

def certOf (e : E) : Option (RepCertC K0 K1) := (buildC cf e).toOption

/-! ## C: the controls of the measurements (R-T, `controls2.json`), through the builder -/

-- C1 `xⁿ·log(2·xⁿ)`: the constant `log 2` absorbed (a descent), one ledger entry
def C1 : E := .mul (pw X pn) (.log (.mul (q 2) (pw X pn)))
#guard report C1 == "abs n=2 L=1"
-- C2 `C1 + log x`: `log x` appears itself, so `log 2` stays a symbol (generic)
def C2 : E := .add C1 (.log X)
#guard report C2 == "gen n=2 L=1"
-- C3 `e^{2x}·eˣ`: rescaled (`e^{2x}` first, `eˣ` its root)
def C3 : E := .mul (.exp (.mul (q 2) X)) (.exp X)
#guard report C3 == "abs n=1 L=0"
-- C4 `log x·exp(½ log x)`: `√x`, refused (D4)
def C4 : E := .mul (.log X) (.exp (.mul (q (1/2)) (.log X)))
#guard report C4 == "rootOverLog"
-- C5 `eˣ·e^{x+1}`: the new constant `e` (an exp entry), generic
def C5 : E := .mul (.exp X) (.exp (.add X (q 1)))
#guard report C5 == "gen n=1 L=1"
-- C6 `log x² + log x`: a log pair (`N = 2` from `log x²` first), exact
def C6 : E := .add (.log (.zpow X 2)) (.log X)
#guard report C6 == "abs n=1 L=0"
-- C7 `log x + log(−x)`: `κ = −1`, generic
def C7 : E := .add (.log X) (.log (.neg X))
#guard report C7 == "gen n=1 L=1"
-- C8 `x·log x`: a log tower
def C8 : E := .mul X (.log X)
#guard report C8 == "abs n=1 L=0"
-- C10 `x^{−5n−1}·(2 + xⁿ)`: rebased (`xⁿ` from `x^{−5n−1}`)
def C10 : E := .mul (pw X (.add (q (-1)) (.mul (q (-5)) pn))) (.add (q 2) (pw X pn))
#guard report C10 == "abs n=2 L=0"
-- C11 `x^{n+½}·xⁿ`: `√x`, refused
def C11 : E := .mul (pw X (.add pn (q (1/2)))) (pw X pn)
#guard report C11 == "rootOverLog"
-- C12 `x^{2n+1}·xⁿ`: rebased
def C12 : E := .mul (pw X (.add (.mul (q 2) pn) (q 1))) (pw X pn)
#guard report C12 == "abs n=2 L=0"
-- C14 `C1 + exp(log x)`: `exp(log x) = x` whatever the shift of `log x` (the shift enters `rwE`'s
-- constant and cancels), so the constant stays absorbed
def C14 : E := .add C1 (.exp (.log X))
#guard report C14 == "abs n=2 L=1"
-- C15 `C1 + log x²`: `log x² = 2(t − h)` carries the shift (`rwL`'s constant), so the symbol stays
def C15 : E := .add C1 (.log (.zpow X 2))
#guard report C15 == "gen n=2 L=1"

-- C16 (`xʳ·log(2·xⁿ)`, two parameters) is checked compiled, not here: over `FQ 1 → FQ 4` it costs
-- about 25 minutes interpreted. R-T entry `S-E-3.1.4-709` (`x⁵(d + e·xʳ)(a + b·log(c·xⁿ))`) is the
-- same case through `speccorpus tbdraft` (item 9): absorbed, a symbol in the `xʳ` step's argument.

/-! ## D: degenerate inputs (checklist item 2) -/

-- D1 the zero integrand; D2 `x`; D3 `1/0`; D4 `log 0`; D5 `0⁻²`
#guard report (q 0) == "abs n=0 L=0"
#guard report X == "abs n=0 L=0"
#guard report (.inv (q 0)) == "undefined"
#guard report (.log (q 0)) == "undefined"
#guard report (.zpow (q 0) (-2)) == "undefined"
-- D6 `log 1 = 0` (a log rewrite with `κ = 1`, no step); D7 `e⁰ = 1`
#guard report (.log (q 1)) == "abs n=0 L=0"
#guard report (.exp (q 0)) == "abs n=0 L=0"
-- D8 `log n` (a log of a parameter): a symbol, generic
#guard report (.log pn) == "gen n=0 L=1"
-- D9 four new log constants: more than three symbols
#guard report (.add (.add (.log pn) (.log (.add pn (q 1))))
    (.add (.log (.add pn (q 2))) (.log (.add pn (q 3))))) == "tooMany"
-- D9b three new log constants: exactly the three symbols
#guard report (.add (.add (.log pn) (.log (.add pn (q 1)))) (.log (.add pn (q 2)))) == "gen n=0 L=3"
-- D10 `log(x − x)`: a log of the zero value
#guard report (.log (.add X (.neg X))) == "undefined"

/-! ## F: forged certificates (rule 9b), each rejected by the checker

The forgeries built from the builder's certificates share one `#guard` (each certificate is built
once; building is the tests' cost); its list is in the order of the comments. -/

def forgeB (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with ledger := c.ledger.map fun
      | .logK i c' _ => .logK i c' (3 : K1)
      | e => e }
def forgeTop (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with descent := c.descent.map fun d => { d with top₀ := d.top₀ + 1 } }
def setAnn (c : RepCertC K0 K1) (p : ℕ) (a : AnnC K1) : RepCertC K0 K1 :=
  { c with visit := c.visit.map fun pa => if pa.1 = p then (p, a) else pa }
def doubleShift (c : RepCertC K0 K1) : RepCertC K0 K1 :=
  { c with visit := c.visit.map fun
      | (p, .genL h) => (p, .genL (2 * h))
      | pa => pa }

-- F0 the honest certificates pass (C1 with a descent, C2 without);
-- F1 a ledger `b` changed (`2 ↦ 3`): the later log identity fails;
-- F2 the descent's top value moved by `1`;
-- F3 a descent claimed where the symbols do not cancel (C2 with C1's descent);
-- F4 another tower's descent a level too low (C3's); F4b at the same level (C12's rebased tower);
-- F5 malformed ledgers: a wrong index, `c = 0`, `b = 0`, four entries;
-- F6 a scale `0`; a dropped constant outside the ledger (C3);
-- F7 a log rewrite with `N = 0` (C6); an exp rewrite whose constant is not in the ledger (C5);
-- F8 the wrong number of symbols;
-- F10 a shift that does not absorb (C1's shift doubled): not accepted as is
#guard (do
    let c1 ← certOf C1; let c2 ← certOf C2; let c3 ← certOf C3; let c12 ← certOf C12
    let c5 ← certOf C5; let c6 ← certOf C6
    pure [chk C1 c1, chk C2 c2, chk C1 (forgeB c1), chk C1 (forgeTop c1),
      chk C2 { c2 with descent := c1.descent }, chk C1 { c1 with descent := c3.descent },
      chk C1 { c1 with descent := c12.descent },
      chk C2 { c2 with ledger := [.logK 1 1 2] }, chk C2 { c2 with ledger := [.logK 0 0 2] },
      chk C2 { c2 with ledger := [.logK 0 1 0] },
      chk C2 { c2 with ledger := [.expK 0 1, .expK 1 1, .expK 2 1, .expK 3 1] },
      chk C3 (setAnn c3 3 (.genE 0 [] 0 [])), chk C3 (setAnn c3 3 (.genE 1 [] 1 [])),
      chk C6 (setAnn c6 3 (.rwL 0 [1] [])), chk C5 { (setAnn c5 4 (.rwE [1] [])) with ledger := [] },
      (match repOfC ι 2 σ (C1.mapC ι) c1 with | .error m => m | .ok _ => "ok"),
      toString ((chk C1 (doubleShift c1)).startsWith "ok")]) ==
  some ["ok true", "ok false", "position 7: log identity fails",
    "descent: the top value does not match", "descent: the top value does not match",
    "descent: level", "descent: the tower does not match",
    "the ledger is not well formed", "the ledger is not well formed", "the ledger is not well formed",
    "the ledger is not well formed", "position 3: scale 0",
    "position 3: dropped constant not in the ledger", "position 3: N = 0",
    "position 4: exp constant not in the ledger", "symbols", "false"]

-- F9 an irregular tower: `log x` and `log 2x` both as generators
def C13 : E := .add (.log X) (.log (.mul (q 2) X))
#guard chk C13 ⟨[(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)], [], none⟩
    == "the tower is not regular"
-- F9b the same irregular tower, now with a descent (the regularity check over `K₀`)
def anns13₀ : List (ℕ × AnnC K0) :=
  [(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)]
def desc13 : Option (DescentC K0) :=
  match walkC [0, 0, 0] [] C13.subterms anns13₀ with
  | .ok s0 => (s0.get 5).map fun v => ⟨s0.n, s0.T, v⟩
  | .error _ => none
#guard chk C13 ⟨[(0, .plain), (1, .genL 0), (2, .plain), (3, .plain), (4, .genL 0), (5, .plain)], [],
    desc13⟩ == "the tower is not regular"
-- F11–F14 the checker's own undefined cases: `1/0`, `log 0` (as a generator and as a rewrite), `0⁻²`
#guard chk (.inv (q 0)) ⟨[(0, .plain), (1, .plain)], [], none⟩ == "position 1: inverse of 0"
#guard chk (.log (q 0)) ⟨[(0, .plain), (1, .genL 0)], [], none⟩ == "position 1: log 0"
#guard chk (.log (q 0)) ⟨[(0, .plain), (1, .rwL 1 [] [])], [], none⟩ == "position 1: log 0"
#guard chk (.zpow (q 0) (-2)) ⟨[(0, .plain), (1, .plain)], [], none⟩ ==
    "position 1: negative power of 0"
-- F15 a certificate that leaves a subterm unvisited
#guard chk C8 ⟨[(0, .plain), (1, .genL 0)], [], none⟩ == "not every subterm is visited"

/-! ## H: honest inputs and conservativity (checklist items 3, 11) -/

def kindC {e₀ : E} {R : RunC K0 K1} : ResultC e₀ R → String
  | .viaP r => match r with
    | .ran _ _ _ _ r => match r with
      | .integral .. => "viaP integral" | .notElementary => "viaP notElementary"
      | .unknown => "viaP unknown" | .invalidTower _ => "viaP invalidTower"
    | .refused m => s!"viaP refused {m}"
  | .ranAbs _ _ _ _ _ _ r => match r with
    | .integral .. => "abs integral" | .notElementary => "abs notElementary" | _ => "abs other"
  | .ranGen _ _ _ _ r => match r with
    | .integral .. => "gen integral" | .notElementary => "gen notElementary" | _ => "gen other"
  | .toS2b .. => "S2b"
  | .refused w => refuseS w
  | .unchecked m => s!"unchecked {m}"

def R : RunC K0 K1 := ⟨cf⟩
-- H1 conservativity: ADR 0044's run answers `log x` (through `buildS`), so the run is `viaP`
#guard kindC (integrateC R (.log X)) == "viaP integral"
-- H2 conservativity on a `notElementary` answer: `1/log x`
#guard kindC (integrateC R (.inv (.log X))) == "viaP notElementary"
-- H3 a generic answer on a log tower over `FQ 3`: `log n` (a constant), integral
#guard kindC (integrateC R (.log pn)) == "gen integral"
-- H4 an exp tower goes to S2b; a refusal is passed through
#guard kindC (integrateC R C1) == "S2b"
#guard kindC (integrateC R C4) == "rootOverLog"

/-! ## G: guards added for the mutation run's survivors (M17, M18) -/

-- G17 `exp(x + log 2)`: the exp generator drops the symbol (`genE 1 [] σ₀ [1]`: generator `eˣ`,
-- value `2·t`), so its argument is symbol-free (M17 keeps `σ₀` in the argument)
def G17 : E := .exp (.add X (.log (q 2)))
#guard report G17 == "abs n=1 L=1"
#guard ((certOf G17).map fun c => c.visit.any fun pa => match pa.2 with
  | .genE _ _ q _ => q != 0 | _ => false) == some true
-- G18 `e + eⁿ + e^{n²}`: three exp constants independent over ℤ use all three symbols
-- (M18 refuses `tooMany`)
def G18 : E := .add (.add (.exp (q 1)) (.exp pn)) (.exp (.mul pn pn))
#guard report G18 == "gen n=0 L=3"

end Risch.TB.Tests
```

## Amendment S′'s point layer, merged ahead of C-S9c (2026-12-03)

Amendment S′ (form (a); signed off 2026-12-01; built on `adr55-amendSp`, where its record in this ADR is) was to land on `main` only with ADR 0051's S2b-P proof of C-S9c. ADR 0051's S2b-C2 needs the point layer earlier: C-D3's `freeE` reads `outSpanAt`. The lead's decision, verbatim:

> Conflict: option 1, amended S′ merge condition: merge Point.lean and the
> Interface.lean change now, keeping PointExists.lean and ptDyn for S2b-P;
> first verify mechanically that nothing merged depends on sorry (CI grep,
> #print axioms on the builder's definitions and theorems); if the
> builder's searchPt fallback needs C-S9c, merge only the point layer and
> keep the fallback with PointExists.lean. Move the headline C-S2 to S2b-P.

**What merges (branch `adr55-pointlayer`, from `main`):**
- `Risch/TB/Point.lean` as on `adr55-amendSp`: the point layer split out of `Interface.lean`, with `outSpanAt` and `decEntry`.
- `Interface.lean`'s split: it imports `Risch.TB.Point` instead of `Risch.TB.PointExists`.
- `Test/Adr55Point.lean`.
- The statement check's pins of `outSpanAt` and `decEntry`, with their three perturbations: `decEntry` without `relAt`, `decEntry` with the whole-list `indepAt`, `outSpanAt` without the span test.

**What waits for S2b-P:**
- **`searchPt`'s fallback** (the second stage, `Nat.find` over C-S9c) needs C-S9c, so it stays with `PointExists.lean`. `searchPt` keeps amendment S's body (fuel 64), unchanged from `main`, with a docstring line saying so.
- **The rest of the statement check:** `exists_decPt`'s pin, `searchPt_C`'s update, the two `searchPt` stage perturbations and the `exists_decPt` perturbation.
- **Adr55Build1's S′ guards**, which exercise the `Nat.find` stage.

**Checks:**
- **`sorry`:** preflight's `sorry`/`admit` step (`ci.yml`'s grep) passes, and no `sorry` occurs in `Point.lean` or `Interface.lean`.
- **Axioms:** a scan of every declaration under `Risch.TB` (`Lean.collectAxioms`, `~/scratch/s2bc/AxTB.lean`) reports "2509 declarations under Risch.TB; 0 with other axioms".
  - Negative control: the same scan on `adr55-amendSp` reports "2510 declarations under Risch.TB; 43 with other axioms" (`sorryAx`, through `searchPt`, `cfFQ` and the builder).
- **Build and tests:**
  - `lake build` passes (5,530 jobs), and `check_imports.py` passes (1,497 files).
  - `Test/Adr55Point.lean` and `Test/Adr55Statements.lean` compile with 0 errors.
  - `test_adr55_statements.py`: "Adr55Statements negative control passed (2 positive controls; 65 perturbed copies rejected by Lean; 10 perturbed texts rejected by the text check; the refuse-everything builder rejected at complete only; 68 compiles, 2 at a time)", rc 0.

## Amendment S″: a nonzero-coordinate stage before `Nat.find` (signed off by the lead, 2026-12-08)

**Why.** Amendment S′'s second stage takes `Nat.find` over C-S9c along `ptEnum`, whose iterated
`Nat.unpair` reaches a point with `d` nonzero coordinates only past an index growing like
`2^(2^d)`: `2.1·10¹¹` at `d = 5`. Inputs whose values vanish when a parameter is `0` therefore never
finish. This was found in ADR 0051's known debt 27 step 0: 9 of 20 sampled Rubi `u^m` entries over
`FQ 5`–`FQ 15`. They first crashed with a stack overflow, fixed by `Risch/NatFindImpl.lean`, and
then did not finish.

**What.**
- **`decPt`** (`Risch/TB/Interface.lean`) tries `nzFuel = 16` points `nzPt k j` with every
  coordinate `0..k` nonzero (signed primes; `Risch/TB/Point.lean`) and takes the first at which
  `decEntry` holds. Otherwise it takes the first enumerated point, `Nat.find` as before.
- **Callers:** `searchPt`'s second stage and ADR 0051's `ptDyn` both call it.
- **Proofs:** they use only `decPt_spec` (`decEntry` holds at the chosen point). No statement
  changes.

**Soundness does not rest on the new stage; liveness in practice does.** Every chosen point is
re-checked. `Nat.find` over C-S9c still guarantees termination in principle, but it does not finish
in practice past about five parameters.

**Measured** (ADR 0051, "Amendment S″"): 7 of the 9 inputs answer. The other 2 are slow in `FQ`
arithmetic, not in the search; that is ADR 0051's known performance item.

**Statement check:**
- `nzPrimes`, `nzPt`, `nzFuel` and `decPt` are pinned, and `searchPt_C` is re-pinned.
- Four new perturbations, each rejected: `decPt` without its `decEntry` test; without its nonzero
  stage; `nzPt` with a zero coordinate; `nzFuel = 0`.
- ADR 0051's `ptDyn` is re-pinned in `Test/S2bStatements.lean`.

**Tests:** `Test/Adr55NzPt.lean`. A constructed `κ ∈ FQ 5` vanishes at both fixed points, at every
point with a zero coordinate and at `nzPt 5 0`, so `searchPt` returns `nzPt 5 1`. Its controls:
- `ptEnum`'s first 64 points each have a zero coordinate;
- the all-ones index is `210,066,388,901`;
- a zero entry gets no point.

**Changed test expectations (rule 14).** No answer changes in the tests run before the gate (`Adr55Build1`, `Adr55Point`, `S2bP`,
`S2bRunE`, `S2bFreeLedger1–5`, `FFCanonRuns`): the same certificates, kinds and freeness. The
gate's full suite checks the rest. Two observed points change:

- **`Test/Adr55Build1.lean`**, `searchPt repT [2] fE`: its second stage's point was `c₀ = −5`
  (S′'s first enumerated deciding point). It is now `c₀ = 5`, `nzPt 0 2`: `nzPt 0 0` and
  `nzPt 0 1` give `fE = 1`, which decides nothing. S′'s `−5` is kept as a separate guard on the
  enumeration.
- **ADR 0051's `Test/FFCanonRuns.lean` (a4)**, `ptDyn` on `gE`/`gF`'s ledgers: the 2 proposed points
  were `c₀ = 0` and `c₀ = −5`, with 366 `rep` reads. They are now `nzPt` points:
  - `gE`: `[2, 3, 5, 7]` and `[−11, −13, −17, −19]`;
  - `gF`: `[2, 3, 5, 7]` and `[−13, −17, −19, −23]`;
  - 3 reads.

  The checks that the points certify the ledger free and agree under `repT`, and that the zero
  representative changes them, all still pass.

**First gate FAILED (2026-12-09, record `5b4719359d87`, `Busy: no`).** Step 8 failed: in
`scripts/test_s2b_statements.py`, the perturbation "ptDyn proposing a point where C-S9c's hypotheses
fail" still quoted `ptDyn`'s old body, so its pattern no longer occurred. The parallel test phase
passed. Fixed by quoting the new body (`some (FQOps.decPt rep …)`). Re-run locally:
`test_s2b_statements.py --jobs 4` passed (152 negative controls), rc 0.

## Amendment QR: a multiplicative basis of the rational log bases, and radical constants split out of exp generators (scoping, 2026-12-12; docs only, for sign-off)

**The lead (2026-12-12), verbatim:** "Q1: gate adr64-n12p as it stands (producer, wiring, tests). N1-S4
becomes its own stage. Before its design: one ADR 0055 amendment combining amendment Q (saturating
log bases to a multiplicative basis) and the e^{x²+√2} fix (radical constants split out of exp
generators' arguments into the ledger). Scope it (docs only, survey before estimating), and say which
of N1's scope clauses it would make unnecessary. Stop for sign-off. Then N1-S4's design pass,
considering denominators carried as certificate witnesses."

Background: ADR 0064 §7.6 (amendment Q, one rational base's primitive root), §14 (N1's scope gaps) and
§15 (the known debt `e^{x²+√2}`, a third gap with perfect powers).

### QR.1 Survey (before estimating)

- **Where log entries come from.** `logConstAnn` (`Risch/TB/Builder.lean`) handles a log constant
  `κ` in four steps:
  1. it splits off `κ`'s exp-symbol part (`splitSym`);
  2. it looks for a multiplicative relation `κ₀^N = ±Π bᵢ^{mᵢ}` with the existing log bases
    (`logRel`, re-checked by `relOK`);
  3. only if none exists, it appends one entry `logK i 1 κ₀`;
  4. "ledger full" is its only internal refusal.

  So relations among input bases are already found: `log 2·log 4` and `log 6·log 2·log 3` come out
  free (measured `gen`). What is missing are bases that are not inputs. `18` and `2` need `3`; `√4`
  alone needs `2`.
- **Where an exp generator's constant goes.** In `bstep`'s exp case without a tower relation
  (`spanQS … = none`), the argument's constant `q` is placed in three ways:
  1. a re-basing restart when its coordinates are fractional on exp entries only (`genERebase`);
  2. else dropped when `q` is in the ledger exponents' ℤ-span (`try1`, `genE … q m`);
  3. else **kept inside the generator** (`try2`, `genE … 0 m`).

  For `e^{x²+√2}`, `q` is the radical's symbol `σ` itself, a ledger *value* and not an exponent. So
  `try2` fires and `√2` enters the tower: §14's clause (i) refusal. `e^{x²+½·log 2}` takes the
  descent route (`abs`), and is unaffected by what follows.
- **Restart machinery.**
  - `BRun` holds the restart choices: `scale`, `lc`, `shift`, `ediv`, `splitAt`, and `charged`,
    TB-S12's measure.
  - `loopStep` and `Reached` enumerate them.
  - Step 4's signed definitions (`NoWitRun`, `NoSymRun`, `LedgerIndep`) quantify over every
    `Reached` choice, from `bpass`'s initial ledger `[]`.
- **What reads these steps.** The figures are mentions of `bpass`/`bstep`/`logConstAnn`/`genE`, with
  file sizes in lines:
  - `Risch/TB/`:

    | file | mentions | lines |
    |---|---|---|
    | `L17` | 112 | 2,568 |
    | `Walk0` | 68 | 2,292 |
    | `Fuel` | 83 | 1,036 |
    | `CrossPassLog` | 31 | 562 |
    | `CrossPassLogStep` | 37 | 548 |
    | `CrossPassPass` | 36 | 122 |
    | `SF` | 26 | 1,346 |
    | `Support` | 24 | 909 |
    | `S8` | 24 | 387 |
    | `Pass` | 19 | 187 |
    | `Real3` | 13 | 1,382 |
    | `ArgI` | 9 | 1,484 |
    | `SatW` | 7 | 656 |
    | `S6Undef`, `S6Root`, `Const2b` | 8–11 each | |

  - S2b's builder-reading proofs:

    | file | mentions | lines |
    |---|---|---|
    | `Claim` | 100 | 990 |
    | `FreeF` | 34 | 881 |
    | `FreeExpF1` | 24 | 639 |
    | `FreeLift` | 31 | 231 |
    | `NoWitTop` | 25 | 229 |
    | `NoWitPass` / `NoWitStep` / `NoWitCert` | 6–13 each | |
    | `HypIndep` | 11 | 218 |
    | `FreeLedger` | 11 | 282 |

  - "Ledger full" is reasoned about in `L17` (TB-S8: the builder never refuses on `sfIn`),
    `CrossPassLog` and `S2b/LedgerInd`. Each exp/log position adds at most one entry, so there are
    at most `J = nEL e₀` entries.
- **Measured** (`runE` as on `adr64-n12p`), all `sfIn`, no witness:

  | input | run | cause |
  |---|---|---|
  | `e^{x²+√2}` | refused | the radical kept in the generator |
  | `e^{x²}/(√4 + 2)` | refused | perfect power, no `log 2` |
  | `e^{x²}/(√9 + 3)` | refused | perfect power, no `log 3` |
  | `e^{x²}/(√18/√2 + 3)` | refused | a product of bases is a square, no `log 3` |
  | `e^{x²}/(√((e+1)²) + e + 1)` | refused | a perfect power with a non-rational base |
  | `√((e+1)²)·e^{x²}`, `e^{x²}/(8^{1/3} + 2)` | `rel` | no zero divisor |

### QR.2 The amendment, in two parts

- **(R) Radical constants out of exp generators.**
  - In the exp case's `try2`: if the constant `q` mentions the symbol of a *radical* exp entry (one
    whose exponent has fractional coordinates on the others, by `spanQS`, as `splitLedger`), append
    a new entry `expK i q` and drop `q` with `m` the new unit vector (`genE d cv q m`), in place of
    keeping it.
  - It never fires without a radical, so `S2bInR`, `NoLedgerRun` and step 4's independent class
    (none has a radical) are untouched. An inertness lemma carries their proofs.
  - Its position creates a generator, so it previously created no entry: the per-position bound
    `≤ J` still holds.
  - The checker (`walkC`) already accepts `genE` with a ledger vector, so it needs no change.
- **(Q) A saturated multiplicative basis of the rational log bases.**
  - `ConstOps` gains `ratQ` (a constant's rational value; §7.6).
  - A pass that meets a rational `κ₀` not saturated with the current rational bases restarts with a
    new `BRun` choice, `qbase`: a basis of the saturation (Hermite form over ℤ) of the exponent
    vectors over the primes of all rational bases seen.
  - `logConstAnn` then writes each rational `κ₀` over `qbase`: entries for the basis elements as they
    are needed, and a relation for the rest.
  - The basis has rank at most the number of rational log positions, so the total stays `≤ J`. But
    one step may now add several entries (`18` adds `2` and `3`), so TB-S8's per-step counting
    argument becomes a total-count argument.
  - The relations are re-checked as today (`relOK`); `ledgerFreeB` and the checker are untouched.
  - **Not covered:** non-rational bases (`(e+1)²`, or anything in `ℚ(c) ∖ ℚ`). A basis there needs
    multivariate factorization, with its completeness proved.

### QR.3 Which of N1's scope clauses it makes unnecessary

| N1 clause | after QR |
|---|---|
| `RadFlatRun` (i): the tower free of the dependent symbols | **unnecessary**, by (R), with a lemma in QR proving it follows from `S2bIn ∧ NoWitRun` (no other path puts a radical symbol into a generator: `sfIn` keeps symbols out of the derivations, and (R) keeps them out of the arguments) |
| `RadFlatRun` (ii): radicands free of the dependent symbols | **still needed**: nested radicals (`√(1+√2)`) are radical towers, recorded under the algebraic-constants item |
| §15.3's gap (1), the Kummer condition (not yet a clause) | **closed for rational radicands** by (Q): over a saturated rational basis the Smith form sees the true group (`√4 = 2`, `√18/√2 = 3`), and since `F` is purely transcendental over ℚ the Kummer degree is full. **Still open for non-rational radicands** (`√((e+1)²)`), so N1-S4 would still need a Kummer clause restricted to radicands outside ℚ, or (Q) extended to symbolic bases |
| `NoWitRun` | unchanged: witness generators are N2–N3's |

### QR.4 Estimate (raw; my guess, after the survey)

| piece | raw |
|---|---|
| (R): the builder change | 120–250 |
| (R): inertness on the existing scopes (`S2bInR`, `NoLedgerRun`, the independent class) | 150–400 |
| (R): TB-S8 and the walk/checker correspondence for the new branch | 150–500 |
| (R): clause (i) from `S2bIn ∧ NoWitRun` | 200–500 |
| (Q): the builder change (`ratQ`, factoring, saturation, the `qbase` restart, multi-entry steps) | 250–500 |
| (Q): TB-S8's ledger count as a total (rank ≤ rational log positions), and fuel/TB-S12 for the new restart kind | 500–1,200 |
| (Q): C-S2's freeness proofs on `S2bInR` re-established (its log entries change: `18`, `2` → `2`, `3`) | 300–800 |
| **QR** | **1,670–4,150** (with overlap in the shared proofs, perhaps **1,500–3,800**) |

- (R) alone is 620–1,650. (Q) alone is 1,050–2,500, larger than §7.6's 600–1,500 for the full basis,
  because the survey shows C-S2's freeness proofs read the log entries.
- (Q) extended to non-rational bases is unscoped. My guess is a further 800–2,000 (multivariate
  factorization and its completeness).

**Decisions needed:**
1. QR as scoped ((R) and (Q) over rational bases), only (R) first, or another split.
2. A trigger for the amendment.

### QR.4 The lead's decisions (2026-12-12): (R) dropped, (Q) alone

- **Approval (verbatim):** "QR approved: (R) first, then (Q) over rational bases; budget 4,000 raw
  lines, checkpoint after (R) lands. With (R), prove RadFlatRun (i) from S2bIn ∧ NoWitRun and drop the
  clause from S2bInN1 (bring the amended text). Non-rational perfect-power radicands: leave to N1-S4's
  design (Kummer clause for non-rational radicands, or a run-side perfect-power test in FQ, whichever
  is cheaper)."
- **What QR.3 got wrong.** QR.3's row for clause (i) was wrong. `sfIn` also admits a radical
  multiplying a log's argument (`log(√2·x)`), and `genL` keeps the whole argument. So (R) alone does
  not imply clause (i).
- **The WIP stopped at TB-S8's realization walk** (`Walk0.bstep_W`): the new entry's exponent is
  defined through the `K₀` mirror, which the shadow model cannot realize. ADR 0064 §15.4 has the
  details and the estimates.
- **Decision (verbatim):** "Drop (R); keep RadFlatRun clause (i) as signed. Record one known-debt
  entry for the family "radical constants inside exp and log generators" (e^{x²+√2}, log(√2·x),
  1/(x·log(√2x)) which is elementary), pointing at the algebraic-constants item, with the R-restricted
  (300–500) and log split (700–1,200) estimates and the Walk0 obstruction. Keep the WIP commit 020dab10
  as reference. Proceed with (Q) alone (budget 2,500 raw, checkpoint halfway), then N1-S4's design
  pass."
- **Status.** (R) is dropped; its WIP is branch `adr55-qr` at `020dab10`, unmerged and kept as
  reference. (Q) proceeds alone.

### QR.5 (Q) dropped too (2026-12-12)

- **The lead's decision (verbatim):** "(Q) dropped. Record it as known debt together with the (R)
  entry, with the exactOK/lone-odd-use obstruction and the 300–700 estimate for (a); note in ADR 0055
  that both builder normalizations for algebraic constants hit deep invariants (Walk0's model for R,
  exactOK for Q), pointing at the algebraic-constants item. Keep 031b1054 as reference."
- **Both normalizations hit deep invariants.** Amendment QR proposed two normalizations of algebraic
  constants in the builder, and each stopped at an invariant far from the change:
  - **(R)**, radical constants split out of exp generators, stopped at TB-S8's realization walk
    (`Walk0`). Its shadow model cannot express the new entry's exponent.
  - **(Q)**, a saturated rational log basis, stopped at the checker's `exactOK`. An exact log entry
    needs an odd lone use, so a saturated entry with an even coefficient becomes absolute, and N1's
    certificates refuse absolute entries.
- **Where they now stand.** Both are known debt under roadmap item 4, algebraic constants: (R) in ADR
  0064 §15.4 (WIP `020dab10`) and (Q) in ADR 0064 §15.5 (WIP `031b1054`, about 220 lines, with fix
  (a), an `exactOK` amendment, estimated at 300–700). Neither branch will be merged.
- **What replaces (Q).** Perfect-power radicands go to N1-S4's design pass, starting from a run-side
  perfect-power test in `FQ`.

