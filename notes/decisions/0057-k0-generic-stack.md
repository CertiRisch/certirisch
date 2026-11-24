# ADR 0057: K0, the curve stack generic over a computable field `K`

- **Status: draft v1 (2026-11-23), for the lead's review brief.** Reserved in
  `notes/decisions/RESERVED.md` (`b596c19e`). The measurements are in (§2 `BEq`, §3 route (a),
  §6 the spike K0-1), and the estimate is calibrated by the spike (§7). Open questions in §8.
- **The lead's direction (2026-11-23), verbatim:**

  > On the next stage: K0, as the status note proposes, approved in principle;
  > draft its ADR after amendment H's gate, starting by re-checking the
  > NF P BEq debt (known debt) and the unramified-ℚ_q choice for route
  > (a) against Mathlib, as decided earlier.

  > For K0: the Witt-vector route (Frac W(GaloisField p f) as
  > ℚ_q) is the candidate for route (a); include the missing pieces you
  > listed in K0's scoping, and measure the NF P BEq options before
  > choosing.

## The lead's decisions on draft v0 (2026-11-23), verbatim

> Decisions: (1) keep ADR 0025/0029's signed-off ℚ statements verbatim
> as thin wrappers of the new generic ones (statements and pins
> unchanged; proofs become instantiations). (2) Land the NF P BEq fix
> (derived from DecidableEq) now as its own small gated change, closing
> known-debt 5. (3) Within 3× of ℚ is the target, not a blocker:
> measure and record; proved-equal fast versions follow if needed.
> (4) Yes: the short spike (ADR 0025's executable layer made generic;
> count the breaking proofs), then calibrate the estimate and stop for
> my review brief. The interface-check script is approved in principle,
> for trust-base sign-off at the build. Also: since degree-1 primes come
> from prime divisors of norm values (no Chebotarev), check whether
> route (a) can run over ℚ_p at such a prime, chosen past every bound
> it needs (Schur's argument giving infinitely many), which would make
> the Witt-vector ℚ_q unnecessary; report before route (a) is designed.

**Where each lands in this draft:**
- (1) §4 "The meaning", and §7's question 1, closed;
- (2) merged as `c717b5bf` (CI record `b4bf3b5e`), closing known debt 5;
- (3) §5;
- (4) §6 (the spike, done) and §7 (the calibrated estimate);
- the route (a) question: §3, "Route (a) over `ℚ_p`?".

## 1. What K0 is (from ADR 0052)

ADR 0052, decision 4: F1 → F2 → **K0** → milestone 1. Milestone 1 (ADR 0054) went ahead of K0 on
rational residues and is complete on `S1b` (`notes/2026-11-23-adr54-m1-status.md`). K0 is "the
`K`-generic refactor of ADR 0025/0029's layer on F2, with the spike's 134 guards as its regression
tests over three fields. Performance is decided there."

ADR 0052's commitments for the `K`-stack:
- **The checkers become generic** in a computable field `K` (`ℚ` and `NF P`): ADR 0025's orders and
  places, ADR 0029's divisors and `Pic⁰`. The spike (`~/scratch/spike-nfcheck/REPORT.md`) measured
  this as mechanical for the executable code: about 1,100 lines, and the 134 guards give the same
  verdicts over `ℚ(i)`, `ℚ(√−3)` and `ℚ(∛2)`.
- **Irreducibility over `K`** comes from F2's `FactorSystem (NF P)` (ADR 0056), through B-S3's
  `FactorSystem.toIrrCert`. The spike showed it is load-bearing for soundness: with it stubbed, a
  split residue polynomial made the checkers accept a wrong place list.
- **Realizations of the `K`-stack carry an embedding `σ : K →+* Ck`,** as HypK's do.
- **Torsion goes through `K ↪ ℚ_p` at a degree-1 prime,** as ADR 0020's `sigmaQF` does for
  `ℚ(√d)`. The pinned Mathlib has no Schur or Chebotarev result for the existence of such primes
  (ADR 0052's open-items table).
- **Performance is left to K0.** The spike measured 9–10× over `ℚ`, interpreted, with `NF.inv`
  (an extended gcd per call) about 1,000× a rational inverse.
- **The interface principle** (ADR 0052 decision 5): consumers take `FactorSystem K` and
  `IrrCertSystem K W`, never the implementation. A check script can come with K0.

What K0 unlocks: milestone 1's number-field residues (the log part over the residues' splitting
field), and route (a) for curves without a base point (ADR 0054, §Decisions after the TD-S spike,
item 2: "after K0").

## 2. Known debt 5: `NF P`'s two `BEq` instances (measured)

**The debt** (ADR 0056's build record): `NF P`'s own `BEq` (through `Ext P`) and the
`instBEqOfDecidableEq` that `Risch.Poly`'s generic code derives are not definitionally equal.

**Re-checked on `main` (2026-11-23, `~/scratch/k0-scope/BEq.lean`):**
- `(inferInstance : BEq (NF P)) = instBEqOfDecidableEq` by `rfl` fails.
- The same equation holds by `lawful_beq_subsingleton`, since both instances are lawful.

**The options:**
- **(a)** delete `NF P`'s own `BEq` and `LawfulBEq` (`Risch/NumField/FieldDefs.lean`), so that both
  come from `DecidableEq` and generic code agrees with `NF`-level code by `rfl`;
- **(b)** keep both, and state the `K`-generic lemmas for any `[BEq K] [LawfulBEq K]`, bridging with
  `lawful_beq_subsingleton` where needed.

**Measured** (scratch worktree `~/scratch/k0-scope/wt-beq`, option (a) applied):
- `lake build Risch.AlgC.F2.Deliver`: `Build completed successfully (4495 jobs)`, with no proof
  change. The full `lake build`: `Build completed successfully (5030 jobs)`, again with no proof
  change anywhere in the repository. The 27 test files that use `NF P` or `NumField` (ADR 0033's,
  0039's, 0052's, 0054's and 0056's, among them `Adr33Statements`, `Adr39Statements`,
  `Adr56Statements`) all compile with no error against that build.
- Timing, under the gate lock, 5 alternating runs per file, medians:

  | file | (b) today: `NF`'s own `BEq` | (a): from `DecidableEq` | difference |
  |---|---|---|---|
  | `Test/Adr56.lean` (F2, 42 guards, three fields) | 7.38 s | 7.60 s | +3.0% |
  | `Test/Adr56Quick.lean` | 2.62 s | 2.65 s | +1.0% |
  | `Test/Adr56Statements.lean` | 3.55 s | 3.67 s | +3.4% |

  The totals include about 2.5 s of imports, so on evaluation alone (a) costs about 4–5% on F2's
  workload.

**Recommendation: (a).** One instance, `rfl` agreement between generic and `NF` code, and no proof
change through F2, at a cost of a few percent that the performance work in §5 dwarfs.

## 3. Route (a)'s unramified `ℚ_q`: the Witt-vector candidate (re-checked against Mathlib)

**The candidate (the lead, 2026-11-23):** `ℚ_q := Frac W(GaloisField p f)`.

**What the pinned Mathlib (v4.35.0; unchanged since ADR 0054's 2026-11-22 listing) gives:**
- `𝕎 k` for a field `k` of characteristic `p` is a DVR: `WittVector.isDiscreteValuationRing`
  (`RingTheory/WittVector/DiscreteValuationRing.lean`), with `Irreducible (p : 𝕎 k)`, and units
  exactly the elements with nonzero `coeff 0`.
- `𝕎 k` is `p`-adically complete: `WittVector.isAdicCompleteIdealSpanP`
  (`RingTheory/WittVector/Complete.lean`). So it is Henselian at `(p)`,
  `IsAdicComplete.henselianRing` (`RingTheory/Henselian.lean`): **the Hensel lemma route (a)
  needs.**
- `𝕎 (ZMod p) ≃+* ℤ_[p]`: `WittVector.equiv` (`RingTheory/WittVector/Compare.lean`). Through it,
  `𝕎 𝔽_q` is a `ℤ_[p]`-algebra.
- The fraction field appears as notation `K(p, k)` in `WittVector/Isocrystal.lean`, not as a named
  `ℚ_q`.

**Missing, for K0 or route (a) to build:**
1. a named unramified extension `ℚ_q` of `ℚ_[p]` (the candidate above);
2. its degree, `[ℚ_q : ℚ_[p]] = f`;
3. a norm or valuation on `Frac W(𝔽_q)` extending `ℚ_[p]`'s (from the DVR structure);
4. its relation to `PadicAlgCl p`, which G5's `𝕂`-based arguments use (`redPt`, `rd`, `ptsK`):
   either an embedding `ℚ_q ↪ PadicAlgCl p` with the norm compatibility, or G5's reduction made
   generic in the complete field;
5. (not yet checked) how much of G5's reduction is generic in the field, and how much is tied to
   `PadicAlgCl p`'s norm.

### Route (a) over `ℚ_p`? (the lead's question, 2026-11-23; paper argument, not machine-checked)

**Answer: yes. Route (a) can run over `ℚ_p` at a degree-1 prime, chosen past every bound, so the
Witt-vector `ℚ_q` is unnecessary.**

**Why `ℚ_q` came in.** The TD-S spike's route (a) (`~/scratch/spike-tds/REPORT.md`, steps a1–a4)
already runs over `ℚ_p`:
- the base point is `A = (x₀, α)`, `α` a root of an irreducible factor `g` of `Yⁿ − T(x₀)`,
  `K = ℚ(α)`;
- the prime `p` makes `α ↦ y_A ∈ ℤ_pˣ` (Hensel), a degree-1 prime of `K`.

What it lacked was the **existence of infinitely many** suitable `p`. A suitable `p` needs
`p ≡ 1 (mod n)` (`goodRed5`, so `ζ_n ∈ ℤ_p`) and a simple root of `g` mod `p`. The spike priced that
as Chebotarev for `ℚ(ζ_n, a^{1/n})` by Schur plus Dedekind–Kummer (1,000–3,000 raw). It offered
`ℚ_q` (`q = pⁿ`, where every `a ∈ 𝔽_p^×` is an `n`-th power) to avoid this, at the price of retyping
G5's `ℚ_[p]` power-series lemmas (a3′: 3,000–8,000 instead of 1,500–4,000).

**The degree-1 prime without Dedekind–Kummer or Galois theory:**
1. **A primitive-element certificate.** Take `θ = α + c·ζ_n` (`c ∈ ℤ` chosen so that `θ` generates
   `ℚ(ζ_n, α)`; Mathlib's `Field.exists_primitive_element` for existence). Take `F ∈ ℤ[X]` with
   `F(θ) = 0`, and `h, k ∈ ℚ[X]` with `Φ_n(h(X)) ≡ 0` and `g(k(X)) ≡ 0 (mod F)` over `ℚ`. These are
   divisibilities, checkable by polynomial arithmetic, and computed by F1/F2 and linear algebra.
   `F` need not be irreducible for soundness. Its existence (completeness) comes from the
   minimal polynomial of `θ`.
2. **Schur's argument on `F`:** for every bound `B` there is a prime `p > B` dividing some value
   `F(m)`, `m ∈ ℤ`. Mathlib proves exactly this argument for `F = Φ_k`
   (`Nat.exists_prime_gt_modEq_one`, `NumberTheory/PrimesCongruentOne.lean`: a prime factor of
   `Φ_k(k·n!)`). The general case is the same proof: `F(c·B!·t) = c·(1 + B!·t·G(t))` with
   `c = F(0)`, plus a `t` with `|1 + B!·t·G(t)| > 1`. If `F(0) = 0`, any `p > B` divides `F(p)`.
3. **From a root of `F` mod `p` to both conditions.** Take `p` also past the denominators of `h, k`,
   past `n` and past `disc(g)`, and `t = m mod p` with `F(t) ≡ 0`. Then:
   - `h(t)` is a root of `Φ_n` mod `p`, so `p ≡ 1 (mod n)` (Mathlib's `isRoot_cyclotomic_iff`
     with `orderOf`, as in `Nat.exists_prime_gt_modEq_one`'s last step);
   - `k(t)` is a simple root of `g` mod `p`, so `hensels_lemma` (`NumberTheory/Padics/Hensel.lean`)
     gives `α ↦ y_A ∈ ℤ_p`. `y_A` is a unit when `p ∤ T(x₀)`.
4. **Every other bound** route (a) needs is a "for all large `p`" condition: `goodRed5`, `p ∤ a·Ŵ(x₀)`,
   the Taylor rows' left inverses mod `p`, `sepBound`-type separation. Step 2's `B` is taken past
   all of them. The run's search terminates by this existence (`Nat.find`, as `primeRun`).

**What this changes in route (a)'s plan:**
- **Removed:** `ℚ_q` and all of §3's missing pieces 1–5. Route (a)'s a3′ stays the cheaper
  retyping of `yA : ℚ` to `ℤ_p` inside `𝕂 = PadicAlgCl p` (1,500–4,000 raw). G5's `ℚ_[p]`
  power-series lemmas are unchanged.
- **Added:**
  - Schur's lemma for a general `F` (150–400 raw, generalizing Mathlib's cyclotomic proof);
  - the primitive-element certificate and its checker (300–1,000 raw).

  This replaces the spike's Schur + Dedekind–Kummer item (1,000–3,000).
- **Unchanged:** the divisor stack over `K = ℚ(α)` with the embedding `K → ℚ_p` at the degree-1
  prime (route (a)'s a3 is K0 itself), and the descent a4.

**Not yet checked:** that no step of a3–a4 needs `p` in a class beyond what step 2 provides (all
the conditions seen are "`p` large" or "`p ≡ 1 (mod n)`"), and the exact form of G5's lemmas that
take `yA : ℚ` (41 files). Both belong to route (a)'s own design, after K0.

## 4. The generic stack (design)

**The carrier.** `K` with `[Field K] [DecidableEq K]` and a computable `FactorSystem K` (ADR 0052
B-D2), `BEq` from `DecidableEq` (§2, option (a)). Instances: `ℚ` (F1's `factorSystemQ`) and `NF P`
(F2's `factorSystemNF`, for every `P` with `Fact (Irreducible P.poly)`). A curve over `K` is ADR
0029's `Curve` with `Poly K` coefficients.

**Irreducibility over `K`.** The checkers' irreducibility side conditions (`checkPlace`'s `μ` and
`π`, `checkIrr` for the curve) use `IrrCertSystem K W`. Over `NF P` it is F2's
`FactorSystem.toIrrCert` (B-S3, proved). `ℚ` keeps Rabin and `ZCert` as its fast path. The spike's
two splitting fibres (`z² + z + 1` over `ℚ(√−3)`, `z³ − 2` over `ℚ(∛2)`) become permanent negative
tests (rule 9b).

**The meaning.** Realizations of the `K`-stack carry an embedding `σ : K →+* Ck` (as HypK's do). The
constant field is explicit, by ADR 0052's decision (1). Over `ℚ`, `σ` is the unique map, and the
`ℚ` statements are recovered as the `K = ℚ` instance. **ADR 0025/0029's signed-off `ℚ` statements stay
verbatim, as thin wrappers of the generic ones** (the lead's decision (1)). Their statements and pins
are unchanged, and their proofs become instantiations at `K = ℚ`.

**Torsion over `K`.** It goes through `K ↪ ℚ_p` at a degree-1 prime (ADR 0052), as ADR 0020's
`sigmaQF`. **Existence of degree-1 primes needs neither Chebotarev nor Schur:** a prime dividing a
value of the norm (`Int.exists_prime_and_dvd`, as JacK's `exists_eligible`,
`Risch/JacK/EligibleK.lean:119`) gives a root of `μ` mod `p`. The scoping report (T5) says so, and it
answers ADR 0052's open-items row "Schur-type degree-1 primes". The search terminates by that
existence. G5's `ℚ_p` theory is reused through the embedding, so most of G5's 810 `p`-adic mentions
need no change beyond the map.

**Porting order.** Each step keeps the `ℚ` path green:
1. ADR 0025's orders and places;
2. ADR 0029's divisors, `L(D)`, `checkPrin`;
3. GCInt's runs;
4. G5's torsion through `σ_p`;
5. ADR 0054's run (number-field residues are a later milestone; K0 only makes the stack ready).

**The interface check** (ADR 0052 decision 5): a script that refuses an import of an implementation
module (`Risch/NumField/*`, F1's, F2's) from the generic stack's consumers. It is a new trust-base
script, so it needs the lead's sign-off.

## 5. Performance (left to K0 by ADR 0052)

The spike's baseline is 9–10× over `ℚ`, interpreted. In its microbenchmark, polynomial
multiplication costs 5×, `mod` and `==` 6.6×, scalar multiplication 6×, and `NF.inv` about 1,000×
(an extended gcd per call). The candidates:
- **integer coordinates with a common denominator** for `NF P` elements (as ADR 0047's flat field),
  so arithmetic is over `ℤ` and inverses are rare;
- **monic once:** make the checkers' moduli monic at the start, so `mod` needs no inverse per step;
- **`NF.inv` with a cached Bézout pair** for the fixed `μ`: one gcd per field, not per call;
- **the compiled route** for heavy checks (as `routecheck`).

Each is a computable implementation proved equal to today's (`@[csimp]` or a checked
accelerator), so no signed-off definition changes. The order is decided by measurement on the
spike's 134 guards over the three fields. **Target: within 3× of `ℚ`, not a blocker** (the lead's
decision (3)): measure and record, with proved-equal fast versions to follow if needed.

## 6. The spike K0-1 (the lead's decision (4); 2026-11-23)

**Scope.** In a scratch worktree at `main` (`~/scratch/k0-scope/wt-spike`; diff
`~/scratch/k0-scope/spike-K0-1.diff`, 9 files, +108/−80), ADR 0025's executable layer was made
generic in `{K : Type} [Field K] [DecidableEq K]`:
- the list and matrix helpers (`lget`, `ladd`, `lneg`, `lscale`, `lmul`, `leqN`, `yreduce`, `mget`,
  `mmul`, `mid`, `meq`, `detAux`, `mdet`);
- `Curve`, `OrderBasis`, `MaxCert`, `Mat`;
- `denExcept`, `m3`, `cmul`, `checkMaxAt`, `checkMax`, `Curve.infExp`, `recip`, `Curve.atInf`;
- the place series helpers (`nred`, `smul'`, `sadd`, `sevalQ`, `SZ`, `zget`, `zadd`, `zmul`, `sord`)
  and `numPolyL`.

`PlaceW`, `checkPlace` and `checkFibre` (which carry ℚ's irreducibility certificates) and ADR
0029's layer were not in the spike.

**The design that kept breakage small (two choices, each tried both ways):**
1. **Default parameters, not renamed types.** `structure Curve (K : Type := ℚ) [Field K]` (likewise
   `OrderBasis`, `MaxCert`, `Mat`, `SZ`). `Curve` still means `Curve ℚ`, every `Curve.*` name keeps
   its namespace, and dot notation on values of generic functions (`C.atInf.toPolyK`) still resolves.
   The first try, `CurveK` with `abbrev Curve := CurveK ℚ`, broke 42 name references and every `rw`
   through an alias. Side effect: projections display as `C.n ℚ`.
2. **`pX`, `pC`, `ofList` stay monomorphic over ℚ**, with generic `pXK`, `pCK` beside them for the
   generic definitions (only `recip` and `sevalQ` use them). Generic `pX` broke every lemma
   statement about a bare `pX` (more than 10 in `AlgC/M1/P3.lean` alone).

**The breaking proofs (the count the lead asked for): 5 in the library, 2 test guards.** `lake
build` is green after them (5030 jobs), and all 439 test files compile:
1. `GC/Places/Series.lean` `lget_nil`: the statement needs the type, `lget ([] : List PQ) k`;
2. `AlgC/M1/P2.lean` `recip_zero`: the statement needs `recip (0 : PQ) k` (two later errors in the
   file came from it);
3. `G5/PlaceWit.lean` `sum_coefA`: `congr 1` timed out in `whnf` (200,000 heartbeats). It was
   replaced by `refine congrArg₂ (· + ·) ?_ ?_`, and `simp [coefA]` by an explicit `simp only`;
4. `GC/Infinity.lean` `toPoly_recip`: simp names `pC, pX` → `pCK, pXK`;
5. `AlgC/M1/LP.lean` `mget_mid` and three `have`s: `(mid n : Mat)` annotations;
6. (tests) `Test/GCChecks.lean`: `(mid 3 : Mat)` and `(Curve.mk … : Curve)`.

So the ℚ proofs survive generic definitions almost untouched: elaboration fills `K := ℚ`.

**A cost on the ℚ path (measured, under the gate lock, 3 runs each, interpreted `#guard`s):**

| file | `main` | spike | difference |
|---|---|---|---|
| `Test/Adr29Checks.lean` | 28.6 s | 30.6 s | +6.6% |
| `Test/GCChecks.lean` | 4.3 s | 7.3 s | +68% |

The generic code runs through instance dictionaries at `K = ℚ`. K0 has to win this back on the ℚ
path with ℚ-specialized code (`@[specialize]`, or `@[csimp]` ℚ versions proved equal), so that ℚ
users see no regression. This is in addition to §5's target for `K ≠ ℚ`.

## 7. Stages and estimate (calibrated by the spike)

**What the spike shows:**
- Making the definitions generic is cheap. The 9 files' change is about a third of ADR 0025's
  executable layer. The whole executable stack is about 1,100 lines (the `NF` spike), so all of it
  is about 400–900 changed lines.
- The ℚ proofs break in about 1 site per 20 generalized definitions.
- **What the spike does not measure** is the generic *proofs*. Under decision (1) the ℚ statements
  become instantiations, so ADR 0025/0029's soundness and completeness proofs move to `K`. That is
  the 630 ℚ-type mentions in the proofs (GC 257, GCInt 90, G5 283). Their Mathlib theory is generic
  (Round 2's core already is), so the work is retyping plus the places where `ℚ`-specific facts
  are used (Rabin, `ZCert`, `CharZero` shortcuts, `decide` on ℚ).

**An option the spike opens (for the lead):** since the ℚ proofs survive generic definitions, the
`K` statements could be proved only where a `K ≠ ℚ` consumer needs them (number-field residues,
route (a)), with the ℚ proofs left as they are. That is cheaper than moving every proof to `K`.
Decision (1) as given moves them all.

| stage | content | estimate (raw) |
|---|---|---|
| K0-0 | known debt 5 (done: merged `c717b5bf`, record `b4bf3b5e`) | done |
| K0-1 | the spike (done, this section) | done |
| K0-2a | the executable layers generic (ADR 0025 complete, ADR 0029, GCInt's and G5's executable defs), with `PlaceW`/`checkPlace` over an `IrrCertSystem K W` and ℚ's `PlaceW` kept verbatim with a conversion | 600–1,500 |
| K0-2b | the generic proofs of ADR 0025/0029's statements, the ℚ ones as instantiations (decision (1)) | 3,500–9,000 |
| K0-3 | GCInt and G5 through `σ` and degree-1 primes (§4) | 1,500–4,000 |
| K0-4 | performance: the ℚ path back to `main`'s speed (ℚ-specialized code); `K ≠ ℚ` measured against §5's 3× target | 500–1,500 |
| K0-5 | the interface check script (trust base), statement checks, the 134 guards over three fields | 300–800 |

**Total: about 6,400–16,800 raw**, still in line with T5's 6,000–15,000. With the option above
(generic proofs only where needed), K0-2b would shrink to about 1,000–3,000, for a total of about
3,900–10,800. A 2× bridge factor applies to K0-2b's restated proofs.

## 8. Open questions for the lead

Draft v0's four questions are answered by the lead's decisions above. New ones from the spike:
1. **Generic proofs everywhere, or where needed?** Decision (1) makes the ℚ statements thin
   wrappers of generic ones, so every ADR 0025/0029 proof moves to `K` (K0-2b: 3,500–9,000). The
   spike shows the ℚ proofs survive generic definitions almost untouched. The alternative is to
   generalize only the statements a `K ≠ ℚ` consumer needs (number-field residues, route (a)) and
   leave the other ℚ proofs as they are (K0-2b: 1,000–3,000). Keep decision (1) as given, or take
   the narrower option?
2. **The ℚ-path regression** (§6: +6.6% and +68% on two test files): require K0 to restore `main`'s
   ℚ speed before its gate (K0-4 first), or measure and record it as for `K ≠ ℚ` (decision (3))?
3. **The design choices** in §6 (default type parameters; monomorphic `pX`, `pC`, `ofList`): adopt
   them for the build?
