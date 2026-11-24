# ADR 0057: K0, the curve stack generic over a computable field `K`

- **Status: draft v0 (2026-11-23), scoping.** Reserved in `notes/decisions/RESERVED.md` (`b596c19e`).
  Not for sign-off yet: the measurements in §2 and §3 are in, the stage estimates in §6 are not
  calibrated.
- **The lead's direction (2026-11-23), verbatim:**

  > On the next stage: K0, as the status note proposes, approved in principle;
  > draft its ADR after amendment H's gate, starting by re-checking the
  > NF P BEq debt (known debt) and the unramified-ℚ_q choice for route
  > (a) against Mathlib, as decided earlier.

  > For K0: the Witt-vector route (Frac W(GaloisField p f) as
  > ℚ_q) is the candidate for route (a); include the missing pieces you
  > listed in K0's scoping, and measure the NF P BEq options before
  > choosing.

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

## 4. The generic stack (design questions)

TO BE DRAFTED:
- the carrier: `[Field K] [DecidableEq K]` with `BEq` from `DecidableEq` (§2), and a computable
  `FactorSystem K`;
- the meaning: realizations with `σ : K →+* Ck`;
- the irreducibility path over `K` (B-S3), with `ℚ` keeping `checkIrrZ`/Rabin as its fast path;
- the porting order (ADR 0025's layer, ADR 0029's, then G5's torsion through degree-1 primes);
- the interface check script (ADR 0052 decision 5).

## 5. Performance (left to K0 by ADR 0052)

TO BE DRAFTED: integer coordinates with a common denominator (as ADR 0047's flat field); monic
polynomials once, so that `mod` needs no inverses; the compiled-check route for heavy runs. Baseline
from the spike: 9–10× over `ℚ`.

## 6. Stages and estimate

TO BE DRAFTED (uncalibrated). Inputs: the spike's measurements (executable code about 1,100 lines,
mechanical; proofs: 257 ℚ-type mentions in `Risch/GC`, 90 in `GCInt`, 283 in `G5`).

## 7. Open questions for the lead

TO BE DRAFTED.
