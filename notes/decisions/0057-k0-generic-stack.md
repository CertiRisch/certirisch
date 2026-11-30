# ADR 0057: K0, the curve stack generic over a computable field `K`

- **Status: signed off by the lead (2026-11-24), v3, for K0-2a's scope.** K0-3 is outside this
  sign-off (its own amendment with Lean texts later). The lead's sign-off, verbatim:

  > M-3 and M-4 confirmed; T7 broad (every statement in this sign-off) is
  > right. ADR 0057 v3 signed off for K0-2a's scope (K0-3 outside it, its
  > own amendment later). Record the sign-off, merge the ADR docs-only
  > under the lock, and build K0-2a under its stop triggers (T1 re-timing
  > the watched files at every step; T7 for any statement found false).
  > Bring the interface check's exact deny- and allowlists for trust-base
  > sign-off at the build, with the other trust-base items, before the
  > gate.

  History: v1 (`580ac79d`) reviewed (`notes/reviews/2026-11-23-adr57.md`: 1 high, 6 medium,
  4 low); v2 (`a1892d3a`) re-reviewed (`notes/reviews/2026-11-24-adr57b.md`: 0 high, 4 medium,
  5 low); v3 (`93f8885d`) resolves the re-review: T1 watches four more files at every K0-2a and K0-3
  step (§8); K0-P2/K0-P3 corrected; Appendix C's rules rebuilt at the constant level with the
  re-review's probes as controls; K0-3 outside this sign-off (§7); the lows; the three remaining
  `_toK` lemmas proved (the reviewer's proofs, adopted). Nothing is built. Reserved in
  `notes/decisions/RESERVED.md` (`b596c19e`).
- **The lead's direction (2026-11-23), verbatim:**

  > On the next stage: K0, as the status note proposes, approved in principle;
  > draft its ADR after amendment H's gate, starting by re-checking the
  > NF P BEq debt (known debt) and the unramified-ℚ_q choice for route
  > (a) against Mathlib, as decided earlier.

  > For K0: the Witt-vector route (Frac W(GaloisField p f) as
  > ℚ_q) is the candidate for route (a); include the missing pieces you
  > listed in K0's scoping, and measure the NF P BEq options before
  > choosing.

## The lead's decisions (2026-11-23 and 2026-11-24), verbatim

**On draft v0:**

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

**On draft v1:**

> Decisions: (1) generalize proofs only where a number-field consumer
> needs them (ℚ statements as wrappers where a generic version
> exists); (2) measure and record the ℚ-path slowdown, not a blocker,
> provided no existing test crosses its time limit (check under
> run_tests.py's limits); record it in notes/known-debt.md with the
> fix (specializing the generic code at ℚ); (3) adopt both design
> choices (default type parameters; ℚ-only pX/pC/ofList with generic
> versions beside). Route (a) over ℚ_p via Schur's argument approved;
> keep the Witt-vector ℚ_q in the ADR as the recorded fallback.
> Recalibrate the estimate for (1). The review is starting.

**On the review of v1** (quoted in full in `notes/reviews/2026-11-23-adr57.md`): draft v2 with H-1,
M-1 to M-6, L-1, L-2, and the other lows as proposed; push; stop for a targeted re-review.

**On v2's open questions (2026-11-24):**

> Decisions: (1) T1 at 80% of each limit (and the 18,000 MB kernel
> peak): approved. (2) checkL_toK, checkPrin_toK, checkRed_toK proved at
> K0-2a; the re-review checks their statements now; a false one at the
> build is a stop. (3) The interface check's shape (Lean-side constant
> use, transitive through Risch constants; the K := ℚ default-leak
> check; deny-list and allowlist) signed off; the exact lists at the
> build. The targeted re-review is starting.

**On the re-review of v2 (2026-11-24):**

> ADR 0057 re-review: copy ~/scratch/review-adr57b/REPORT.md into
> notes/reviews/ with the provenance check; then tell the reviewer to
> remove its worktree. v3: M-1 add Adr45Checks, Adr43Checks,
> Adr35Checks, Adr32BChecks to T1's watched files, applying T1 at every
> K0-2a and K0-3 step. M-2 K0-P2/K0-P3: p % n = 1 % n. M-3 rebuild the
> interface check's rules at the constant level (no blanket ban on
> Risch.GC; a scope rule that works for generic code inside Risch.GC),
> and adopt the reviewer's six probes (private decls, Curve.mk on ℚ, an
> abbrev for ℚ, a leak in a constant outside the namespace, CompPoly
> Ext arithmetic, nesting under an allowlisted wrapper) as negative
> controls. M-4 state that K0-3 is outside this sign-off (its own
> amendment with Lean texts later); make §6/§7 agree on which stage
> ports GCInt's and G5's executable code. Lows: drop A.3's extra
> [BEq K] [LawfulBEq K]; extend the ℚ-compatibility checks to A.5 and
> the conversions, defining SRep.toK; add to the degree-1 prime service
> that each nonzero element is a unit at all but finitely many primes;
> price exists_reduced in K0-3; K0-P3 with a rational a. Adopt the
> reviewer's _toK proofs (out/P2-proved.lean) for K0-2a. Push; stop for
> a short confirmation of M-3 and M-4.

**Where each lands:**

| item | where |
|---|---|
| v0 (1) ℚ statements as wrappers | §4 "The meaning", narrowed by v1 (1) |
| v0 (2) known debt 5 | merged `c717b5bf` (record `b4bf3b5e`) |
| v0 (3) the 3× target | §5 |
| v0 (4) the spike | §6 |
| v0, route (a) over `ℚ_p` | §3 (approved by v1's decisions) |
| v1 (1) generic proofs only where needed | §4, §7 (K0-2b), Appendix A.7 (the list) |
| v1 (2) the ℚ-path slowdown | §6 (checked under `run_tests.py`), known debt 20 (Pending) |
| v1 (3) the design choices | §4, Appendix A (with review L-3's `[Zero K]` and simp lemmas) |
| review H-1 | Appendix A (Lean texts), §9 (checklist), §7 (estimate), §8 (stop triggers) |
| review M-1 | §8 (trigger T1, the headroom procedure) |
| review M-2 | §4 (services), Appendix A.1 (`DegOnePrime`), A.6–A.7 (`[CharZero K]`), A.10 (base change) |
| review M-3 | Appendix A.8 (`irrQZ`, `checkPlace_toK`, proved) |
| review M-4 | §3, §4 "Torsion over `K`" (corrected), Appendix A.11, §7 (K0-3) |
| review M-5 | Appendix A.9 (the compatibility checks, with negative controls), §7 (K0-5) |
| review M-6 | Appendix C (the Lean-side interface check, with negative controls) |
| review L-1 | §3 step 3 |
| review L-2 | §3 step 1, Appendix A.11 (`exists_prime_gt_pow_root`) |
| review L-3 | Appendix A.1 (`[Zero K]`), A.2 (`pXK_rat`, `pCK_rat`, `ofListK_rat`) |
| review L-4 | §1, §3, §4, §6, §7 text |
| v2 decision (1) T1 at 80% | §8 (T1, approved) |
| v2 decision (2) the three `_toK` lemmas | proved in Appendix A.9b (the re-review's proofs); §8 T7 |
| v2 decision (3) the interface check's shape | §4, Appendix C (signed off; the exact lists at the build) |
| re-review M-1 | §8 T1: four more files, every K0-2a and K0-3 step |
| re-review M-2 | Appendix A.11: K0-P2, K0-P3 with `p % n = 1 % n` |
| re-review M-3 | §4 "The interface check", Appendix C (rules I1–I4, scope, controls X1–X11) |
| re-review M-4 | §4 "Porting order", §6, §7: K0-3 outside this sign-off; GCInt's and G5's executable code is K0-3's |
| re-review L-1 | Appendix A.3: the extra `[BEq K] [LawfulBEq K]` dropped |
| re-review L-2 | Appendix A.9c: A.5, the remaining helpers, `checkMults`, `placeAt`, the Mathlib side; `SRep.toK` |
| re-review L-3 | Appendix A.1: `DegOnePrimeSystem.cofinite` |
| re-review L-4 | §7: `exists_reduced` priced in K0-3 |
| re-review L-5 | Appendix A.11: K0-P3 for `a ∈ ℚ`, with the run's predicate |
| re-review nits | generated docstrings say `K`; A.7 names `constField_eq_rat`; counts corrected |

## 1. What K0 is (from ADR 0052)

ADR 0052, decision 4: F1 → F2 → **K0** → milestone 1. Milestone 1 (ADR 0054) went ahead of K0 on
rational residues and is complete on `S1b` (`notes/2026-11-23-adr54-m1-status.md`). K0 is "the
`K`-generic refactor of ADR 0025/0029's layer on F2, with the spike's 134 guards as its regression
tests over three fields. Performance is decided there."

ADR 0052's commitments for the `K`-stack:
- **The checkers become generic** in a computable field `K` (`ℚ` and `NF P`): ADR 0025's orders and
  places, ADR 0029's divisors and `Pic⁰`. The spike (`~/scratch/spike-nfcheck/REPORT.md`) measured
  this as mechanical for the executable code: about 1,100 lines, and the 134 guards give the same
  verdicts over `ℚ(i)`, `ℚ(√−3)` and `ℚ(∛2)`. Appendix A confirms it: its executable part (A.2–A.5)
  is generated from `main`'s text by a fixed rewriting and compiles unchanged otherwise.
- **Irreducibility over `K`** comes from F2's `FactorSystem (NF P)` (ADR 0056), through B-S3's
  `FactorSystem.toIrrCert`. It is load-bearing for soundness: Appendix B's splitting-fibre rows show
  a ℚ-place witness accepted over `ℚ` and refused over a field where its fibre splits.
- **Realizations of the `K`-stack carry an embedding `σ : K →+* Ck`,** as HypK's do.
- **Torsion goes through `K ↪ ℚ_p` at a degree-1 prime,** as ADR 0020's `sigmaQF` does for
  `ℚ(√d)`. The pinned Mathlib has no Schur or Chebotarev result for the existence of such primes
  (ADR 0052's open-items table); K0-3 proves the general Schur lemma (§4, A.11).
- **Performance is left to K0.** The spike measured 9–10× over `ℚ`, interpreted, with `NF.inv`
  (an extended gcd per call) about 1,000× a rational inverse.
- **The interface principle** (ADR 0052 decision 5): checkers take `IrrCertSystem K W`, producers
  `FactorSystem K`, never an implementation (§4). The check is Appendix C.

What K0 unlocks: milestone 1's number-field residues (the log part over the residues' splitting
field), and **TD-S route (a)** for curves without a base point (ADR 0054, §Decisions after the TD-S
spike, item 2: "after K0"). "TD-S route (a)" is the TD-S spike's route (a) (a base point over
`K = ℚ(α)`, then descent), not ADR 0054 amendment E item 5's "route (a)" (constructing G5's bases),
which route (b) replaced (review L-4).

## 2. Known debt 5: `NF P`'s two `BEq` instances (measured; resolved)

**The debt** (ADR 0056's build record): `NF P`'s own `BEq` (through `Ext P`) and the
`instBEqOfDecidableEq` that `Risch.Poly`'s generic code derives were not definitionally equal.

**Measured** (scratch worktree `~/scratch/k0-scope/wt-beq`): option (a), deleting `NF P`'s own
`BEq` and `LawfulBEq` so both come from `DecidableEq`, needed no proof change anywhere (`lake build`:
5030 jobs), and cost 1–3.4% on F2's test files (5 alternating runs each under the gate lock):

| file | (b) `NF`'s own `BEq` | (a) from `DecidableEq` | difference |
|---|---|---|---|
| `Test/Adr56.lean` (F2, 42 guards, three fields) | 7.38 s | 7.60 s | +3.0% |
| `Test/Adr56Quick.lean` | 2.62 s | 2.65 s | +1.0% |
| `Test/Adr56Statements.lean` | 3.55 s | 3.67 s | +3.4% |

**Resolved** by the lead's decision (2) on v0: merged as `c717b5bf` (CI record `b4bf3b5e`), known
debt 5 closed. ℚ needs no analogous fix: its `BEq` is `instBEqOfDecidableEq` by `rfl` (review,
item 2).

## 3. TD-S route (a) over `ℚ_p` (approved, 2026-11-23)

**The decision** (the lead, on v1): TD-S route (a) runs over `ℚ_p` at a degree-1 prime chosen past
every bound it needs, by Schur's argument. The Witt-vector `ℚ_q` is the recorded fallback (below).
The review checked the argument and found it correct once the bound list is complete (L-1, now in
step 3).

**Why `ℚ_q` came in.** The TD-S spike's route (a) (`~/scratch/spike-tds/REPORT.md`, steps a1–a4)
already runs over `ℚ_p`:
- the base point is `A = (x₀, α)`, `α` a root of an irreducible factor `g` of `Yⁿ − T(x₀)`,
  `K = ℚ(α)`;
- the prime `p` makes `α ↦ y_A ∈ ℤ_pˣ` (Hensel), a degree-1 prime of `K`.

What it lacked was the **existence of infinitely many** suitable `p`: `p ≡ 1 (mod n)` (`goodRed5`, so
`ζ_n ∈ ℤ_p`) and a simple root of `g` mod `p`. The spike priced that as Chebotarev by Schur plus
Dedekind–Kummer (1,000–3,000 raw), and offered `ℚ_q` to avoid it, at the price of retyping G5's
`ℚ_[p]` power-series lemmas (3,000–8,000 instead of 1,500–4,000).

**The degree-1 prime without Dedekind–Kummer or Galois theory:**
1. **The run decides its conditions directly** (review L-2). At each candidate `p` (in increasing
   order, past the bound `B` of step 3), it checks "`Yⁿ − a` has a root mod `p`", `p ≡ 1 (mod n)`
   and `p ∤ n·a`. Together these make `Yⁿ − a` split completely mod `p`, so `g` has a simple root
   mod `p`. No certificate is computed: there is no producer, no checker and no rule 9c question.
   The search terminates by an existence proof (`Nat.find`), A.11's `exists_prime_gt_pow_root`
   (stated for `a ∈ ℚ` with the run's whole predicate; re-review L-5).
2. **The existence proof (proof only).** Inside `AlgebraicClosure ℚ`, take the primitive element
   `θ = α + c·ζ_n` of `ℚ(ζ_n, α)` (`Field.primitive_element_inf_aux`, which gives this form;
   `Field.exists_primitive_element` gives only some primitive element), its minimal polynomial
   `F ∈ ℤ[X]` (cleared of denominators), and `h, k ∈ ℚ[X]` with `ζ_n = h(θ)`, `α = k(θ)`
   (`IntermediateField.mem_adjoin_simple_iff`), so that `F ∣ Φ_n(h(X))` and `F ∣ g(k(X))`
   (`minpoly.dvd`). **Schur's lemma for a general `F`** (A.11's `exists_prime_gt_dvd_eval`):
   for every bound `B` there is a prime `p > B` dividing some `F(m)`. The proof:
   `F(c·B!·t) = c·(1 + B!·t·H(c·B!·t))` with `c = F(0)` (if `F(0) = 0`, any `p > B` divides `F(p)`),
   and a prime factor of the second factor exceeds `B`. That needs `F` nonconstant and a `t` with
   `|1 + B!·t·H(c·B!·t)| > 1`, which exists since only finitely many `t` give `±1`. Mathlib's
   `Nat.exists_prime_gt_modEq_one` is the cyclotomic case, but its proof uses cyclotomic facts
   (`coprime_of_root_cyclotomic`, `sub_one_lt_natAbs_cyclotomic_eval`), so the general case is
   proved afresh (150–400 raw), not copied.
3. **From a root of `F` mod `p` to both conditions.** Take `B` past (review L-1):
   - `n` (so `p ∤ n`, for `isRoot_cyclotomic_iff`'s `NeZero (n : ZMod p)`);
   - the content of `F` and the denominators of the quotients `Q_h`, `Q_k` in `Φ_n(h(X)) = F·Q_h` and
     `g(k(X)) = F·Q_k`, and the denominators of `h` and `k`. Without the content, `F = 3·F₀` makes
     `3 ∣ F(m)` for every `m`, and `h(t)` need not be a root of `Φ_n` mod 3 (the review's
     counterexample);
   - the denominators of `g` (equivalently of `a = T(x₀)`), so that `g` is `p`-integral for
     `hensels_lemma` over `ℤ_p`;
   - `disc(g)`, so the root of `g` mod `p` is simple.

   Then for `t = m mod p` with `F(t) ≡ 0`: `h(t)` is a root of `Φ_n` mod `p`, so `p ≡ 1 (mod n)`
   (`isRoot_cyclotomic_iff` with `orderOf`); `k(t)` is a simple root of `g` mod `p`, so
   `hensels_lemma` (`NumberTheory/Padics/Hensel.lean`) gives `α ↦ y_A ∈ ℤ_p`, a unit when
   `p ∤ T(x₀)`.
4. **Every other bound route (a) needs is cofinite or `p ≡ 1 (mod n)`** (checked by the review
   against `goodRed5`, `G5/Defs.lean`): `goodRed5`'s "odd", `p % n == 1` and `p`-integrality,
   `lc f` a unit, the Bézout identity; the TD-S spike's base-point conditions `p ∤ a·num/den(Ŵ(x₀))`
   with `x₀ ∈ ℤ`. The `K`-side conditions (left inverses, separation) are over `K`; they become
   rational bounds through the norms of their denominators and of the elements that must be units.
   Step 3's `B` is taken past all of them.

**What this changes in route (a)'s plan:** `ℚ_q` and its missing pieces are not needed. Route (a)'s
a3′ stays the cheaper retyping of `yA : ℚ` to `ℤ_p` inside `𝕂 = PadicAlgCl p` (1,500–4,000 raw);
`σ_p : K → ℚ_p ⊂ PadicAlgCl p` is all a3/a3′ need (review L-1). Added: the general Schur lemma
(shared with K0-3, §4), and its corollary for `Xⁿ − a` (A.11). The primitive-element certificate
and its checker (v1: 300–1,000 raw) are gone (L-2). **Not yet checked:** the exact form of G5's
lemmas that take `yA : ℚ` (41 files). That belongs to route (a)'s own design, after K0.

### The recorded fallback: the Witt-vector `ℚ_q`

Used only if route (a)'s design meets a step that needs `p` in a class Schur's argument does not
supply. The candidate is `ℚ_q := Frac W(GaloisField p f)`. What the pinned Mathlib (v4.35.0) gives:
- `𝕎 k` for a field `k` of characteristic `p` is a DVR: `WittVector.isDiscreteValuationRing`, with
  `Irreducible (p : 𝕎 k)`, and units exactly the elements with nonzero `coeff 0`;
- `𝕎 k` is `p`-adically complete (`WittVector.isAdicCompleteIdealSpanP`), so Henselian at `(p)`
  (`IsAdicComplete.henselianRing`);
- `𝕎 (ZMod p) ≃+* ℤ_[p]` (`WittVector.equiv`), so `𝕎 𝔽_q` is a `ℤ_[p]`-algebra;
- the fraction field appears as notation `K(p, k)` in `WittVector/Isocrystal.lean`.

It would need: a named `ℚ_q`, its degree `f` over `ℚ_[p]`, a norm extending `ℚ_[p]`'s, and its
relation to `PadicAlgCl p` (an embedding with norm compatibility, or G5's reduction made generic in
the complete field). The review confirmed these names (`probe/Witt.lean`).

## 4. The generic stack (design)

**The carrier.** `K` with `[Field K] [DecidableEq K] [CharZero K]`, `BEq` from `DecidableEq` (§2).
`[CharZero K]` is for the generic proofs (Puiseux and ramification indices, derivative coprimality,
Yun, the injective `ℚ`-cast; review M-2 (b)); the executable layer needs only
`[Field K] [DecidableEq K]`, and the structures only `[Zero K]` (review L-3). The structures keep
`main`'s names with a default parameter: `Curve (K := ℚ)`, `OrderBasis`, `MaxCert`, `LCert`, `PCert`,
`Mat`, `SZ` (decision (3) on v1). `Curve` is ADR 0025's G1-E1 (review L-4). The witness structures
that carry irreducibility witnesses take the witness type: `PlaceWK K W`, `FibreWK K W`,
`WSuppK K W`, `SRepK K W`.

**The services (review M-2 (d)).** Following ADR 0052 decision 5:
- **checkers take only `S : IrrCertSystem K W`** (B-D1): `checkPlaceK`, `checkFibreK`, `checkSuppK`,
  `checkLK`, `checkPrinK`, `checkRedK`, and the statements about them. Any certificate system can
  be plugged in: F2's `irrCertNF P` (`FactorSystem.toIrrCert`, B-S3) over `NF P`, ℚ's fast path
  `irrQZ` (below), or a checked accelerator with real witnesses, without a factorization;
- **producers take `FactorSystem K`** (B-D2): they need the factors (B-D2's "places and fibres need
  the factors"), and so do the completeness proofs;
- **reduction at a degree-1 prime is a service** (review M-2 (a)), `DegOnePrime K` and
  `DegOnePrimeSystem K` (A.1): a prime `p`, a computable `p`-integrality test and residue map into
  `ZMod p`, and their meaning, an embedding `σ_p : K →+* ℚ_[p]` under which they are `‖σ a‖ ≤ 1`
  and reduction (`DegOnePrime.Realizes`). G5's executable checks reduce rational data with
  `.num`/`.den` (`goodRed5`'s `polyInt`/`pUnit`, `modP`, `redQ`, `pInt`); over `K` they reduce
  through this service only. The service also promises cofiniteness (`cofinite`, re-review L-3):
  each nonzero `a ∈ K` is a `p`-unit at every service prime past some bound, which G5's prime search
  over `K` needs to terminate. ℚ's instance is `degOnePrimeQ` (A.8: the least prime `p > B` with
  `p ≡ 1 (mod n)`, `ratRes`); `NF P`'s is K0-3's (a root `r` of `P` mod `p`, `p` past the bounds of
  §3 step 3). **These texts are K0-3's**, previews outside this sign-off (§7).

**ℚ's fast path (review M-3).** `irrQZ : IrrCertSystem ℚ (IrrCert × Option ZCert)` (A.8):
`check := checkIrrQZ` (Rabin or ADR 0033's `ZCert`), `produce g := (⟨2, []⟩, some (zcertOf g))`,
sound by `irreducible_of_checkIrrQZ`, complete by `zcertOf_complete` (the `ZCert` half carries
completeness; Rabin, which has no Lean producer, rides along as an accelerator). It is a `def` in
A.8, proved, not stated. ℚ's `PlaceW` keeps its four irreducibility fields, and converts:
`PlaceW.toK w : PlaceWK ℚ (IrrCert × Option ZCert)` (and `FibreW.toK`, `WSupp.toK`, `SRep.toK`).
All six checker conversions are proved in the draft: `checkPlace_toK` (by `rfl`), `checkFibre_toK`,
`checkSupp_toK` (by `simp`), and `checkL_toK`, `checkPrin_toK`, `checkRed_toK` (the re-review's
proofs, adopted for K0-2a; standard axioms only). A.9c adds A.5's (`repS_toK`, `precAtLeast_toK`,
`checkRepOld_toK`), `checkMults_toK`, `placeAt_toK`, and the Mathlib side (`xSeries_toK`,
`isExpansion_toK`, `placeIs_toK`, and `FF (Curve.ofGC C) = GC.FF C` by `rfl`), all proved
(re-review L-2).

**Base change (review M-2 (c)).** TD-S route (a)'s curve is over `ℚ` and its base point over
`K = ℚ(α)`. `Curve.baseChange K C` maps the coefficients along `ℚ → K` (computable,
`CPolynomial.mapRingHom`; A.10). **The irreducibility source over `K(x)`:**
- for G5's curves `yⁿ = T` (squarefree, nonconstant `T`): Eisenstein at any irreducible factor of
  `T` over `K`, since squarefreeness survives the extension in characteristic 0. This is M1-S1's
  argument (ADR 0054) over `K`: A.10's `irreducible_baseChange_superF`;
- for general curves over `K`: ADR 0052's W4 (Hilbert irreducibility, not in Mathlib). A consumer
  supplies `Fact (Irreducible (Curve.baseChange K C).toPolyK)` itself, and none does in K0.

**Irreducibility over `K`.** The spike's two splitting fibres (`z² + z + 1` over `ℚ(√−3)`, `z³ − 2`
over `ℚ(∛2)`) and Appendix B's (`x² − 2` over `ℚ(√2)`, `z³ − 15` over `ℚ(∛15)`) are permanent
negative tests (rule 9b).

**The meaning.** Realizations of the `K`-stack carry an embedding `σ : K →+* Ck` (as HypK's do); one
exists for every algebraic `K` (A.11's `exists_realization`, proved: the non-vacuity row). The
constant field is `K` (A.7's `constField_eq`). Over `ℚ`, `σ` is the unique map. **Generic proofs only
where a number-field consumer needs them** (decision (1) on v1): A.7 lists those statements; each
of ADR 0025/0029/0038's ℚ statements named there becomes its instance at `K = ℚ`, `S = irrQZ`, with
its text and pin unchanged. Every other ℚ proof stays a ℚ proof over the generic definitions, which
equal `main`'s at `K = ℚ` (A.9, review M-5).

**Torsion over `K` (corrected, review M-4; K0-3's, outside this sign-off).** It goes through `σ_p : K ↪ ℚ_p` at a degree-1 prime
(ADR 0052), as ADR 0020's `sigmaQF`. v1 said existence "needs neither Chebotarev nor Schur", citing
a prime factor of one norm value (`Int.exists_prime_and_dvd`, as JacK's `exists_eligible`). One norm
value has finitely many prime factors; a prime past the bounds (good reduction and the rest) needs
infinitely many. JacK's own proof gets them by Schur's trick (`exists_good_prime`,
`Risch/JacK/EligibleK.lean`, factoring `N²·D₀ − 1`), which is Schur's argument for `X² − D₀`. For
`deg μ > 2`, and with `p ≡ 1 (mod n)` (`goodRed5`), it is §3's general Schur lemma applied to a
primitive element of `ℚ(θ, ζ_n)`: A.11's `exists_prime_gt_root_mod_one`. So **K0-3 depends on the
general Schur lemma** too. It is shared between K0-3 and TD-S route (a), and priced in K0-3 (§7).
G5's `ℚ_p` theory is reused through `σ_p`, so most of G5's 810 `p`-adic mentions need no change
beyond the map.

**Porting order** (re-review M-4: §6 and §7 agree). Each step keeps the `ℚ` path green, and is
timed (§8, trigger T1):
1. K0-2a: ADR 0025's orders and places (A.2–A.3);
2. K0-2a: ADR 0029's divisors, `L(D)`, `checkPrin`, and ADR 0038 C0/C4's `SRep`/`repS`/`precAtLeast`
   and `superF` (A.4–A.5);
3. K0-3: GCInt's runs (their executable code made generic);
4. K0-3: G5's executable code through the degree-1-prime service, and G5's torsion through `σ_p`;
5. ADR 0054's run (number-field residues are a later milestone; K0 only makes the stack ready).

Steps 3–4 are K0-3, **outside this sign-off**: K0-3 comes back as its own amendment, with the Lean
texts of its generic GCInt and G5 definitions and statements, and stops for sign-off before its
build.

**The interface check (review M-6, re-review M-3): Appendix C.** v1's import ban was both too
strong (the generic stack transitively imports `Risch/NumField/*`) and too weak (a re-export passes
it). The check is Lean-side (its shape signed off, decision (3) on v2): it reads the constants each
declaration uses. v3 rebuilds its rules at the constant level, so they work for generic code that
lives in `Risch.GC` at the build (no blanket ban on `Risch.GC`):
- **Scope.** A declaration is checked iff its name (a private name read as its user name) is under
  the stack's namespace, it is declared in one of the generic stack's modules (at the build: the
  `Defs` modules A.2–A.5 replace in place, and the generic-proof modules of K0-2b), and it is not an
  allowlisted ℚ wrapper. The allowlist is **exact names**; a wrapper's own auxiliary declarations go
  with it, nothing else nested under it. So ℚ wrappers that sit beside the generic code in the same
  module and namespace are excluded one by one, and everything else there is checked.
- **I1:** no constant **defined in an implementation module** (`Risch.NumField.*`, `Risch.Fac.*`,
  `Risch.AlgC.F2.*`, CompPoly's `Fields.Extension.*`), no ℚ-only name of the stack (`PQ`, `pX`, `pC`,
  `ofList`, `checkIrrQ`, `checkIrrQZ`, `IrrCert`), and no allowlisted wrapper.
- **I2:** no constant of a generic structure's namespace (type, `mk`, projections, recursors, the
  definitions under it) whose `K` argument reduces (`whnf`) to `ℚ`: the default leak, seen through an
  abbreviation or `id`.
- **I3:** a definition (data) uses no `ℚ` at all (`Rat`, `Rat.*`), so reductions go through the
  degree-1-prime service, not `.num`/`.den`. Theorems may mention `ℚ` (statements about `ℚ ⊆ K`).
- **I4:** no `@[implemented_by]` or `@[extern]` on a checked declaration.
- I1 and I2 also apply to the closure: the Risch constants outside the scope that a checked
  declaration uses, transitively. `optParam` defaults (the structures' `K := ℚ`) are not uses.

Controls (rules 9, 9b; output in §9), each a permanent test: v2's N1–N6; the re-review's six probes
the lead named, X1 (a private declaration), X1b (`Curve.mk` at `ℚ`), X2 (an abbreviation of `ℚ`), X6 (a
leak in a constant outside the namespace), X4 (CompPoly `Ext` arithmetic), X9 (nesting under an
allowlisted wrapper); and X3 (`id ℚ`), X5 (F1's `berlekamp`, now refused by module, not by the
`Risch.GC` ban), X7 (`Poly ℚ` spelled out), X8 (`.num`/`.den`), X10 (through a `partial def`), X11
(`@[implemented_by]`); positive controls P1 (a ℚ wrapper by exact name) and P2 (a generic definition
through the interfaces only). It is a trust-base script: its self-test joins `fullsuite.sh` and
`ci.yml` in the build's merge (checklist item 14), and its exact lists come to the lead then.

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
accelerator), so no signed-off definition changes. **Target: within 3× of `ℚ`, not a blocker** (the
lead's decision (3) on v0): measure and record, with proved-equal fast versions to follow if needed.

**The kernel lane (review M-1).** `@[specialize]` and `@[csimp]` change compiled and interpreted
code only. `decide +kernel` (`Test/Kernel/G5NonVac{K,Tor}`, `ExitExamples`) reduces the definitions
themselves. If K0-2a or K0-3 slows the kernel files, the remedy is ℚ-monomorphic entry points proved equal
to the generic ones, or a recorded slowdown within their limits. Trigger T1 (§8) watches them.

## 6. The spike K0-1 (the lead's decision (4) on v0; 2026-11-23)

**Scope.** In a scratch worktree at `main` (`~/scratch/k0-scope/wt-spike`; diff
`~/scratch/k0-scope/spike-K0-1.diff`, 9 files, +108/−80), ADR 0025's executable layer was made
generic in `{K : Type} [Field K] [DecidableEq K]`: the list and matrix helpers, `Curve`,
`OrderBasis`, `MaxCert`, `Mat`, `denExcept` … `Curve.atInf`, the place series helpers and
`numPolyL`. `PlaceW`, `checkPlace`, `checkFibre` and ADR 0029's layer were not in the spike;
Appendix A now covers them.

**The design that kept breakage small (adopted, decision (3) on v1):**
1. **Default parameters, not renamed types.** `structure Curve (K : Type := ℚ) …` (likewise
   `OrderBasis`, `MaxCert`, `Mat`, `SZ`). `Curve` still means `Curve ℚ`, every `Curve.*` name keeps its
   namespace, and dot notation still resolves. The first try, `CurveK` with
   `abbrev Curve := CurveK ℚ`, broke 42 name references and every `rw` through an alias.
2. **`pX`, `pC`, `ofList` stay ℚ-only**, with generic `pXK`, `pCK` (and `ofListK`) beside them, and
   `@[simp] pXK_rat : (pXK : Poly ℚ) = pX` and `pCK_rat` by `rfl` (review L-3), so ℚ proofs that
   mention `pX`/`pC` survive generic definitions that use `pXK`/`pCK`.

**The breaking proofs: 5 in the library, 2 test guards**, all by elaboration (type annotations,
simp names, one `congr 1` that timed out in `whnf`), none by mathematics. `lake build` was green
after them (5030 jobs), and all 439 top-level test files compiled (`Test/Kernel/` was not in that
count; the review compiled `G5NonVac{K,Tor}` on the spike: both pass). None of the fixed lemmas is
pinned by a statement check (review M-5).

**The ℚ-path cost** (under the gate lock, interpreted `#guard`s): `Test/Adr29Checks.lean` +6.6%,
`Test/GCChecks.lean` +68% (whole-file wall time, imports included; about 2.3–2.6× on evaluation
alone, the review's estimate). The review measured the tightest files on the spike: `G5NonVacTor`
+0.1%, `G5NonVacK` −1.0%, `Adr38Tests` +1.8%, `Adr38HGenus` +2.3%, memory unchanged.

**Checked under `run_tests.py`'s limits** (decision (2) on v1). On the spike worktree,
`python3 scripts/run_tests.py`: `parallel: 433 files (26 with budgets), 10 jobs, 1050 s; timed: 18
files sequential, 716 s`, `tests fail=0`, exit 0, max peak RSS 14,380 MB. No existing test crosses
its limit at the spike's scope. **K0-2a generalizes about twice the spike's scope** (the rest of
ADR 0025's layer, ADR 0029's layer, `PlaceW`, A.5), and **K0-3 the executable code of GCInt and G5**,
which the ADR 0038 files, `Adr45Checks`, `Adr43Checks`, `Adr35Checks`, `Adr32BChecks` and `G5NonVacK`
evaluate (re-review M-4: §6 and §7 agree). So the condition is re-checked at every K0-2a and K0-3 step:
trigger T1 (§8). The
slowdown is recorded as known debt 20 (Pending, branch `adr57-k0`; it exists only once K0's build
lands), with the fix: specialize the generic code at `ℚ`.

## 7. Stages and estimate (recalibrated)

**What this ADR signs off (re-review M-4):** K0-0 to K0-2b, K0-4 and K0-5, with Appendix A's
texts. **K0-3 is outside this sign-off.** It comes back as its own amendment, with the Lean texts of
GCInt's and G5's generic definitions (through the degree-1-prime service) and statements (G5-S8/S9,
the torsion decision over `K`, `exists_reduced`), and stops for sign-off before its build. Appendix
A's K0-3 items (A.1's `DegOnePrime*`, A.7's `exists_reduced`, A.8's `degOnePrimeQ`, A.11) are
previews. K0-3's estimate below is provisional.

**Calibration.** Generic proofs only where a number-field consumer needs them (decision (1) on v1).
The consumers and what they need (A.7):
- **number-field residues** (milestone 1's extension): places and fibres over `K` (S3–S9 over `K`),
  divisors, `L(D)`, `checkPrin` (D-S0–D-S9 over `K`), `checkPrin_complete`, the constant field (all
  K0-2b); and torsion over `K` (K0-3);
- **TD-S route (a):** the divisor stack over `K = ℚ(α)` and base change with its irreducibility
  (A.10; K0-2b); `exists_reduced` over `K`, which rests on G5's Riemann and reduction layers
  (re-review L-4; K0-3), and G5's K′ with `y_A ∈ ℤ_p`.

The factors: 0.85 for executable and tooling stages (milestone 1's build came in at 2,110 against
5,300–13,700); 2× for restated proofs (the bridge factor).

| stage | content | raw | factor | calibrated |
|---|---|---|---|---|
| K0-0 | known debt 5 | done | | done |
| K0-1 | the spike | done | | done |
| K0-2a | ADR 0025/0029's executable layers and A.5 generic in place (Appendix A.2–A.5 is the text), `PlaceWK` over `IrrCertSystem K W`, ℚ's `PlaceW` with its conversion lemmas (A.8–A.9c, proved in the draft) | 600–1,500 | 0.85 | 510–1,280 |
| K0-2b | the generic proofs of A.7 except `exists_reduced`, the ℚ statements as their instances; base change and its irreducibility (A.10) | 1,350–3,600 | 2× | 2,700–7,200 |
| K0-3 (provisional; its own amendment) | GCInt's and G5's executable code generic; G5 through `σ_p`; `NF P`'s `DegOnePrimeSystem` with its lemmas relating it to `σ_p`, and cofiniteness; the general Schur lemma and its corollaries; `exists_reduced` over `K` with G5's Riemann and reduction layers (re-review L-4: +800–2,000) | 2,750–7,200 | 2× | 5,500–14,400 |
| K0-4 | performance: the ℚ path specialized; `K ≠ ℚ` measured against the 3× target | 500–1,500 | 0.85 | 430–1,280 |
| K0-5 | the interface check (Appendix C, v3's rules and controls) and its self-test, the permanent compatibility test (A.9–A.9c), statement checks, the 134 guards over three fields | 500–1,400 | 0.85 | 430–1,190 |
| **total** | | **5,700–15,200** | | **9,570–25,350** |
| of which signed off here | K0-2a, K0-2b, K0-4, K0-5 | 2,950–8,000 | | 4,070–10,950 |

Conditional: if T1 fires on a kernel file, ℚ-monomorphic entry points proved equal (200–600 raw,
170–510 calibrated), in K0-4. v2's total was 5,100–13,700 raw (8,480–22,700 calibrated); the
increase is `exists_reduced`'s G5 layer (moved from K0-2b to K0-3) and the rebuilt interface check.

## 8. Stop triggers

The build stops and reports to the lead on any of these (the review's six, made operational, and T7):

- **T1. Test headroom (review M-1; approved, 2026-11-24).** At each K0-2a and K0-3 step (§4's
  porting order; re-review M-1), the curve-stack files with the least headroom are timed solo under
  the gate lock
  (`flock ~/scratch/ci-local/lock timeout 1800`), against `main`, peak RSS with
  `/usr/bin/time -f %M`: the six `Test/Adr38*` files (`Adr38Tests`, `Adr38HGenus`, `Adr38HGenus6`,
  `Adr38HGenus6b`, `Adr38CTests`, `Adr38FTests`; 155–174 s of 300 s in the latest gate, `c717b5bf`),
  `Test/Adr29Checks.lean` (77.8 s), GCInt's run files `Test/Adr45Checks.lean` (454.9 s of 720 s),
  `Test/Adr43Checks.lean` (345.8 s of 630 s), `Test/Adr35Checks.lean` (277.5 s of 600 s) and
  `Test/Adr32BChecks.lean` (85.1 s of 300 s) (re-review M-1: they `import Risch` and run `rischGC*`,
  which use the generalized definitions), and `Test/Kernel/G5NonVacK.lean` (207 s of 400 s,
  13.5 GB) and `Test/Kernel/G5NonVacTor.lean` (70.5 s of 300 s, 14.5 GB). The projected gate time is the latest
  gate time × (branch solo / `main` solo). **Stop** if any projected time exceeds 80% of its
  `run_tests.py` limit (e.g. 240 s of 300 s; 576 s of `Adr45Checks`'s 720 s, a solo ratio of
  1.27×), or a kernel file's peak exceeds its
  `RSS_MB` cap less 2,000 MB (18,000 of 20,000 MB). The measurements go into the build record, one
  row per step.
- **T2. A signed-off ℚ statement's text must change** beyond elaboration annotations (a
  `(… : PQ)`, a `(K := ℚ)`).
- **T3. A compatibility check fails** (A.9 at the build, `Test/K0Compat.lean`): a generic definition
  is not equal at `K = ℚ` to `main`'s frozen copy, by `rfl` or its stated lemma.
- **T4. Breaking proofs exceed 3× the spike's rate** (5 per about 40 generalized definitions): more
  than 15 broken library proofs per 40 definitions in a K0-2a step.
- **T5. TD-S route (a)'s prime needs a condition** that is neither cofinite nor `p ≡ 1 (mod n)`
  (§3 step 4), or K0-3's `NF P` reduction needs one. Then the recorded fallback (§3) is reopened.
- **T6. The estimate is exceeded by 1.5×** at a stage boundary (a stage's calibrated upper bound).
- **T7. A statement of this sign-off is false as stated at the build** (the lead's decision (2) on
  v2, for the three `_toK` lemmas, now proved; extended to every Appendix A statement in this
  sign-off, as the re-review suggested after finding K0-P2/K0-P3 false at `n = 1`).

## 9. Pre-sign-off checklist (CLAUDE.md)

### Item 1: rule 9c

| input | of | kind | from where |
|---|---|---|---|
| `K = NF P` | every `K`-statement and checker over `NF P` | problem data | computed by the run from `f`: `P` from the residues' `μ` (B-D3: "constant fields come from the runs' μ"), never supplied |
| the curve over `K` | checkers, statements | problem data | `Curve.baseChange K C` of the curve computed from `f`, or the run's own curve over `K` |
| `S : IrrCertSystem K W` | checkers | a service (code), not data | `irrCertNF P` (B-S3 from F2) or `irrQZ`; every statement holds for any `S` (it uses `S.sound` only) |
| the `W` witnesses (`πIrr`, `μIrr`) | `checkPlaceK` | witnesses | checked by `S.check` |
| `PlaceWK`, `FibreWK`, `WSuppK`, `SRepK`, `OrderBasis`, `MaxCert`, `LCert`, `PCert`, `Mults` | checkers | witnesses | as in ADR 0025/0029/0038 C0 (unchanged roles) |
| `FactorSystem K` | producers, completeness proofs | a service | F1's `factorSystemQ`, F2's `factorSystemNF` |
| the prime `p` and its root `r` | G5 over `K` (K0-3) | computed | `DegOnePrimeSystem.find B n`: the least prime past the bound `B` with `p ≡ 1 (mod n)` (canonical, decidable conditions); `B`, `n` computed from `f` (§3 step 3) |
| `σ`, `σ_p` | the meaning (realizations, `DegOnePrime.Realizes`) | not an input | noncomputable, in proofs only |
| `θ`, `F`, `h`, `k` (route (a)) | the existence proof of §3 | not an input | proof only (review L-2) |

No problem data is supplied.

### Item 2: degenerate settings

Machine-checked rows are Appendix B guards (Part 3 unless noted).

| setting | result | evidence |
|---|---|---|
| `NF P` with `deg P = 1` | not representable: `nfParams` needs `2 ≤ deg P`; `K = ℚ` is the ℚ path (`irrQZ`) | Part 1 (every ℚ guard through the generic checkers) |
| the generic stack over `K ⊋ ℚ` on ℚ data (base change) | agrees with ℚ wherever `π` and `μ` stay irreducible over `K` | Part 2, 2b: honest `checkMax`, places, fibres, `L(D)`, `checkPrin` over `ℚ(√2)`, `ℚ(i)`, `ℚ(∛15)` pass |
| splitting fibres | refused over `K` (correct: the ℚ-place is not a place over `K`) | Part 2: `x² − 2` over `ℚ(√2)` (accepted over ℚ and `ℚ(i)`); `z³ − 15` over `ℚ(∛15)` (the `μ` check alone). The spike's `z² + z + 1` over `ℚ(√−3)`, `z³ − 2` over `ℚ(∛2)` join at K0-5 |
| zero curve `y² = 0` over `K` | no maximality certificate passes | `!checkMax (⟨2, [0, 0]⟩ : Curve (NF P2)) …` |
| `g = 0`, non-monic irreducible `g` for the factor-derived check | refused (B-D1's completeness is for monic `g`; the witnesses' `μ`, `π` are monic) | `!(irrCertNF P2).check 0 ()`, `!… (C 2 * (X² + 1)) ()` |
| `g = 0` for `irrQZ` | refused | `!irrQZ.check 0 (irrQZ.produce 0)` |
| characteristic `p` | excluded: `[CharZero K]` on every statement (A.6–A.7); the executable layer is characteristic-free | hypothesis |
| degenerate witnesses (`default` `MaxCert`, `e = 0`, empty `ys`, `c = 0`, `k = 0`, `p = 1`) | refused | Part 1 (ADR 0025's, through the generic checkers) |
| `find B n` with `n = 1`, `B = 0` | `p = 2` | `(degOnePrimeQ.find 0 1).p == 2` |
| `n = 1` in the Schur corollaries | v2's K0-P2/K0-P3 concluded `p % n = 1`, false at `n = 1` (the re-review's machine-checked negations); v3 states `p % n = 1 % n` | statement fix (A.11) |
| an arbitrary `S` (more general than the call sites) | the statements use only `S.sound`; Appendix B runs two different `S` (`irrQZ`, `irrCertNF`) | Parts 1, 2 |
| zero derivation | not applicable (no derivation in K0) | |

### Item 3: honest-input controls

Every reject exit has an accepted honest input: Part 1 ports ADR 0025's and 0029's honest controls
(every `checkMax`/`checkPlace`/`checkFibre`/`checkL`/`checkPrin`/`checkRed` acceptance); Part 2's
base-changed honest data pass over each field where they should; `irrQZ` accepts `z² − 2` and
`z³ − 15` through its producer; `irrCertNF P2` accepts `X² + 1`.

### Item 4: no unstated signatures

Appendix A states every generic definition and statement of this sign-off (and K0-3's as previews).
Its sorried items are statements: A.6's `irreducible_atInf`, `atInf_equiv`; A.7; A.10's
`toPoly_baseChange`, `irreducible_baseChange_superF`; and the K0-3 previews (A.11's three Schur
lemmas, `degOnePrimeQ`'s `realizes` and `cofinite`). Proved in the draft (standard axioms): `irrQZ`;
the six checker conversions `checkPlace_toK` … `checkRed_toK`; A.9c's `checkMults_toK`,
`repFibre_toK`, `repS_toK`, `precAtLeast_toK`, `checkRepOld_toK`, `placeAt_toK`, `xSeries_toK`,
`isExpansion_toK`, `placeIs_toK`; `detAux_eq`, `mdet_eq`, `checkMaxAt_eq`, `checkMax_eq`; the
`findPrime` lemmas; `exists_realization`; the simp lemmas `pXK_rat`, `pCK_rat`, `ofListK_rat`.

### Item 5: path coverage

K0 changes no run. Its target class is the checker path over `K`: support → fibres → places →
maximality → `L(D)` → principal divisors → reducedness. Appendix B Part 2b runs it end to end over
`ℚ(i)` on real data: the cusp's support with three fibres and the fibre at infinity, `L(D)` for two
divisors and for `10·c0`, and the Picard curve's principal divisor `(x)` (`checkPrin`, which runs
`checkSupp`, every fibre's places and the orders). The runs that produce witnesses over `K` are
K0-3's and the residue milestone's.

### Item 6: stand-ins

**Stand-in (temporary):** Part 2's witnesses over `K` are ℚ producer output base-changed, not output
of a producer over `K`. Before K0-3's completeness sign-off, the same path test re-runs with
witnesses produced over `K` (F2-factored fibres), including a fibre that splits over `K`.

### Item 7: failure-site table

| failure site | excluded by |
|---|---|
| a place witness over `K` whose fibre polynomial `π` is reducible over `K` is accepted | `place_ideal`, `exists_expansion` (both through the system's `sound` field) |
| a residue polynomial `μ` reducible over `K` (a splitting fibre) is accepted, and a fibre's place list is wrong | `fibre_complete`, `fibre_complete_atInf` |
| a generic definition differs from `main`'s at `K = ℚ`, changing a ℚ statement's meaning | `checkMaxAt_eq`, `checkMax_eq`, `detAux_eq`, `checkPlace_toK`, `checkFibre_toK`, `checkSupp_toK`, `checkL_toK`, `checkPrin_toK`, `checkRed_toK`, `repS_toK`, `checkRepOld_toK`, `precAtLeast_toK`, `isExpansion_toK`, `placeIs_toK` |
| ℚ's fast path is unsound or incomplete as a certificate system | `checkPlace_toK` (ℚ's check is the generic one at `irrQZ`), `irreducible_of_checkIrrQZ`, `zcertOf_complete` (in `irrQZ`) |
| (K0-3, preview) the degree-1 prime is not prime, not past the bound, or not `≡ 1 (mod n)` | `findPrime_prime`, `findPrime_gt`, `findPrime_cong` |
| (K0-3, preview) the prime search does not terminate | `exists_prime_gt_mod`, `exists_prime_gt_root_mod_one`, `exists_prime_gt_pow_root`, `exists_prime_gt_dvd_eval` |
| a base-changed curve is not irreducible over `K(x)` (its function field not a field) | `irreducible_baseChange_superF` |
| no realization `σ` exists (the `K`-statements vacuous) | `exists_realization` |
| `L(D)` over `K` certified with a wrong basis, or `L(D) = 0` wrongly | `L_basis`, `L_eq_bot` |
| a principal-divisor or reducedness claim over `K` is wrong | `prin_sound`, `reduced_of_check`, `reduced_unique`, `reduced_principal` |
| the constant field is larger than `K` | `constField_eq` |
| an honest principal divisor over `K` has no certificate (incompleteness) | `checkPrin_complete` |
| (K0-3, preview) TD-S route (a) finds no reduced representative over `K` | `exists_reduced` |

`python3 scripts/check_failure_sites.py notes/decisions/0057-k0-generic-stack.md --section "Item 7"
--draft ~/scratch/adr57/AppADraft.lean --root .` (run from the worktree):

```
ok   row a place witness over `K` whose fibre polynomial `π` is reducible over `K` is accepted: place_ideal, exists_expansion, sound
ok   row a residue polynomial `μ` reducible over `K` (a splitting fibre) is accepted, and a fibre's place list is wrong: fibre_complete, fibre_complete_atInf
ok   row a generic definition differs from `main`'s at `K = ℚ`, changing a ℚ statement's meaning: checkMaxAt_eq, checkMax_eq, detAux_eq, checkPlace_toK, checkFibre_toK, checkSupp_toK, checkL_toK, checkPrin_toK, checkRed_toK, repS_toK, checkRepOld_toK, precAtLeast_toK, isExpansion_toK, placeIs_toK
ok   row ℚ's fast path is unsound or incomplete as a certificate system: checkPlace_toK, irrQZ, irreducible_of_checkIrrQZ, zcertOf_complete, irrQZ
ok   row (K0-3, preview) the degree-1 prime is not prime, not past the bound, or not `≡ 1 (mod n)`: findPrime_prime, findPrime_gt, findPrime_cong
ok   row (K0-3, preview) the prime search does not terminate: exists_prime_gt_mod, exists_prime_gt_root_mod_one, exists_prime_gt_pow_root, exists_prime_gt_dvd_eval
ok   row a base-changed curve is not irreducible over `K(x)` (its function field not a field): irreducible_baseChange_superF
ok   row no realization `σ` exists (the `K`-statements vacuous): exists_realization
ok   row `L(D)` over `K` certified with a wrong basis, or `L(D) = 0` wrongly: L_basis, L_eq_bot
ok   row a principal-divisor or reducedness claim over `K` is wrong: prin_sound, reduced_of_check, reduced_unique, reduced_principal
ok   row the constant field is larger than `K`: constField_eq
ok   row an honest principal divisor over `K` has no certificate (incompleteness): checkPrin_complete
ok   row (K0-3, preview) TD-S route (a) finds no reduced representative over `K`: exists_reduced
failure-site check passed (13 rows, draft /home/claude/scratch/adr57/AppADraft.lean)
exit 0
```

Not statement-excludable, so outside the table: the `K := ℚ` default leaking into generic code, and
an implementation used by generic code (Appendix C, I1/I2, with its controls); the ℚ-path slowdown
(§8, T1).

### Item 8: mutation table (shared harness)

Spec `~/scratch/adr57/mutants.json` (draft `AppADraft.lean`, tests `AppBTests.lean`; the 20 proved helpers `sorry`d, among them v3's `_toK` and A.9c lemmas; mutants from `mutants_src.py`). Command, from the worktree:

`nice -n 19 python3 scripts/mutate_common.py ~/scratch/adr57/mutants.json --root . --strict-listings --timeout 900`

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (56.2 s, peak 5232 MB)
G1 checkPlaceK: pi's irreducibility dropped: 4 #guard failures, 0 other errors -> caught
G2 checkPlaceK: mu's irreducibility dropped: 4 #guard failures, 0 other errors -> caught
G3 checkPlaceK: Hensel derivative weight i -> 1: 78 #guard failures, 0 other errors -> caught
G4 checkFibreK: sum e f == n -> <= n: 3 #guard failures, 0 other errors -> caught
G5 checkFibreK: separator order at P_i strict -> weak: 3 #guard failures, 0 other errors -> caught
G6 checkMaxAt: disc = a w dropped: 2 #guard failures, 0 other errors -> caught
G7 checkMax: cofactor constant dropped: 2 #guard failures, 0 other errors -> caught
G8 recip: k + 1 -> k + 2 terms: 36 #guard failures, 2 other errors -> caught
G9 sevalQ: Horner order reversed: 90 #guard failures, 1 other errors -> caught
G10 irrQZ: the ZCert half dropped: 2 #guard failures, 2 other errors -> caught
G11 irrQZ: producer gives no ZCert: 2 #guard failures, 1 other errors -> caught
G12 degOnePrimeQ: residue num only: 1 #guard failures, 0 other errors -> caught
G13 degOnePrimeQ: congruence dropped from the search: 2 #guard failures, 0 other errors -> caught
G14 baseChange: coefficients not mapped (zero): 15 #guard failures, 0 other errors -> caught
G15 checkSuppK: distinct fibre polynomials dropped: 1 #guard failures, 0 other errors -> caught
G16 checkLK: K4 (N S = h delta I) dropped: 1 #guard failures, 0 other errors -> caught
G17 checkLK: K5 left inverses dropped: 5 #guard failures, 0 other errors -> caught
G18 checkPrinK: a * a^-1 = 1 dropped: 1 #guard failures, 0 other errors -> caught
G19 checkRedK: residue degree 1 dropped: 2 #guard failures, 0 other errors -> caught
G20 checkRedK: d_j < 0 -> <= 0: 2 #guard failures, 0 other errors -> caught
G21 checkPlaceK: uniformizer order == -> >=: 3 #guard failures, 0 other errors -> caught
G22 ordFin: order off by one: 11 #guard failures, 0 other errors -> caught
G23 checkPlaceK: residue generator value dropped: 3 #guard failures, 0 other errors -> caught
G24 checkLK: K2 membership at finite places dropped: 3 #guard failures, 0 other errors -> caught
summary: 24 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

Every mutant is caught by a `#guard` (24 of 24, none equivalent or listed; unchanged from v2 on the v3 draft). The "other errors" are the compatibility and conversion checks (A.9) breaking as well, which the harness does not count. The Mathlib-side definitions (A.6) and the statements (A.7, A.10, A.11) are meanings, not executable; they have no proofs yet, so the proofs-on mode (rule 8) has nothing to run: their mutation table is due at K0-2b, when the proofs exist.
### Item 10: non-vacuity

`exists_realization` (proved): every algebraic `K` has a realization `σ : K →+* AlgebraicClosure ℚ`.
The checkers' hypotheses are satisfiable over `K`: Appendix B Part 2 and 2b pass real certificates
over three number fields.

### The compatibility checks (review M-5) and their negative controls

A.9 compares the generic definitions at `K = ℚ` with `main`'s (live here; frozen verbatim in
`Test/K0Compat.lean` at the build): `rfl` for the list, matrix and series helpers, `recip`,
`Curve.Valid`, `infExp`, `atInf`, and (A.9c, re-review L-2) `zget`, `zadd`, `numPolyL`, `colN`,
`powB`, `prodCoords`, `superF`; `detAux_eq` by induction and then `mdet_eq`, `checkMaxAt_eq`,
`checkMax_eq` (the review's item 4); and the conversion lemmas (A.8–A.9c), with `SRep.toK`. Negative controls
(`~/scratch/adr57/compat_neg.py`): each deliberately wrong generic definition fails its own check.

`python3 ~/scratch/adr57/compat_neg.py`:

```
PASS | R1 recip with k + 2 terms (the review recipBad) | error lines: [1095, 1108, 1141, 1173, 1194, 1272] | at the expected check: [1095]
     1095 example : (recip (K := ℚ)) = GC.recip := rfl
     1108 example (C : GC.Curve) : Curve.ofGC C.atInf = (Curve.ofGC C).atInf := rfl
     1141 have ha : (Curve.ofGC C).atInf = Curve.ofGC C.atInf := rfl
     1173 have hic : infCoords (Curve.ofGC C) (OrderBasis.ofGC B) = GC.infCoords C B := rfl
     1194 have hoi : ∀ δ w u, ordInf (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) u = GC.ordInf C B δ w u := fun 
     1272 rw [show (Curve.ofGC C).atInf = Curve.ofGC C.atInf from rfl, ← checkFibre_toK]
PASS | R2 detAux with the sign pattern flipped (needs the induction, not rfl) | error lines: [1115] | at the expected check: [1115]
     1115 | cons r rs ih => simp only [detAux, GC.detAux, ih]
PASS | R3 smul' truncation T + 1 | error lines: [1063, 1073, 1097, 1099, 1100, 1161, 1193] | at the expected check: [1097]
     1063 rfl
     1073 rfl
     1097 example : (smul' (K := ℚ)) = GC.smul' := rfl
     1099 example : (sevalQ (K := ℚ)) = GC.sevalQ := rfl
     1100 example : (zmul (K := ℚ)) = GC.zmul := rfl
     1161 fun _ _ _ _ => rfl
     1193 have hof : ∀ δ w u, ordFin (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) u = GC.ordFin C B δ w u := fun 
all controls behave
exit 0
```

### The interface check's controls (Appendix C)

On the draft (Appendix A followed by Appendix C): `interface check passed: 436 declarations in scope under Risch.K0Draft` (the count includes auxiliary declarations: matchers, projections, derived instances). `python3 ~/scratch/adr57/ifneg.py` (each control appended to the draft before the check):

```
PASS | N1 direct use of an implementation module (NF arithmetic) | refused | other errors: 0
PASS | N2 NF.inv called in generic code | refused | other errors: 0
PASS | N3 re-export through a neutral name outside NS | refused | other errors: 0
PASS | N4 re-export through a ℚ wrapper of NS (irrQZ) | refused | other errors: 0
PASS | N5 bare Curve in generic code (the K := ℚ default) | refused | other errors: 0
PASS | N6 bare OrderBasis in a generic statement | refused | other errors: 0
PASS | X1 a private declaration with a bare Curve, used by a generic one | refused | other errors: 0
PASS | X1b Curve.mk at ℚ in a generic declaration | refused | other errors: 0
PASS | X2 Curve applied to an abbreviation of ℚ | refused | other errors: 0
PASS | X6 a bare-Curve constant outside NS, used by generic code | refused | other errors: 0
PASS | X4 CompPoly Ext arithmetic (NF P's representation) in generic code | refused | other errors: 0
PASS | X9 a declaration nested under an allowlisted wrapper (irrQZ.*) using NF | refused | other errors: 0
PASS | X3 Curve applied to (id ℚ) | refused | other errors: 0
PASS | X5 F1 internal (berlekamp) in generic code, without the Risch.GC ban | refused | other errors: 0
PASS | X7 Poly ℚ spelled out in a generic definition | refused | other errors: 0
PASS | X8 Rat.num/den in a generic definition | refused | other errors: 0
PASS | X10 an implementation reached through a partial def outside NS | refused | other errors: 0
PASS | X11 @[implemented_by] on a generic definition | refused | other errors: 0
PASS | P1 a ℚ wrapper (allowlisted by exact name) using zcertOf passes | accepted | other errors: 0
PASS | P2 a generic definition through the interfaces only passes | accepted | other errors: 0
all controls behave
exit 0
```

## 10. For the lead's confirmation (confirmed, 2026-11-24: see the status)

v2's three questions are closed by the lead's decisions of 2026-11-24 (quoted above). The lead asked
for a short confirmation of:
1. **Re-review M-3:** Appendix C's v3 rules (scope by namespace, module and exact allowlist; I1 by
   defining module; I2 with `whnf` on the type argument, on the closure too; I3 no `ℚ` in data
   definitions; I4 no `implemented_by`/`extern`) and its controls (§9).
2. **Re-review M-4:** the sign-off boundary (§7: K0-3 outside, its own amendment with texts), and
   the stage split (§4's porting order, §6, §7: GCInt's and G5's executable code is K0-3's).

## Appendix A: the Lean texts (draft v3, `Risch.K0Draft`; `~/scratch/adr57/AppADraft.lean`)

Compiles against `main` (`7d92f795`, the branch's merge of `origin/main`) with
`lake env lean`: no error; the sorried declarations are the statements listed in §9 item 4.
v3's changes: A.3's extra `BEq` binders dropped; `DegOnePrimeSystem.cofinite`; K0-P2/K0-P3 fixed;
the three `_toK` proofs (the re-review's, `out/P2-proved.lean`); A.9c; the K0-3 preview markings;
generated docstrings say `K`.
Generated by `~/scratch/adr57/gen/assemble.py` from `gen/skeleton.lean` and `main`'s sources
(`gen/gen.py`'s fixed rewriting, A.2–A.5).

```lean
import Risch.GC.Div.G4c
import Risch.G5.RepDefs
import Risch.G5.Defs
import Risch.Fac.Instances
import Risch.AlgC.F2.Deliver
import Risch.NumField.PlaceIrr
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# ADR 0057 (K0) Appendix A, draft v3: the generic curve stack's definitions and statements

A namespaced draft (`Risch.K0Draft`) that compiles against `main`, so the generic texts can be
signed off before the build (review H-1). In the build these replace the ℚ definitions in place
(`Risch.GC`, with the default type parameter `K := ℚ`); here they live beside them, so main's
definitions are reachable as `GC.*` for the compatibility checks (A.9, review M-5).

The executable parts (A.2–A.5) are generated from main's text by `~/scratch/adr57/gen/gen.py`
(`PQ → Poly K`, `Mat → Mat K`, `pX/pC → pXK/pCK`, `List ℚ → List K`, the witness structures with
`K` and the irreducibility witness type `W`, and `checkIrrQZ … → S.check …`); nothing else in their
bodies changes. Statements carry `sorry` (allowed in a scratch draft; none of this goes to `main`
as is).

Sections:
* A.1 the carrier and the services (`IrrCertSystem` for checkers, `FactorSystem` for producers,
  `DegOnePrime` for reduction at a degree-1 prime, review M-2);
* A.2–A.5 the executable layers of ADR 0025, 0029 and 0038 C0/C4, generic;
* A.6 the Mathlib side, generic;
* A.7 the generic statements a number-field consumer needs (decision (1) on v1);
* A.8 ℚ's fast path as an `IrrCertSystem` and the `PlaceW` conversion (review M-3);
* A.9 the `K = ℚ` compatibility checks (review M-5; the draft of the permanent test);
* A.10 base change `Curve ℚ → Curve K` and its irreducibility source (review M-2 (c));
* A.11 the Schur lemmas (review M-4, L-1, L-2) and non-vacuity of realizations.

**Outside this sign-off (re-review M-4): K0-3's texts**, included as previews only: A.1's
`DegOnePrime`, `DegOnePrime.Realizes`, `DegOnePrimeSystem`; A.7's `exists_reduced`; A.8's
`degOnePrimeQ` and its helpers; A.11's Schur lemmas. K0-3 restates them in its own amendment, with
the generic G5 and GCInt texts, and stops for sign-off before its build.
-/

set_option linter.unusedSectionVars false

namespace Risch.K0Draft

open CompPoly
open Risch.AlgC (IrrCertSystem FactorSystem)
open Risch.GC (Mults)

/-! ## A.1 Carrier, structures, services -/

/-- ℚ's polynomials (the ℚ-only names stay ℚ-only, design choice 2). -/
abbrev PQ := Poly ℚ

abbrev Mat (K : Type := ℚ) [Zero K] := List (List (Poly K))
abbrev SZ (K : Type := ℚ) [Zero K] := List (List (Poly K))

/-- **K0-E1 (G1-E1, generic).** `f = yⁿ + Σ_{i<n} lowᵢ(x) yⁱ` over `K[x]` (review L-3: `[Zero K]`). -/
structure Curve (K : Type := ℚ) [Zero K] where
  n : ℕ
  low : List (Poly K)
deriving Inhabited

/-- **K0-E3 (G1-E3, generic).** -/
structure OrderBasis (K : Type := ℚ) [Zero K] where
  num : List (List (Poly K))
  den : List (Poly K)
deriving Inhabited

/-- **K0-E4 (G1-E4, generic).** The fields and their meaning are G1-E4's. -/
structure MaxCert (K : Type := ℚ) [Zero K] where
  one : List (Poly K)
  m : List (List (List (Poly K)))
  p : Poly K
  e : ℕ
  a : Poly K
  a₂ : Poly K
  w : Poly K
  al' : Poly K
  be' : Poly K
  s : Poly K
  t : Poly K
  U : Mat K
  V : Mat K
  Vi : Mat K
  d : List (Poly K)
  g : List (Poly K)
  h : List (Poly K)
  al : List (Poly K)
  be : List (Poly K)
  k : ℕ
  Cw : List (List (List (Poly K)))
  Psi : Mat K
  R : Mat K
deriving Inhabited

/-- **K0-E6 (G2-E6, generic).** A place witness over `K`: G2-E6's fields, with the two
irreducibility witnesses of type `W` (checked by an `IrrCertSystem K W`). ℚ's `PlaceW` keeps its
four fields `πIrr, πZ, μIrr, μZ` and converts (A.8). -/
structure PlaceWK (K : Type) [Zero K] (W : Type) where
  πIrr : W
  μ : Poly K
  μIrr : W
  α : Poly K
  e : ℕ
  c : Poly K
  cinv : Poly K
  ys : List (Poly K)
  M : ℕ
  z0 : Poly K
  dinv : Poly K
  unif : List (Poly K)
  resgen : List (Poly K)
deriving Inhabited

/-- **K0-E7 (G2-E7, generic).** -/
structure FibreWK (K : Type) [Zero K] (W : Type) where
  π : Poly K
  places : List (PlaceWK K W)
  sep : List (List (Poly K))
deriving Inhabited

/-- **K0-D9 (G3-D9, generic).** `Mults` has no field in it and is main's. -/
structure WSuppK (K : Type) [Zero K] (W : Type) where
  fins : List (FibreWK K W)
  inf : FibreWK K W
deriving Inhabited

/-- **K0-D10 (G3-D10, generic).** The left inverses have entries in `K`. -/
structure LCert (K : Type := ℚ) [Zero K] where
  N : Mat K
  d : List ℤ
  S : Mat K
  dexp : List ℕ
  hexp : List ℕ
  gexp : List ℕ
  L : List (List (List K))
  Linf : List (List K)
deriving Inhabited

/-- **K0-D12 (G4-D12, generic).** -/
structure PCert (K : Type := ℚ) [Zero K] where
  u : List (Poly K)
  aexp : List ℕ
  u' : List (Poly K)
  aexp' : List ℕ
deriving Inhabited

/-- **K0-C0 (C0-D1, generic).** -/
structure SRepK (K : Type) [Zero K] (W : Type) where
  fin : List (Option (List (PlaceWK K W)))
  inf : Option (List (PlaceWK K W))
deriving Inhabited

/-- **K0-R1 (review M-2 (a); K0-3's, preview). Reduction at a degree-1 prime, computable.** A prime `p`, a test
of `p`-integrality and the residue in `ZMod p`. Over `NF P` the implementation (K0-3) is a root
`r` of `P` mod `p`, `p` past the bounds of L-1; generic code (G5 over `K`) reduces through this
interface only (decision 5), never through `NF`'s representation. -/
structure DegOnePrime (K : Type) where
  p : ℕ
  isInt : K → Bool
  res : K → ZMod p

/-- **K0-R1.** Its meaning: an embedding `σ_p : K →+* ℚ_p` (noncomputable, part of the proof only)
under which `isInt` is `‖σ a‖ ≤ 1` and `res` is reduction of `σ a`. -/
structure DegOnePrime.Realizes {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) : Prop where
  isInt_iff : ∀ a, R.isInt a = true ↔ ‖σ a‖ ≤ 1
  res_eq : ∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a

/-- **K0-R2 (review M-2 (a), M-4; K0-3's, preview). The service:** for every bound `B` and modulus `n ≥ 1`, a
degree-1 prime `p > B` with `p ≡ 1 (mod n)`, realized by some `σ_p`. Its existence for `NF P` is the
general Schur lemma (A.11, `exists_prime_gt_root_mod_one`), applied to `P` and `Φ_n`. -/
structure DegOnePrimeSystem (K : Type) [Field K] where
  find : ℕ → ℕ → DegOnePrime K
  prime : ∀ B n, (find B n).p.Prime
  gt : ∀ B n, B < (find B n).p
  cong : ∀ B n, 0 < n → (find B n).p % n = 1 % n
  realizes : ∀ B n, letI : Fact (find B n).p.Prime := ⟨prime B n⟩
    ∃ σ : K →+* ℚ_[(find B n).p], (find B n).Realizes σ
  /-- Re-review L-3: every nonzero element is a `p`-unit at all service primes past some bound (the
  termination and completeness of G5's prime search over `K`). -/
  cofinite : ∀ n (a : K), a ≠ 0 → ∃ B₀, ∀ B, B₀ ≤ B →
    (find B n).isInt a = true ∧ (find B n).res a ≠ 0

/-! ## A.2 Helpers and G1 (ADR 0025's executable layer), generic -/

section GenericK
variable {K : Type} [Field K] [DecidableEq K]

def pXK : Poly K := CPolynomial.X
def pCK (a : K) : Poly K := CPolynomial.C a

/-- A polynomial from its coefficient list (ascending), over `K`. -/
def ofListK (cs : List K) : Poly K := ((List.range cs.length).map fun i => pCK (cs.getD i 0) * pXK ^ i).sum

/-- Review L-3: the ℚ names agree with the generic ones by `rfl`. -/
@[simp] theorem pXK_rat : (pXK : Poly ℚ) = GC.pX := rfl
@[simp] theorem pCK_rat (a : ℚ) : pCK a = GC.pC a := rfl
theorem ofListK_rat (cs : List ℚ) : ofListK cs = GC.ofList cs := rfl

/-- Lists of polynomials as polynomials in a second variable (`y`, `Z` or `t`). -/
def lget (u : List (Poly K)) (i : ℕ) : (Poly K) := u.getD i 0

def ladd (u v : List (Poly K)) : List (Poly K) :=
  (List.range (max u.length v.length)).map fun i => lget u i + lget v i

def lneg (u : List (Poly K)) : List (Poly K) := u.map (- ·)

def lscale (a : (Poly K)) (u : List (Poly K)) : List (Poly K) := u.map (a * ·)

def lmul (u v : List (Poly K)) : List (Poly K) :=
  (List.range (u.length + v.length - 1)).map fun k =>
    ((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum

/-- Equality as polynomials (trailing zeros ignored), compared up to length `n`. -/
def leqN (n : ℕ) (u v : List (Poly K)) : Bool :=
  (List.range n).all (fun i => lget u i == lget v i) && u.length ≤ n && v.length ≤ n

/-- `u mod (yⁿ + Σ lowᵢ yⁱ)`, as a list of length `n`. -/
def yreduce (n : ℕ) (low : List (Poly K)) (u : List (Poly K)) : List (Poly K) :=
  let w := (List.range (u.length - n)).foldl (fun w _ =>
      let d := w.length - 1
      let c := lget w d
      ladd (w.take d) (List.replicate (d - n) 0 ++ low.map fun a => -(c * a))) u
  (List.range n).map (lget w)

def mget (A : (Mat K)) (i j : ℕ) : (Poly K) := (A.getD i []).getD j 0

def mmul (A B : (Mat K)) (r s c : ℕ) : (Mat K) :=
  (List.range r).map fun i => (List.range c).map fun j =>
    ((List.range s).map fun t => mget A i t * mget B t j).sum

def mid (n : ℕ) : (Mat K) := (List.range n).map fun i => (List.range n).map fun j => if i = j then 1 else 0

def meq (A B : (Mat K)) (r c : ℕ) : Bool :=
  (List.range r).all fun i => (List.range c).all fun j => mget A i j == mget B i j

/-- Laplace expansion along the first remaining row. -/
def detAux (a : ℕ → ℕ → (Poly K)) : List ℕ → List ℕ → (Poly K)
  | [], _ => 1
  | r :: rs, cols => ((List.range cols.length).map fun j =>
      (if j % 2 = 0 then (1 : (Poly K)) else -1) * a r (cols.getD j 0) * detAux a rs (cols.eraseIdx j)).sum

def mdet (A : (Mat K)) (n : ℕ) : (Poly K) := detAux (mget A) (List.range n) (List.range n)

/-- **G1-E1.** Validity: `n ≥ 2` and `n` lower coefficients. -/
def Curve.Valid (C : (Curve K)) : Bool := 2 ≤ C.n && C.low.length == C.n

/-- `Π_{k ≠ j} den_k` (`j = n`: the full product). -/
def denExcept (B : (OrderBasis K)) (n j : ℕ) : (Poly K) :=
  ((List.range n).filter (· ≠ j)).foldl (fun a k => a * lget B.den k) 1

def m3 (c : (MaxCert K)) (i j k : ℕ) : (Poly K) := lget ((c.m.getD i []).getD j []) k

/-- The product of two elements given by coordinates. -/
def cmul (c : (MaxCert K)) (n : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun s => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 c i j s).sum

/-- **G1-E4.** The local maximality check at `c.p` (no gcd, no factoring: multiplications,
comparisons, and remainders by `p` in (c4)). -/
def checkMaxAt (C : (Curve K)) (B : (OrderBasis K)) (c : (MaxCert K)) : Bool :=
  let n := C.n
  let num (j : ℕ) : List (Poly K) := B.num.getD j []
  let dall := denExcept B n n
  -- (c0) shape, nonzero denominators, det ≠ 0, 1 in the span
  C.Valid && B.num.length == n && B.den.length == n &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  mdet ((List.range n).map fun i => (List.range n).map fun j => lget (num j) i) n != 0 &&
  leqN n ((List.range n).foldl (fun acc j =>
      ladd acc (lscale (lget c.one j * denExcept B n j) (num j))) []) [dall] &&
  -- (c1) closure under multiplication
  (List.range n).all (fun i => (List.range n).all fun j =>
    leqN n (lscale dall (yreduce n C.low (lmul (num i) (num j))))
      (lscale (lget B.den i * lget B.den j) ((List.range n).foldl (fun acc k =>
        ladd acc (lscale (m3 c i j k * denExcept B n k) (num k))) []))) &&
  -- (c2) trace matrix, discriminant, p squarefree, cofactor coprime to p
  (let trb := (List.range n).map fun k => ((List.range n).map fun j => m3 c k j j).sum
   let T : (Mat K) := (List.range n).map fun i => (List.range n).map fun j =>
     ((List.range n).map fun k => m3 c i j k * lget trb k).sum
   mdet T n == c.a * c.w && c.a * c.a₂ == c.p ^ c.e && c.al' * c.w + c.be' * c.p == 1 &&
   c.s * c.p + c.t * CPolynomial.derivative c.p == 1 &&
   -- (c3) Smith witnesses
   meq (mmul (mmul c.U T n n n) c.V n n n)
     ((List.range n).map fun i => (List.range n).map fun j => if i = j then lget c.d i else 0) n n &&
   meq (mmul c.Vi c.V n n n) (mid n) n n &&
   (List.range n).all (fun i => c.p == lget c.g i * lget c.h i &&
     lget c.al i * c.p + lget c.be i * lget c.d i == lget c.g i)) &&
  -- generators G_j = (column j of V)·h_j
  (let G (j : ℕ) : List (Poly K) := (List.range n).map fun r => mget c.V r j * lget c.h j
   -- (c4) every product of k generators lies in pO
   (List.range (n ^ c.k)).all (fun code =>
     let idx := (List.range c.k).map fun t => code / n ^ t % n
     let prod := idx.foldl (fun acc j => cmul c n acc (G j)) c.one
     prod.all fun x => x % c.p == 0) &&
   -- (c5) Φ via Cw, and Ψ Φ = 1 + p R
   (List.range n).all (fun j => (List.range n).all fun mm =>
     let unit_mm := (List.range n).map fun t => if t = mm then (1 : (Poly K)) else 0
     leqN n (cmul c n unit_mm (G j))
       ((List.range n).map fun r => ((List.range n).map fun l =>
          mget c.V r l * lget c.h l * lget ((c.Cw.getD j []).getD mm []) l).sum)) &&
   (let Phi : (Mat K) := (List.range (n * n)).map fun jl =>
      (List.range n).map fun mm => lget ((c.Cw.getD (jl / n) []).getD mm []) (jl % n)
    meq (mmul c.Psi Phi n (n * n) n)
      ((List.range n).map fun i => (List.range n).map fun j =>
        (if i = j then (1 : (Poly K)) else 0) + c.p * mget c.R i j) n n))

/-- **G1-E4.** Global maximality: the local check with a nonzero constant cofactor. -/
def checkMax (C : (Curve K)) (B : (OrderBasis K)) (c : (MaxCert K)) : Bool :=
  checkMaxAt C B c && c.w.natDegree == 0 && c.w != 0

/-- `⌈deg aᵢ / (n − i)⌉` maximized: the scaling exponent of `y` at infinity. -/
def Curve.infExp (C : (Curve K)) : ℕ :=
  (List.range C.n).foldl (fun acc i =>
    let a := C.low.getD i 0
    if a == 0 then acc else max acc ((a.natDegree + (C.n - i) - 1) / (C.n - i))) 0

/-- `t^k · a(1/t)` for `deg a ≤ k` (coefficient reversal with padding). -/
def recip (a : (Poly K)) (k : ℕ) : (Poly K) :=
  ((List.range (k + 1)).map fun j => pCK (a.coeff (k - j)) * pXK ^ j).sum

/-- **G1-E5.** `f∞(t, w) = t^(n·E) f(1/t, w/t^E)`, `E = infExp`: the curve at infinity, computed
from `f` (rule 9c). Its places over `t = 0` are the places of `f` at `x = ∞`. -/
def Curve.atInf (C : (Curve K)) : (Curve K) :=
  ⟨C.n, (List.range C.n).map fun i => recip (C.low.getD i 0) ((C.n - i) * C.infExp)⟩

/-! ## A.3 G2 (places and fibres), generic; the checkers take an `IrrCertSystem` only (M-2 (d)) -/

/-- Elements of `K(θ) = K[z]/(μ)` as polynomials in `z`, reduced mod `μ`. Truncated series in
`t` are lists of such elements; polynomials in `Z` over series are lists of series. -/
def nred (μ a : (Poly K)) : (Poly K) := a % μ

def smul' (μ : (Poly K)) (T : ℕ) (u v : List (Poly K)) : List (Poly K) :=
  (List.range T).map fun k => nred μ (((List.range (k + 1)).map fun i => lget u i * lget v (k - i)).sum)

def sadd (T : ℕ) (u v : List (Poly K)) : List (Poly K) := (List.range T).map fun k => lget u k + lget v k

/-- `a(x(t))` for `a ∈ K[x]` (Horner), `x(t)` a truncated series. -/
def sevalQ (μ : (Poly K)) (T : ℕ) (a : (Poly K)) (xs : List (Poly K)) : List (Poly K) :=
  (List.range (a.natDegree + 1)).reverse.foldl (fun acc i =>
    sadd T (smul' μ T acc xs) [pCK (a.coeff i)]) []

def zget (u : (SZ K)) (i : ℕ) : List (Poly K) := u.getD i []

def zadd (T : ℕ) (u v : (SZ K)) : (SZ K) := (List.range (max u.length v.length)).map fun i => sadd T (zget u i) (zget v i)

def zmul (μ : (Poly K)) (T : ℕ) (u v : (SZ K)) : (SZ K) :=
  (List.range (u.length + v.length - 1)).map fun k =>
    (List.range (k + 1)).foldl (fun acc i => sadd T acc (smul' μ T (zget u i) (zget v (k - i)))) []

/-- The `t`-order of a truncated series (`T` if all coefficients vanish mod `μ`). -/
def sord (μ : (Poly K)) (T : ℕ) (s : List (Poly K)) : ℕ :=
  ((List.range T).find? fun k => nred μ (lget s k) != 0).getD T

variable {W : Type} [Inhabited W]

/-- `x(t) = α + c tᵉ`, truncated at `T`. -/
def PlaceWK.xs (w : (PlaceWK K W)) (T : ℕ) : List (Poly K) :=
  (List.range T).map fun k => (if k = 0 then w.α else 0) + (if k = w.e then w.c else 0)

/-- `G(t, Z) = f(x(t), Σ ysᵢ tⁱ + t^N Z)`, `t`-truncated at `T`. -/
def PlaceWK.G (C : (Curve K)) (w : (PlaceWK K W)) (T : ℕ) : (SZ K) :=
  let N := w.ys.length
  let yz : (SZ K) := [(List.range T).map (lget w.ys), (List.range T).map fun k => if k = N then 1 else 0]
  let xs := w.xs T
  (List.range (C.n + 1)).foldl (fun acc i =>
    let a := if i = C.n then (1 : (Poly K)) else C.low.getD i 0
    let ypow := (List.range i).foldl (fun p _ => zmul w.μ T p yz) [[1]]
    zadd T acc (ypow.map fun s => smul' w.μ T (sevalQ w.μ T a xs) s)) []

/-- The expansion of an element with coordinates `u` (over `K[x]`, basis `B`): numerator and
denominator series, `t`-truncated at `T` (the numerator uses the truncated `y`). -/
def PlaceWK.elemSeries (C : (Curve K)) (B : (OrderBasis K)) (w : (PlaceWK K W)) (T : ℕ) (u : List (Poly K)) :
    List (Poly K) × List (Poly K) :=
  let n := C.n
  let xs := w.xs T
  let yser := (List.range T).map (lget w.ys)
  let ypow (i : ℕ) := (List.range i).foldl (fun p _ => smul' w.μ T p yser) [1]
  let numPoly : List (Poly K) := (List.range n).foldl (fun acc j =>
    ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []
  let numS := (List.range n).foldl (fun acc i =>
    sadd T acc (smul' w.μ T (sevalQ w.μ T (lget numPoly i) xs) (ypow i))) []
  (numS, sevalQ w.μ T (denExcept B n n) xs)

/-- **G2-E6.** The place check. -/
def checkPlaceK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (π : (Poly K)) (w : (PlaceWK K W)) : Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  S.check π w.πIrr && S.check w.μ w.μIrr && 1 ≤ w.e &&
  nred w.μ (sevalQ w.μ 1 π [w.α]).head! == 0 &&
  nred w.μ (w.c * w.cinv) == 1 &&
  N ≤ w.M &&
  (let G := w.G C T
   G.all (fun s => (List.range w.M).all fun j => nred w.μ (lget s j) == 0) &&
   (let hZ : List (Poly K) := G.map fun s => lget s w.M
    let hv := (List.range hZ.length).foldl (fun (a : (Poly K)) (i : ℕ) => a + lget hZ i * w.z0 ^ i) 0
    let hd := (List.range hZ.length).foldl (fun (a : (Poly K)) (i : ℕ) => a + pCK (i : K) * lget hZ i * w.z0 ^ (i - 1)) 0
    nred w.μ hv == 0 && nred w.μ (hd * w.dinv) == 1)) &&
  -- uniformizer: ord = 1 (relative to the denominator), within the truncation
  (let (nu, de) := w.elemSeries C B T w.unif
   let o := sord w.μ T de
   o + 1 < N && sord w.μ T nu == o + 1) &&
  -- residue generator: value θ = z at t = 0
  (let (nu, de) := w.elemSeries C B T w.resgen
   let o := sord w.μ T de
   o < N && sord w.μ T nu ≥ o && nred w.μ (lget nu o - pXK * lget de o) == 0)

/-- **G2-E7.** The fibre check: every place checks (including `π`'s irreducibility), `deg π ∣ deg μᵢ`,
`Σ eᵢ·(deg μᵢ / deg π) = n`, and the separating elements (one per pair `i < j`, in
lexicographic order): order `≥ 1` at `Pᵢ`, order `0` at `Pⱼ`. -/
def checkFibreK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (fw : (FibreWK K W)) : Bool :=
  let r := fw.places.length
  let dπ := fw.π.natDegree
  let pairs := (List.range r).flatMap fun i => ((List.range r).filter (i < ·)).map fun j => (i, j)
  fw.places.all (fun w => checkPlaceK S C B fw.π w && w.μ.natDegree % dπ == 0) &&
  (fw.places.map fun w => w.e * (w.μ.natDegree / dπ)).sum == C.n &&
  pairs.length == fw.sep.length &&
  (pairs.zip fw.sep).all fun ((i, j), u) =>
    let wi := fw.places.getD i default
    let wj := fw.places.getD j default
    let Ti := max (wi.M + 1) (wi.ys.length + 1)
    let Tj := max (wj.M + 1) (wj.ys.length + 1)
    let (ni, di) := wi.elemSeries C B Ti u
    let (nj, dj) := wj.elemSeries C B Tj u
    let oi := sord wi.μ Ti di
    let oj := sord wj.μ Tj dj
    oi + 1 < wi.ys.length && sord wi.μ Ti ni > oi &&
    oj < wj.ys.length && sord wj.μ Tj nj == oj

/-- The numerator polynomial (in `y`, coefficients in `K[x]`) of the element with coordinates `u`. -/
def numPolyL (B : (OrderBasis K)) (n : ℕ) (u : List (Poly K)) : List (Poly K) :=
  (List.range n).foldl (fun acc j => ladd acc (lscale (lget u j * denExcept B n j) (B.num.getD j []))) []

/-! ## A.4 G3/G4 (ADR 0029's executable layer), generic -/

/-- `π^k` products over the listed fibres. -/
def piPow (ps : List (Poly K)) (ex : List ℕ) : (Poly K) := ((ps.zip ex).map fun pk => pk.1 ^ pk.2).prod

/-- Column `j` of a polynomial matrix (rows `k < n`). -/
def colN (N : (Mat K)) (n j : ℕ) : List (Poly K) := (List.range n).map fun k => mget N k j

/-- A truncated series' coefficient at an integer index (`0` below `0`). -/
def iget (s : List (Poly K)) (k : ℤ) : (Poly K) := if k < 0 then 0 else lget s k.toNat

/-- The `θ`-coordinates (length `deg μ`) of a residue. -/
def resCoords (μ a : (Poly K)) : List K := (List.range μ.natDegree).map fun i => (nred μ a).coeff i

/-- The power basis `1, y, …, y^{n-1}` as an order basis (a computation device only). -/
def powB (n : ℕ) : (OrderBasis K) :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i = j then (1 : (Poly K)) else 0,
   List.replicate n 1⟩

/-- `L·Ψ = I` for `Ψ` given by its columns (`L` by rows): the band map is injective. -/
def leftInv (L : List (List K)) (cols : List (List K)) : Bool :=
  let c := cols.length
  L.length == c &&
  (List.range c).all fun a => (List.range c).all fun b =>
    (((L.getD a []).zip (cols.getD b [])).map fun p => p.1 * p.2).sum == if a = b then 1 else 0

/-- A witnessed support is well formed: the maximal order (S4) and the local order of `C.atInf` at
`t` (S9 v3, no `p = t` condition), every fibre checks (S8), the fibre polynomials are distinct, and
the fibre at infinity is over `t` (S9). -/
def checkSuppK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) : Bool :=
  let ps := s.fins.map (·.π)
  checkMax C B mc && checkMaxAt C.atInf Bi mci &&
  s.fins.all (checkFibreK S C B) && checkFibreK S C.atInf Bi s.inf && s.inf.π == pXK &&
  (List.range ps.length).all fun i => (List.range ps.length).all fun j => i == j || lget ps i != lget ps j

/-- Multiplicities match the support's shape. -/
def checkMults (s : (WSuppK K W)) (m : Mults) : Bool :=
  m.fin.length == s.fins.length &&
  (s.fins.zip m.fin).all (fun fm => fm.2.length == fm.1.places.length) &&
  m.inf.length == s.inf.places.length

section Bands
variable (C : Curve K) (B : OrderBasis K)

/-- At a finite place `w` (multiplicity `m`) of a fibre: the numerator series of the element with
coordinates `u`, and the band start `lo = o - m`, where `o` is the order of the denominator
`(Π den) · δ` at `w`. Returns `(lo, numerator, ok)`, `ok` = exact orders and enough precision. -/
def finBand (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : ℤ × List (Poly K) × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let oD := sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T))
  let oδ := sord w.μ T (sevalQ w.μ T δ (w.xs T))
  let lo : ℤ := (oD + oδ : ℕ) - m
  (lo, (w.elemSeries C B T u).1, oD < T && oδ < T && lo + w.e ≤ N)

/-- K2 at a finite place: the numerator vanishes below the band (`ord vⱼ ≥ -m`). -/
def memFin (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : Bool :=
  let (lo, num, ok) := finBand C B δ w m u
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

/-- The band entries (`θ`-coordinates of the `e` coefficients from `lo`) at a finite place. -/
def bandFin (δ : (Poly K)) (w : (PlaceWK K W)) (m : ℤ) (u : List (Poly K)) : List K :=
  let (lo, num, _) := finBand C B δ w m u
  (List.range w.e).flatMap fun r => resCoords w.μ (iget num (lo + r))

/-- `Ψ_π` by columns `(j, i)`, `i < deg π`: the bands of `xⁱ vⱼ` over the fibre's places. -/
def psiFin (N : (Mat K)) (δ : (Poly K)) (fw : (FibreWK K W)) (ms : List ℤ) : List (List K) :=
  (List.range C.n).flatMap fun j => (List.range fw.π.natDegree).map fun i =>
    (fw.places.zip ms).flatMap fun wm => bandFin C B δ wm.1 wm.2 ((colN N C.n j).map (pXK ^ i * ·))

/-- At infinity: `φ(xᵈʲ vⱼ) = t^{-S} A'ⱼ(t, w) / Q̃(t)` with `Q = δ·Π den`, `Q̃` its reversal
(`Q̃(0) ≠ 0`), and `A'ⱼ` polynomial in `t, w` (coordinates over the power basis of `C.atInf`).
Returns `(S, [A'ⱼ])`. -/
def infCoords (N : (Mat K)) (δ : (Poly K)) (d : List ℤ) : ℤ × List (List (Poly K)) :=
  let n := C.n
  let E := C.infExp
  let Q := δ * denExcept B n n
  let cs := (List.range n).map fun j => numPolyL B n (colN N n j)
  let Ks := cs.map fun c => (List.range n).foldl (fun a i => max a ((lget c i).natDegree + E * i)) 0
  let ss : List ℤ := (List.range n).map fun j => (Ks.getD j 0 : ℤ) + d.getD j 0 - Q.natDegree
  let S := ss.foldl max (ss.getD 0 0)
  (S, (List.range n).map fun j =>
    let c := cs.getD j []
    let K := Ks.getD j 0
    (List.range n).map fun i => pXK ^ (S - ss.getD j 0).toNat * recip (lget c i) (K - E * i))

/-- K2 and the band at an infinite place `w` (multiplicity `m`): `lo = e·S - m`. -/
def infBand (S : ℤ) (w : (PlaceWK K W)) (m : ℤ) (a : List (Poly K)) : ℤ × List (Poly K) × Bool :=
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let lo : ℤ := w.e * S - m
  (lo, (w.elemSeries C.atInf (powB C.n) T a).1, lo + w.e ≤ N)

def memInf (S : ℤ) (w : (PlaceWK K W)) (m : ℤ) (a : List (Poly K)) : Bool :=
  let (lo, num, ok) := infBand C S w m a
  ok && (List.range lo.toNat).all fun k => nred w.μ (lget num k) == 0

def psiInf (S : ℤ) (As : List (List (Poly K))) (fw : (FibreWK K W)) (ms : List ℤ) : List (List K) :=
  As.map fun a => (fw.places.zip ms).flatMap fun wm =>
    let (lo, num, _) := infBand C S wm.1 wm.2 a
    (List.range wm.1.e).flatMap fun r => resCoords wm.1.μ (iget num (lo + r))

end Bands

/-- **G3-D10.** The `L(D)` check (Hess Thm 5.1 as a certificate; multiplications and comparisons):
the support and shapes; K4 `N S = h δ I`; K4g `gᵢ·e_P ≥ D(P)`; at each fibre K2 (membership) and
K5 (`L_π Ψ_π = I`); at infinity K2∞ and K6 (`L_∞ Ψ_∞ = I`). G2's `checkFibreK` already checks
`Σ e·f = n` (K1; also implied by K5 with distinct places). `g` (K4g) is a proof-route witness: it
makes `z ∈ L(D) ⇒ g z ∈ O` global; D-S4 holds without it (a local argument at each prime). -/
def checkLK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (m : Mults) (lc : (LCert K)) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let r := s.fins.length
  let δ := piPow ps lc.dexp
  let h := piPow ps lc.hexp
  checkSuppK S C B mc Bi mci s && checkMults s m &&
  lc.N.length == n && lc.N.all (·.length == n) && lc.S.length == n && lc.S.all (·.length == n) &&
  lc.d.length == n && lc.dexp.length == r && lc.hexp.length == r && lc.gexp.length == r &&
  lc.L.length == r &&
  -- K4
  meq (mmul lc.N lc.S n n n) ((mid n).map (·.map (h * δ * ·))) n n &&
  -- K4g
  ((s.fins.zip m.fin).zip lc.gexp).all (fun fmg => (fmg.1.1.places.zip fmg.1.2).all
    fun wm => wm.2 ≤ (fmg.2 * wm.1.e : ℕ)) &&
  -- K2, K5 at each fibre
  ((s.fins.zip m.fin).zip lc.L).all (fun fmL =>
    let fw := fmL.1.1
    let ms := fmL.1.2
    (fw.places.zip ms).all (fun wm => (List.range n).all fun j => memFin C B δ wm.1 wm.2 (colN lc.N n j)) &&
    leftInv fmL.2 (psiFin C B lc.N δ fw ms)) &&
  -- K2∞, K6
  (let (S, As) := infCoords C B lc.N δ lc.d
   (s.inf.places.zip m.inf).all (fun wm => As.all fun a => memInf C S wm.1 wm.2 a) &&
   leftInv lc.Linf (psiInf C S As s.inf m.inf))

/-- Coordinates of a product (structure constants of the checked basis, G1's `MaxCert.m`). -/
def prodCoords (n : ℕ) (mc : (MaxCert K)) (u v : List (Poly K)) : List (Poly K) :=
  (List.range n).map fun k => ((List.range n).flatMap fun i => (List.range n).map fun j =>
    lget u i * lget v j * m3 mc i j k).sum

/-- The exact order of the element with coordinates `u` over denominator `δ` at a finite place:
`some (ord)` if the numerator's order is below the precision, else `none`. -/
def ordFin (C : (Curve K)) (B : (OrderBasis K)) (δ : (Poly K)) (w : (PlaceWK K W)) (u : List (Poly K)) : Option ℤ :=
  let (lo, num, ok) := finBand C B δ w 0 u
  let N := w.ys.length
  let k := sord w.μ N num
  if ok && k < N then some ((k : ℤ) - lo) else none

/-- The exact order at an infinite place (`d = 0`, one element). -/
def ordInf (C : (Curve K)) (B : (OrderBasis K)) (δ : (Poly K)) (w : (PlaceWK K W)) (u : List (Poly K)) : Option ℤ :=
  let (S, As) := infCoords C B (u.map fun c => [c]) δ [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powB C.n) T (As.getD 0 [])).1
  let k := sord w.μ N num
  if k < N then some ((k : ℤ) - w.e * S) else none

/-- **G4-D12.** `D = E + (a)` checked place by place: `a · a⁻¹ = 1` (so `a` is a unit off the listed
fibres), and `ord_P a = D(P) - E(P)` exactly at every listed place, finite and infinite. -/
def checkPrinK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (mD mE : Mults) (pc : (PCert K)) : Bool :=
  let n := C.n
  let ps := s.fins.map (·.π)
  let δ := piPow ps pc.aexp
  let δ' := piPow ps pc.aexp'
  checkSuppK S C B mc Bi mci s && checkMults s mD && checkMults s mE &&
  pc.u.length == n && pc.u'.length == n && pc.aexp.length == ps.length && pc.aexp'.length == ps.length &&
  leqN n (prodCoords n mc pc.u pc.u') (lscale (δ * δ') mc.one) &&
  (((s.fins.zip mD.fin).zip mE.fin).all fun fde =>
    ((fde.1.1.places.zip fde.1.2).zip fde.2).all fun wde =>
      ordFin C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2)) &&
  (((s.inf.places.zip mD.inf).zip mE.inf).all fun wde =>
      ordInf C B δ wde.1.1 pc.u == some (wde.1.2 - wde.2))

/-- The witness of the listed place `A`. -/
def WSuppK.placeAt (s : (WSuppK K W)) (A : Bool × ℕ × ℕ) : (PlaceWK K W) :=
  if A.1 then s.inf.places.getD A.2.2 default else ((s.fins.getD A.2.1 default).places).getD A.2.2 default

/-- **G4-D13.** `D` is maximally reduced along the listed rational place `A`: all multiplicities
`≥ 0`, `A`'s residue field is `K` (`deg μ = 1`), and an `L(D - A)` certificate with every `dⱼ < 0`
for `j < n`, read through `getD` (so `L(D - A) = 0`; v2, review M-2). -/
def checkRedK (S : IrrCertSystem K W) (C : (Curve K)) (B : (OrderBasis K)) (mc : (MaxCert K)) (Bi : (OrderBasis K)) (mci : (MaxCert K))
    (s : (WSuppK K W)) (m : Mults) (A : Bool × ℕ × ℕ) (lc : (LCert K)) : Bool :=
  m.fin.all (·.all (0 ≤ ·)) && m.inf.all (0 ≤ ·) &&
  (if A.1 then A.2.2 < s.inf.places.length
   else A.2.1 < s.fins.length && A.2.2 < ((s.fins.getD A.2.1 default).places).length) &&
  (s.placeAt A).μ.natDegree == 1 &&
  checkLK S C B mc Bi mci s (m.subA A) lc && (List.range C.n).all fun j => lc.d.getD j 0 < 0

/-! ## A.5 ADR 0038's C0-D1/C4-D1 and G5-D1's `superF`, generic -/

/-- **C0-D1.** A fibre with its place witnesses replaced; `π` and `sep` kept. -/
def repFibre (fw : (FibreWK K W)) : Option (List (PlaceWK K W)) → (FibreWK K W)
  | none => fw
  | some ps => ⟨fw.π, ps, fw.sep⟩

/-- **C0-D1.** A support with the replacement applied fibre by fibre (the `i`-th finite fibre
takes `r.fin`'s `i`-th entry; missing entries are `none`). -/
def repS (s : (WSuppK K W)) (r : (SRepK K W)) : (WSuppK K W) :=
  ⟨s.fins.mapIdx fun i fw => repFibre fw (r.fin.getD i none), repFibre s.inf r.inf⟩

/-- **G5-D6 (amended, review L-3).** The old fibres the replacement touches pass `checkFibreK`
(finite ones over `B`, the one at infinity over `Bi`). -/
def checkRepOldK (S : IrrCertSystem K W) (C : (Curve K)) (B Bi : (OrderBasis K)) (s : (WSuppK K W)) (r : (SRepK K W)) : Bool :=
  ((List.range s.fins.length).all fun i =>
    (r.fin.getD i none).isNone || checkFibreK S C B (s.fins.getD i default)) &&
  (r.inf.isNone || checkFibreK S C.atInf Bi s.inf)

/-- **C4-D1.** Every place witness of `s`, finite and at infinity, has at least `N₀` coefficients
of `y`. -/
def precAtLeast (s : (WSuppK K W)) (N₀ : ℕ) : Bool :=
  s.fins.all (fun fw => fw.places.all fun w => N₀ ≤ w.ys.length) &&
  s.inf.places.all fun w => N₀ ≤ w.ys.length

/-- **G5-D1.** `C` is `yⁿ − f(x)`: `low = [−f, 0, …, 0]`. Returns `f`. -/
def superF (C : (Curve K)) : Option (Poly K) :=
  if C.Valid && (C.low.drop 1).all (· == 0) then some (-(C.low.getD 0 0)) else none

end GenericK

/-! ## A.6 The Mathlib side, generic -/

section Mathlib
variable {K : Type} [Field K] [CharZero K]

/-- **K0-E1.** `f` as a Mathlib polynomial over `K[x]`. -/
noncomputable def Curve.toPoly (C : Curve K) : Polynomial (Polynomial K) :=
  Polynomial.X ^ C.n + ∑ i ∈ Finset.range C.n,
    Polynomial.C (CPolynomial.toPoly (C.low.getD i 0)) * Polynomial.X ^ i

/-- **K0-E1.** `f` over `K(x)`. -/
noncomputable def Curve.toPolyK (C : Curve K) : Polynomial (RatFunc K) :=
  C.toPoly.map (algebraMap (Polynomial K) (RatFunc K))

/-- **K0-E1.** The function field `K(x)[y]/(f)`. -/
abbrev FF (C : Curve K) := AdjoinRoot C.toPolyK

noncomputable def xF (C : Curve K) : FF C := algebraMap (RatFunc K) (FF C) RatFunc.X
noncomputable def yF (C : Curve K) : FF C := AdjoinRoot.root C.toPolyK

variable [DecidableEq K]

/-- **K0-E3.** The basis element `b_j`. -/
noncomputable def OrderBasis.elem (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K)
    (j : Fin C.n) : FF C :=
  (∑ i ∈ Finset.range C.n,
      algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K)
        (CPolynomial.toPoly (lget (B.num.getD j []) i))) * yF C ^ i) *
    (algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K)
      (CPolynomial.toPoly (lget B.den j))))⁻¹

noncomputable def OrderBasis.span (C : Curve K) [Fact (Irreducible C.toPolyK)] (B : OrderBasis K) :
    Submodule (Polynomial K) (FF C) :=
  Submodule.span (Polynomial K) (Set.range (B.elem C))

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **K0-E8.** -/
noncomputable def PlaceWK.xSeries {W : Type} (w : PlaceWK K W) :
    LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)) :=
  HahnSeries.ofPowerSeries ℤ _ (PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.α)) +
    PowerSeries.C (AdjoinRoot.mk _ (CPolynomial.toPoly w.c)) * PowerSeries.X ^ w.e)

/-- **K0-E8.** -/
def IsExpansion {W R : Type} [CommRing R] (w : PlaceWK K W)
    (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R) (ε : FF C →+* LaurentSeries R) : Prop :=
  ε (xF C) = HahnSeries.map w.xSeries ι.toRingHom ∧
    (∀ i < w.ys.length, (ε (yF C)).coeff (i : ℤ) =
      ι (AdjoinRoot.mk _ (CPolynomial.toPoly (lget w.ys i)))) ∧
    (ε (yF C)).coeff (w.ys.length : ℤ) = ι (AdjoinRoot.mk _ (CPolynomial.toPoly w.z0))

/-- **K0-E8.** The integral closure of `K[x]`. -/
noncomputable abbrev OC := integralClosure (Polynomial K) (FF C)

/-- **K0-E8.** -/
def IsPlaceValuation {R : Type} [CommRing R] (ε : FF C →+* LaurentSeries R) (P : Ideal (OC C)) :
    Prop :=
  ∀ (z : OC C) (k : ℕ), z ∈ P ^ k ↔ (ε z.1 = 0 ∨ (k : ℤ) ≤ (ε z.1).order)

noncomputable instance instFiniteDimensionalFF : FiniteDimensional (RatFunc K) (FF C) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible C.toPolyK).ne_zero).finite

theorem algebraMap_injective : Function.Injective (algebraMap (Polynomial K) (FF C)) := by
  rw [IsScalarTower.algebraMap_eq (Polynomial K) (RatFunc K) (FF C)]
  exact (algebraMap (RatFunc K) (FF C)).injective.comp (IsFractionRing.injective _ _)

instance instTorsionFreeFF : Module.IsTorsionFree (Polynomial K) (FF C) :=
  Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap_injective C)

instance instDedekindOC : IsDedekindDomain (OC C) :=
  integralClosure.isDedekindDomain (Polynomial K) (RatFunc K) (FF C)

/-- **K0-S5 (S5, generic).** -/
theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by
  sorry

instance factAtInf : Fact (Irreducible C.atInf.toPolyK) := ⟨irreducible_atInf C⟩

/-- **K0-S5 (S5, generic).** -/
theorem atInf_equiv :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ := by
  sorry

instance instFractionOC : IsFractionRing (OC C) (FF C) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (FF C)

open IsDedekindDomain

/-- **K0-D1 (G3-D1, generic).** -/
noncomputable def phiInf : FF C ≃+* FF C.atInf := Classical.choose (atInf_equiv C)

/-- **K0-D2.** -/
def InfPlace : Type :=
  {w : HeightOneSpectrum (OC C.atInf) //
    algebraMap (Polynomial K) (OC C.atInf) Polynomial.X ∈ w.asIdeal}

abbrev Place : Type := HeightOneSpectrum (OC C) ⊕ InfPlace C

/-- **K0-D2.** -/
noncomputable def Place.val : Place C → FF C → WithZero (Multiplicative ℤ)
  | .inl v, z => v.valuation (FF C) z
  | .inr w, z => w.1.valuation (FF C.atInf) (phiInf C z)

/-- **K0-D3.** -/
abbrev Divisor : Type := Place C →₀ ℤ

/-- **K0-D4.** -/
def LSpace (D : Divisor C) : Set (FF C) := {z | ∀ p, Place.val C p z ≤ WithZero.exp (D p)}

/-- **K0-D5.** -/
def PrincipalRel (D E : Divisor C) (a : FF C) : Prop :=
  a ≠ 0 ∧ ∀ p, Place.val C p a = WithZero.exp (E p - D p)

/-- **K0-D6.** A place of degree 1: its residue field is `K`. -/
def Place.IsRational : Place C → Prop
  | .inl v => ∀ z : OC C, ∃ q : K, z - algebraMap (Polynomial K) (OC C) (Polynomial.C q) ∈ v.asIdeal
  | .inr w => ∀ z : OC C.atInf, ∃ q : K,
      z - algebraMap (Polynomial K) (OC C.atInf) (Polynomial.C q) ∈ w.1.asIdeal

/-- **K0-D7.** -/
def IsReducedAlong (A : Place C) (D : Divisor C) : Prop :=
  0 ≤ D ∧ LSpace C (D - Finsupp.single A 1) = {0}

/-- **K0-D8.** -/
def PlaceIs {W : Type} (w : PlaceWK K W) (P : Ideal (OC C)) : Prop :=
  ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
    IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P

open Classical in
/-- **K0-D9.** -/
noncomputable def wdivFun {W : Type} (s : WSuppK K W) (m : Mults) : Place C → ℤ
  | .inl v => (((s.fins.zip m.fin).flatMap fun fm => fm.1.places.zip fm.2).map
      fun wk => if PlaceIs C wk.1 v.asIdeal then wk.2 else 0).sum
  | .inr w => ((s.inf.places.zip m.inf).map
      fun wk => if PlaceIs C.atInf wk.1 w.1.asIdeal then wk.2 else 0).sum

/-- The element with coordinate list `u`. -/
noncomputable def vecL (B : OrderBasis K) (u : List (Poly K)) : FF C :=
  ∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • B.elem C i

/-- **K0-D11.** -/
noncomputable def vElem {W : Type} (B : OrderBasis K) (s : WSuppK K W) (lc : LCert K) (j : ℕ) : FF C :=
  vecL C B (colN lc.N C.n j) /
    algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) lc.dexp))

abbrev LIdx (lc : LCert K) : Type := Σ j : Fin C.n, Fin (lc.d.getD j 0 + 1).toNat

/-- **K0-D11.** -/
noncomputable def basisL {W : Type} (B : OrderBasis K) (s : WSuppK K W) (lc : LCert K) :
    LIdx C lc → FF C :=
  fun ji => xF C ^ (ji.2 : ℕ) * vElem C B s lc ji.1

/-- **K0-D12.** -/
noncomputable def aElem {W : Type} (B : OrderBasis K) (s : WSuppK K W) (pc : PCert K) : FF C :=
  vecL C B pc.u / algebraMap (Polynomial K) (FF C) (CPolynomial.toPoly (piPow (s.fins.map (·.π)) pc.aexp))

end Mathlib

/-! ## A.7 The generic statements a number-field consumer needs

Decision (1) on v1: generic proofs only where a `K ≠ ℚ` consumer needs them. Each ℚ statement of
ADR 0025/0029/0038 named here becomes its instance at `K = ℚ, S = irrQZ` (A.8), with its text and
pin unchanged. The consumers: number-field residues (milestone 1's extension: places, fibres,
divisors, `L(D)`, `checkPrin` over `K`) and TD-S route (a) (the divisor stack over `K = ℚ(α)`,
reduced representatives). -/

section Statements
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {W : Type} [Inhabited W] (S : IrrCertSystem K W)
variable (C : Curve K) [Fact (Irreducible C.toPolyK)]
open IsDedekindDomain

/-- **K0-S3 (S3).** -/
theorem mem_span_of_checkMaxAt (B : OrderBasis K) (c : MaxCert K) (h : checkMaxAt C B c = true)
    (z : FF C) (hz : IsIntegral (Polynomial K) z)
    (hk : ∃ k : ℕ, (CPolynomial.toPoly c.p) ^ k • z ∈ B.span C) : z ∈ B.span C := by
  sorry

/-- **K0-S4 (S4).** -/
theorem span_eq_integralClosure (B : OrderBasis K) (c : MaxCert K) (h : checkMax C B c = true) :
    B.span C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
  sorry

/-- **K0-S6 (S6).** -/
theorem exists_expansion (B : OrderBasis K) (π : Poly K) (w : PlaceWK K W)
    (h : checkPlaceK S C B π w = true) :
    ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ)),
      IsExpansion C w (RingEquiv.refl _) ε := by
  sorry

/-- **K0-S7 (S7).** -/
theorem place_ideal (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true) (π : Poly K)
    (w : PlaceWK K W) (h : checkPlaceK S C B π w = true) :
    ∃ (ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly w.μ))) (P : Ideal (OC C)),
      IsExpansion C w (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε P ∧ P.IsMaximal ∧
      P.LiesOver (Ideal.span {CPolynomial.toPoly π}) ∧
      P.ramificationIdx (Polynomial K) = w.e ∧
      P.inertiaDeg (Polynomial K) = w.μ.natDegree / π.natDegree := by
  sorry

/-- **K0-S8 (S8).** -/
theorem fibre_complete (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)
    (fw : FibreWK K W) (h : checkFibreK S C B fw = true) :
    ∃ P : Fin fw.places.length → Ideal (OC C),
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε (P i)) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree / fw.π.natDegree) ∧
      ∀ Q : Ideal (OC C), Q.IsPrime → Q.LiesOver (Ideal.span {CPolynomial.toPoly fw.π}) →
        ∃ i, Q = P i := by
  sorry

/-- **K0-S9 (S9).** (Amendments review L-1, 2026-11-24: φ is stated `K`-linear, as in amendment C's
S5.) -/
theorem fibre_complete_atInf (B : OrderBasis K) (mc : MaxCert K)
    (hB : checkMaxAt C.atInf B mc = true) (fw : FibreWK K W) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf B fw = true) :
    ∃ (φ : FF C ≃+* FF C.atInf) (P : Fin fw.places.length → Ideal (OC C.atInf)),
      φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      (∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a) ∧
      Function.Injective P ∧
      (∀ i, ∃ ε : FF C.atInf →+* LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ)),
        IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧
          IsPlaceValuation C.atInf ε (P i) ∧
        ε (φ (xF C)) * (fw.places.get i).xSeries = 1) ∧
      (∀ i, (P i).IsMaximal ∧ (P i).LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) ∧
        (P i).ramificationIdx (Polynomial K) = (fw.places.get i).e ∧
        (P i).inertiaDeg (Polynomial K) = (fw.places.get i).μ.natDegree) ∧
      ∀ Q : Ideal (OC C.atInf), Q.IsPrime → Q.LiesOver (Ideal.span {(Polynomial.X : Polynomial K)}) →
        ∃ i, Q = P i := by
  sorry

/-- **K0-DS0 (D-S0).** -/
theorem phiInf_unique (φ : FF C ≃+* FF C.atInf) :
    (φ (xF C) = (xF C.atInf)⁻¹ ∧ φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹) ↔
      φ = phiInf C := by
  sorry

/-- **K0-DS1 (D-S1).** -/
theorem wdiv_exists (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (m : Mults) (hs : checkSuppK S C B mc Bi mci s = true)
    (hm : checkMults s m = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m := by
  sorry

/-- **K0-DS2 (D-S2).** -/
theorem val_bridge (B : OrderBasis K) (mc : MaxCert K) (hB : checkMax C B mc = true)
    (fw : FibreWK K W) (h : checkFibreK S C B fw = true) (i : Fin fw.places.length) :
    ∃ (v : HeightOneSpectrum (OC C)) (ε : FF C →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C (fw.places.get i) (RingEquiv.refl _) ε ∧ IsPlaceValuation C ε v.asIdeal ∧
      (∀ v' : HeightOneSpectrum (OC C), PlaceIs C (fw.places.get i) v'.asIdeal ↔ v' = v) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inl v) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε z).orderTop := by
  sorry

/-- **K0-DS3 (D-S3).** -/
theorem val_bridge_inf (Bi : OrderBasis K) (mci : MaxCert K)
    (hBi : checkMaxAt C.atInf Bi mci = true) (fw : FibreWK K W) (hπ : fw.π = pXK)
    (h : checkFibreK S C.atInf Bi fw = true) (i : Fin fw.places.length) :
    ∃ (w : InfPlace C) (ε : FF C.atInf →+*
        LaurentSeries (AdjoinRoot (CPolynomial.toPoly (fw.places.get i).μ))),
      IsExpansion C.atInf (fw.places.get i) (RingEquiv.refl _) ε ∧
        IsPlaceValuation C.atInf ε w.1.asIdeal ∧
      (∀ w' : InfPlace C, PlaceIs C.atInf (fw.places.get i) w'.1.asIdeal ↔ w' = w) ∧
      ∀ (z : FF C) (k : ℤ), Place.val C (.inr w) z ≤ WithZero.exp k ↔
        (((-k : ℤ)) : WithTop ℤ) ≤ (ε (phiInf C z)).orderTop := by
  sorry

/-- **K0-DS4 (D-S4).** `L(D)` is a `K`-space with the certified basis. -/
theorem L_basis (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (m : Mults) (lc : LCert K) (h : checkLK S C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span K (Set.range (basisL C B s lc)) ∧
      LinearIndependent K (basisL C B s lc) := by
  sorry

/-- **K0-DS5 (D-S5).** -/
theorem L_eq_bot (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (m : Mults) (lc : LCert K) (h : checkLK S C B mc Bi mci s m lc = true)
    (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  sorry

/-- **K0-DS6 (D-S6).** -/
theorem prin_sound (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (mD mE : Mults) (pc : PCert K)
    (h : checkPrinK S C B mc Bi mci s mD mE pc = true) :
    ∃ D E : Divisor C, ⇑D = wdivFun C s mD ∧ ⇑E = wdivFun C s mE ∧
      PrincipalRel C D E (aElem C B s pc) := by
  sorry

/-- **K0-DS7 (D-S7).** -/
theorem reduced_of_check (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (m : Mults) (A : Bool × ℕ × ℕ) (lc : LCert K)
    (h : checkRedK S C B mc Bi mci s m A lc = true) :
    ∃ (D : Divisor C) (p : Place C), ⇑D = wdivFun C s m ∧
      (if A.1 then ∃ w : InfPlace C, p = .inr w ∧ PlaceIs C.atInf (s.placeAt A) w.1.asIdeal
       else ∃ v, p = .inl v ∧ PlaceIs C (s.placeAt A) v.asIdeal) ∧
      Place.IsRational C p ∧ IsReducedAlong C p D := by
  sorry

/-- **K0-DS8 (D-S8).** -/
theorem reduced_unique (A : Place C) (hA : Place.IsRational C A) (D₁ D₂ : Divisor C)
    (h₁ : IsReducedAlong C A D₁) (h₂ : IsReducedAlong C A D₂) (r₁ r₂ : ℤ) (a : FF C)
    (ha : PrincipalRel C (D₁ + r₁ • Finsupp.single A 1) (D₂ + r₂ • Finsupp.single A 1) a) :
    D₁ = D₂ ∧ r₁ = r₂ := by
  sorry

/-- **K0-DS9 (D-S9).** -/
theorem reduced_principal (A : Place C) (hA : Place.IsRational C A) (D : Divisor C)
    (hD : IsReducedAlong C A D) (r : ℤ) (a : FF C)
    (ha : PrincipalRel C (D + r • Finsupp.single A 1) 0 a) : D = 0 ∧ r = 0 := by
  sorry

/-- **K0-DS10 (D-S10, generic: the constant field is `K`; its ℚ instance is `constField_eq_rat`).** -/
theorem constField_eq (A : Place C) (hA : Place.IsRational C A) (z : FF C) (hz : IsAlgebraic K z) :
    ∃ q : K, z = algebraMap K (FF C) q := by
  sorry

/-- **K0-C4 (C4-S1, `checkPrin_complete`, generic).** -/
theorem checkPrin_complete (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K)
    (s : WSuppK K W) (hs : checkSuppK S C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n)
    (mD mE : Mults) (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : SRepK K W, checkSuppK S C B mc Bi mci (repS s r) = true →
      precAtLeast (repS s r) N₀ = true →
        ∃ pc : PCert K, checkPrinK S C B mc Bi mci (repS s r) mD mE pc = true := by
  sorry

/-- **K0-E2 (E-S2, `exists_reduced`, over `K`; TD-S route (a); K0-3's, preview: it rests on G5's
Riemann and reduction layers, re-review L-4).** Reduced representatives exist
over `K`. The ℚ proof lifts to `PadicAlgCl 2`; over `K` through any embedding of `K` into it
(`K` algebraic over ℚ). -/
theorem exists_reduced (hK : Algebra.IsAlgebraic ℚ K) (f : Poly K) (hf : superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Place C) (D : Divisor C) :
    ∃ (E : Divisor C) (r : ℤ) (a : FF C),
      IsReducedAlong C A E ∧ PrincipalRel C D (E + r • Finsupp.single A 1) a := by
  sorry

end Statements

/-! ## A.8 ℚ's fast path as an `IrrCertSystem`, and the `PlaceW` conversion (review M-3) -/

/-- **K0-Q1. ℚ's fast path:** Rabin (`checkIrrQ`, no producer: an accelerator) or ADR 0033's
`ZCert` (producer `zcertOf`, which carries completeness). -/
def irrQZ : IrrCertSystem ℚ (GC.IrrCert × Option NumField.ZCert) where
  check g w := GC.checkIrrQZ g w.1 w.2
  produce g := (⟨2, []⟩, some (AlgC.zcertOf g))
  sound g w h := GC.irreducible_of_checkIrrQZ g w.1 w.2 h
  complete g hlc hi := by
    simp [GC.checkIrrQZ, AlgC.zcertOf_complete g hlc hi]

/-- The residue of a rational number mod `p` (`num · den⁻¹`; meaningful when `p ∤ den`). -/
def ratRes (p : ℕ) (a : ℚ) : ZMod p := (a.num : ZMod p) * ((a.den : ZMod p))⁻¹

theorem exists_prime_gt_mod (B n : ℕ) : ∃ p, B < p ∧ p.Prime ∧ p % max n 1 = 1 % max n 1 := by
  obtain ⟨p, hp, hB, hm⟩ := Nat.exists_prime_gt_modEq_one (k := max n 1) B (by omega)
  exact ⟨p, hB, hp, hm⟩

/-- The least prime `p > B` with `p ≡ 1 (mod max n 1)`. -/
def findPrime (B n : ℕ) : ℕ := Nat.find (exists_prime_gt_mod B n)

theorem findPrime_prime (B n : ℕ) : (findPrime B n).Prime := by
  exact (Nat.find_spec (exists_prime_gt_mod B n)).2.1
theorem findPrime_gt (B n : ℕ) : B < findPrime B n := by
  exact (Nat.find_spec (exists_prime_gt_mod B n)).1
theorem findPrime_cong (B n : ℕ) (hn : 0 < n) : findPrime B n % n = 1 % n := by
  have h : findPrime B n % max n 1 = 1 % max n 1 := (Nat.find_spec (exists_prime_gt_mod B n)).2.2
  rw [show max n 1 = n by omega] at h
  exact h

/-- **K0-R3 (K0-3's, preview). ℚ's degree-1 prime service** (every prime of ℚ has degree 1; `σ_p` is the inclusion
`ℚ → ℚ_p`, unique). -/
def degOnePrimeQ : DegOnePrimeSystem ℚ where
  find B n := ⟨findPrime B n, fun a => a.den % findPrime B n != 0, ratRes (findPrime B n)⟩
  prime B n := findPrime_prime B n
  gt B n := findPrime_gt B n
  cong B n hn := findPrime_cong B n hn
  realizes B n := by
    sorry
  cofinite n a ha := by
    sorry

/-- In the build `Curve` is one type (`GC.Curve = Curve ℚ`); in this draft the two are distinct,
so the conversions below are the identity on fields. -/
def Curve.ofGC (C : GC.Curve) : Curve ℚ := ⟨C.n, C.low⟩
def OrderBasis.ofGC (B : GC.OrderBasis) : OrderBasis ℚ := ⟨B.num, B.den⟩
def MaxCert.ofGC (c : GC.MaxCert) : MaxCert ℚ :=
  ⟨c.one, c.m, c.p, c.e, c.a, c.a₂, c.w, c.al', c.be', c.s, c.t, c.U, c.V, c.Vi, c.d, c.g, c.h,
   c.al, c.be, c.k, c.Cw, c.Psi, c.R⟩

/-- **K0-Q2. The `PlaceW` conversion** (this one is real in the build too: ℚ's `PlaceW` keeps its
four irreducibility fields, decision on v1 (3)). -/
def PlaceW.toK (w : GC.PlaceW) : PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨(w.πIrr, w.πZ), w.μ, (w.μIrr, w.μZ), w.α, w.e, w.c, w.cinv, w.ys, w.M, w.z0, w.dinv, w.unif,
   w.resgen⟩

def FibreW.toK (fw : GC.FibreW) : FibreWK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨fw.π, fw.places.map PlaceW.toK, fw.sep⟩

/-- **K0-Q3. The conversion lemma:** ℚ's place check is the generic one at `irrQZ`. -/
theorem checkPlace_toK (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) :
    GC.checkPlace C B π w = checkPlaceK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B) π (PlaceW.toK w) := by
  rfl

/-- **K0-Q3.** The fibre check likewise. -/
theorem checkFibre_toK (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) :
    GC.checkFibre C B fw = checkFibreK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B) (FibreW.toK fw) := by
  have hd : PlaceW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  simp only [GC.checkFibre, checkFibreK, FibreW.toK, List.all_map, List.length_map, List.map_map,
    Function.comp_def, hg, ← checkPlace_toK]
  rfl

/-! ## A.9 `K = ℚ` compatibility (review M-5): main's definitions against the generic ones

The draft of the permanent test: in the build, main's definitions are frozen verbatim in
`Test/K0Compat.lean` (namespace `Risch.GC.Old`) and compared with the generic ones at `K = ℚ`.
Here main's live definitions play the frozen copies' part. The negative control
(`~/scratch/adr57/CompatNeg.lean`) must fail. -/

section Compat

example : (lget (K := ℚ)) = GC.lget := rfl
example : (ladd (K := ℚ)) = GC.ladd := rfl
example : (lneg (K := ℚ)) = GC.lneg := rfl
example : (lscale (K := ℚ)) = GC.lscale := rfl
example : (lmul (K := ℚ)) = GC.lmul := rfl
example : (leqN (K := ℚ)) = GC.leqN := rfl
example : (yreduce (K := ℚ)) = GC.yreduce := rfl
example : (mget (K := ℚ)) = GC.mget := rfl
example : (mmul (K := ℚ)) = GC.mmul := rfl
example : (mid (K := ℚ)) = GC.mid := rfl
example : (meq (K := ℚ)) = GC.meq := rfl
example : (recip (K := ℚ)) = GC.recip := rfl
example : (nred (K := ℚ)) = GC.nred := rfl
example : (smul' (K := ℚ)) = GC.smul' := rfl
example : (sadd (K := ℚ)) = GC.sadd := rfl
example : (sevalQ (K := ℚ)) = GC.sevalQ := rfl
example : (zmul (K := ℚ)) = GC.zmul := rfl
example : (sord (K := ℚ)) = GC.sord := rfl
example : (piPow (K := ℚ)) = GC.piPow := rfl
example : (iget (K := ℚ)) = GC.iget := rfl
example : (resCoords (K := ℚ)) = GC.resCoords := rfl
example : (leftInv (K := ℚ)) = GC.leftInv := rfl
example (C : GC.Curve) : (Curve.ofGC C).Valid = C.Valid := rfl
example (C : GC.Curve) : (Curve.ofGC C).infExp = C.infExp := rfl
example (C : GC.Curve) : Curve.ofGC C.atInf = (Curve.ofGC C).atInf := rfl

/-- `detAux` is structurally recursive, so the two copies are equal by induction, not `rfl`
(the review's item 4). -/
theorem detAux_eq (a : ℕ → ℕ → PQ) (rs cs : List ℕ) : detAux a rs cs = GC.detAux a rs cs := by
  induction rs generalizing cs with
  | nil => rfl
  | cons r rs ih => simp only [detAux, GC.detAux, ih]

theorem mdet_eq (A : GC.Mat) (n : ℕ) : mdet A n = GC.mdet A n := detAux_eq _ _ _

theorem checkMaxAt_eq (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) :
    checkMaxAt (Curve.ofGC C) (OrderBasis.ofGC B) (MaxCert.ofGC c) = GC.checkMaxAt C B c := by
  simp only [checkMaxAt, GC.checkMaxAt, mdet_eq]; rfl

theorem checkMax_eq (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) :
    checkMax (Curve.ofGC C) (OrderBasis.ofGC B) (MaxCert.ofGC c) = GC.checkMax C B c := by
  simp only [checkMax, GC.checkMax, checkMaxAt_eq]; rfl

end Compat

/-! ### A.9b The divisor layer's conversions (K0-Q3, continued) -/

def WSupp.toK (s : GC.WSupp) : WSuppK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨s.fins.map FibreW.toK, FibreW.toK s.inf⟩
def LCert.ofGC (lc : GC.LCert) : LCert ℚ := ⟨lc.N, lc.d, lc.S, lc.dexp, lc.hexp, lc.gexp, lc.L, lc.Linf⟩
def PCert.ofGC (pc : GC.PCert) : PCert ℚ := ⟨pc.u, pc.aexp, pc.u', pc.aexp'⟩

/-- **K0-Q3.** The support check likewise. -/
theorem checkSupp_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) :
    GC.checkSupp C B mc Bi mci s = checkSuppK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B)
      (MaxCert.ofGC mc) (OrderBasis.ofGC Bi) (MaxCert.ofGC mci) (WSupp.toK s) := by
  have ha : (Curve.ofGC C).atInf = Curve.ofGC C.atInf := rfl
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  simp only [GC.checkSupp, checkSuppK, WSupp.toK, ha, ← checkMax_eq, ← checkMaxAt_eq, List.all_map,
    Function.comp_def, ← checkFibre_toK, List.map_map, hπ]
  rfl

/-- **K0-Q3.** The `L(D)` check likewise. -/
theorem checkL_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (m : Mults) (lc : GC.LCert) :
    GC.checkL C B mc Bi mci s m lc = checkLK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B)
      (MaxCert.ofGC mc) (OrderBasis.ofGC Bi) (MaxCert.ofGC mci) (WSupp.toK s) m (LCert.ofGC lc) := by
  have hfins : (WSupp.toK s).fins = s.fins.map FibreW.toK := rfl
  have hinfp : (WSupp.toK s).inf = FibreW.toK s.inf := rfl
  have hpl : ∀ fw : GC.FibreW, (FibreW.toK fw).places = fw.places.map PlaceW.toK := fun _ => rfl
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  have hmults : ∀ m, checkMults (WSupp.toK s) m = GC.checkMults s m := by
    intro m
    simp only [checkMults, GC.checkMults, hfins, hinfp, hpl, List.length_map, List.zip_map_left, List.all_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  have hmem : ∀ δ w m u, memFin (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) m u = GC.memFin C B δ w m u :=
    fun _ _ _ _ => rfl
  have hband : ∀ δ w m u, bandFin (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) m u = GC.bandFin C B δ w m u :=
    fun _ _ _ _ => rfl
  have hpsi : ∀ N δ fw ms, psiFin (Curve.ofGC C) (OrderBasis.ofGC B) N δ (FibreW.toK fw) ms = GC.psiFin C B N δ fw ms := by
    intro N δ fw ms
    simp only [psiFin, GC.psiFin, hpl, hπ, List.zip_map_left, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq, hband]
    rfl
  have hinf : ∀ S w m a, memInf (Curve.ofGC C) S (PlaceW.toK w) m a = GC.memInf C S w m a := fun _ _ _ _ => rfl
  have hpsiI : ∀ S As fw ms, psiInf (Curve.ofGC C) S As (FibreW.toK fw) ms = GC.psiInf C S As fw ms := by
    intro S As fw ms
    simp only [psiInf, GC.psiInf, hpl, List.zip_map_left, List.flatMap_map, Prod.map_fst, Prod.map_snd, id_eq]
    rfl
  have hic : infCoords (Curve.ofGC C) (OrderBasis.ofGC B) = GC.infCoords C B := rfl
  simp only [checkLK, ← checkSupp_toK, hmults]
  simp only [GC.checkL, hfins, hinfp, hpl, hπ, List.map_map, Function.comp_def,
    List.length_map, List.zip_map_left, List.all_map, Prod.map_fst, Prod.map_snd, id_eq, hmem, hpsi, hinf, hpsiI, hic]
  rfl

/-- **K0-Q3.** The principal-divisor check likewise. -/
theorem checkPrin_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) :
    GC.checkPrin C B mc Bi mci s mD mE pc = checkPrinK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B)
      (MaxCert.ofGC mc) (OrderBasis.ofGC Bi) (MaxCert.ofGC mci) (WSupp.toK s) mD mE
      (PCert.ofGC pc) := by
  have hfins : (WSupp.toK s).fins = s.fins.map FibreW.toK := rfl
  have hinfp : (WSupp.toK s).inf = FibreW.toK s.inf := rfl
  have hpl : ∀ fw : GC.FibreW, (FibreW.toK fw).places = fw.places.map PlaceW.toK := fun _ => rfl
  have hπ : ∀ fw : GC.FibreW, (FibreW.toK fw).π = fw.π := fun _ => rfl
  have hmults : ∀ m, checkMults (WSupp.toK s) m = GC.checkMults s m := by
    intro m
    simp only [checkMults, GC.checkMults, hfins, hinfp, hpl, List.length_map, List.zip_map_left, List.all_map,
      Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]
  have hof : ∀ δ w u, ordFin (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) u = GC.ordFin C B δ w u := fun _ _ _ => rfl
  have hoi : ∀ δ w u, ordInf (Curve.ofGC C) (OrderBasis.ofGC B) δ (PlaceW.toK w) u = GC.ordInf C B δ w u := fun _ _ _ => rfl
  simp only [checkPrinK, ← checkSupp_toK, hmults]
  simp only [GC.checkPrin, hfins, hinfp, hpl, hπ, List.map_map, Function.comp_def,
    List.length_map, List.zip_map_left, List.all_map, Prod.map_fst, Prod.map_snd, id_eq, hof, hoi]
  rfl

/-- **K0-Q3.** The reducedness check likewise. -/
theorem checkRed_toK (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis)
    (mci : GC.MaxCert) (s : GC.WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : GC.LCert) :
    GC.checkRed C B mc Bi mci s m A lc = checkRedK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B)
      (MaxCert.ofGC mc) (OrderBasis.ofGC Bi) (MaxCert.ofGC mci) (WSupp.toK s) m A
      (LCert.ofGC lc) := by
  have hd : PlaceW.toK default = default := rfl
  have hfd : FibreW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  have hpa : (WSupp.toK s).placeAt A = PlaceW.toK (s.placeAt A) := by
    unfold WSuppK.placeAt GC.WSupp.placeAt
    split <;> simp only [WSupp.toK, FibreW.toK, hg, hgf]
  simp only [checkRedK, hpa, ← checkL_toK]
  simp only [GC.checkRed, WSupp.toK, FibreW.toK, List.length_map, hgf]
  rfl

/-! ### A.9c Compatibility of the helpers, A.5 and the Mathlib side (re-review L-2) -/

section Compat2

example : (zget (K := ℚ)) = GC.zget := rfl
example : (zadd (K := ℚ)) = GC.zadd := rfl
example (B : GC.OrderBasis) : numPolyL (OrderBasis.ofGC B) = GC.numPolyL B := rfl
example : (colN (K := ℚ)) = GC.colN := rfl
example (n : ℕ) : powB (K := ℚ) n = OrderBasis.ofGC (GC.powB n) := rfl
example (n : ℕ) (mc : GC.MaxCert) : prodCoords n (MaxCert.ofGC mc) = GC.prodCoords n mc := rfl
example (C : GC.Curve) : superF (Curve.ofGC C) = G5.superF C := rfl

/-- ℚ's `SRep` converted (re-review L-2: C4-S1's `∀ r : SRepK` needs it). -/
def SRep.toK (r : G5.SRep) : SRepK ℚ (GC.IrrCert × Option NumField.ZCert) :=
  ⟨r.fin.map (·.map (·.map PlaceW.toK)), r.inf.map (·.map PlaceW.toK)⟩

theorem checkMults_toK (s : GC.WSupp) (m : Mults) : checkMults (WSupp.toK s) m = GC.checkMults s m := by
  simp only [checkMults, GC.checkMults, WSupp.toK, FibreW.toK, List.length_map, List.zip_map_left,
    List.all_map, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq]

theorem repFibre_toK (fw : GC.FibreW) (o : Option (List GC.PlaceW)) :
    repFibre (FibreW.toK fw) (o.map (·.map PlaceW.toK)) = FibreW.toK (G5.repFibre fw o) := by
  cases o <;> rfl

theorem repS_toK (s : GC.WSupp) (r : G5.SRep) : repS (WSupp.toK s) (SRep.toK r) = WSupp.toK (G5.repS s r) := by
  have hn : (none : Option (List (PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert)))) =
      (none : Option (List GC.PlaceW)).map (·.map PlaceW.toK) := rfl
  simp only [repS, G5.repS, WSupp.toK, SRep.toK]
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have hgd : ∀ (l : List (Option (List GC.PlaceW))) (j : ℕ),
        (l.map (Option.map (List.map PlaceW.toK))).getD j none = (l.getD j none).map (List.map PlaceW.toK) := by
      intro l j; rw [hn, List.getD_map]
    simp only [List.getElem_mapIdx, List.getElem_map]
    simp only [show (fun x : Option (List GC.PlaceW) => Option.map (fun x => List.map PlaceW.toK x) x) =
      Option.map (List.map PlaceW.toK) from rfl, hgd, repFibre_toK]
  · exact repFibre_toK _ _

theorem precAtLeast_toK (s : GC.WSupp) (N₀ : ℕ) : precAtLeast (WSupp.toK s) N₀ = G5.precAtLeast s N₀ := by
  simp only [precAtLeast, G5.precAtLeast, WSupp.toK, FibreW.toK, List.all_map, Function.comp_def]
  rfl

theorem checkRepOld_toK (C : GC.Curve) (B Bi : GC.OrderBasis) (s : GC.WSupp) (r : G5.SRep) :
    checkRepOldK irrQZ (Curve.ofGC C) (OrderBasis.ofGC B) (OrderBasis.ofGC Bi) (WSupp.toK s) (SRep.toK r) =
      G5.checkRepOld C B Bi s r := by
  have hn : (none : Option (List (PlaceWK ℚ (GC.IrrCert × Option NumField.ZCert)))) =
      (none : Option (List GC.PlaceW)).map (·.map PlaceW.toK) := rfl
  have hfd : FibreW.toK default = default := rfl
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  simp only [checkRepOldK, G5.checkRepOld, WSupp.toK, SRep.toK, List.length_map, hn, List.getD_map,
    Option.isNone_map, hgf, ← checkFibre_toK]
  rw [show (Curve.ofGC C).atInf = Curve.ofGC C.atInf from rfl, ← checkFibre_toK]

theorem placeAt_toK (s : GC.WSupp) (A : Bool × ℕ × ℕ) :
    (WSupp.toK s).placeAt A = PlaceW.toK (s.placeAt A) := by
  have hd : PlaceW.toK default = default := rfl
  have hfd : FibreW.toK default = default := rfl
  have hg : ∀ (l : List GC.PlaceW) (i : ℕ), (l.map PlaceW.toK).getD i default = PlaceW.toK (l.getD i default) := by
    intro l i; rw [← hd, List.getD_map]
  have hgf : ∀ (l : List GC.FibreW) (i : ℕ), (l.map FibreW.toK).getD i default = FibreW.toK (l.getD i default) := by
    intro l i; rw [← hfd, List.getD_map]
  unfold WSuppK.placeAt GC.WSupp.placeAt
  split <;> simp only [WSupp.toK, FibreW.toK, hg, hgf]

/-- The Mathlib side at `K = ℚ`: the function fields are main's, and the meanings agree. -/
example (C : GC.Curve) : (Curve.ofGC C).toPolyK = C.toPolyK := rfl
example (C : GC.Curve) : FF (Curve.ofGC C) = GC.FF C := rfl

theorem xSeries_toK (w : GC.PlaceW) : (PlaceW.toK w).xSeries = w.xSeries := rfl

theorem isExpansion_toK (C : GC.Curve) [hC : Fact (Irreducible C.toPolyK)] (w : GC.PlaceW) {R : Type}
    [CommRing R] (ι : AdjoinRoot (CPolynomial.toPoly w.μ) ≃+* R) (ε : GC.FF C →+* LaurentSeries R) :
    letI : Fact (Irreducible (Curve.ofGC C).toPolyK) := hC
    IsExpansion (Curve.ofGC C) (PlaceW.toK w) ι ε ↔ GC.IsExpansion C w ι ε := Iff.rfl

theorem placeIs_toK (C : GC.Curve) [hC : Fact (Irreducible C.toPolyK)] (w : GC.PlaceW) (P : Ideal (GC.OC C)) :
    letI : Fact (Irreducible (Curve.ofGC C).toPolyK) := hC
    PlaceIs (Curve.ofGC C) (PlaceW.toK w) P ↔ GC.PlaceIs C w P := Iff.rfl

end Compat2

/-! ## A.10 Base change `Curve ℚ → Curve K` (review M-2 (c)) -/

section BaseChange
variable (K : Type) [Field K] [DecidableEq K] [CharZero K]

/-- **K0-B1.** The coefficients mapped along `ℚ → K` (computable: `CPolynomial.mapRingHom`). -/
def Curve.baseChange (C : GC.Curve) : Curve K :=
  ⟨C.n, C.low.map (CPolynomial.mapRingHom (Rat.castHom K))⟩

/-- **K0-B2.** Base change commutes with the Mathlib polynomial. -/
theorem toPoly_baseChange (C : GC.Curve) :
    (Curve.baseChange K C).toPoly = C.toPoly.map (Polynomial.mapRingHom (Rat.castHom K)) := by
  sorry

/-- **K0-B3. The irreducibility source for G5's curves over `K`:** `yⁿ − T` with `T` squarefree
and nonconstant stays irreducible over `K(x)` (Eisenstein at any irreducible factor of `T` over `K`;
squarefreeness survives the extension in characteristic 0). This is M1-S1's argument (ADR 0054)
over `K`. For general curves over `K` the source is ADR 0052's W4 (Hilbert irreducibility, not in
Mathlib): a consumer supplies `Fact (Irreducible (Curve.baseChange K C).toPolyK)` itself. -/
theorem irreducible_baseChange_superF (C : GC.Curve) (f : PQ) (hf : G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) (hdeg : 0 < f.natDegree) :
    Irreducible (Curve.baseChange K C).toPolyK := by
  sorry

end BaseChange

/-! ## A.11 The Schur lemmas (review M-4, L-1, L-2; K0-3's, preview) and non-vacuity -/

/-- **K0-P1 (review M-4). Schur's lemma for a general polynomial:** a nonconstant `F ∈ ℤ[X]` has a
root mod infinitely many primes. Mathlib's `Nat.exists_prime_gt_modEq_one` is the cyclotomic case;
its proof uses cyclotomic facts, so this one is proved afresh (`F(c·B!·t) = c·(1 + B!·t·H)`). Shared
by K0-3 (degree-1 primes of `NF P` past every bound) and TD-S route (a). -/
theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
  sorry

/-- **K0-P2 (review M-4, L-1).** Degree-1 primes with `p ≡ 1 (mod n)` past any bound: `P` has a
root mod `p`. Proof: K0-P1 for the minimal polynomial `F` of a primitive element `θ = α + c·ζ_n` of
`ℚ(α, ζ_n)` (`Field.primitive_element_inf_aux`), with `B` past `n`, the content of `F` and the
denominators of the quotients in `Φ_n(h(X)) = F·Q_h`, `P(k(X)) = F·Q_k` (L-1). The primitive
element is part of the proof only (review L-2): no certificate is computed. -/
theorem exists_prime_gt_root_mod_one (P : Polynomial ℤ) (hP : 0 < P.natDegree) (n : ℕ)
    (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧
      ∃ r : ZMod p, (P.map (Int.castRingHom (ZMod p))).IsRoot r := by
  sorry

/-- **K0-P3 (review L-2, re-review M-2, L-5): TD-S route (a)'s prime**, decided directly by the run at
each candidate `p` (no primitive-element certificate): `p ≡ 1 (mod n)`, `p ∤ n`, `p` past `a`'s
numerator and denominator, and `Yⁿ − a` has a root mod `p` (so it splits completely mod `p`). `a = T(x₀)`
is rational. Existence (the termination of the search) is K0-P2 for `den(a)ⁿ·Xⁿ − num(a)·den(a)ⁿ⁻¹`. -/
theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧
      ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p) := by
  sorry

/-- **K0-N1 (non-vacuity, checklist item 10).** A realization of an algebraic `K` exists: an
embedding into an algebraically closed field (here `AlgebraicClosure ℚ`). -/
theorem exists_realization (K : Type) [Field K] [CharZero K] (hK : Algebra.IsAlgebraic ℚ K) :
    Nonempty (K →+* AlgebraicClosure ℚ) :=
  haveI := hK
  ⟨(IsAlgClosed.lift (M := AlgebraicClosure ℚ) (R := ℚ) (S := K)).toRingHom⟩

end Risch.K0Draft
```

## Appendix B: the tests (`~/scratch/adr57/AppBTests.lean`)

Appended to Appendix A by the mutation harness (264 `#guard` lines). Draft + tests: no error, 58 s, 4.6 GB peak.
Generated by `~/scratch/adr57/gen/gentests.py`: Parts 1 and 1b are `Test/GCChecks.lean` and
`Test/Adr29Checks.lean` (data verbatim, their checkers re-pointed at the generic ones); Parts 2, 2b
and 3 are new.

```lean

/-! # Appendix B (draft v2): tests of the generic stack (`#guard`s)

Part 1: `Test/GCChecks.lean` (ADR 0025's Appendix B; untrusted producer data), verbatim, with its
`checkMax`, `checkMaxAt`, `checkPlace`, `checkFibre` guards run through the generic checkers at
`K = ℚ`, `S = irrQZ` (A.8's conversions). Every honest input still passes and every forgery is still
refused. -/

namespace Risch.GC.K0W
open CompPoly
open Risch.K0Draft (irrQZ checkPlaceK checkFibreK checkSuppK checkLK checkPrinK checkRedK PlaceWK FibreWK WSuppK degOnePrimeQ pXK pCK)

def gMaxAt (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  K0Draft.checkMaxAt (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC c)
def gMax (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  K0Draft.checkMax (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC c)
def gPlace (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) : Bool :=
  checkPlaceK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) π (K0Draft.PlaceW.toK w)
def gFibre (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) : Bool :=
  checkFibreK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.FibreW.toK fw)
def gSupp (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) : Bool :=
  checkSuppK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC mc)
    (K0Draft.OrderBasis.ofGC Bi) (K0Draft.MaxCert.ofGC mci) (K0Draft.WSupp.toK s)
def gL (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (lc : GC.LCert) : Bool :=
  checkLK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC mc)
    (K0Draft.OrderBasis.ofGC Bi) (K0Draft.MaxCert.ofGC mci) (K0Draft.WSupp.toK s) m (K0Draft.LCert.ofGC lc)
def gPrin (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) : Bool :=
  checkPrinK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC mc)
    (K0Draft.OrderBasis.ofGC Bi) (K0Draft.MaxCert.ofGC mci) (K0Draft.WSupp.toK s) mD mE (K0Draft.PCert.ofGC pc)
def gRed (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (A : Bool × ℕ × ℕ) (lc : GC.LCert) : Bool :=
  checkRedK irrQZ (K0Draft.Curve.ofGC C) (K0Draft.OrderBasis.ofGC B) (K0Draft.MaxCert.ofGC mc)
    (K0Draft.OrderBasis.ofGC Bi) (K0Draft.MaxCert.ofGC mci) (K0Draft.WSupp.toK s) m A (K0Draft.LCert.ofGC lc)

end Risch.GC.K0W

namespace Risch.GC.K0T
open CompPoly Risch.GC.K0W
open Risch.K0Draft (irrQZ checkPlaceK checkFibreK PlaceWK FibreWK degOnePrimeQ pXK pCK)

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩
def MC_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def IA_cusp : ℚ := (2 : ℚ)
def IC_cusp : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_tri : Curve := ⟨3, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-6 : ℚ), (1 : ℚ), (10 : ℚ), (0 : ℚ), (-4 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩
def B_tri : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]]⟩
def MC_tri : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (-972 : ℚ), (-1620 : ℚ), (945 : ℚ), (2970 : ℚ), (999 : ℚ), (-1080 : ℚ), (-945 : ℚ), (-270 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(125/144 : ℚ), (-25/72 : ℚ), (-175/96 : ℚ), (-175/288 : ℚ)], t := ofList [(-1/6 : ℚ), (-85/144 : ℚ), (55/288 : ℚ), (35/72 : ℚ), (35/288 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-6 : ℚ), (-5 : ℚ), (5 : ℚ), (5 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (6 : ℚ), (11 : ℚ), (6 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_tri : ℚ := (2 : ℚ)
def IC_tri : IrrCert := ⟨13, [([0, 0, 3], [7])]⟩

def C_quart : Curve := ⟨4, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def B_quart : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_quart : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], p := ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(-256 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-768 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (256 : ℚ)], a₂ := ofList [(1/256 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1 : ℚ)], t := ofList [(0 : ℚ), (1/4 : ℚ)], U := [[ofList [(1/4 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1/4 : ℚ)], (0 : PQ), (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 4, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_quart : ℚ := (2 : ℚ)
def IC_quart : IrrCert := ⟨13, [([0, 0, 0, 10], [7])]⟩

def C_cuspInf : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩
def B_cuspInf : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cuspInf : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def IA_cuspInf : ℚ := (2 : ℚ)
def IC_cuspInf : IrrCert := ⟨3, [([0, 2], [1])]⟩

def C_cub : Curve := ⟨3, [ofList [(0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)], (0 : PQ)]⟩
def B_cub : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MC_cub : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]]]], p := ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(-1/4 : ℚ)], t := ofList [(0 : ℚ), (1/8 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], [ofList [(4/27 : ℚ)], ofList [(0 : ℚ), (1/3 : ℚ)], ofList [(-2/9 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(-2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(2/3 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(-4 : ℚ), (0 : ℚ), (27 : ℚ)], ofList [(27 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [ofList [(2/3 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(-4/27 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [(0 : PQ), ofList [(-9/4 : ℚ)], ofList [(0 : ℚ), (-3/2 : ℚ)]], [ofList [(-3/2 : ℚ)], (0 : PQ), ofList [(1/3 : ℚ)]]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(4/9 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-2/3 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }
def IA_cub : ℚ := (1 : ℚ)
def IC_cub : IrrCert := ⟨3, [([1], [0])]⟩


def Beq_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩
def MCeq_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }
def MCforge_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 3, a := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [(0 : PQ), (0 : PQ)], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def C_six : Curve := ⟨6, [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]⟩
def IA_six : ℚ := (1 : ℚ)
def IC_six : IrrCert := ⟨13, [([12, 7, 6, 4, 1, 4], [5, 7, 3, 10, 12]), ([11, 9, 12, 10, 1, 11], [9, 11, 6, 11, 7])]⟩

def PW_cusp0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], M := 7, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)]], M := 3, z0 := ofList [(-1/16 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)]], M := 3, z0 := ofList [(1/16 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_tri0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1/6 : ℚ)], cinv := ofList [(6 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/6 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-1/648 : ℚ)], (0 : PQ), (0 : PQ), ofList [(-181/69984 : ℚ)], (0 : PQ), (0 : PQ)], M := 21, z0 := ofList [(-1085/22674816 : ℚ)], dinv := ofList [(12 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_tri2 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-15 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨13, [([0, 0, 10], [6])]⟩, α := ofList [(2 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (4 : ℚ)], ofList [(0 : ℚ), (287/45 : ℚ)], ofList [(0 : ℚ), (23831/8100 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (371303/874800 : ℚ)], dinv := ofList [(0 : ℚ), (1/720 : ℚ)], unif := [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ)] }

def PW_cuspInf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)]], M := 3, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)]], M := 4, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def PW_cubm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cub0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ), ofList [(-1 : ℚ)]], M := 4, z0 := (0 : PQ), dinv := ofList [(-1 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_cubp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/2 : ℚ)]], M := 4, z0 := ofList [(-105/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def IRRforge5 : PQ := ofList [-2, 0, -2, 1, 0, 1]
def ICforge5 : IrrCert := ⟨7, [([5, 5, 6, 1, 1], [5, 3, 4, 5])]⟩
def PW_forgeMu : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-64 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(4 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/8 : ℚ)], ofList [(0 : ℚ), (3/128 : ℚ)]], M := 3, z0 := ofList [(0 : ℚ), (-1/1024 : ℚ)], dinv := ofList [(0 : ℚ), (1/128 : ℚ)], unif := [ofList [(-4 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]] }


/-! # Appendix B: tests (`#guard`s; data from `emit.py` and `places.py`, untrusted) -/

/-! ## Sanity: the definitions are not vacuous -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- f(2, y) for the cusp y² − x³ is y² − 8
#guard C_cusp.spec 2 == ofList [-8, 0, 1]
-- y² ≡ x³ mod f on the cusp; y³ ≡ x³·y
#guard yreduce 2 C_cusp.low [0, 0, 1] == [ofList [0, 0, 0, 1], 0]
#guard yreduce 2 C_cusp.low [0, 0, 0, 1] == [0, ofList [0, 0, 0, 1]]
-- the curve at infinity of the cusp is w² − t (E = 2); of the smooth quartic, w⁴ + 1 − t⁴ (E = 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_quart.infExp == 1 && C_quart.atInf.low == [ofList [1, 0, 0, 0, -1], 0, 0, 0]
-- a 2×2 determinant and the identity
#guard mdet [[ofList [1], ofList [2]], [ofList [3], ofList [4]]] 2 == ofList [-2]
#guard meq (mmul (mid 3) (mid 3) 3 3 3) (mid 3) 3 3
-- Rabin over 𝔽_5: X² − 2 is irreducible (2 is not a square mod 5); X² − 4 is not
-- (X^5 − X ≡ 3X mod X² − 2, and X·3X + 2·(X² − 2) = 5X² − 4 ≡ 1 mod 5)
#guard checkIrrQ (ofList [-2, 0, 1]) ⟨5, [([0, 1], [2])]⟩
#guard (List.range 5).all fun s => (List.range 5).all fun t =>
  !checkIrrQ (ofList [-4, 0, 1]) ⟨5, [([s], [t])]⟩

/-! ## G1: curves and irreducibility (honest inputs pass; out-of-class inputs fail) -/

#guard C_cusp.Valid && C_tri.Valid && C_quart.Valid && C_cuspInf.Valid
-- degenerate curves: n = 1, n = 0, and a coefficient list of the wrong length
#guard !(Curve.mk 1 [ofList [0, 1]]).Valid && !(Curve.mk 0 []).Valid && !(Curve.mk 2 [ofList [1]]).Valid
#guard checkIrr C_cusp IA_cusp IC_cusp
#guard checkIrr C_tri IA_tri IC_tri
#guard checkIrr C_quart IA_quart IC_quart
#guard checkIrr C_cuspInf IA_cuspInf IC_cuspInf
-- reducible y² − x² = (y − x)(y + x): no certificate at any small a, q, for any witness tried
#guard ((List.range 7).map (fun a => (a : ℚ) - 3)).all fun a => [3, 5, 7, 11].all fun q =>
  [([1], [0]), ([0], [1]), ([1], [1]), ([2, 1], [3])].all fun st =>
    !checkIrr ⟨2, [ofList [0, 0, -1], 0]⟩ a ⟨q, [st]⟩
-- Rabin forgery: y⁴ + 3y² + 2 = (y² + 1)(y² + 2), both factors irreducible mod 7; its Frobenius
-- condition X^(7⁴) ≡ X holds, so only the r = 2 Bézout condition rejects it
#guard frob 7 (redQ 7 (ofList [2, 0, 3, 0, 1])) 4 == CPolynomial.X % redQ 7 (ofList [2, 0, 3, 0, 1])
#guard (List.range 7).all fun s => (List.range 7).all fun t =>
  !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, [([s, 1], [t])]⟩
-- … and with the r = 2 witness omitted
#guard !checkIrrQ (ofList [2, 0, 3, 0, 1]) ⟨7, []⟩
-- a non-prime q, a non-monic g, a q dividing a denominator
#guard !checkIrrQ (ofList [-2, 0, 1]) ⟨9, [([1], [0])]⟩
#guard !checkIrrQ (ofList [-2, 0, 2]) IC_cusp
#guard !checkIrrQ (ofList [-1/5, 0, 1]) ⟨5, [([1], [0])]⟩

/-! ## G1: maximality -/

#guard gMax C_cusp B_cusp MC_cusp
#guard gMax C_tri B_tri MC_tri
#guard gMax C_quart B_quart MC_quart
#guard gMax C_cuspInf B_cuspInf MC_cuspInf
-- the cusp's equation order (not maximal), with the producer's honest best certificate
#guard !gMax C_cusp Beq_cusp MCeq_cusp
-- adversarial (rule 9b): the g = 1 forgery (claimed trace radical pO) on the equation order
#guard !gMax C_cusp Beq_cusp MCforge_cusp
-- p missing the discriminant's prime; p = x², not squarefree (with a and a₂ kept consistent)
#guard !gMax C_cusp B_cusp { MC_cusp with p := 1 }
#guard !gMax C_cusp B_cusp { MC_cusp with p := ofList [0, 0, 1], a₂ := ofList [0, 0, 0, 1/4] }
-- degenerate witnesses: a zero denominator, a singular basis, k = 0, the empty certificate
#guard !gMax C_cusp { B_cusp with den := [1, 0] } MC_cusp
#guard !gMax C_cusp ⟨[[1], [1]], [1, 1]⟩ MC_cusp
#guard !gMax C_cusp B_cusp { MC_cusp with k := 0 }
#guard !gMax C_cusp B_cusp default
-- a basis that is not a ring: 1, y/x²
#guard !gMax C_cusp ⟨[[1], [0, 1]], [1, ofList [0, 0, 1]]⟩ MC_cusp
-- the quartic with k one too small
#guard !gMax C_quart B_quart { MC_quart with k := MC_quart.k - 1 }
-- an inconsistent cofactor w
#guard !gMax C_cusp B_cusp { MC_cusp with w := ofList [1, 1] }


/-! ## G2: places and fibres -/

def FW_cusp0 : FibreW := ⟨ofList [0, 1], [PW_cusp0], []⟩
def FW_cusp1 : FibreW := ⟨ofList [-1, 1], [PW_cusp1p, PW_cusp1m], [[ofList [-1], ofList [0, 1]]]⟩
def FW_tri0 : FibreW := ⟨ofList [0, 1], [PW_tri0], []⟩
def FW_tri2 : FibreW := ⟨ofList [-2, 1], [PW_tri2], []⟩
def FW_cuspInf : FibreW := ⟨ofList [0, 1], [PW_cuspInf], []⟩

-- honest inputs: the cusp over x = 0 (e = 2), x = 1 (two places), ∞ (e = 2, on w² = t);
-- the trigonal genus-3 curve over x = 0 (e = 3) and x = 2 (f = 3: residue field ℚ(∛15))
#guard gPlace C_cusp B_cusp (ofList [0, 1]) PW_cusp0
#guard gPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard gPlace C_cusp B_cusp (ofList [-1, 1]) PW_cusp1m
#guard gPlace C_tri B_tri (ofList [0, 1]) PW_tri0
#guard gPlace C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard gFibre C_cusp B_cusp FW_cusp0
#guard gFibre C_cusp B_cusp FW_cusp1
#guard gFibre C_tri B_tri FW_tri0
#guard gFibre C_tri B_tri FW_tri2
#guard C_cusp.atInf.low == C_cuspInf.low
#guard gFibre C_cuspInf B_cuspInf FW_cuspInf

-- wrong ramification, a zero c, no expansion terms, M < N, a wrong root, a wrong fibre
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 1 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with e := 0 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with c := 0, cinv := 0 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [] }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with M := 2 }
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with z0 := 1 }
#guard !gPlace C_cusp B_cusp (ofList [-2, 1]) PW_cusp1p
-- the uniformizer witness must have order 1 (x has order 2 at the cusp's place over 0)
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with unif := [ofList [0, 1], 0] }
-- the residue generator must have value θ (ℚ(∛15): 0 is not θ)
#guard !gPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with resgen := [0, 0, 0] }
-- a residue field claimed of degree 3 whose μ is reducible (z³ − 8 = (z − 2)(z² + 2z + 4))
#guard !gPlace C_tri B_tri (ofList [-2, 1]) { PW_tri2 with μ := ofList [-8, 0, 0, 1] }
-- a fibre missing a place (Σ e f = 1 ≠ 2), and the same place listed twice
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p], sep := [] }
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p] }
-- a separating element that does not separate (x − 1 vanishes at both places)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with sep := [[ofList [-1, 1], 0]] }
-- a fibre over a reducible π (x² − 1)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with π := ofList [-1, 0, 1] }


/-! ## Adversarial forgeries (rule 9b): each satisfies every conjunct but one, and claims something
false. Each is a permanent test; the mutation table records which conjunct it pins. -/

-- G1-E2, monic (M3): 25y² + 15y + 2 = (5y + 1)(5y + 2); mod 5 it is the constant 2, which passes
-- Rabin vacuously (degree drop)
#guard !checkIrrQ (ofList [2, 15, 25]) ⟨5, [([0], [3])]⟩
-- G1-E2, q-integrality (M5): y² − (51/5)y + 2 = (y − 1/5)(y − 10); reading 1/5 as 0 mod 5 gives the
-- irreducible y² + 2
#guard !checkIrrQ (ofList [2, -51/5, 1]) ⟨5, [([0, 4], [3])]⟩
-- G1-E2, Frobenius (M6): (y² + 1)(y³ − 2), factors irreducible mod 7 of degrees 2 and 3, so
-- X^7 − X is coprime to it; only X^(7⁵) ≢ X rejects it
#guard !checkIrrQ IRRforge5 ICforge5

/-- The cusp's equation order's structure constants (basis 1, y). -/
def mEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
/-- `Cw[j][m] = m[m][j]`: the coordinates when the generators are a multiple of the identity. -/
def CwEq : List (List (List PQ)) := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 0, 1], 0]]]
def xP : PQ := ofList [0, 1]

/-- A certificate claiming the cusp's equation order is maximal with `p = 1` (no prime at all). -/
def MCp1 : MaxCert :=
  { one := [1, 0], m := mEq, p := 1, e := 0, a := 1, a₂ := 1, w := 1, al' := 1, be' := 0,
    s := 1, t := 0, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [0, 0, 0, 2]],
    g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1, Cw := CwEq,
    Psi := [[0, 0, 0, 0], [0, 0, 0, 0]], R := [[-1, 0], [0, -1]] }
-- c2, disc = a·w (M14): disc = 4x³ but a·w = 1
#guard !gMax C_cusp Beq_cusp MCp1
-- c2, a·a₂ = p^e (M15): a := disc, but a·a₂ = 4x³ ≠ 1 = p⁰
#guard !gMax C_cusp Beq_cusp { MCp1 with a := ofList [0, 0, 0, 4] }

/-- The `I = pO` family at `p = x` on the equation order (the claimed trace radical too small). -/
def MCpO : MaxCert :=
  { one := [1, 0], m := mEq, p := xP, e := 3, a := ofList [0, 0, 0, 1], a₂ := 1, w := 4,
    al' := ofList [1/4], be' := 0, s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [xP, xP], al := [0, 0], be := [1, 1], k := 1, Cw := CwEq,
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
-- c3, U T V = D (M18): D claimed to be the identity
#guard !gMax C_cusp Beq_cusp MCpO
-- c3, Vi V = 1 (M20): V = x·1 (not invertible), D = T·x, g = (x, x), h = (1, 1)
#guard !gMax C_cusp Beq_cusp { MCpO with V := [[xP, 0], [0, xP]], d := [ofList [0, 2], ofList [0, 0, 0, 0, 2]], g := [xP, xP], h := [1, 1], al := [1, 1], be := [0, 0] }
-- c3, p = g h (M21): honest Smith data (g = (1, x)), h forged to (x, x) instead of (x, 1)
#guard !gMax C_cusp Beq_cusp { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], al := [0, 1], be := [1/2, 0] }
-- c5, Cw (M25): honest trace radical (x, y), k = 2; Cw[0][1] forged to (0, 1) (claims y·x = y)
#guard !gMax C_cusp Beq_cusp { MCpO with d := [2, ofList [0, 0, 0, 2]], g := [1, xP], h := [xP, 1], al := [0, 1], be := [1/2, 0], k := 2, Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [0, 0, 1], 0]]] }

-- c0, det (M11): the singular "basis" (1, 1) with the algebra ℚ[x] × ℚ[x] as structure: every
-- other conjunct passes with p = 1, on any curve with n = 2
#guard !gMax C_cusp ⟨[[1], [1]], [1, 1]⟩
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], p := 1, e := 0, a := 1, a₂ := 1,
    w := 1, al' := 1, be' := 0, s := 1, t := 0, U := [[1, -1], [-1, 2]], V := mid 2, Vi := mid 2,
    d := [1, 1], g := [1, 1], h := [1, 1], al := [1, 1], be := [0, 0], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [0, 1]]], Psi := [[0, 0, 0, 0], [0, 0, 0, 0]],
    R := [[-1, 0], [0, -1]] }

/-- `y² = x²(x − 1)²(x + 2)` with the order `ℚ[x][y/x]`: maximal at `x`, not at `x − 1`. -/
def C_two : Curve := ⟨2, [ofList [0, 0, -2, 3, 0, -1], 0]⟩
def B_two : OrderBasis := ⟨[[1], [0, 1]], [1, xP]⟩
def MC_two : MaxCert :=
  { one := [1, 0], m := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]], p := xP, e := 0,
    a := 1, a₂ := 1, w := ofList [8, -12, 0, 4], al' := ofList [1/8], be' := ofList [3/2, 0, -1/2],
    s := 0, t := 1, U := mid 2, V := mid 2, Vi := mid 2, d := [2, ofList [4, -6, 0, 2]],
    g := [1, 1], h := [xP, xP], al := [0, ofList [3/2, 0, -1/2]], be := [1/2, 1/4], k := 1,
    Cw := [[[1, 0], [0, 1]], [[0, 1], [ofList [2, -3, 0, 1], 0]]],
    Psi := [[1, 0, 0, 0], [0, 1, 0, 0]], R := [[0, 0], [0, 0]] }
-- honest: the order is maximal at x
#guard gMaxAt C_two B_two MC_two
-- global (M27): the cofactor w = 4(x − 1)²(x + 2) is not a constant, so x − 1 is never checked
#guard !gMax C_two B_two MC_two

-- G2, μ irreducible (M28): the cusp over x = 4 has two rational places (y = ±8); one "place" with
-- the reducible μ = z² − 64 (claimed f = 2) passes every other check, and makes a one-place fibre
#guard !gPlace C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard !gFibre C_cusp B_cusp ⟨ofList [-4, 1], [PW_forgeMu], []⟩
-- G2, vanishing below M (M33): y = 2t³ is not on the cusp (t⁶ coefficient 3), h(Z) = 4Z
#guard !gPlace C_cusp B_cusp (ofList [0, 1]) { PW_cusp0 with ys := [0, 0, 0, 2], dinv := ofList [1/4] }

/-- `(y − x)² = x⁵`: at `x = 0` one place with `e = 2`; a forged `e = 1` expansion `y = t + t²Z`
has `h(Z) = Z²`, a double root, and no solution. -/
def C_tac : Curve := ⟨2, [ofList [0, 0, 1, 0, 0, -1], ofList [0, -2]]⟩
def B_eq2 : OrderBasis := ⟨[[1], [0, 1]], [1, 1]⟩
-- G2, simple root (M35)
#guard !gPlace C_tac B_eq2 (ofList [0, 1])
  { πIrr := default, μ := ofList [0, 1], μIrr := default, α := 0, e := 1, c := 1, cinv := 1, ys := [0, 1], M := 4,
    z0 := 0, dinv := 0, unif := [xP, 0], resgen := [0, 0] }

-- G2, fibre: a bogus place (y = 5 at x = 1) in place of the true second place (M39)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
-- the same place twice, with no separating element (M42) and with one that is a unit at both (M43)
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [] }
#guard !gFibre C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

-- Completeness gap of G1-E2 (refusal, not a soundness issue). ILLUSTRATIVE ONLY (review L-4): the
-- guard tries two fixed witnesses; the evidence that no certificate exists is v4check.py. f = y⁴ − 2(2x + 1)y² + 1, the
-- minimal polynomial of √x + √(x + 1), is irreducible over ℚ(x) with Galois group V₄ (no 4-cycle),
-- so f(a, y) is reducible mod every prime and Rabin's test never applies (v4check.py: 0 hits for
-- a ∈ [−10, 10], q < 300). The checker refuses; ADR 0025 "The irreducibility certificate's reach".
def C_v4 : Curve := ⟨4, [1, 0, ofList [-2, -4], 0]⟩
#guard ((List.range 5).map (fun a => (a : ℚ) - 2)).all fun a => [3, 5, 7, 11, 13].all fun q =>
  !checkIrr C_v4 a ⟨q, [([1], [0])]⟩ && !checkIrr C_v4 a ⟨q, [([0, 1], [1])]⟩


/-! ## v2 tests (review of draft v1) -/

-- H-1: the place check certifies π. The honest trigonal place over x = 2 with a reducible π
-- ((x − 2)³, (x − 2)(x − 3)(x − 5)) passed v1's gPlace; S7 would then claim f = 1 (true: 3)
#guard !gPlace C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard !gPlace C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2
#guard !gPlace C_tri B_tri (ofList [-8, 12, -6, 1]) { PW_tri2 with πIrr := ⟨5, [([1], [0])]⟩ }
-- honest control for the new conjunct: the cusp over the irreducible π = x² − 2: one place,
-- e = 1, residue field ℚ(2^(1/4)) (α = θ²), f = 4/2 = 2
#guard gPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard gFibre C_cusp B_cusp ⟨ofList [-2, 0, 1], [PW_cusp2], []⟩

-- M-1 (review X6): q-adic denominators read as num only: (y − 1/2)(y − 1) would pass
#guard !checkIrrQ (ofList [1/2, -3/2, 1]) ⟨3, [([0, 2], [1])]⟩
-- M-1 (review X8): n = 6 needs witnesses for r = 2 and r = 3; (y² + 1)(y² + y + 2)(y² + 2y + 2),
-- three irreducible quadratics mod 3, passes the r = 2 condition alone
#guard !checkIrrQ (ofList [4, 6, 10, 9, 7, 3, 1]) ⟨3, [([0, 1, 0, 2], [1])]⟩
-- honest control with two prime factors of n: y⁶ + x·y + 1
#guard C_six.Valid && checkIrr C_six IA_six IC_six

-- M-1: a fibre with three places (y³ − y − x over x = 0: y ≈ −1, 0, 1), and a non-transitive
-- forgery (review X12): places (−1, 0, −1) with separators valid for the pairs (0,1) and (1,2)
-- only; the true place y ≈ 1 is missing
#guard gMax C_cub B_cub MC_cub
#guard gFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp],
  [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩
#guard !gFibre C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubm],
  [[1, 1, 0], [0, 1, 0], [0, 1, 0]]⟩


/-! ## Sign-off review of v2: L-1's forgeries (permanent guards)

Each makes a false fibre claim: one place over `x = 1` on the cusp, which has two. Each passes every
`gPlace` conjunct but one (verified by the reviewer against `gPlace` without that conjunct),
and is refused here for a grid of 75 witnesses. -/

def gridSO : List (List PQ) :=
  ([-2, -1, 0, 1, 2].flatMap fun a => [-2, -1, 0, 1, 2].flatMap fun b => [-1, 0, 1].map fun c =>
    [ofList [a, b], ofList [c]])
-- F1 (inflated e): x = 1 + t², y = 1 + (3/2)t² + (3/8)t⁴ + t⁵Z, h(Z) = 2Z, z0 = 0 (a valid Hensel
-- certificate); every computed series is even, so only the uniformizer conjunct refuses it
def PW_F1 : PlaceW := { PW_cusp1p with e := 2, ys := [1, 0, 3/2, 0, 3/8], M := 5, z0 := 0, dinv := ofList [1/2] }
#guard gridSO.all fun u => !gPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F1 with unif := u }
#guard gridSO.all fun u => !gFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F1 with unif := u }], []⟩
-- F2 (inflated f): the rational place over x = 1 written over ℚ(√2) (μ = z² − 2, certified), so
-- f = 2; every value is rational, so only the residue generator refuses it
def PW_F2 : PlaceW := { PW_cusp1p with μ := ofList [-2, 0, 1], μIrr := ⟨5, [([0, 1], [2])]⟩ }
#guard gridSO.all fun u => !gPlace C_cusp B_cusp (ofList [-1, 1]) { PW_F2 with resgen := u }
#guard gridSO.all fun u => !gFibre C_cusp B_cusp ⟨ofList [-1, 1], [{ PW_F2 with resgen := u }], []⟩


/-! ## Part 2: base change to number fields (`ℚ(√2)`, `ℚ(i)`, `ℚ(∛15)`), `S = irrCertNF`

Every check but irreducibility is a set of polynomial identities and non-vanishings, preserved by
the injective `ℚ → K`; so base-changed honest data pass over `K` exactly when the fibre polynomials
and residue polynomials stay irreducible over `K`. A fibre that splits over `K` is refused (its
place witnesses are not places over `K`): the splitting-fibre rows. -/

open Risch.NumField Risch.AlgC

def m2 : PQ := ofList [-2, 0, 1]
theorem m2d : 2 ≤ m2.natDegree := by native_decide
abbrev P2 : CompPoly.Extension.ExtensionParams ℚ := nfParams m2 m2d
instance : Fact (Irreducible P2.poly) := fact_irreducible_of_checkIrrZ m2 m2d (zcertOf m2) (by native_decide)
def mi : PQ := ofList [1, 0, 1]
theorem mid' : 2 ≤ mi.natDegree := by native_decide
abbrev Pi : CompPoly.Extension.ExtensionParams ℚ := nfParams mi mid'
instance : Fact (Irreducible Pi.poly) := fact_irreducible_of_checkIrrZ mi mid' (zcertOf mi) (by native_decide)
def m15 : PQ := ofList [-15, 0, 0, 1]
theorem m15d : 2 ≤ m15.natDegree := by native_decide
abbrev P15 : CompPoly.Extension.ExtensionParams ℚ := nfParams m15 m15d
instance : Fact (Irreducible P15.poly) := fact_irreducible_of_checkIrrZ m15 m15d (zcertOf m15) (by native_decide)

section BC
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

def bc (a : PQ) : Poly (NF P) := CPolynomial.mapRingHom (Rat.castHom (NF P)) a
def bcL (u : List PQ) : List (Poly (NF P)) := u.map (bc P)
def bcLL (u : List (List PQ)) : List (List (Poly (NF P))) := u.map (bcL P)
def bcB (B : GC.OrderBasis) : K0Draft.OrderBasis (NF P) := ⟨bcLL P B.num, bcL P B.den⟩
def bcMC (c : GC.MaxCert) : K0Draft.MaxCert (NF P) :=
  ⟨bcL P c.one, c.m.map (bcLL P), bc P c.p, c.e, bc P c.a, bc P c.a₂, bc P c.w, bc P c.al',
   bc P c.be', bc P c.s, bc P c.t, bcLL P c.U, bcLL P c.V, bcLL P c.Vi, bcL P c.d, bcL P c.g,
   bcL P c.h, bcL P c.al, bcL P c.be, c.k, c.Cw.map (bcLL P), bcLL P c.Psi, bcLL P c.R⟩
def bcW (w : GC.PlaceW) : PlaceWK (NF P) Unit :=
  ⟨(), bc P w.μ, (), bc P w.α, w.e, bc P w.c, bc P w.cinv, bcL P w.ys, w.M, bc P w.z0, bc P w.dinv,
   bcL P w.unif, bcL P w.resgen⟩
def bcF (fw : GC.FibreW) : FibreWK (NF P) Unit := ⟨bc P fw.π, fw.places.map (bcW P), bcLL P fw.sep⟩

def kMax (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  K0Draft.checkMax (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bcMC P c)
def kMaxAt (C : GC.Curve) (B : GC.OrderBasis) (c : GC.MaxCert) : Bool :=
  K0Draft.checkMaxAt (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bcMC P c)
def kPlace (C : GC.Curve) (B : GC.OrderBasis) (π : PQ) (w : GC.PlaceW) : Bool :=
  checkPlaceK (F2.irrCertNF P) (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bc P π) (bcW P w)
def kFibre (C : GC.Curve) (B : GC.OrderBasis) (fw : GC.FibreW) : Bool :=
  checkFibreK (F2.irrCertNF P) (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bcF P fw)
end BC

-- honest maximality certificates stay valid over each field (identities and non-vanishings)
#guard [kMax P2 C_cusp B_cusp MC_cusp, kMax P2 C_tri B_tri MC_tri, kMax P2 C_cub B_cub MC_cub,
  kMax Pi C_cusp B_cusp MC_cusp, kMax Pi C_quart B_quart MC_quart, kMax P15 C_cuspInf B_cuspInf MC_cuspInf].all id
#guard kMaxAt P2 C_two B_two MC_two && !kMax P2 C_two B_two MC_two
-- maximality forgeries are refused over K too
#guard !kMax P2 C_cusp Beq_cusp MCforge_cusp && !kMax Pi C_cusp Beq_cusp MCp1 && !kMax P2 C_cusp Beq_cusp MCpO
-- honest places and fibres whose π and μ stay irreducible over K
#guard kPlace P2 C_cusp B_cusp (ofList [0, 1]) PW_cusp0 && kPlace P2 C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
#guard kPlace Pi C_tri B_tri (ofList [-2, 1]) PW_tri2 && kPlace P2 C_tri B_tri (ofList [-2, 1]) PW_tri2
#guard kFibre P2 C_cusp B_cusp FW_cusp1 && kFibre Pi C_cusp B_cusp FW_cusp0 && kFibre P2 C_tri B_tri FW_tri2
#guard kFibre P2 C_cuspInf B_cuspInf FW_cuspInf
#guard kFibre Pi C_cub B_cub ⟨ofList [0, 1], [PW_cubm, PW_cub0, PW_cubp], [[1, 1, 0], [1, 1, 0], [0, 1, 0]]⟩
-- splitting fibres (degenerate row): over ℚ(√2), π = x² − 2 splits, so ℚ's one place over it is
-- refused (accepted over ℚ and over ℚ(i), where π and μ = z⁴ − 2 stay irreducible)
#guard gPlace C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2 && kPlace Pi C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard !kPlace P2 C_cusp B_cusp (ofList [-2, 0, 1]) PW_cusp2
#guard !kFibre P2 C_cusp B_cusp ⟨ofList [-2, 0, 1], [PW_cusp2], []⟩
-- over ℚ(∛15), μ = z³ − 15 of the trigonal place over x = 2 splits (π = x − 2 does not): refused by
-- the μ check alone
#guard !kPlace P15 C_tri B_tri (ofList [-2, 1]) PW_tri2 && kPlace P15 C_cusp B_cusp (ofList [-1, 1]) PW_cusp1p
-- forgeries over K: reducible π (H-1's), reducible μ (M28), a bogus second place (M39)
#guard !kPlace P2 C_tri B_tri (ofList [-30, 31, -10, 1]) PW_tri2 && !kPlace Pi C_tri B_tri (ofList [-8, 12, -6, 1]) PW_tri2
#guard !kPlace P2 C_cusp B_cusp (ofList [-4, 1]) PW_forgeMu
#guard !kFibre Pi C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, { PW_cusp1p with ys := [5] }] }
#guard !kFibre P2 C_cusp B_cusp { FW_cusp1 with places := [PW_cusp1p, PW_cusp1p], sep := [[1, 0]] }

/-! ## Part 3: degenerate rows and the services -/

-- the factor-derived check refuses g = 0 and a non-monic irreducible g (B-D1's completeness is for
-- monic g only; the checkers' μ and π are monic by construction of the witnesses)
#guard !(F2.irrCertNF P2).check 0 () && !(F2.irrCertNF P2).check (CPolynomial.C 2 * (CPolynomial.X ^ 2 + 1)) ()
#guard (F2.irrCertNF P2).check (CPolynomial.X ^ 2 + 1) () && !(F2.irrCertNF P2).check (CPolynomial.X ^ 2 - 2) ()
-- ℚ's fast path: g = 0 refused; the producer's witness passes on monic irreducibles (completeness
-- rides on ZCert, the Rabin half is an accelerator)
#guard !irrQZ.check 0 (irrQZ.produce 0) && irrQZ.check (ofList [-2, 0, 1]) (irrQZ.produce (ofList [-2, 0, 1]))
#guard irrQZ.check (ofList [-15, 0, 0, 1]) (irrQZ.produce (ofList [-15, 0, 0, 1])) && !irrQZ.check (ofList [-64, 0, 1]) (irrQZ.produce (ofList [-64, 0, 1]))
-- a zero curve (y² = 0, valid shape) has no maximality certificate: the honest cusp data fail on it
#guard !K0Draft.checkMax (⟨2, [0, 0]⟩ : K0Draft.Curve (NF P2)) (bcB P2 B_cusp) (bcMC P2 MC_cusp)
-- base change keeps n and maps the coefficients
#guard (K0Draft.Curve.baseChange (NF P2) C_tri).n == 3 && (K0Draft.Curve.baseChange (NF P2) C_tri).low == bcL P2 C_tri.low
-- ℚ's degree-1 primes: the least p > B with p ≡ 1 (mod n); the residue of 1/2 mod 13 is 7
#guard (degOnePrimeQ.find 10 3).p == 13 && (degOnePrimeQ.find 0 1).p == 2 && (degOnePrimeQ.find 20 4).p == 29
#guard (degOnePrimeQ.find 10 3).res (1/2) == 7 && (degOnePrimeQ.find 10 3).isInt (1/2) && !(degOnePrimeQ.find 10 3).isInt (1/13)
-- L-3: the generic names at ℚ
#guard (pXK : Poly ℚ) == GC.pX && pCK (3 : ℚ) == GC.pC 3

end Risch.GC.K0T


/-! # Part 1b: `Test/Adr29Checks.lean` (ADR 0029 Appendix B and the review forgeries), its
checkers re-pointed at the generic ones at `K = ℚ` -/

/-!
# ADR 0029's tests (Appendix B, verbatim), with the review's forgeries (v2)

Copied from ADR 0029 (accepted 2026-11-14), Appendix B: `Data.lean` (from `~/scratch/adr29/prod.py`,
untrusted data), `LinvW.lean` (the left inverses, computed from the checker's own bands), `Tests.lean`
(sanity, guards, forgeries), and the review's forgeries and controls (v2: review M-1, M-2, M-3), each
block in the ADR's order. Every forgery is a permanent test (CLAUDE.md rule 9b).
-/

-- Generated by ~/scratch/adr29/prod.py (untrusted data for the checkers).

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly

def C_cusp : Curve := ⟨2, [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MC_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_cusp : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_cusp : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := (0 : PQ), s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_cusp_c0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 27, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_c0], []⟩

def PW_cusp_c1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(3/2 : ℚ)], ofList [(3/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(3/128 : ℚ)], ofList [(-3/256 : ℚ)], ofList [(7/1024 : ℚ)], ofList [(-9/2048 : ℚ)], ofList [(99/32768 : ℚ)], ofList [(-143/65536 : ℚ)], ofList [(429/262144 : ℚ)], ofList [(-663/524288 : ℚ)], ofList [(4199/4194304 : ℚ)], ofList [(-6783/8388608 : ℚ)], ofList [(22287/33554432 : ℚ)], ofList [(-37145/67108864 : ℚ)], ofList [(1002915/2147483648 : ℚ)], ofList [(-1710855/4294967296 : ℚ)], ofList [(5892945/17179869184 : ℚ)], ofList [(-10235115/34359738368 : ℚ)], ofList [(71645805/274877906944 : ℚ)], ofList [(-126233085/549755813888 : ℚ)], ofList [(447553665/2199023255552 : ℚ)], ofList [(-797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(11435320455/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_c1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-3/2 : ℚ)], ofList [(-3/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-3/128 : ℚ)], ofList [(3/256 : ℚ)], ofList [(-7/1024 : ℚ)], ofList [(9/2048 : ℚ)], ofList [(-99/32768 : ℚ)], ofList [(143/65536 : ℚ)], ofList [(-429/262144 : ℚ)], ofList [(663/524288 : ℚ)], ofList [(-4199/4194304 : ℚ)], ofList [(6783/8388608 : ℚ)], ofList [(-22287/33554432 : ℚ)], ofList [(37145/67108864 : ℚ)], ofList [(-1002915/2147483648 : ℚ)], ofList [(1710855/4294967296 : ℚ)], ofList [(-5892945/17179869184 : ℚ)], ofList [(10235115/34359738368 : ℚ)], ofList [(-71645805/274877906944 : ℚ)], ofList [(126233085/549755813888 : ℚ)], ofList [(-447553665/2199023255552 : ℚ)], ofList [(797813055/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-11435320455/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_cusp1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_c1p, PW_cusp_c1m], [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]]⟩

def PW_cusp_c2 : PlaceW := { πIrr := ⟨3, [([0, 2], [1])]⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([0, 0, 0, 1], [2])]⟩, α := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (3/2 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/16 : ℚ)], ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (3/512 : ℚ)], ofList [(0 : ℚ), (-3/1024 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (7/8192 : ℚ)], ofList [(0 : ℚ), (-9/16384 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (99/524288 : ℚ)], ofList [(0 : ℚ), (-143/1048576 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (429/8388608 : ℚ)], ofList [(0 : ℚ), (-663/16777216 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (4199/268435456 : ℚ)], ofList [(0 : ℚ), (-6783/536870912 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (22287/4294967296 : ℚ)], ofList [(0 : ℚ), (-37145/8589934592 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1002915/549755813888 : ℚ)], ofList [(0 : ℚ), (-1710855/1099511627776 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (5892945/8796093022208 : ℚ)], ofList [(0 : ℚ), (-10235115/17592186044416 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (71645805/281474976710656 : ℚ)], ofList [(0 : ℚ), (-126233085/562949953421312 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (447553665/4503599627370496 : ℚ)], ofList [(0 : ℚ), (-797813055/9007199254740992 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (11435320455/288230376151711744 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_cusp2 : FibreW := ⟨ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], [PW_cusp_c2], []⟩

def PW_cusp_cinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_cusp : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_cusp_cinf], []⟩

def PW_cusp_ct1p : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], ofList [(1/2 : ℚ)], ofList [(-1/8 : ℚ)], ofList [(1/16 : ℚ)], ofList [(-5/128 : ℚ)], ofList [(7/256 : ℚ)], ofList [(-21/1024 : ℚ)], ofList [(33/2048 : ℚ)], ofList [(-429/32768 : ℚ)], ofList [(715/65536 : ℚ)], ofList [(-2431/262144 : ℚ)], ofList [(4199/524288 : ℚ)], ofList [(-29393/4194304 : ℚ)], ofList [(52003/8388608 : ℚ)], ofList [(-185725/33554432 : ℚ)], ofList [(334305/67108864 : ℚ)], ofList [(-9694845/2147483648 : ℚ)], ofList [(17678835/4294967296 : ℚ)], ofList [(-64822395/17179869184 : ℚ)], ofList [(119409675/34359738368 : ℚ)], ofList [(-883631595/274877906944 : ℚ)], ofList [(1641030105/549755813888 : ℚ)], ofList [(-6116566755/2199023255552 : ℚ)], ofList [(11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(-171529806825/70368744177664 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_cusp_ct1m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], ofList [(-1/2 : ℚ)], ofList [(1/8 : ℚ)], ofList [(-1/16 : ℚ)], ofList [(5/128 : ℚ)], ofList [(-7/256 : ℚ)], ofList [(21/1024 : ℚ)], ofList [(-33/2048 : ℚ)], ofList [(429/32768 : ℚ)], ofList [(-715/65536 : ℚ)], ofList [(2431/262144 : ℚ)], ofList [(-4199/524288 : ℚ)], ofList [(29393/4194304 : ℚ)], ofList [(-52003/8388608 : ℚ)], ofList [(185725/33554432 : ℚ)], ofList [(-334305/67108864 : ℚ)], ofList [(9694845/2147483648 : ℚ)], ofList [(-17678835/4294967296 : ℚ)], ofList [(64822395/17179869184 : ℚ)], ofList [(-119409675/34359738368 : ℚ)], ofList [(883631595/274877906944 : ℚ)], ofList [(-1641030105/549755813888 : ℚ)], ofList [(6116566755/2199023255552 : ℚ)], ofList [(-11435320455/4398046511104 : ℚ)]], M := 24, z0 := ofList [(171529806825/70368744177664 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWt1_cusp : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_cusp_ct1p, PW_cusp_ct1m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_cusp : WSupp := ⟨[FW_cusp0, FW_cusp1, FW_cusp2], FWi_cusp⟩

def C_pic : Curve := ⟨3, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ)]⟩

def B_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_pic : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], a₂ := ofList [(-1/27 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/4 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def Bi_pic : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]⟩

def MCi_pic : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 2, a := ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(-27 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-54 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-27 : ℚ)], al' := ofList [(-1/27 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)]], [(0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ)]], V := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)], ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], k := 3, Cw := [[[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], [[(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), (0 : PQ)]] }

def PW_pic_p01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-154/6561 : ℚ)], dinv := ofList [(1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def PW_pic_p0w : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(1 : ℚ), (1 : ℚ), (1 : ℚ)], μIrr := ⟨5, [([2, 4], [3])]⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1/9 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (5/81 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-10/243 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(0 : ℚ), (22/729 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(0 : ℚ), (-154/6561 : ℚ)], dinv := ofList [(0 : ℚ), (1/3 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_p01, PW_pic_p0w], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]]⟩

def PW_pic_p1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨7, [([0, 0, 6], [3])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2/3 : ℚ)], ofList [(0 : ℚ), (5/9 : ℚ)], ofList [(0 : ℚ), (-14/81 : ℚ)], ofList [(0 : ℚ), (-77/486 : ℚ)], ofList [(0 : ℚ), (200/729 : ℚ)], ofList [(0 : ℚ), (-514/6561 : ℚ)], ofList [(0 : ℚ), (-4454/19683 : ℚ)], ofList [(0 : ℚ), (67525/236196 : ℚ)], ofList [(0 : ℚ), (69553/3188646 : ℚ)], ofList [(0 : ℚ), (-7211435/19131876 : ℚ)], ofList [(0 : ℚ), (8820149/28697814 : ℚ)], ofList [(0 : ℚ), (232061503/1033121304 : ℚ)], ofList [(0 : ℚ), (-240430520/387420489 : ℚ)], ofList [(0 : ℚ), (296461186/1162261467 : ℚ)], ofList [(0 : ℚ), (6668669362/10460353203 : ℚ)], ofList [(0 : ℚ), (-238609008671/251048476872 : ℚ)], ofList [(0 : ℚ), (-14272043959/376572715308 : ℚ)], ofList [(0 : ℚ), (28828197979093/20334926626632 : ℚ)], ofList [(0 : ℚ), (-38652569448425/30502389939948 : ℚ)], ofList [(0 : ℚ), (-333585850976279/366028679279376 : ℚ)], ofList [(0 : ℚ), (565112932692671/205891132094649 : ℚ)], ofList [(0 : ℚ), (-3007945995480725/2470693585135788 : ℚ)], ofList [(0 : ℚ), (-22186650788405231/7412080755407364 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (2497816708891220489/533669814389330208 : ℚ)], dinv := ofList [(0 : ℚ), (1/6 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)] }

def FW_pic1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_pic_p1], []⟩

def PW_pic_pinf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 3, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/3 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 28, z0 := (0 : PQ), dinv := ofList [(1/3 : ℚ)], unif := [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ), (0 : PQ)] }

def FWi_pic : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_pic_pinf], []⟩

def S_pic : WSupp := ⟨[FW_pic0, FW_pic1], FWi_pic⟩

def C_six : Curve := ⟨2, [ofList [(-1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_six : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(1 : ℚ)], t := ofList [(0 : ℚ), (-1/6 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_six : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_six : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 0, a := ofList [(1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], al := [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 1, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_six_s01 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_s0m : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FW_six0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_s01, PW_six_s0m], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def PW_six_sinfp : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(-5/128 : ℚ)], dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def PW_six_sinfm : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(-1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ)], M := 24, z0 := ofList [(5/128 : ℚ)], dinv := ofList [(-1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_six : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_six_sinfp, PW_six_sinfm], [[ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]]⟩

def S_six : WSupp := ⟨[FW_six0], FWi_six⟩

def C_ell : Curve := ⟨2, [ofList [(0 : ℚ), (-1 : ℚ), (0 : ℚ), (-1 : ℚ)], (0 : PQ)]⟩

def B_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MC_ell : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (4 : ℚ), (0 : ℚ), (4 : ℚ)], a₂ := ofList [(1/4 : ℚ)], w := ofList [(1 : ℚ)], al' := ofList [(1 : ℚ)], be' := (0 : PQ), s := ofList [(0 : ℚ), (-9/2 : ℚ)], t := ofList [(1 : ℚ), (0 : ℚ), (3/2 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), (0 : PQ)], be := [ofList [(1 : ℚ)], ofList [(1 : ℚ)]], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def Bi_ell : OrderBasis := ⟨[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]⟩

def MCi_ell : MaxCert := { one := [ofList [(1 : ℚ)], (0 : PQ)], m := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], p := ofList [(0 : ℚ), (1 : ℚ)], e := 1, a := ofList [(0 : ℚ), (1 : ℚ)], a₂ := ofList [(1 : ℚ)], w := ofList [(4 : ℚ), (0 : ℚ), (4 : ℚ)], al' := ofList [(1/4 : ℚ)], be' := ofList [(0 : ℚ), (-1 : ℚ)], s := (0 : PQ), t := ofList [(1 : ℚ)], U := [[ofList [(1/2 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1/2 : ℚ)]]], V := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], Vi := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ), (0 : ℚ), (1 : ℚ)]], g := [ofList [(1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], h := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(1 : ℚ)]], al := [(0 : PQ), ofList [(1 : ℚ)]], be := [ofList [(1 : ℚ)], (0 : PQ)], k := 2, Cw := [[[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], [[(0 : PQ), ofList [(1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)]]], Psi := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)]], R := [[(0 : PQ), (0 : PQ)], [(0 : PQ), (0 : PQ)]] }

def PW_ell_e0 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FW_ell0 : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_e0], []⟩

def PW_ell_e1 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], μIrr := ⟨3, [([0, 2], [1])]⟩, α := ofList [(1 : ℚ)], e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (1/4 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1/32 : ℚ)], ofList [(0 : ℚ), (1/32 : ℚ)], ofList [(0 : ℚ), (-3/128 : ℚ)], ofList [(0 : ℚ), (1/64 : ℚ)], ofList [(0 : ℚ), (-21/2048 : ℚ)], ofList [(0 : ℚ), (15/2048 : ℚ)], ofList [(0 : ℚ), (-49/8192 : ℚ)], ofList [(0 : ℚ), (11/2048 : ℚ)], ofList [(0 : ℚ), (-325/65536 : ℚ)], ofList [(0 : ℚ), (297/65536 : ℚ)], ofList [(0 : ℚ), (-1067/262144 : ℚ)], ofList [(0 : ℚ), (475/131072 : ℚ)], ofList [(0 : ℚ), (-27149/8388608 : ℚ)], ofList [(0 : ℚ), (24507/8388608 : ℚ)], ofList [(0 : ℚ), (-89573/33554432 : ℚ)], ofList [(0 : ℚ), (10327/4194304 : ℚ)], ofList [(0 : ℚ), (-612959/268435456 : ℚ)], ofList [(0 : ℚ), (570103/268435456 : ℚ)], ofList [(0 : ℚ), (-2125093/1073741824 : ℚ)], ofList [(0 : ℚ), (992307/536870912 : ℚ)]], M := 24, z0 := ofList [(0 : ℚ), (-29734145/17179869184 : ℚ)], dinv := ofList [(0 : ℚ), (1/4 : ℚ)], unif := [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), ofList [(1 : ℚ)]] }

def FW_ell1 : FibreW := ⟨ofList [(-1 : ℚ), (1 : ℚ)], [PW_ell_e1], []⟩

def PW_ell_einf : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 2, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-1/8 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/16 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(-5/128 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), ofList [(7/256 : ℚ)], (0 : PQ), (0 : PQ)], M := 25, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [(0 : PQ), ofList [(1 : ℚ)]], resgen := [(0 : PQ), (0 : PQ)] }

def FWi_ell : FibreW := ⟨ofList [(0 : ℚ), (1 : ℚ)], [PW_ell_einf], []⟩

def S_ell : WSupp := ⟨[FW_ell0, FW_ell1], FWi_ell⟩

def S_pic_nofib : WSupp := ⟨[], FWi_pic⟩

def M_c_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P0 : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_c_2inf : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_c_2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P1p_minf : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_P1p_minf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_negP0 : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_negP0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_P2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_P2 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_c_mix : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_c_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_p_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_3inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(3 : ℤ)]⟩
def LC_p_3inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_4inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_p_4inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_8inf : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_p_8inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_P0w : Mults := ⟨[[(0 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P0w : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-1 : ℤ), (-2 : ℤ), (0 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_P1 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_p_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_p_fib0_m : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_p_fib0_m : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_mix : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_p_mix : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_p_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_red0 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_p_redP01 : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_redP01 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(-2 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_p_notred : Mults := ⟨[[(1 : ℤ), (1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_notred : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_c_redP1p : Mults := ⟨[[(-1 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_redP1p : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(1 : ℚ)], ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(0 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_c2 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_c_c1m_c2 : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (1 : ℤ)], [(-1 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1m_c2 : LCert := { N := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], d := [(-2 : ℤ), (-2 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [0, 0, 1], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_neg : Mults := ⟨[[(-1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_p_neg : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ)], (0 : PQ)]], d := [(-2 : ℤ), (-3 : ℤ), (-2 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [1, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_c_neginf : Mults := ⟨[[(-1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_c_neginf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-2 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 0], hexp := [1, 0, 0], gexp := [0, 0, 0], L := [[], [], []], Linf := [] }

def M_c_c1p_m2c0 : Mults := ⟨[[(-2 : ℤ)], [(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_c_c1p_m2c0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ)], ofList [(0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ)]]], dexp := [0, 1, 0], hexp := [1, 0, 0], gexp := [0, 1, 0], L := [[], [], []], Linf := [] }

def M_p_3inf_nofib : Mults := ⟨[], [(3 : ℤ)]⟩
def LC_p_3inf_nofib : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [], hexp := [], gexp := [], L := [], Linf := [] }

def M_s_zero : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(0 : ℤ), (0 : ℤ)]⟩
def LC_s_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infs : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (1 : ℤ)]⟩
def LC_s_infs : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_3infp : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(3 : ℤ), (0 : ℤ)]⟩
def LC_s_3infp : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_infp_minfm : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(1 : ℤ), (-1 : ℤ)]⟩
def LC_s_infp_minfm : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_s_mix : Mults := ⟨[[(2 : ℤ), (0 : ℤ)]], [(2 : ℤ), (-1 : ℤ)]⟩
def LC_s_mix : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ)]], d := [(1 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ)], ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2], hexp := [0], gexp := [2], L := [[]], Linf := [] }

def M_s_red0 : Mults := ⟨[[(0 : ℤ), (0 : ℤ)]], [(-1 : ℤ), (0 : ℤ)]⟩
def LC_s_red0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-3 : ℤ)], S := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0], hexp := [0], gexp := [0], L := [[]], Linf := [] }

def M_e_zero : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_zero : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_e_3P0 : Mults := ⟨[[(3 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_3P0 : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0], hexp := [0, 0], gexp := [2, 0], L := [[], []], Linf := [] }

def M_e_P0_minf : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ)]], [(-1 : ℤ)]⟩
def LC_e_P0_minf : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(-1 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_2P0_m2inf : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ)]], [(-2 : ℤ)]⟩
def LC_e_2P0_m2inf : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(0 : ℤ), (-2 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (1 : ℚ)]]], dexp := [1, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_e_P1 : Mults := ⟨[[(0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_e_P1 : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (-1 : ℤ)], S := [[ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], dexp := [0, 1], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_e_mix : Mults := ⟨[[(5 : ℤ)], [(-1 : ℤ)]], [(1 : ℤ)]⟩
def LC_e_mix : LCert := { N := [[ofList [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [3, 0], hexp := [0, 1], gexp := [3, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_drop_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_extra_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_extra : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(3 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_8inf_move_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(8 : ℤ)]⟩
def LC_F_p_8inf_move : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ), (1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_divpi0_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_divpi0 : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(1 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_timespi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [2, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_P1_allpi1_dadj_M : Mults := ⟨[[(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_p_P1_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [0, 2], hexp := [0, 0], gexp := [0, 1], L := [[], []], Linf := [] }

def M_F_c_mix_nonreduced_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_nonreduced : LCert := { N := [[ofList [(1 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-3 : ℚ), (0 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)]]], dexp := [1, 0, 1], hexp := [0, 1, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_c_P2_drop_M : Mults := ⟨[[(0 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(1 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P2_drop : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [0, 0, 1], hexp := [0, 0, 0], gexp := [0, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_4inf_wrongD_M : Mults := ⟨[[(1 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(4 : ℤ)]⟩
def LC_F_p_4inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ), (-2 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [1, 0], L := [[], []], Linf := [] }

def M_F_c_2inf_wrongD_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(2 : ℤ)]⟩
def LC_F_c_2inf_wrongD : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (0 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_p_mix_timesrho_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timesrho : LCert := { N := [[ofList [(-2 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-2 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), (0 : PQ)], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_mix_allpi0_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(2 : ℤ), (1 : ℤ), (0 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ), (-2 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [4, 2], hexp := [0, 0], gexp := [3, 2], L := [[], []], Linf := [] }

def M_F_p_fib0_m_allpi0_dadj_M : Mults := ⟨[[(-1 : ℤ), (-1 : ℤ)], [(0 : ℤ)]], [(6 : ℤ)]⟩
def LC_F_p_fib0_m_allpi0_dadj : LCert := { N := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], d := [(2 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[ofList [(1 : ℚ)], (0 : PQ), (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)], (0 : PQ)], [(0 : PQ), (0 : PQ), ofList [(1 : ℚ)]]], dexp := [0, 0], hexp := [0, 0], gexp := [0, 0], L := [[], []], Linf := [] }

def M_F_c_P0_allpi0_dadj_M : Mults := ⟨[[(1 : ℤ)], [(0 : ℤ), (0 : ℤ)], [(0 : ℤ)]], [(0 : ℤ)]⟩
def LC_F_c_P0_allpi0_dadj : LCert := { N := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(1 : ℚ)]]], d := [(1 : ℤ), (1 : ℤ)], S := [[ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [2, 0, 0], hexp := [0, 0, 0], gexp := [1, 0, 0], L := [[], [], []], Linf := [] }

def M_F_c_mix_allpi1_dadj_M : Mults := ⟨[[(2 : ℤ)], [(0 : ℤ), (-1 : ℤ)], [(1 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_c_mix_allpi1_dadj : LCert := { N := [[ofList [(1 : ℚ)], ofList [(0 : ℚ), (-1 : ℚ)]], [ofList [(1 : ℚ)], ofList [(-1 : ℚ)]]], d := [(2 : ℤ), (2 : ℤ)], S := [[ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]], [ofList [(0 : ℚ), (2 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (-2 : ℚ), (0 : ℚ), (1 : ℚ)]]], dexp := [1, 1, 1], hexp := [0, 0, 0], gexp := [1, 0, 1], L := [[], [], []], Linf := [] }

def M_F_p_mix_timespi1_dadj_M : Mults := ⟨[[(3 : ℤ), (-1 : ℤ)], [(2 : ℤ)]], [(-2 : ℤ)]⟩
def LC_F_p_mix_timespi1_dadj : LCert := { N := [[ofList [(-1 : ℚ), (1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)], ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [ofList [(-1 : ℚ), (1 : ℚ)], (0 : PQ), (0 : PQ)]], d := [(0 : ℤ), (0 : ℤ), (-1 : ℤ)], S := [[(0 : PQ), (0 : PQ), ofList [(0 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ), (-1 : ℚ), (1 : ℚ)]], [ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)], (0 : PQ)], [(0 : PQ), ofList [(-1 : ℚ), (2 : ℚ), (-1 : ℚ)], ofList [(1 : ℚ), (-2 : ℚ), (1 : ℚ)]]], dexp := [3, 2], hexp := [1, 0], gexp := [3, 2], L := [[], []], Linf := [] }

end Risch.GC.K0T29

namespace Risch.GC.K0T29
open Risch.GC.K0W
open CompPoly
def LCL_c_zero : LCert := { LC_c_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P0 : LCert := { LC_c_P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_2inf : LCert := { LC_c_2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P1p_minf : LCert := { LC_c_P1p_minf with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ)]] }
def LCL_c_negP0 : LCert := { LC_c_negP0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_P2 : LCert := { LC_c_P2 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_c_mix : LCert := { LC_c_mix with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_zero : LCert := { LC_p_zero with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_P01 : LCert := { LC_p_P01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]] }
def LCL_p_3inf : LCert := { LC_p_3inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_4inf : LCert := { LC_p_4inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_p_8inf : LCert := { LC_p_8inf with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P0w : LCert := { LC_p_P0w with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_P1 : LCert := { LC_p_P1 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_fib0_m : LCert := { LC_p_fib0_m with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_p_mix : LCert := { LC_p_mix with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_red0 : LCert := { LC_p_red0 with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_p_redP01 : LCert := { LC_p_redP01 with L := [[[(1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)]] }
def LCL_p_notred : LCert := { LC_p_notred with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_c_redP1p : LCert := { LC_c_redP1p with L := [[[(0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ)], [(1/4 : ℚ), (-1 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (1 : ℚ)]] }
def LCL_c_c1p_c2 : LCert := { LC_c_c1p_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ)]], [[(-1/4 : ℚ), (1 : ℚ)], [(1/4 : ℚ), (1 : ℚ)]], [[(-1/4 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)], [(-1/4 : ℚ), (1/4 : ℚ), (-1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1m_c2 : LCert := { LC_c_c1m_c2 with L := [[[(-1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (1/2 : ℚ)]], [[(1 : ℚ), (-1/4 : ℚ)], [(-1 : ℚ), (-1/4 : ℚ)]], [[(-1/4 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)], [(-1/4 : ℚ), (-1/4 : ℚ), (-1/4 : ℚ), (-1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/2 : ℚ), (1/2 : ℚ)], [(1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ), (1/4 : ℚ)]]], Linf := [[(-1 : ℚ), (-1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_p_neg : LCert := { LC_p_neg with L := [[[(0 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(0 : ℚ), (1/3 : ℚ), (1/3 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (-1 : ℚ), (-1 : ℚ)], [(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(1 : ℚ), (1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_c_neginf : LCert := { LC_c_neginf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_c_c1p_m2c0 : LCert := { LC_c_c1p_m2c0 with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/4 : ℚ), (-1 : ℚ)]], [[(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1/2 : ℚ), (1/2 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_p_3inf_nofib : LCert := { LC_p_3inf_nofib with L := [], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_s_zero : LCert := { LC_s_zero with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_infs : LCert := { LC_s_infs with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]] }
def LCL_s_3infp : LCert := { LC_s_3infp with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_infp_minfm : LCert := { LC_s_infp_minfm with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1/2 : ℚ), (0 : ℚ)]] }
def LCL_s_mix : LCert := { LC_s_mix with L := [[[(1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ)]]], Linf := [[(1/2 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (-1 : ℚ)]] }
def LCL_s_red0 : LCert := { LC_s_red0 with L := [[[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ)]] }
def LCL_e_zero : LCert := { LC_e_zero with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_3P0 : LCert := { LC_e_3P0 with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P0_minf : LCert := { LC_e_P0_minf with L := [[[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_e_2P0_m2inf : LCert := { LC_e_2P0_m2inf with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_P1 : LCert := { LC_e_P1 with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_e_mix : LCert := { LC_e_mix with L := [[[(0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ)], [(1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_drop : LCert := { LC_F_p_8inf_drop with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_extra : LCert := { LC_F_p_8inf_extra with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_8inf_move : LCert := { LC_F_p_8inf_move with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0 : LCert := { LC_F_p_mix_timespi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_divpi0 : LCert := { LC_F_p_mix_divpi0 with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi0_dadj : LCert := { LC_F_p_mix_timespi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_P1_allpi1_dadj : LCert := { LC_F_p_P1_allpi1_dadj with L := [[[(1/3 : ℚ), (2/3 : ℚ), (-1/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (2/3 : ℚ)], [(1/3 : ℚ), (-1/3 : ℚ), (-1/3 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (3/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (3/4 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_mix_nonreduced : LCert := { LC_F_c_mix_nonreduced with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(1/4 : ℚ), (-1 : ℚ)], [(-1/2 : ℚ), (0 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(1 : ℚ), (-1 : ℚ), (1 : ℚ), (-3 : ℚ)], [(1/2 : ℚ), (-3/2 : ℚ), (1 : ℚ), (-1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P2_drop : LCert := { LC_F_c_P2_drop with L := [[[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_4inf_wrongD : LCert := { LC_F_p_4inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1/2 : ℚ), (-1/2 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_2inf_wrongD : LCert := { LC_F_c_2inf_wrongD with L := [[[(0 : ℚ), (1 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ), (0 : ℚ)], [(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_p_mix_timesrho : LCert := { LC_F_p_mix_timesrho with L := [[[(-1/6 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (-1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_allpi0_dadj : LCert := { LC_F_p_mix_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
def LCL_F_p_fib0_m_allpi0_dadj : LCert := { LC_F_p_fib0_m_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ)]], [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1 : ℚ), (0 : ℚ)]] }
def LCL_F_c_P0_allpi0_dadj : LCert := { LC_F_c_P0_allpi0_dadj with L := [[[(0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ)]], [[(1/2 : ℚ), (1/2 : ℚ)], [(1/2 : ℚ), (-1/2 : ℚ)]], [[(1/2 : ℚ), (0 : ℚ), (0 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (1/2 : ℚ), (0 : ℚ)], [(0 : ℚ), (0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (1/2 : ℚ), (0 : ℚ), (0 : ℚ)]]], Linf := [[(1 : ℚ), (0 : ℚ)], [(0 : ℚ), (1 : ℚ)]] }
def LCL_F_c_mix_allpi1_dadj : LCert := { LC_F_c_mix_allpi1_dadj with L := [[[(1 : ℚ), (0 : ℚ)], [(1 : ℚ), (-1 : ℚ)]], [[(5/23 : ℚ), (-28/23 : ℚ)], [(-3/23 : ℚ), (-20/23 : ℚ)]], [[(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (2 : ℚ)], [(-1/2 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (1 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/2 : ℚ), (1/2 : ℚ), (-1 : ℚ), (1 : ℚ)]]], Linf := [[(-1 : ℚ), (1 : ℚ)], [(-1 : ℚ), (0 : ℚ)]] }
def LCL_F_p_mix_timespi1_dadj : LCert := { LC_F_p_mix_timespi1_dadj with L := [[[(-1/3 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/9 : ℚ), (-1 : ℚ), (1 : ℚ)], [(-1/9 : ℚ), (0 : ℚ), (-1 : ℚ)]], [[(0 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)], [(-1/2 : ℚ), (-1/2 : ℚ), (0 : ℚ)]]], Linf := [[(0 : ℚ), (0 : ℚ), (1 : ℚ)], [(0 : ℚ), (-1 : ℚ), (0 : ℚ)], [(-1 : ℚ), (0 : ℚ), (0 : ℚ)]] }
end Risch.GC.K0T29

/-! # Appendix B: tests (`#guard`s; data from `prod.py`, untrusted; L from the checker's own bands) -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly IsDedekindDomain

/-! ## Sanity: the definitions are not vacuous -/

section Sanity

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

-- `0 ∈ L(D)` for every `D`; `1 ∈ L(0)`
example (D : Divisor C) : (0 : FF C) ∈ LSpace C D := fun p => by
  cases p <;> simp [Place.val]
example : (1 : FF C) ∈ LSpace C 0 := fun p => by
  cases p <;> simp [Place.val]
-- `D = D + (1)`; `0` has no divisor
example (D : Divisor C) : PrincipalRel C D D 1 :=
  ⟨one_ne_zero, fun p => by cases p <;> simp [Place.val]⟩
example (D E : Divisor C) : ¬ PrincipalRel C D E 0 := fun h => h.1 rfl

end Sanity

-- the curves at infinity (E = 2 for the cusp, E = 2 for the Picard curve y³ = x⁴ + 1)
#guard C_cusp.infExp == 2 && C_cusp.atInf.low == [ofList [0, -1], 0]
#guard C_pic.infExp == 2 && C_pic.atInf.low == [ofList [0, 0, -1, 0, 0, 0, -1], 0, 0]
-- `recip`, `piPow`, `iget`, `resCoords`
#guard recip (ofList [1, 2]) 3 == ofList [0, 0, 2, 1]
#guard piPow [pX, ofList [-1, 1]] [2, 1] == pX ^ 2 * ofList [-1, 1]
#guard iget [1, 2] (-1) == 0 && iget [1, 2] 1 == 2
#guard resCoords (ofList [1, 1, 1]) (ofList [0, 0, 1]) == [-1, -1]
#guard leftInv [[1, 0], [0, 1]] [[1, 0], [0, 1]] && !leftInv [[1, 0], [0, 1]] [[1, 0], [0, 0]]

/-! ## Supports (G1/G2 data: maximal orders, the local order at `t`, fibres) -/

#guard gSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp
#guard gSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic
-- a support with a fibre listed twice (not distinct) is refused
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨[FW_pic0, FW_pic0, FW_pic1], FWi_pic⟩
-- forgery: a checked fibre of `C.atInf` over `t − 1` (two finite places of `FF C`) passed off as
-- the fibre at infinity; only the `π = t` conjunct refuses it
#guard gFibre C_cusp.atInf Bi_cusp FWt1_cusp
#guard !gSupp C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp ⟨S_cusp.fins, FWt1_cusp⟩
-- a finite fibre with a place missing; an empty fibre at infinity
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic
  ⟨[{ FW_pic0 with places := FW_pic0.places.take 1, sep := [] }, FW_pic1], FWi_pic⟩
#guard !gSupp C_pic B_pic MC_pic Bi_pic MCi_pic ⟨S_pic.fins, { FWi_pic with places := [] }⟩

/-! ## G3b: honest `L(D)` certificates (ℓ = Σ max(0, dⱼ + 1); expected values from Riemann–Roch,
genus 0 (cusp) and 3 (Picard curve), or worked by hand) -/

def ellOf (lc : LCert) : ℕ := (lc.d.map fun dj => (dj + 1).toNat).sum

#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_zero LCL_c_zero && ellOf LCL_c_zero == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P0 LCL_c_P0 && ellOf LCL_c_P0 == 2
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_2inf LCL_c_2inf && ellOf LCL_c_2inf == 3
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P1p_minf LCL_c_P1p_minf && ellOf LCL_c_P1p_minf == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_negP0 LCL_c_negP0 && ellOf LCL_c_negP0 == 0
-- a place of degree 4 (over x² − 2, residue field ℚ(2^{1/4})): ℓ = 4 + 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P2 LCL_c_P2 && ellOf LCL_c_P2 == 5
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_mix LCL_c_mix && ellOf LCL_c_mix == 4
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_zero LCL_p_zero && ellOf LCL_p_zero == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P01 LCL_p_P01 && ellOf LCL_p_P01 == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_3inf LCL_p_3inf && ellOf LCL_p_3inf == 2
-- the canonical class 4∞ of the smooth plane quartic: ℓ = g = 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_4inf LCL_p_4inf && ellOf LCL_p_4inf == 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_8inf && ellOf LCL_p_8inf == 6
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P0w LCL_p_P0w && ellOf LCL_p_P0w == 1
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_P1 LCL_p_P1 && ellOf LCL_p_P1 == 2
-- 6∞ − (x)₀ ~ 3∞
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_fib0_m LCL_p_fib0_m && ellOf LCL_p_fib0_m == 2
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix LCL_p_mix && ellOf LCL_p_mix == 3
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_red0 LCL_p_red0 && ellOf LCL_p_red0 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_redP01 LCL_p_redP01 && ellOf LCL_p_redP01 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_notred LCL_p_notred && ellOf LCL_p_notred == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_redP1p LCL_c_redP1p && ellOf LCL_c_redP1p == 1
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_c2 LCL_c_c1p_c2 && ellOf LCL_c_c1p_c2 == 0
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1m_c2 LCL_c_c1m_c2 && ellOf LCL_c_c1m_c2 == 0
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_neg LCL_p_neg && ellOf LCL_p_neg == 0
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_neginf LCL_c_neginf && ellOf LCL_c_neginf == 0

-- an empty finite support (D = 3∞ listed with no finite fibres; δ = h = g = 1)
#guard gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic_nofib M_p_3inf_nofib LCL_p_3inf_nofib &&
  ellOf LCL_p_3inf_nofib == 2
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_c1p_m2c0 LCL_c_c1p_m2c0 && ellOf LCL_c_c1p_m2c0 == 0

-- v2 (review L-2): y² = x⁶ + 1 (genus 2; two rational places at infinity, ∞₊ and ∞₋, with a
-- separator; its curve at infinity is itself) and y² = x³ + x (genus 1; a ramified rational place
-- at x = 0 whose expansion y = s(1 + s⁴)^{1/2} does not terminate; a place of degree 2 over x − 1)
#guard gSupp C_six B_six MC_six Bi_six MCi_six S_six && C_six.atInf.low == C_six.low
#guard gSupp C_ell B_ell MC_ell Bi_ell MCi_ell S_ell
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_zero LCL_s_zero && ellOf LCL_s_zero == 1
-- (x)_∞ = ∞₊ + ∞₋: ℓ = 2 (1, x)
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_infs LCL_s_infs && ellOf LCL_s_infs == 2
-- deg 3 > 2g − 2: ℓ = 3 − 2 + 1
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_3infp LCL_s_3infp && ellOf LCL_s_3infp == 2
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_infp_minfm LCL_s_infp_minfm && ellOf LCL_s_infp_minfm == 0
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_mix LCL_s_mix && ellOf LCL_s_mix == 2
#guard gL C_six B_six MC_six Bi_six MCi_six S_six M_s_red0 LCL_s_red0 && ellOf LCL_s_red0 == 0
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_zero LCL_e_zero && ellOf LCL_e_zero == 1
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_3P0 LCL_e_3P0 && ellOf LCL_e_3P0 == 3
-- P0 − ∞ is 2-torsion, not 0; 2P0 − 2∞ = (x)
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P0_minf LCL_e_P0_minf && ellOf LCL_e_P0_minf == 0
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_2P0_m2inf LCL_e_2P0_m2inf && ellOf LCL_e_2P0_m2inf == 1
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_P1 LCL_e_P1 && ellOf LCL_e_P1 == 2
#guard gL C_ell B_ell MC_ell Bi_ell MCi_ell S_ell M_e_mix LCL_e_mix && ellOf LCL_e_mix == 4
-- (x) = 2·P0 − 2∞ on y² = x³ + x (the ramified place's order read from the non-terminating series)
#guard gPrin C_ell B_ell MC_ell Bi_ell MCi_ell S_ell ⟨[[2], [0]], [0]⟩ ⟨[[0], [0]], [2]⟩
  ⟨[pX, 0], [0, 0], [1, 0], [1, 0]⟩
-- (x) = P01 + P0m − ∞₊ − ∞₋ on y² = x⁶ + 1; 0 is reduced along ∞₊
#guard gPrin C_six B_six MC_six Bi_six MCi_six S_six ⟨[[1, 1]], [0, 0]⟩ ⟨[[0, 0]], [1, 1]⟩
  ⟨[pX, 0], [0], [1, 0], [1]⟩
#guard gRed C_six B_six MC_six Bi_six MCi_six S_six ⟨[[0, 0]], [0, 0]⟩ (true, 0, 0) LCL_s_red0
-- M-3's control: on y² = x⁶ + 1 one witness of the finite place (0, 1) passes as a place of
-- C.atInf = C too; D-S7 (v2) dispatches on A.1, so the place it names is on A's side
#guard gPlace C_six B_six pX PW_six_s01 && gPlace C_six.atInf Bi_six pX PW_six_s01

/-! ## G3b: forgeries (rule 9b; every witness rebuilt, L from the forged data's own bands) -/

-- a basis missing an element (dⱼ − 1), an extra element (dⱼ + 1), an element moved (Σ d kept)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_drop_M LCL_F_p_8inf_drop
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_extra_M LCL_F_p_8inf_extra
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_8inf_move_M LCL_F_p_8inf_move
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P2_drop_M LCL_F_c_P2_drop
-- v₀·π (not spanning at π), v₀/π (not in the ideal), v₀·π with d₀ − deg π (∞ kept consistent),
-- all vⱼ/π with d + deg π
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_M LCL_F_p_mix_timespi0
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_divpi0_M LCL_F_p_mix_divpi0
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi0_dadj_M LCL_F_p_mix_timespi0_dadj
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_P1_allpi1_dadj_M LCL_F_p_P1_allpi1_dadj
-- all vⱼ/π with d + deg π (the elements leave the ideal at π; ∞ consistent)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_allpi0_dadj_M LCL_F_p_mix_allpi0_dadj
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_fib0_m_allpi0_dadj_M LCL_F_p_fib0_m_allpi0_dadj
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_P0_allpi0_dadj_M LCL_F_c_P0_allpi0_dadj
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_allpi1_dadj_M LCL_F_c_mix_allpi1_dadj
-- v₀·(x − 1), d₀ − 3, and the left inverse for the second fibre left out (so its K2 and K5 would
-- be skipped)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M
  { LCL_F_p_mix_timespi1_dadj with L := LCL_F_p_mix_timespi1_dadj.L.take 1 }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timespi1_dadj_M LCL_F_p_mix_timespi1_dadj
-- v₀·(x − 2), d₀ − 1: a prime outside the support divides v₀; the infinite side stays consistent
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_mix_timesrho_M LCL_F_p_mix_timesrho
-- a non-reduced basis (v₀ += x^big v₁)
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_mix_nonreduced_M LCL_F_c_mix_nonreduced
-- the certificate of D checked (with L rebuilt) for D + P
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_F_p_4inf_wrongD_M LCL_F_p_4inf_wrongD
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_F_c_2inf_wrongD_M LCL_F_c_2inf_wrongD
-- the honest certificate of D checked for another divisor (L not rebuilt)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_8inf LCL_p_4inf
-- a perturbed left inverse; wrong shapes. `g = 1` for a divisor with a positive finite part: K4g is a
-- proof-route conjunct (D-S4 holds without it), guarded so the route's witness stays checked
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with Linf := (LCL_p_mix.Linf.modify 0 fun r => r.modify 0 (· + 1)) }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with L := LCL_p_mix.L.modify 0 fun M => M.modify 0 fun r => r.modify 0 (· + 1) }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with gexp := [0, 0] }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with d := [1, 0] }
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0]], [0]⟩ LCL_p_P01
-- an empty left inverse
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix { LCL_p_mix with Linf := [] }
-- a zero column of N (the K4 relation fails)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with N := LCL_p_mix.N.map fun r => r.modify 0 fun _ => 0 }
-- δ one power too small (vⱼ's denominators not covered)
#guard !gL C_pic B_pic MC_pic Bi_pic MCi_pic S_pic M_p_mix
  { LCL_p_mix with dexp := LCL_p_mix.dexp.modify 0 (· - 1) }

/-! ## G4a: principal divisors (Picard curve: fibres [x: P01, P0w], [x − 1: P1]; ∞ rational, e = 3) -/

-- (x) = P01 + P0w − 3∞
def PC_x : PCert := ⟨[pX, 0, 0], [0, 0], [1, 0, 0], [1, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
-- (y − 1) = 4·P01 − 4∞; (y − 1)⁻¹ = (y² + y + 1)/x⁴
def PC_y1 : PCert := ⟨[-1, 1, 0], [0, 0], [1, 1, 1], [4, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[4, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [4]⟩ PC_y1
-- ((y − 1)/x) = 3·P01 − P0w − ∞
def PC_y1x : PCert := ⟨[-1, 1, 0], [1, 0], [1, 1, 1], [3, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩ PC_y1x
-- wrong multiplicities (finite; infinite)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[2, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [2]⟩ PC_x
-- the wrong denominator (claims (y − 1)/x's divisor for y − 1)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[3, 0], [0]], [0]⟩ ⟨[[0, 1], [0]], [1]⟩
  { PC_y1x with aexp := [0, 0] }
-- forgery: a = x − 2 has a zero off the listed fibres (over x = 2); every listed order is right
-- (0 at P01, P0w, P1; −3 at ∞), so only the inverse check refuses it
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩
  ⟨[ofList [-2, 1], 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩
-- an honest control: a nonzero constant has divisor 0
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 2], [5]], [-1]⟩ ⟨[[1, 2], [5]], [-1]⟩
  ⟨[2, 0, 0], [0, 0], [1/2, 0, 0], [0, 0]⟩
-- multiplicity lists shorter than the places: P0w (resp. ∞) dropped, so (x) = P01 + P0w (resp.
-- (x) = P01 + P0w with ∞ unlisted) would go unchecked there
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1], [0]], [0]⟩ ⟨[[0], [0]], [3]⟩ PC_x
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], []⟩ ⟨[[0, 0], [0]], []⟩ PC_x
-- an order beyond the precision: a = x³⁰ has order 30 at P01 and P0w (|ys| = 24); read as a lower
-- bound it would be "24"
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[24, 24], [0]], [0]⟩ ⟨[[0, 0], [0]], [90]⟩
  ⟨[pX ^ 30, 0, 0], [0, 0], [1, 0, 0], [30, 0]⟩
-- forgery: a = 0 (with any claimed inverse)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ ⟨[[0, 0], [0]], [0]⟩
  ⟨[0, 0, 0], [0, 0], [1, 0, 0], [0, 0]⟩

/-! ## G4b: reduced representatives -/

-- along A = ∞ (pic): 0 and P01 are reduced; P01 + P0w is not (ℓ(P01 + P0w − ∞) = ℓ(2∞) = 1)
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_redP01
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_notred
-- not effective (−P01; its L(D − A) = 0 certificate is honest)
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[-1, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_neg
-- along A = c0 on the cusp (genus 0): 0 is reduced, c1p is not
#guard gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_negP0
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 0, 0) LCL_c_redP1p
-- not effective at infinity (cusp, along c0: −∞; its L(D − A) = 0 certificate is honest)
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 0], [0]], [-1]⟩ (false, 0, 0) LCL_c_neginf
-- a false claim with a certificate for another divisor (P01 + P0w is not reduced; L(−∞)'s certificate)
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ (true, 0, 0) LCL_p_red0
-- A out of range
#guard !gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 1) LCL_p_red0

/-! ## Path test (G1 → G2 → G3 → G4 on the Picard curve): `4·P01 ~ 4∞` (via `(y − 1)⁻¹`), and `0` is
maximally reduced along `∞`: the class of `4·P01 − 4∞` in `Pic⁰` is `0`, represented by `0 + 4∞`. -/

def PC_y1inv : PCert := ⟨[1, 1, 1], [4, 0], [-1, 1, 0], [0, 0]⟩
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [4]⟩ ⟨[[4, 0], [0]], [0]⟩ PC_y1inv
#guard gRed C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[0, 0], [0]], [0]⟩ (true, 0, 0) LCL_p_red0

/-! ## The statement-level control for D-S8's effectivity (`IsReducedAlong`'s `0 ≤ D`), machine-checked
pieces: on the cusp along `A = c0`, `D₂ = c1p − c0` has `L(D₂ − A) = 0` and `D₂ = 0 + (a)` with
`a = (y − x²)/(x·…)` given by coordinates, so `D₁ = 0` and `D₂` (both with `r = 0`) are equivalent and
distinct; only `D₂ ≥ 0` fails. -/

def PC_c0 : PCert := ⟨[pX, -1], [1, 0, 0], [pX, 1], [0, 1, 0]⟩
#guard gPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[-1], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 0], [0]], [0]⟩ PC_c0
#guard LCL_c_c1p_m2c0.d.all (· < 0)

/-! ## The statement-level control for D-S8's `hA` (machine-checked pieces): on the cusp (genus 0),
the degree-4 place `A = c2`: `D₁ = c1p` and `D₂ = c1m` are effective, `L(Dᵢ − A) = 0`, and
`D₁ = D₂ + (a)` with `a = (y − x)/(y + x)`, yet `D₁ ≠ D₂`. Only `A`'s rationality fails. -/

def PC_c : PCert := ⟨[ofList [1, 1], -2], [0, 1, 0], [ofList [1, 1], 2], [0, 1, 0]⟩
#guard gPrin C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩
  ⟨[[0], [0, 1], [0]], [0]⟩ PC_c
#guard (LCL_c_c1p_c2.d.all (· < 0)) && (LCL_c_c1m_c2.d.all (· < 0))
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [1, 0], [0]], [0]⟩ (false, 2, 0) LCL_c_c1p_c2
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp ⟨[[0], [0, 1], [0]], [0]⟩ (false, 2, 0) LCL_c_c1m_c2

end Risch.GC.K0T29

/-! # v2: the review's forgeries and controls (`~/scratch/review-adr29/lean/Forge29.lean` and
`Extra29.lean`, verbatim; permanent tests, review M-1, M-2, M-3) -/

/-! # Review of ADR 0029 draft v1: forgeries for the "required" and "equivalent" survivors
(the reviewer's; appended to Appendices A and B). Each forged input is refused by the draft as
committed, and is refused by exactly one conjunct, named on each block. Every witness is the
forger's: supports and place witnesses (checked by G2's own `checkFibre`), multiplicities, `LCert`
or `PCert`. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

open CompPoly

/-! ## S1 (`checkMax`): reachable. The power basis `{1, y}` of the cusp spans `ℚ[x, y]`, which is not
maximal at `x = 0`. With no finite fibre listed, `B` is read only at infinity, and the certificate
`v = (1, y)`, `d = (0, −1)` claims `L(∞) = span{1}`. But `y/x` has no finite pole and `ord_∞ = −1`,
so `ℓ(∞) = 2` (the honest certificate below, on G1's maximal basis `{1, y/x}`). -/

def S_cusp_noF : WSupp := ⟨[], FWi_cusp⟩
def LC_c_inf1 : LCert := ⟨[[1, 0], [0, 1]], [0, 0], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_c_inf1 &&
  ellOf LC_c_inf1 == 2
def LC_F_c_inf1_powB : LCert :=
  ⟨[[1, 0], [0, 1]], [0, -1], [[1, 0], [0, 1]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard ellOf LC_F_c_inf1_powB == 1
#guard !gMax C_cusp (powB 2) MC_cusp
#guard !gL C_cusp (powB 2) MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ LC_F_c_inf1_powB

/-! ## B1 (the denominator's order exact): reachable. On the cusp at `c0` (`T = 28`), the honest
certificate of `L(10·c0)` (`v = (1/x⁵, (y/x)/x⁵)`, `d = (5, 4)`, `ℓ = 11`), with `N` and `δ` padded
by `x¹⁰` (the same elements: `δ = x¹⁵` has order 30 at `c0`), claimed for `8·c0` (`ℓ = 9`). A saturated
`sord` reads `δ`'s order as 28, so the band start is `22` instead of `24`: K2 and K5 then examine
the bands of `L(10·c0)`, and `1/x⁵` (order −10) is certified to lie in `L(8·c0)`. -/

def S_cusp_c0 : WSupp := ⟨[FW_cusp0], FWi_cusp⟩
def LC_c_10c0 : LCert := ⟨[[1, 0], [0, 1]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [5], [0], [5],
  [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[10]], [0]⟩ LC_c_10c0 &&
  ellOf LC_c_10c0 == 11
def LC_F_c_8c0_pad : LCert := ⟨[[pX ^ 10, 0], [0, pX ^ 10]], [5, 4], [[pX ^ 5, 0], [0, pX ^ 5]], [15],
  [0], [4], [[[1, 0], [0, 1]]], [[1, 0], [0, 1]]⟩
#guard (finBand C_cusp B_cusp (pX ^ 15) PW_cusp_c0 8 [pX ^ 10, 0]).1 == 22
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[8]], [0]⟩ LC_F_c_8c0_pad

/-! ## P5 (the infinite order exact): reachable. A shorter witness of the Picard curve's place at
infinity, `|ys| = 5` (`w = s² + s⁵Z`, Hensel at `s⁹`: `h(Z) = 3Z`), passes G2's `checkFibre`. The
numerator of `x` at infinity is `t³ = s⁹`, beyond the precision, so `sord` saturates at 5: read as
exact, `ord_∞ x = 5 − 3·4 = −7`, and `(x) = P01 + P0w − 7∞` is certified (truly `−3∞`). -/

def PW_pic_pinf5 : PlaceW :=
  { PW_pic_pinf with ys := PW_pic_pinf.ys.take 5, M := 9, z0 := 0, dinv := ofList [(1/3 : ℚ)] }
def FWi_pic5 : FibreW := ⟨FWi_pic.π, [PW_pic_pinf5], []⟩
def S_pic5 : WSupp := ⟨S_pic.fins, FWi_pic5⟩
#guard gFibre C_pic.atInf Bi_pic FWi_pic5 && gSupp C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5
#guard ordInf C_pic B_pic 1 PW_pic_pinf5 PC_x.u == none && ordInf C_pic B_pic 1 PW_pic_pinf PC_x.u == some (-3)
#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [7]⟩ PC_x

/-! ## L8a (the length of `d`): not equivalent. `checkRed` and D-S5 read `d` with `List.all`, not
through `getD`. The honest `L(0)` certificate of the cusp with its columns swapped (`v = (y/x, 1)`,
`d = (−1, 0)`), then `d` truncated to `[−1]`: the check reads the missing `d₁` as `0` (as `basisL`
does), so `1 ∈ L(0)` is in the certified basis, while `d.all (· < 0)` holds. Without the length
conjunct, `checkRed` accepts "`∞` is maximally reduced along `∞`" (false: `L(∞ − ∞) = L(0) ∋ 1`). -/

def LC_c_zero_sw : LCert := ⟨[[0, 1], [1, 0]], [-1, 0], [[0, 1], [1, 0]], [], [], [], [], [[0, 1], [1, 0]]⟩
#guard gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_c_zero_sw &&
  ellOf LC_c_zero_sw == 1
def LC_F_c_zero_trunc : LCert := { LC_c_zero_sw with d := [-1] }
#guard LC_F_c_zero_trunc.d.all (· < 0)
#guard !gL C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [0]⟩ LC_F_c_zero_trunc
#guard !gRed C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_noF ⟨[], [1]⟩ (true, 0, 0) LC_F_c_zero_trunc

/-! ## D-S7: one witness, two places. On `y² = x⁶ + 1` the curve at infinity is the curve itself, so
a witness of the finite place `(0, 1)` is also a valid witness of `C.atInf`'s place `(t, w) = (0, 1)`,
i.e. `∞₊`. D-S7 matches on `p`, not on `A.1`, so its `∃ p` may be `.inr ∞₊` when `A` names `(0, 1)`. -/

def C6 : Curve := ⟨2, [ofList [-1, 0, 0, 0, 0, 0, -1], 0]⟩
def PW6 : PlaceW := { πIrr := ⟨2, []⟩, μ := ofList [(0 : ℚ), (1 : ℚ)], μIrr := ⟨2, []⟩, α := (0 : PQ), e := 1, c := ofList [(1 : ℚ)], cinv := ofList [(1 : ℚ)], ys := [ofList [(1 : ℚ)], (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), (0 : PQ), ofList [(1/2 : ℚ)], (0 : PQ)], M := 8, z0 := (0 : PQ), dinv := ofList [(1/2 : ℚ)], unif := [ofList [(0 : ℚ), (1 : ℚ)], (0 : PQ)], resgen := [(0 : PQ), (0 : PQ)] }
#guard C6.atInf.n == C6.n && C6.atInf.low == C6.low
#guard gPlace C6 (powB 2) pX PW6 && gPlace C6.atInf (powB 2) pX PW6

end Risch.GC.K0T29

/-! # Reviewer's extra control (appended after Forge29.lean): the "precision too short" degenerate
row machine-checked. With the short infinite witness of the Picard curve (`|ys| = 5`), the honest
relation `(x) = P01 + P0w − 3∞` is refused (sound, not complete), as the ADR's row argues. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W
open CompPoly

#guard !gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
#guard gPrin C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x

end Risch.GC.K0T29

/-! # Amendment 1 (stage G4c): honest-input controls for D-S11 and D-S12 (2026-11-15)

D-S11 applies to the cusp: its basis passes `checkMax`, its fibre over `x = 0` passes `checkFibre`
and has a place of residue degree 1. D-S12 applies too: the basis at infinity passes `checkMaxAt` on
`C.atInf`, and the fibre at infinity (over `t = 0`, `π = pX`) passes `checkFibre` with a place of
residue degree 1. -/

namespace Risch.GC.K0T29
open Risch.GC.K0W

#guard gMax C_cusp B_cusp MC_cusp && gFibre C_cusp B_cusp FW_cusp0 &&
  FW_cusp0.places.any (fun w => w.μ.natDegree == 1)
#guard gMaxAt C_cusp.atInf Bi_cusp MCi_cusp && FWi_cusp.π == pX &&
  gFibre C_cusp.atInf Bi_cusp FWi_cusp && FWi_cusp.places.any (fun w => w.μ.natDegree == 1)

end Risch.GC.K0T29


/-! ## Part 2b: the divisor layer over a number field (`ℚ(i)`): ADR 0029's honest certificates on
the cusp and the Picard curve, base-changed (all their fibre and residue polynomials stay irreducible
over `ℚ(i)`), and two of the review's forgeries -/

namespace Risch.GC.K0T29
open CompPoly Risch.GC.K0T Risch.NumField Risch.AlgC
open Risch.K0Draft (checkSuppK checkLK checkPrinK checkRedK WSuppK)

section BC29
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
def bcS (s : GC.WSupp) : WSuppK (NF P) Unit := ⟨s.fins.map (bcF P), bcF P s.inf⟩
def bcLC (lc : GC.LCert) : K0Draft.LCert (NF P) :=
  ⟨bcLL P lc.N, lc.d, bcLL P lc.S, lc.dexp, lc.hexp, lc.gexp,
   lc.L.map (·.map (·.map (Rat.castHom (NF P)))), lc.Linf.map (·.map (Rat.castHom (NF P)))⟩
def bcPC (pc : GC.PCert) : K0Draft.PCert (NF P) := ⟨bcL P pc.u, pc.aexp, bcL P pc.u', pc.aexp'⟩
def kL (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (m : Mults) (lc : GC.LCert) : Bool :=
  checkLK (F2.irrCertNF P) (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bcMC P mc) (bcB P Bi)
    (bcMC P mci) (bcS P s) m (bcLC P lc)
def kPrin (C : GC.Curve) (B : GC.OrderBasis) (mc : GC.MaxCert) (Bi : GC.OrderBasis) (mci : GC.MaxCert)
    (s : GC.WSupp) (mD mE : Mults) (pc : GC.PCert) : Bool :=
  checkPrinK (F2.irrCertNF P) (K0Draft.Curve.baseChange (NF P) C) (bcB P B) (bcMC P mc) (bcB P Bi)
    (bcMC P mci) (bcS P s) mD mE (bcPC P pc)
end BC29

#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_P0 LCL_c_P0
#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp M_c_mix LCL_c_mix
#guard kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[10]], [0]⟩ LC_c_10c0
#guard kPrin Pi C_pic B_pic MC_pic Bi_pic MCi_pic S_pic ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [3]⟩ PC_x
-- forgeries refused over ℚ(i) too
#guard !kL Pi C_cusp B_cusp MC_cusp Bi_cusp MCi_cusp S_cusp_c0 ⟨[[8]], [0]⟩ LC_F_c_8c0_pad
#guard !kPrin Pi C_pic B_pic MC_pic Bi_pic MCi_pic S_pic5 ⟨[[1, 1], [0]], [0]⟩ ⟨[[0, 0], [0]], [7]⟩ PC_x
-- generic atInf at ℚ and over ℚ(i) (`recip`'s padding: the quartic's constant term)
#guard (K0Draft.Curve.ofGC C_cusp).atInf.low == (K0Draft.Curve.ofGC C_cusp.atInf).low
#guard (K0Draft.Curve.baseChange (NF Pi) Risch.GC.K0T.C_quart).atInf.low ==
  bcL Pi (ofList [1, 0, 0, 0, -1] :: [0, 0, 0])

end Risch.GC.K0T29
```

## Appendix C: the interface check (`~/scratch/adr57/IfaceCheck.lean`)

Appended to Appendix A; its controls are `~/scratch/adr57/ifneg.py` (§9).

```lean
/-! # A.12 (draft v3) The interface check, Lean-side (review M-6; re-review M-3)

`#k0_iface_check ns NS mods [M₁, …] allow [w₁, …]` checks every declaration **in scope**: one whose
name (a private name read as its user name) is under `NS`, declared in this file or in a module
under one of the prefixes `Mᵢ`, and not an allowlisted ℚ wrapper. The allowlist is **exact names**
(relative to `NS`); a wrapper's own auxiliary declarations (`match_`, `proof_`, `eq_`, `_…`) go
with it, but nothing else nested under it (re-review X9). This scope works inside `Risch.GC` at the
build: the generic stack's modules are listed, and the ℚ wrappers that live beside the generic code
are named one by one.

For each declaration in scope (its type and value, a structure's constructor type), the check
refuses:
* **(I1)** a constant **defined in an implementation module** (`Risch.NumField.*`, `Risch.Fac.*`,
  `Risch.AlgC.F2.*`, CompPoly's `Fields.Extension.*`: `NF P`, F1 and F2, `Ext` arithmetic), or a
  ℚ-only name of the stack (`PQ`, `pX`, `pC`, `ofList`, `checkIrrQ`, `checkIrrQZ`, `IrrCert`), or
  an allowlisted ℚ wrapper (a re-export through a wrapper);
* **(I2)** a constant of a generic structure's namespace (the type, `mk`, projections, recursors and
  definitions under it) whose `K` argument **reduces** to `ℚ` (`whnf`, so an abbreviation of `ℚ` or
  `id ℚ` is seen; re-review X1b, X2, X3): the `K := ℚ` default leaking into generic code;
* **(I3)** for a definition (data, not a proof or a `Prop`): any use of `ℚ` (`Rat` or `Rat.*`), so
  reductions go through the degree-1-prime service and not through `.num`/`.den` (re-review X7, X8;
  the lead's M-2 (a));
* **(I4)** an `@[implemented_by]` or `@[extern]` attribute (it hides the evaluated code from the
  constant scan).

I1 and I2 are also applied to the **closure**: the Risch constants (and this file's) outside the
scope that a declaration in scope uses, transitively (a re-export or a leak through a neutral
name, re-review X6). Default parameter values (`optParam`, the `K := ℚ` of the structures'
binders) are not uses. -/

open Lean Elab Command Meta in
elab "#k0_iface_check " "ns " ns:ident " mods " "[" ms:ident,* "]" " allow " "[" al:ident,* "]" :
    command => do
  let env ← getEnv
  let nsN := ns.getId
  let mods : Array Name := ms.getElems.map (·.getId)
  let allow : Array Name := al.getElems.map (nsN ++ ·.getId)
  let denyMods : List Name := [`Risch.NumField, `Risch.Fac, `Risch.AlgC.F2, `CompPoly.Fields.Extension]
  let denyExact : List Name := [`Risch.GC.PQ, `Risch.GC.pX, `Risch.GC.pC, `Risch.GC.ofList,
    `Risch.GC.checkIrrQ, `Risch.GC.checkIrrQZ, `Risch.GC.IrrCert]
  let generic : List Name := [`Curve, `OrderBasis, `MaxCert, `LCert, `PCert, `Mat, `SZ, `PlaceWK,
    `FibreWK, `WSuppK, `SRepK].map (nsN ++ ·)
  let userName (n : Name) : Name := (privateToUserName? n).getD n
  let modOf (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!
  let isAux (s : String) : Bool := s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
    s.startsWith "eq_" || s == "eq_def"
  let isAllowed (n : Name) : Bool := allow.any fun a =>
    let u := userName n
    a == u || (a.isPrefixOf u && (u.components.drop a.components.length).all fun c => isAux c.toString)
  let inScope (n : Name) : Bool :=
    nsN.isPrefixOf (userName n) && !isAllowed n &&
      (match modOf n with | none => true | some m => mods.any (·.isPrefixOf m))
  let isDenied (c : Name) : Bool :=
    (match modOf c with | some m => denyMods.any (·.isPrefixOf m) | none => false) ||
      denyExact.contains c || isAllowed c
  let follow (c : Name) : Bool := !inScope c &&
    (match modOf c with | some m => m.getRoot == `Risch | none => true)
  let stripOpt (e : Expr) : Expr :=
    e.replace fun x => if x.isAppOfArity ``optParam 2 then some x.appFn!.appArg! else none
  let exprsOf (c : Name) : List Expr := match env.find? c with
    | some ci => (ci.type :: (match ci.value? with | some v => [v] | none => [])).map stripOpt
    | none => []
  -- I2 on one expression: a generic-structure constant applied to (something reducing to) ℚ
  let leakIn (e : Expr) : MetaM (Option String) := do
    let mut found : Option String := none
    let subs : Array Expr := Id.run do
      let mut acc := #[]
      let mut todo := #[e]
      while !todo.isEmpty do
        let x := todo.back!
        todo := todo.pop
        match x with
        | .app f a => acc := acc.push x; todo := (todo.push f).push a
        | .lam _ t b _ | .forallE _ t b _ => todo := (todo.push t).push b
        | .letE _ t v b _ => todo := ((todo.push t).push v).push b
        | .mdata _ b | .proj _ _ b => todo := todo.push b
        | _ => pure ()
      return acc
    for x in subs do
      if found.isSome then break
      let fn := x.getAppFn
      if let .const g _ := fn then
        if generic.contains g || generic.contains g.getPrefix then
          let args := x.getAppArgs
          if h : 0 < args.size then
            let k := args[0]
            if !k.hasLooseBVars && !k.hasFVar && !k.hasMVar then
              let k' ← try whnf k catch _ => pure k
              if k'.isConstOf ``Rat then found := some s!"{g} applied to {k}"
    return found
  let mut memo : Std.HashMap Name (Option String) := {}
  let mut bad : Array String := #[]
  let mut seen : Nat := 0
  let cands := env.constants.toList.filter fun (n, _) => inScope n
  for (n, ci) in cands do
    seen := seen + 1
    let es := exprsOf n
    -- I4
    if (Compiler.getImplementedBy? env n).isSome || isExtern env n then
      bad := bad.push s!"I4 {n} has @[implemented_by] or @[extern]"
    -- I3: definitions (data)
    let isData ← liftTermElabM do
      match ci with
      | .thmInfo _ => pure false
      | _ => return !(← isProp ci.type)
    if isData then
      for e in es do
        if let some r := e.getUsedConstants.find? (fun c => c == ``Rat || (``Rat).isPrefixOf c) then
          bad := bad.push s!"I3 {n} (a definition) uses {r}"
          break
    for e in es do
      -- I2 on the declaration itself
      if let some r ← liftTermElabM (leakIn e) then bad := bad.push s!"I2 {n}: {r} (the K := ℚ default)"
      for c in e.getUsedConstants do
        if isDenied c then
          bad := bad.push s!"I1 {n} uses {c}"
        else if follow c then
          let mut hit : Option String := memo.getD c none
          if !memo.contains c then
            let mut stack : Array Name := #[c]
            let mut visited : Std.HashSet Name := {}
            while !stack.isEmpty && hit.isNone do
              let d := stack.back!
              stack := stack.pop
              if visited.contains d then continue
              visited := visited.insert d
              if let some (some h) := memo.get? d then hit := some h; break
              for ed in exprsOf d do
                if hit.isNone then
                  if let some r ← liftTermElabM (leakIn ed) then hit := some s!"{d}: {r}"
                for u in ed.getUsedConstants do
                  if hit.isNone then
                    if isDenied u then hit := some s!"{d} uses {u}"
                    else if follow u && !visited.contains u then stack := stack.push u
            memo := memo.insert c hit
          if let some h := hit then bad := bad.push s!"I1/I2 {n} uses {c}, which reaches {h}"
  if bad.isEmpty then
    logInfo m!"interface check passed: {seen} declarations in scope under {nsN}"
  else
    throwError "interface check failed:\n{String.intercalate "\n" bad.toList}"

#k0_iface_check ns Risch.K0Draft mods [] allow [PQ, pXK_rat, pCK_rat, ofListK_rat, irrQZ, ratRes,
  exists_prime_gt_mod, findPrime, findPrime_prime, findPrime_gt, findPrime_cong, degOnePrimeQ,
  Curve.ofGC, OrderBasis.ofGC, MaxCert.ofGC, PlaceW.toK, FibreW.toK, WSupp.toK, LCert.ofGC,
  PCert.ofGC, SRep.toK, checkPlace_toK, checkFibre_toK, checkSupp_toK, checkL_toK, checkPrin_toK,
  checkRed_toK, detAux_eq, mdet_eq, checkMaxAt_eq, checkMax_eq, checkMults_toK, repFibre_toK,
  repS_toK, precAtLeast_toK, checkRepOld_toK, placeAt_toK, xSeries_toK, isExpansion_toK,
  placeIs_toK, Curve.baseChange, toPoly_baseChange, irreducible_baseChange_superF]
```

## Build notes: K0-2a (2026-11-24)

Built on branch `k0-2a`. The record is `notes/2026-11-24-k0-2a-build.md`: steps 1–5, checks, and
T1 at `main`, at step 1 and at the head (no trigger fired). **The lead's trust-base sign-off
(2026-11-24), verbatim:**

> Signed off: the interface check's exact lists (the four denied
> defining modules, the seven denied ℚ-only names, the watched generic
> structures, the scope of four modules plus numPolyL, the ~75-entry
> allowlist); scripts/test_k0_iface.py (20 controls); Test/K0Compat.lean
> and scripts/test_k0_compat.py (5 controls); commit c2a1e6e9's ci.yml
> and fullsuite.sh wiring. Record the deviations (powB ℚ-only with
> powBK beside it; Risch.GC.K for the witness-carrying checkers; the
> three conversion lemmas and A.10 moved to K0-2b) in the ADR's build
> notes. Run gate_merge.sh k0-2a. Then K0-2b, stopping for trust-base
> sign-off before its gate.

**Deviations from Appendix A** (names and placement only; no statement changes):
1. **`powB` stays ℚ-only, with a generic `powBK` beside it** (`powBK_rat : powBK (K := ℚ) n = powB n`,
   by `rfl`). Decision (3) on v1 applies to `pX`, `pC` and `ofList` on the same ground: no argument
   of `powB` fixes `K`. Making `powB` generic broke elaboration across its 312 uses (tried and
   reverted in step 1). The generic checkers use `powBK`.
2. **The witness-carrying checkers live in `Risch.GC.K`** (`Risch/GC/Generic.lean`, after
   `Risch.AlgC.Interfaces`), with Appendix A's names (`PlaceWK`, `checkPlaceK`, …, and `finBand` …
   `ordInf`, `repS`, `precAtLeast`, `superF` over `PlaceWK`). ℚ's `PlaceW`, `checkPlace` … `checkRed`
   keep their names and texts in `Risch.GC`. The witness-free helpers are generic in place, as
   Appendix A has them.
3. **Moved to K0-2b:** A.9c's Mathlib-side lemmas `xSeries_toK`, `isExpansion_toK` and
   `placeIs_toK`, which need A.6's generic Mathlib side, and A.10 (`Curve.baseChange`,
   `toPoly_baseChange`, `irreducible_baseChange_superF`). `Test/K0Generic.lean` uses a test-local
   base change meanwhile.

## Amendment A (signed off by the lead, 2026-11-24): monicity in `checkPlaceK`

**The lead's sign-off, verbatim:**

> Option 1 signed off: amend A.3, adding π.leadingCoeff == 1 &&
> w.μ.leadingCoeff == 1 to checkPlaceK (an amendment to ADR 0057,
> recorded with the reason: IrrCertSystem promises only irreducibility,
> the ported proofs need monicity); re-prove checkPlace_toK (via
> checkIrrQZ implying monic). Make the mutant dropping the conjunct
> catchable: a test-only IrrCertSystem wrapping irrQZ that also accepts
> a non-monic irreducible polynomial (e.g. 2x − 1; still sound), and a
> guard where checkPlaceK must reject a place certified with it.
> Record the OC / IsPlaceValuation deviation (ℚ-only in place, generic
> in Risch.GC.K, definitionally equal at ℚ). Then continue K0-2b
> (Expansion → Valuation → Elem → Place → Ideal → Fibre, the divisor
> layer, checkPrin_complete), rewire the pinned ℚ statements as
> wrappers, run T1, and stop for trust-base sign-off before the gate.

**The change** (A.3, `checkPlaceK`, `Risch/GC/Generic.lean`): its first conjunct is now
`π.leadingCoeff == 1 && w.μ.leadingCoeff == 1`.

**Why.** `IrrCertSystem` (ADR 0052 B-D1) promises only irreducibility. ℚ's `checkPlace` certifies π
and μ with `checkIrrQZ`, and both halves of it (`checkIrrQ`, `checkIrrZ`) test the leading
coefficient. The ℚ proofs of S6–S9 use that (`monic_of_checkIrrQZ`, then the `Monic` hypotheses of
the series and residue lemmas), and the ported proofs need it as well. It also matters for the
executable meaning: `CPolynomial`'s `%` is not the field remainder for a non-monic divisor (`1 % 2z ≠ 1`,
guarded in `Test/K0Generic.lean`), so `nred` assumes a monic `μ`.

**Consequences:**
- `checkPlace_toK` is no longer `rfl`. It is re-proved from `leadingCoeff_of_checkIrrQZ`
  (`Risch/K0/Compat.lean`), since `checkIrrQZ` implies the new conjunct.
- **The mutant dropping the conjunct is catchable.** `Test/K0Generic.lean` has a test-only system
  `irrQZloose` (`irrQZ`, plus `2x − 2`, irreducible and not monic, so still sound). ℚ's honest
  rational place over `x = 1` on the cusp, claimed over `π = 2x − 2`, must be refused by
  `checkPlaceK irrQZloose`. Without the conjunct it is accepted: shown on a temporary copy of
  `checkPlaceK` with the conjunct removed, `~/scratch/adr57/build/MutA.lean`. That control is not
  permanent; K0-2b's mutation table will run it from a spec.

## Amendment B (signed off by the lead, 2026-11-24): `IsExpansion` over `K` is `K`-linear

**The lead's sign-off, verbatim:**

> Amendment B signed off: add K-linearity to the generic IsExpansion
> (ε maps each a : K to its constant series in K(θ)); record it in ADR
> 0057 with the counterexample (K = ℚ(i), y² = x² + 5, the conjugate
> place over x − i), and check that isExpansion_toK and the ℚ wrappers
> are unaffected. Machine-check the counterexample and keep it as a
> permanent negative control (a twisted ε satisfying the old
> IsExpansion, failing the amended one). Continue K0-2b (Place → Ideal
> → Fibre, the divisor layer, checkPrin_complete; the wrappers; T1).
> Before the gate, stop for a short targeted review of amendments A and
> B together, then trust-base sign-off.

**The change** (A.6, `IsExpansion`, `Risch/GC/K/Defs.lean`): a fourth conjunct,
`∀ a : K, ε (algebraMap K (FF C) a) = HahnSeries.C (ι (algebraMap K (AdjoinRoot μ) a))`.

**Why (found by T7 while porting S7).** Without the new conjunct, `IsExpansion` pins only `ε(x)`
and `ε(y)`'s coefficients, not `ε` on the constants. Over ℚ the constants are pinned automatically,
since there is one ring map out of ℚ; the ℚ proofs used that (`Subsingleton (ℚ →+* _)`). Over
`K ≠ ℚ`, `ε` may twist the constants by an automorphism of `K` and land at a conjugate place. Then
`PlaceIs C w P` holds for two places, so D-S2's uniqueness clause (`val_bridge`) is false as
written, and `wdivFun` and the results that rest on it would count a witness twice.

**The counterexample, machine-checked** (`Test/K0AmendB.lean`, a permanent negative control):
- `K = ℚ(i)`; the curve is `y² = x² + 5` from ℚ, base-changed (irreducible over `K(x)` by A.10);
- the place over `π = x − i` at `(i, 2)` has a witness (`y = 2 + (i/2)t + (5/16)t² + t³Z`,
  `h(Z) = 4Z + 5i/16`), and `checkPlaceK (irrCertNF Pi)` accepts it;
- S6 gives an amended expansion `ε`;
- `τ̃` conjugates the constants (`i ↦ −i`) and fixes `x` and `y`. `twisted_expansion` proves that
  `ε' = ε ∘ τ̃` satisfies the three unamended conjuncts and fails amendment B's;
- `twisted_lands_conjugate` proves `ε'(x + i) = t`: ε′ lands at the conjugate place, over `x + i`.
- `conjugate_place` (added after the amendments review, L-2) completes the argument. `τ̃` maps
  integral elements to integral elements, so it restricts to an automorphism `τO` of `OC`. For **any**
  amended `ε` at this place and any prime `P` with `IsPlaceValuation C ε P`, the lemma proves
  `IsPlaceValuation C (ε ∘ τ̃) P′` with `P′ = τO⁻¹(P)`, and `P′ ≠ P` (`x + i ∈ P′ \ P`). So without
  the amendment, `PlaceIs C w` holds for two distinct primes. The existence of a `P` for the honest
  `ε` is S7 (`place_ideal`), given a maximal basis.

**ℚ is unaffected.** `isExpansion_toK` (`Risch/K0/CompatK.lean`) proves that ℚ's `IsExpansion` is the
generic one at `K = ℚ`, because the new conjunct is automatic over ℚ. The ℚ statements (S6–S9,
D-S1–D-S7, which mention expansions through `PlaceIs`) keep their texts. Their wrappers come at the
end of K0-2b.

## Amendment C (signed off by the lead, 2026-11-24): `atInf_equiv` and `phiInf_unique` over `K`

**The lead's sign-off, verbatim:**

> Amendment C signed off: S5 (atInf_equiv) states K-linearity of φ;
> phiInf_unique (D-S0) takes K-linearity as a further condition;
> phiInf chosen from the amended atInf_equiv; the ℚ statements and
> wrappers unaffected (automatic over ℚ). Add the negative control to
> Test/K0AmendB.lean (φ ∘ τ̃ meets the old conditions but differs from
> phiInf). Add to ADR 0057's checklist: any generic statement whose ℚ
> proof uses uniqueness of maps out of ℚ (Subsingleton (ℚ →+* _)) must
> state K-linearity explicitly; K0-3's porting checks for this before
> its build (grep for that Subsingleton use). Continue K0-2b; before the
> gate, the short targeted review now covers amendments A, B and C
> together, then trust-base sign-off.

**The change:**
- generic S5 `atInf_equiv` (`Risch/GC/K/Infinity.lean`) has a third conjunct,
  `∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a`. It is proved from the
  construction (`sigK_const`: `x ↦ 1/x` fixes the constants);
- generic `phiInf` (`Risch/GC/K/DivDefs.lean`) is chosen from the amended `atInf_equiv`;
- generic D-S0 `phiInf_unique` (`Risch/GC/K/G3a.lean`) has the same conjunct among its conditions;
- over ℚ the conjunct is automatic, so ℚ's S5 and D-S0 and their wrappers are unaffected.

**Why (T7, while porting `G3a`).** Without the conjunct, `x` and `y` do not determine φ over `K ≠ ℚ`.
`φ ∘ τ̃`, with τ̃ conjugating the constants and fixing `x` and `y`, meets the same conditions.

**The negative control** (`Test/K0AmendB.lean`, `phiInf_not_unique_without_K_linearity`): on the same
curve over `ℚ(i)`, τ̃ is an automorphism (`τF_τF`). `ψ = phiInf ∘ τ̃` has `phiInf`'s images of `x` and
`y`, and `ψ ≠ phiInf`, because it conjugates the constants.

**Checklist rule (the lead, 2026-11-24).** Any generic statement whose ℚ proof uses uniqueness of maps
out of ℚ (`Subsingleton (ℚ →+* _)`, `RingHom.ext_rat`, `eq_ratCast`) must state `K`-linearity
explicitly. Before its build, K0-3's porting checks for this by grepping its ℚ sources for those uses.
K0-2b's own ℚ sources were checked this way. Every remaining use (`FibreLocal`, `InfLocal`, `InfBand`,
`G3b`, `G4b`, `G4c`) compares `aeval` or `algebraMap` over `K`, or follows from amendments B and C.

**Extension (the lead, 2026-11-24, after the amendments review L-1).** The grep of proofs is not
enough on its own. S9's ℚ proof uses none of those facts; its meaning relies on S5 and D-S0's
uniqueness through the **statement**. So: **any generic statement that quantifies (existentially or
universally) over ring maps or isomorphisms between `K`-algebras states `K`-linearity, whatever its
proof uses.** Applied in K0-2b to S9 (`fibre_complete_atInf` now states φ `K`-linear; Appendix A's
K0-S9 amended to match). The review checked every other `→+*` and `≃+*` in the K chain's statements
and definitions (`IsExpansion` and `PlaceIs` with `ι = refl`, `atInf_equiv`, `phiInf_unique`,
`val_bridge`, `val_bridge_inf`, G3a's statements, and `map_aeval_rat` with its explicit compatibility
hypothesis); the rest are definitions. **For K0-3:** `Risch/GC/Places/PlaceInv.lean`, imported by
`G5/WFibre.lean` and not ported in K0-2b, has two `Subsingleton (algebraMap ℚ (Kμ w.μ) …)` uses
(`IsScalarTower`). K0-3's porting must handle them under this rule.

## Build notes: K0-2b (built; amendments review resolved; trust base signed off; to the gate)

**Deviation: `OC` and `IsPlaceValuation` stay ℚ-only in place.** Their generic versions are in
`Risch.GC.K` (`Risch/GC/K/Defs.lean`) and are definitionally equal at ℚ. Made generic in place, they
caused instance-synthesis and `isDefEq` timeouts in ℚ proofs across G5 (`PlaceWit`, `DiscRoots`,
`SheetZero2`). The other witness-free Mathlib-side definitions (`Curve.toPoly`, `toPolyK`, `FF`, `xF`,
`yF`, `OrderBasis.elem`, `OrderBasis.span`) are generic in place. That cost two ℚ proofs a raised
elaboration limit (`G5/SheetZero2.lean`, `sheet0_vanish_of`; `AlgC/M1/PlaceOfVal.lean`,
`exists_place_of_val`).

**The generic proof chain** is a set of copies of the ℚ proof files in `Risch/GC/K/` (namespace
`Risch.GC.K`), produced by a fixed rewriting (`~/scratch/adr57/build/port.py`) plus fixes by hand.
The ℚ proofs stay ℚ proofs, per §4.

**Deviation: the pinned ℚ statements are not re-proved in place.** The generic chain imports the ℚ
chain (through `Risch.GC.Generic`), so re-proving a pinned theorem from its generic version in its own
module would make a cycle. Instead, `Risch/K0/Wrappers.lean` (namespace `Risch.K0.Wrap`) proves each
pinned statement (S3–S9, D-S0–D-S12, C4-S1) from the generic one at `K = ℚ`, `S = irrQZ`.
`Test/K0Wrappers.lean` checks that each wrapper's type is the pinned theorem's (22 `rfl`s), with
controls in `scripts/test_k0_wrappers.py` (W1–W4). The two `phiInf`s are chosen from different
existence statements, so they are not definitionally equal. `phiInf_eq` bridges them. Since the
amendments review (M-1), it is proved from the **generic** D-S0 at `K = ℚ` and ℚ's S5 spec. Before
that, it used ℚ's `phiInf_unique`, which made D-S0's own wrapper circular and put eight other
wrappers on ℚ's D-S0 proof.

**The wrapper dependency check** (`Test/K0WrapperDeps.lean`, signed off by the lead, 2026-11-24).
For every theorem in `Risch.K0.Wrap`, the pinned ℚ theorems its proof reaches must be among those
its statement reaches. The walk is transitive through every declaration of a `Risch` module, private
and auxiliary declarations and `Risch.GC.K` included. Over ℚ, `irreducible_atInf` and `atInf_equiv`
are reached only through the statements' definitions (ℚ's `Fact` instance at infinity, and
`phiInf`). Each of the 22 wrappers must exist and must use `Risch.GC.K` directly.
- Controls (`scripts/test_k0_wrappers.py`): D0, an honest wrapper, is accepted. D1–D4 are refused:
  D1 is the review's finding, and D2–D4 route it through a root-namespace helper, a helper inside
  `Risch.GC.K`, and a private helper. A walk that stops at `Risch.GC.K`, as the review's sketch did,
  misses D3.
- Run once on the pre-fix `Wrappers.lean` (`bdc41d1b`'s, with only L-1's pattern adjusted): it
  flags the nine wrappers the review named, plus the bridges built on `phiInf_eq`.
- Its controls first exposed a vacuity: `ConstantInfo.value?` returns `none` for theorems unless
  `allowOpaque := true`, so the first version compared nothing.

**The amended generic texts are pinned** (`Test/Adr57Statements.lean`, controls
`scripts/test_adr57_statements.py`: 2 positive, 9 negative, each failing at its intended site). It
pins `IsExpansion` (body, amendment B), `atInf_equiv` and `phiInf` (body), `phiInf_unique` (amendment
C), and S9 with φ `K`-linear (L-1). K0-3 builds on these texts.

**Checks, T1 table, mutation table and the items for trust-base sign-off:**
`notes/2026-11-24-k0-2b-build.md`.

## Amendment D (K0-3; signed off by the lead, 2026-11-25, v3 with the third confirmation's lows): GCInt's and G5's executable code and statements over `K`

> Amendment D signed off (v3, with the third confirmation's lows):
> L-1″ extend the scan to Set-valued definitions and Prop inductives
> (11 definitions, 1 theorem gained; exists_mem_LSpace already
> restated); L-2″ move the 4 IsPlaceValuation-only theorems' stated
> reason from class E to class O. k0-t1fix signed off: add the test
> for a passed record that lost run_tests.tsv (the probe shows exit 2;
> make it a control), then gate it now, first, since main has the
> M-2′ weakness. Then merge main into adr57-k03, record the sign-off,
> do amendment D's docs-only merge, and start K0-3's build under its
> stop triggers (T1 from the data-driven list), stopping for trust-base
> sign-off before each gate.

**At the sign-off (2026-11-25):** L-1″ the scan also reads Set-valued definitions and Prop
inductives (`Scan7`, below: 157 definitions, 179 theorems; 11 definitions and 1 theorem gained,
`exists_mem_LSpace` through `LKq`, already restated over `k`); L-2″ the four `IsPlaceValuation`-only
theorems are listed under class O in the scan's bullets, as in D-4's class-O table. No statement
changed. `k0-t1fix` gained the control for a passed record that lost `run_tests.tsv` (exit 2, with
and without run directories; checked to fail against `t1_watch.py` accepting `partial`).

**The porting plan (lead, 2026-11-25, verbatim):**

> Yes, fix the class table (class O: ten lemmas, val_sep exempted as
> the tenth, matching D-11/D-12) in amendment D's docs-only merge. The
> porting plan is approved: steps of 15–20 modules in g5_order.txt's
> import order, K0-2b's port.py, T1 from the data-driven list at every
> step; stop for trust-base sign-off before each gate, and on any stop
> trigger.

(`g5_order.txt`: `~/scratch/adr57/k03/deps/g5_order.txt`, the 91 G5 modules of (a)'s closure, 15,139
lines, by import depth (55 levels).)


**v3 (after the re-review, `notes/reviews/2026-11-24-adr57d2.md`; the lead's decisions there):**
M-1′ the scan extended to the bodies of Prop-valued definitions and their uses (`Scan5`):
`liftDiv_ratK` is class A (K0-H16, refuted over `ℚ(i)` from H12's data), `riemann_core`'s
instantiation over `K` is `k := σ_p(K)`, `liftDiv_alg` concludes over `σ_p(K)` (K0-H17), D-3 says
"`eval₂ σ_p`, never a `K`-algebra instance on `𝕂`", T8 names the extended scan; M-2′ on branch
`k0-t1fix` (a passed record's `partial` table is an error again); L-1′ the reference guards on
`x² + x/3 − 1` and `x³ − 2`, the precision guard at each prime, `refRoot` failing loudly, mutant D24;
L-2′ the irrational exit keeps `ℚ`; L-3′ busy run directories named, the ratio caveat, the wording;
gap 2's fallback; `val_sep` exempted (the tenth).

**v2 (after the review, `notes/reviews/2026-11-24-adr57d.md`; the lead's decisions there):** H-1
`NF P`'s readings computed exactly (Hensel's lift to `p^{k+1}`), with guards against an independent
`p`-adic reference and a mutant on each reading (also L-4); M-1 the scan redone (component-aware
modules, `→ₐ` binders, `Algebra` instance binders): 120 statements with a map binder, not 77, and two
more class A (`overPl_conj_iff`, `evK_algHom`, both refuted over `ℚ(i)`); M-2 `isRat` over `K`; M-3
T1 also reads the newest gate run directories; L-1 the missing Lean texts; L-2 three conditional
gaps; L-3 the copy ratio 1.06–1.3 and the estimate. Sections changed in v2 say so.

**The lead's request, verbatim:**

> After the gate passes and L-3's paths are re-pointed: draft K0-3's amendment to ADR 0057 (porting
> GCInt's and G5's executable code and statements to K), with Lean texts, starting from your grep
> spike: every statement-level use (ffHom_ext, GReal.Kx_hom_ext, ringHom_ext_OC, hom_eq_evK,
> overPl_of_hom, exists_place_of_hom, and any others) restated with an explicit K-agreement
> hypothesis, each with a machine-checked counterexample over ℚ(i) showing it's needed, as for
> amendments B and C; the 80 proof-level uses handled at the build; PlaceInv.lean's two Subsingleton
> uses. Full checklist, estimate, stop triggers; stop for my review brief.

> Before K0-3: make T1's watch list data-driven: every test whose time in the most recent gate
> record exceeds 70% of its limit is watched automatically, alongside the hand-picked ones; propose
> the change (trust-base) with K0-3's amendment.

The files: `~/scratch/adr57/k03/AppD.lean` (Appendix D, the Lean texts; it compiles on `main`
`ae8ce7e9`, statements `sorry` except where proved), `~/scratch/adr57/k03/AppDTests.lean` (D.2's
tests, 49 `#guard`s in v3, 15 of them `Test/Adr38HG5.lean`'s, copied), `~/scratch/adr57/k03/K0AmendD.lean` (the counterexamples: `Test/K0AmendB.lean`
with amendment D's section appended; at the build it becomes that test's continuation),
`~/scratch/adr57/k03/mutants.json` (the mutation spec), `~/scratch/adr57/k03/deps/` (the dependency
walks), `~/scratch/adr57/k03/t1/watch.py` (the T1 proposal's script).

### D-1. Scope: what K0-3 ports, and two decisions for the lead

**What the consumers need (§4, §7: generic proofs only where a number-field consumer needs them).**
A dependency walk over the ℚ statements (`~/scratch/adr57/k03/deps/Walk.lean`, every constant a
statement's type or proof reaches, transitively through `Risch` modules) gives:

| roots | modules reached | of which G5 |
|---|---|---|
| G5-S1–S7, S10 and E-S2 (`kprime5` … `rischG5_src`, `exists_good_prime5`, `exists_reduced`): torsion over `K` and TD-S route (a) | 154 | 91 modules, 15,139 lines |
| the same, plus completeness (C4-S2 `checkTor5_complete`, G-S6 `rischG5_total_enum`) | 212 | 132 modules, 24,461 lines |

Of the rest, `Risch.GC.*` is ℚ's curve chain, whose generic copy K0-2b built (`Risch.GC.K`). JacK
(Theorem K's `p`-adic analysis over `𝕂 = ℚ̄_p`) and `Jac.Disc` are reused unchanged: G5 over `K` reaches
them through `σ_p : K → ℚ_p → 𝕂`. NumField is ℚ's irreducibility certificates, which
`IrrCertSystem` replaces. **GCInt's statements are not reached** (only `GCInt.Witnessed`'s
`lmap_coeff` and GCInt5's `PessTorsion` definition), so under §4 GCInt stays a ℚ proof over generic
definitions, as §7 already says ("GCInt's runs: their executable code made generic").

**Decision 1 (scope).** (a) K0-3 = G5's soundness and `exists_reduced` over `K` (91 G5 modules),
completeness later, when a consumer needs `rischG5` total over `K`; or (b) both (132 modules). The
lead's request names `hom_eq_evK` and `overPl_of_hom`, which only completeness reaches; this draft
states them and their counterexamples either way. **Recommended: (a)**, with (b)'s texts (K0-G8,
K0-G10) signed off now and built when needed.

**Decision 2 (how).** K0-2b copied the ℚ chain into `Risch.GC.K` (known debt 21). The same for G5
would add another 16,000 (a) or 26,000 (b) duplicated lines (K0-2b's measured ratio: 10,322 library
lines for about 9,700 ℚ lines). The alternative is debt 21's fix first: the ℚ chains become
instances of the generic ones, G5 then generic in place. K0-2b's attempt at `OC` and `IsPlaceValuation`
in place hit instance-synthesis and `isDefEq` timeouts in G5's ℚ proofs, so that route has a known
risk and no measurement. **Recommended: copy (a) now (the port script and the T1/T6 harness exist),
record it under debt 21, and fix debt 21 for both chains in one later stage**, where a spike can
measure the in-place timeouts first. §7's provisional K0-3 estimate did not price the copy; D-6
gives the recalibrated one.

**GCInt's executable layers** (GCInt GI-D1–D5, GCInt5 GI5-D1–D5, GCInt5b D1–D4; 1,005 lines) become
generic as §4 step 3 says, with one new interface: GCInt5 clears the residues' denominators with
`.den`/`.num` (`Defs.lean:145–149`), which the interface check's I3 forbids in generic code. Over
`K` the residues must be rational to be cleared, so the run needs a computable rationality test:
**D-R7 `RatPart K`** (`ofK : K → Option ℚ`, `ofK a = some q ↔ a = q`; `NF P`'s reads the coordinates).
Appendix D gives its text. **(v2, review M-2)** v1 said GCInt5 over `K` refuses a residue `ofK` does
not map to `ℚ`, "GI5b's irrational case". Under the fixed rewriting that is false: GI5-D2's `isRat μ v`
is "constant mod `μ`", true for every residue in `K`, so a residue in `K ∖ ℚ` would pass `isRat`, miss
GI5b's path (`firstIrr`), fail `ofK`, and be a new, uncited refusal of GCInt5's run (rule 9c). v2
redefines it: **`isRatK Rp μ v := (nred μ v).natDegree == 0 && (Rp.ofK ((nred μ v).coeff 0)).isSome`**
(Appendix D). A residue in `K ∖ ℚ` is then GI5b's irrational case, whose statements over `K` cover it;
at `K = ℚ` (`ofK = some`) it is `main`'s `isRat`. **(v3, re-review L-2′) An exception to the
rewriting:** the irrational exit's statements over `K` keep `ℚ`. `rischGC5_irrational`
(`GCInt5/Char.lean:471`) and `eval_not_rat` (`Char.lean:205`) conclude `∉ Set.range (algebraMap ℚ Ck)`;
the rewriting would make that `∉ Set.range σ`, which is false for exactly the residues `isRatK` newly
routes there (`i/x` over `ℚ(i)`: the residue is `σ(i)`). Their `K` texts keep
`∉ Set.range (algebraMap ℚ Ck)`, which stays true (`σ` is injective and fixes `ℚ`). GCInt's
executable port is otherwise the fixed rewriting.

### D-2. The degree-1-prime service (A.1, A.8, A.11's previews, restated)

`DegOnePrime`, `DegOnePrime.Realizes`, `DegOnePrimeSystem` are A.1's texts, unchanged, plus one
field and one function:
- **D-R4 `least`**: `find B n` is the least service prime past `B` (`B < p < (find B n).p` implies
  `find p n = find B n`). G5's run tries `p = 0, 1, …, maxP` as `main`'s does, and keeps `p` only if
  the service's prime at `p` is `p` (**D-R5 `atPrime p n`**: `find (p − 1) n`, compared with `p`).
  Without `least`, a service prime might never be some `find (p − 1) n`, and G5's completeness over
  `K` would fail; with it, `atPrime` is `some` exactly at the service's primes. At `ℚ` they are the
  primes `≡ 1 (mod n)`, as in `main` (guarded).
- `checkK5K` reads `p` from the certificate, as `main` does, and refuses a `p` that is not a service
  prime (`atPrime = none`). So over `ℚ`, `checkK5K irrQZ degOnePrimeQ` agrees with `main`'s
  `checkK5` on every `p`, prime or not (guarded on ADR 0038 amendment H's certificates, `p = 0, 2, 6,
  7, 8, 11`). `main`'s `decide p.Prime` is the service's `prime`.
- **ℚ's instance** `degOnePrimeQ`: A.8's text, plus `least` (`Nat.find`'s minimality; `sorry` in the
  draft).
- **`NF P`'s instance (K0-R8; v2, review H-1)** `degOnePrimeNF P`. A service prime is a prime `p`
  with `p ≡ 1 (mod max n 1)`, `p` prime to the denominators of `P`'s coefficients, and a **simple**
  root `r` of `P` mod `p` (`isDegOnePrime`); Hensel lifts `r` to a root `ρ ∈ ℤ_p`, which is `σ_p(θ)`.
  **v1's readings were wrong** (review H-1): `isInt` read the coordinates' denominators, but an element
  with non-integral coordinates can have an integral image, since `ρ ≡ r (mod p)`. Over `ℚ(i)` at the
  service's own prime 5, `(θ − 2)/5 = −(θ + 2)⁻¹` is a 5-adic unit and v1 said non-integral, so no `σ`
  realized v1's service and `realizes` was unprovable. **v2 computes them exactly** (`nfAt`, option (a)):
  with `p^k` the `p`-part of `a`'s coordinate denominators, Hensel-lift `r` to `ρ_k` mod `p^{k+1}`
  (`henselRoot`: `k + 1` Newton steps in `ZMod (p^{k+1})`), read `N = Σ (p^k cᵢ) ρ_kⁱ` mod `p^{k+1}`;
  `isInt a ⟺ p^k ∣ N`, `res a = N / p^k` mod `p`. A.1's `isInt_iff` and `res_eq` are kept as signed
  off; **K0-R10** `nfAt_realizes` states them for `nfAt` at every service prime. Its existence is
  **K0-P4** `exists_degOnePrimeNF`: K0-P2 for `P` and `Φ_n`, past the denominators and `disc P` (where
  every root mod `p` is simple).
  - **Guards (v2, also L-4):** `nfAt`'s `isInt` and `res` are compared with an **independent**
    reference (`refRead`: the root lifted digit by digit to precision 12, a different algorithm from
    Newton's; `Σ cᵢ ρⁱ` evaluated exactly in `ℚ`; its valuation and residue read), on ten elements at
    every service prime of `ℚ(i)` below 40 (`5, 13, 17, 29, 37`), among them `θ`, `θ + r`,
    `(θ ∓ r)/p`, `1/p`, `(θ − ρ₂)/p²`, `(θ − ρ₃)/p³`, `(θ − ρ₂)/p³`; each prime's set has integral and
    non-integral elements (guarded). H-1's element `(θ − 2)/5` at 5 is integral with a nonzero residue
    (guarded). Mutants D18–D23 (one per reading: v1's coordinate reading, no lift, one Newton step,
    `k = 0`, divisibility by `p^{k+1}`, the remainder for the residue): all caught (D-8).
  - **v3 (re-review L-1′):** v2's guards reached only `ℚ(i)` (degree 2, integral coefficients), so a
    mutant dropping `P`'s coefficient denominators in the Hensel lift survived. The reference guards
    now also run on **`x² + x/3 − 1` at `7, 11, 41`** (rational coefficients) and **`x³ − 2` at `5, 11,
    31`** (a cubic: `ρⁱ` for `i = 2`), with five degree-3 test elements (`θ²`, `(θ² − ρ₂²)/p²`,
    `(θ² − ρ₃²)/p³`, …); the reference's precision (`P(ρ) ≡ 0 mod p¹²`) is guarded **at each prime**;
    and **`refRoot` fails loudly** (`none`, failing every guard that uses it) when a digit has no
    solution, guarded on `x³ − 2` at 7 (2 is not a cube mod 7). Mutant D24 (the denominators dropped)
    is caught.
  - Earlier guards kept: over `ℚ(i)` the service primes for `n = 1` are `5, 13, 17, 29, 37` (`2` is
    refused: `x² + 1 ≡ (x + 1)²` mod 2 has only a double root, and indeed `ℚ(i)` has no embedding into
    `ℚ₂`); for `n = 3`, `13, 37`; for `x² + x/3 − 1`, `7, 11` (`3` refused by the denominator).
- The Schur lemmas K0-P1–K0-P3: A.11's texts, unchanged (D.6).

### D-3. G5 over `K` (Appendix D.2–D.4)

**Executable (D.2).** `main`'s G5-D1–G5-D7 under the fixed rewriting (`PQ → Poly K`,
`List ℚ → List K`, the witness structures with `K` and `W`, `checkPrin → checkPrinK S`, …), with
every `p`-adic reading through a `DegOnePrime` (D-R6: `pIntK`, `pZeroK`, `pUnitK`, `polyIntK`,
`polyZeroK`; `main`'s read `.num`/`.den`). `holoIdx`, `supGenus`, `notDA`, `scaleM`, `xMults`,
`Bounds5`, `G5Refuse` are field-free and reused. The Taylor matrix's exponents `−j/n` are read in
`K` (`powSerK (−(j : K)/n)`). `checkK5K` and `discRank5K` take `S : IrrCertSystem K W` and
`D : DegOnePrimeSystem K`; `checkTor5K` takes `S` only. The run `rischG5K` and its steps are
`main`'s provenance bodies over these. **(v3, re-review M-1′)** G5's statements that read `aeval` at
the canonical `Algebra ℚ 𝕂` (about 40: `alpha_mem_roots`, `norm_aeval_lt_one`, `evPt_*`, …) become
`eval₂ σ_p` under the rewriting: **`eval₂ σ_p`, never a `K`-algebra instance on `𝕂`**, so no
statement's meaning hangs on an instance choice.

**Meaning and statements (D.3, D.4).** `PessTorsionK`, `G5ResultK.Holds`: `main`'s over the
generic divisors (`Risch.GC.K.wdivFun`, `PrincipalRel`). The statements are `main`'s texts under the
rewriting: K0-G1 `kprime5K` (G5-S1), K0-G2–G5 (S2–S5), K0-G6 `rischG5_soundK`, K0-G7 `rischG5_srcK`
(S7, with `stepG5K`), K0-G9 `exists_good_prime5K` (S10: a service prime past every bound, `atPrime`),
K0-E2 `exists_reducedK` (A.7's preview, restated), and for option (b) K0-G8 `checkTor5_completeK`
(C4-S2) and K0-G10 `rischG5_total_enumK` (G-S6; `K` countable through `dec`'s surjectivity, as
`main`'s). **No statement quantifies over a ring map:** `σ_p` is inside the proofs, from
`realizes`. The checklist rule (statements over ring maps state `K`-linearity) therefore bites only
on the lemmas below.

### D-4. The hom lemmas: the statements with a map binder, classified (v2: 120, not 77)

**v1's scan was incomplete (review M-1).** It matched modules with `Name.isPrefixOf`, which compares
components, so `Risch.GCInt5.*` and `Risch.GCInt5b.*` were skipped; and it looked for `→+*`/`≃+*` only,
not `→ₐ`/`≃ₐ`. The table below is v1's 77, unchanged and still correct. The v2 scan and the 43
statements it adds follow it.

v1's scan (`~/scratch/adr57/k03/homs.out`, `types.out`) found 77. Classes:

| class | rule | statements |
|---|---|---|
| **A: `K`-agreement stated, counterexample over `ℚ(i)`** (14) | the ℚ text pins the map on constants through `ℚ`'s uniqueness; over `K` the agreement is a hypothesis | GCInt `ffHom_ext` (K0-H1), G5 `hom_polyQ` (H2), GCInt `map_eval₂₂` (H3), G5 `lift_eq_of_res_eq` (H4), `ringHom_ext_OC` (H5), `exists_checked_of_resMap`, `exists_checked_of_resMap_of` (H6), `hom_eq_evK` (H8), `overPl_of_hom`, `close_of_hom` (H9), GCInt `GReal.exists_place_of_hom`, `…Inf`, `GReal.exists_witnessedPlace`, `…Inf` (H10) |
| **B: the coefficient map read from the map** (5) | restated with `σ.comp (algebraMap K _)` for ℚ's `aeval`; true for every map, no hypothesis | `lift_ev2` (K0-H7, proved in the draft), `ys_pow_lift`, `map_rhoW`, `lift_res_eq_evPt`, `ker_evPt` (`evPt` takes the coefficient map) |
| **E: the map is an expansion** (15) | the only map is `ε` under `IsExpansion`, `K`-linear by amendment B, or the fixed `σ_p` | `map_pi_eq_prod`, `natDegree_mu_le`, `alpha_injOn`, `ev_ys_pow`, `resW_algebraMap`, `resW_yOC`, `ratPt_eq`, `e_eq_ordV`, `ordFin_some`, `orderTop_eq_log`, `order_sigma`, `placeW_natDegree_mu`, GCInt `eps_xF_eq`, `eps_t_eq`, `lmap_xF_ne_C` |
| **P: `Φ` and the places pinned by an equation** (7) | the hypothesis `p.φ ∘ toFF = lmap(lift σ θ) ∘ ε ∘ Φ` already forces `Φ` `K`-linear (evaluate at `a ∈ K`, with amendment B); the rule asks for it explicitly, so the restatement adds `hΦ : ∀ a, Φ (algebraMap K _ a) = algebraMap K _ a` (redundant, so no counterexample exists) | GCInt `GReal.descent_at_place`, `GReal.v_bound_inf`, `GReal.res_r_inf`, `card_FIdx_le`, `embOver_fibre`, `fσ_injective`, `fσ_val` |
| **O: orders and coefficients, any map** (10) | universally quantified over `σ` out of the residue field; the conclusion holds for every injective map (orders and coefficientwise images). A `K`-linearity hypothesis would only weaken them. **Exempted from the rule's letter** (the lead: the nine in D-10 (3); `val_sep` as the tenth in D-11/D-12) | `mem_pow_iff_spec`, `spec_eq_zero_of_not_mem`, `spec_ge_of_mem`, `spec_nonneg`, `e_eq_one`, GCInt `val_coeff_zero`, `val_coeff_k`, `val_unif`, `val_resgen`, `val_sep` |
| **G: generic in the map** (20) | arbitrary rings, no `K` (already field-agnostic), or about `ℚ` itself | `le_orderTop_lmap`, `lmap_ofPS`, `sumCX_map`, `map_mulMatG`, `brK_map`, `constantCoeff_map_field`, `eval_map_field`, `nrmK_map`, `ordK_map`, `order_map_field`, `shiftK_map`, `sum_fin_eq_eval₂`, `val_rat_eq_one`, GCInt `order_lmap`, `lmap_coeff`, `lmap_single`, `lmap_algebraMap`, `ld_lmap`, `res_lmap`, `coeff_minpoly_mem` (states its agreement `τ` already) |
| **X: agreement already stated** (1) | `hC`, agreement on `Ck ⊇ σ(K)`, is a hypothesis over ℚ too; unchanged | GCInt `GReal.Kx_hom_ext` |
| auto-generated (6) | constructor injectivity and `congr_simp` lemmas | `DPlace.mk.inj`, `mk.injEq`, `mk.sizeOf_spec`, `resW.congr_simp`, `sigmaW.congr_simp`, `sigmaW.eq_1` |

**The v2 scan** (`~/scratch/adr57/k03/scan/Scan3.lean`, output `scan/scan3.out`). Every theorem
in a module `Risch.GCInt*` (any component after `Risch` starting with `GCInt`), `Risch.G5.*` or
`Risch.GC.Places.PlaceInv`; every binder at any depth (`∀`, `∃`/`λ`, in hypotheses too) whose type is
`RingHom`, `RingEquiv`, `AlgHom`, `AlgEquiv` or an `Algebra` instance, with its base ring. It finds
**424 theorems: 120 with a map binder, 304 with `Algebra` instances only.** Every one of v1's 77 is
among the 120, and the review's scan (`~/scratch/review-adr57d/scan/scan2.out`) finds none that this
one misses. **The 43 new map-binder statements:**

| class | statements |
|---|---|
| **A** (refuted over `ℚ(i)`, below) | G5 `evK_algHom` (K0-H11), `overPl_conj_iff` (K0-H12): both take `σ : A →ₐ[ℚ] 𝕂`; over `K` the coefficients go through `σ_p`, so the embedding must be over `σ_p(K)` |
| **A∃** (the promised map or isomorphism is `K`-linear; the rule covers existential binders) | G5 `exists_resField` (K0-H13), `exists_resMap_pi` (K0-H15, (b) only), and `exists_kmu_equiv` (K0-H14, found through its `Algebra ℚ` binder: `Kμ μ ≃+* κ` becomes `≃ₐ[K]`). `exists_checked_of_resMapK` needs H13's linearity |
| **P** (as v1's P) | GCInt5 `GReal.through_fin`, `through_inf`, `embThrough_fibre`, `GReal.res_fin_read`, `res_fin_read_of`, `res_inf_read`, `res_inf_read_of` |
| **E** (`ε` under `IsExpansion`) | G5 `fib_sep_mem`, `fib_sep_not_mem` |
| **G** (generic in the map, or over a ring that is not `K`) | GCInt5b `zP`, `zP_coeff`, `zP_ext`, `zP_nil`, `zP_rzAdd`, `zP_rzMul`, `zP_rzStep`, `zP_scale`, `zP_foldl_rzAdd`, `zP_cons_zero`, `rMonic.eq_1`, `rMonic_coeff`, `eval_zP_rzRed`, `eval_zP_foldl_rzStep` (any `φ : ℚ[X] →+* A`, coefficientwise); G5 `algHom_eval_map`, `fieldRange_conj` (generic over `k`), `evQ_comp` (`→ₐ[ℤ_p]`), `evS_comp` (`→ₐ[S]`, `S` any local ring), `exists_pow_of_algHom` (`→ₐ[ZMod p]`, Frobenius) |
| **O, the tenth** (coefficientwise, as `val_coeff_zero`; exempted, D-12; listed in the class-O row above) | GCInt `val_sep` (`∀ ρ : Kμ →+* Ck`, coefficient 0 after `lmap ρ`) |
| compiler-generated (`_proof_`, `_simp_`) | `lmap._proof_3`, `_6`, `_7`, `_10`, `fibEps._proof_2`, `GReal.v_bound_inf._proof_1_4`, `_5`, `_6`, `orderTop_eq_log._proof_1_2`, `nrmK_redPoly_zLift._simp_1_1` |

Corrected count: **120 = 77 + 43** = A 16 (v1's 14, H11, H12) + A∃ 2 + B 5 + E 17 + P 14 + O 10 (9 + `val_sep`) + G 39 + X 1 + auto 6 + compiler-generated 10. A∃ has a third member outside the 120,
`exists_kmu_equiv`, found through its `Algebra ℚ` binder. Under scope (a), the class-A statements in
(a)'s closure are `lift_eq_of_res_eq` (v1), `overPl_conj_iff` and `evK_algHom` (`deps/closure_names.txt`).

**`Algebra` instance binders (review M-1 (iii)): the rule covers instance-supplied maps.** Over `ℚ` an
`[Algebra ℚ T]` is canonical; over `K` an `[Algebra K T]` is a ring map chosen by instance, so **the
checklist rule reads: any generic statement that quantifies over ring maps, isomorphisms, algebra maps
or `K`-algebra structures (instances) between `K`-algebras states `K`-linearity or the compatibility
of the instances, whatever its proof uses.** The 304 instance-only statements by base ring:
- a type parameter (`k`, `Ck`, `R`, a residue field; 290): the statement is generic in the algebra,
  and at its uses over `K` the instance is the canonical one of the structure at hand (`K → Kμ`,
  `Ck → L`); class G. **(v3, re-review M-1′: v2's sentence here was wrong.)** G5's (a)-closure
  members `riemann_core`, `card_conj_ge`, `conjK_*`, `ordK_conj`, `exists_conj_pow` are generic over
  `k`, but `riemann_core` is **instantiated at `k := ℚ`** (`RiemReduced.lean:294`, in (a);
  `CompMath.lean:105`, in (b); at `ZMod p` in `RiemTors.lean:224`). Over `K` those call sites take
  **`k := σ_p(K)` (`σ_p.fieldRange`)**: `F := f.map σ_p`, `q₀ : k[X]` from `exists_clear_poles` at the
  same `k`, `hsep` over that `k`, and `exists_mem_LSpace`'s `v : Fin n → k[X]` (a change to state);
  its `RatK` input is K0-H16 and its integrality K0-H17. The consumers use only `r′ ≥ 1`, so the
  dimension change from `ℚ` to `k` is harmless;
- `ZMod p`, `ℤ_[p]` (residue and `p`-adic level): no `K`; class G;
- `ℚ` (13) and `AlgebraicClosure ℚ` (2): in G5's closures only `exists_kmu_equiv` (A∃, above),
  `hom_polyQ` (A, v1) and `evK_algHom` (A); the rest are GCInt's (`D_zero`, `D_sum`, `D_pow`,
  `D_eval₂`, `D_eval₂₂`: their hypothesis `D (algebraMap ℚ A c) = 0` becomes `D (algebraMap K A c) = 0`,
  the agreement already; `map_eval₂₂` (A, v1); `cover_fy_ne`, `finrank_adjoin_pair_eq/_le`,
  `exists_gReal(_of)`: ported with the instance from `σ`).

**The extended scan (v3, re-review M-1′; at the sign-off, L-1″)** (`~/scratch/adr57/k03/scan/Scan5.lean`, output
`scan/scan5.out`; at the sign-off `scan/Scan7.lean`, output `scan/scan7.out`, which also reads
Set-valued definitions (tested before `whnf`, which unfolds `Set α` to `α → Prop`) and the
constructors of Prop inductives: **157 definitions, 179 theorems**; the 11 definitions gained are
`AlgC.CompleteOn`, `G5.LKq`, `GC.K.Key.LocalData`, `GC.Key.LocalData`, `GC.Maximal.traceRad`,
`NonVac.Agrees`, `S2.DynLike`, `S2.RunParamsK.Sound`, `S2.ToConstLawful`, `Sqrt.SqRealization.Ys`,
`TanP.TanCompleteOn`, and the theorem gained is `exists_mem_LSpace` (through `LKq`, already restated
with `v : Fin n → k[X]`, D-4), `riemann_core` also using `LKq`). v2's scan read theorem types for binders; a theorem whose type is `RatK ℚ D` binds
no map itself, yet quantifies over `ℚ`-embeddings inside `RatK`. `Scan5` finds every Prop-valued
definition in `Risch` that binds a map or `Algebra` instance in its body, or uses such a definition
(to a fixpoint): **146 definitions**; and every theorem in scope whose statement uses one: **178
theorems**. By the definitions they use:
- `PlaceIs` (76), `IsExpansion` (35), both with `IsPlaceValuation` (5): the map is an expansion,
  `K`-linear by amendment B; class E;
- `IsPlaceValuation` alone (4: `mem_pow_iff_spec`, `spec_eq_zero_of_not_mem`, `spec_ge_of_mem`,
  `spec_nonneg`): `ε` is any ring map there, not an expansion, so class E's reason does not apply;
  class O, with the reasons in D-10 (3) (L-2″ at the sign-off);
- `ConjK` (6: `conjK_refl`, `_symm`, `_trans`, `exists_conj_pow`, `onCurve_conj`, `ordK_conj`), `ConjK`
  with `ConjPt` (`card_conj_ge`), `ConjPt` (`conjSetoid._proof_1`), `RatK` with `ConjK` (`ratK_conj`),
  `RatK` (`ratK_transc`, `riemann_core`, `ratK_of_frob` at `ZMod p`): generic in `k`; class G, with
  the instantiation rule above (`k := σ_p(K)` over `K`);
- **`RatK` (`liftDiv_ratK`, in (a)): class A, K0-H16**, `RatK σ_p.fieldRange (liftDivK σ_p C f D)`;
- `WitnessExt`, `WitnessExtF` (`witnessExt_holds`, `_of`, `_F`, `rischG5_total_enum_of_W`; (b)): built
  from `OverPl`, which goes through `σ_p` (`OverPlσ`); restated with it;
- GCInt's (`ThroughAt`, `Through`, `ListedEmb`, `Fam`, `EmbOver`, `EmbThrough`: their maps are places'
  `φ`, `Ck`-linear by `DPlace.φ_C`, and embeddings over `τ`; class-P-like; `GResult*.Holds`,
  `HasElementaryIntegralAnyConstants`: the meaning, whose hidden structures are extensions of `L`, not
  maps of `K`-algebras): GCInt stays over `ℚ` under decision 1; when ported, restated as class P,
  with L-2′'s exception for `rischGC5_irrational`.

**No binder at all** (re-review, `Scan6`): `liftDiv_alg` (in (a)) concludes `IsIntegral ℚ ξ`, which
over `K` needs `K` algebraic over `ℚ`. **K0-H17** `liftDiv_algK` concludes integrality over
`σ_p(K)`, which `exists_clear_poles` at `k := σ_p(K)` needs anyway.

**`liftDiv_ratK`'s counterexample** (`unamended_liftDiv_ratK_false`, no `sorry`; `propext`,
`Classical.choice`, `Quot.sound` and `native_decide` auxiliaries): every point over the honest place
`vh` is `(i, 2)` (`over_vh`: `x − i` and `y − 2` are in `vh`, so `ξ = i`, `η = 2`), so `vh`'s points are
finite and `liftDiv (single vh 1)` is the indicator of `(i, 2)` (`ptsK_vh`); it is `1` at `(i, 2)`
(`overPl_honest`) and `0` at the `ℚ`-conjugate `(−i, 2)` (`τw`). So `RatK ℚ` fails.

**The counterexamples for H11, H12** (`K0AmendD.lean`, no `sorry`; `propext`, `Classical.choice`,
`Quot.sound` and `native_decide` auxiliaries): `unamended_evK_algHom_false` (`σ = τ` as a
`ℚ`-algebra map, `b = C i`: `i ≠ −i`); `unamended_overPl_conj_false`: the honest point `(i, 2)` is over
the honest place `vh` (the kernel of `resW`; `overPl_honest`, proved through `resW`: an element of the
place's prime with coordinates `b` maps to `Σ b(i)·2ᵏ`), and its image under the `ℚ`-embedding `τw` of
`ℚ(i, 2) = Kw`, `(−i, 2)`, is not (`x − i` vanishes there, but `−i − i ≠ 0`). The review's argued
example (`ρ ↦ −ρ` at `p = 5`) is this one with `T = Kw` for `𝕂`.

**The restated texts (Appendix D.5).** K0-H1 `ffHom_extK` (agreement on `K`, `x`, `y`; proved),
K0-H2 `hom_polyK` (`g ∘ C = algebraMap`; proved), K0-H3 `map_eval₂₂K` (`g` agrees with the algebra
maps; proved), K0-H4 `lift_eq_of_res_eqK` (`σ`, `σ'` agree on `K`), K0-H5 `ringHom_ext_OCK` (agreement
on `K[X]`, which contains `K`), K0-H6 `exists_checked_of_resMapK` (`φ` `K`-linear), K0-H7 `lift_ev2K`
(class B; proved), K0-H8 `hom_eq_evKK` and K0-H9 `overPl_of_homK` (`ψ` agrees with `eval₂ σ ξ` on
`K[X]`, `σ : K →+* T` explicit; `OverPlσ` and `evKσ` are G5's `OverPl` and `evK` with `σ` for
`toKK`). The four proved ones use only `propext`, `Classical.choice`, `Quot.sound`. Class A's GCInt
members (H1, H3, H10) and classes P and X are GCInt's; under decision 1 they stay ℚ statements and
their texts are recorded for when GCInt's statements are ported.

**v2 texts (review L-1).** Appendix D now has, besides K0-H1–H9: K0-H9′ `close_of_homK`; K0-H11
`evK_algHomK` (proved); K0-H12 `overPl_conj_iffK` (embeddings over `σ_p.fieldRange`); K0-H13–H15
(the existential forms); D.7, GCInt over `K`: GI-D1–D5 under the fixed rewriting (structures over
`K` and `W`, `checkCurveG` with `S.check (specK C a)` for `main`'s `checkIrr`), `GReal` with its
`σK : K →+* Ck` and its `σ`-linear `toFF`, the fibre's data over `σ` (`rootsμK`, `ρθK`, `lamK`,
`FIdxK`, `fσK`), H10's four texts (K0-H10a–d: agreement on `K`, lifts over `R.σK`) and class P's
seven (K0-P-a–g: `hΦ` where `Φ` is arbitrary; `v_bound_infK` and `res_r_infK` compose with `phiInf`,
`K`-linear by amendment C, so they need none); and `checkK5_toK`, `checkTor5_toK` (K0-Q5, the
compatibility at `ℚ` that D-2 describes).

**The counterexamples** (`K0AmendD.lean`; `K = ℚ(i)`, `y² = x² + 5`, K0AmendB's `τ`, `τF`, `τO`).
Each `Unamended…` is the K0-3 lemma with its ℚ text's hypotheses only, and each is refuted:

| lemma | counterexample | what fails |
|---|---|---|
| H1 `ffHom_ext` | `unamended_ffHom_ext_false`: `τF` and `id` on `FF CK` | agree on `x`, `y`; differ on `i` |
| H2 `hom_polyQ` | `unamended_hom_poly_false`: `map τ` on `Ki[X]` | `g (C i) = C (−i) ≠ C i` |
| H3 `map_eval₂₂` | `unamended_map_eval₂₂_false`: `τ` on `Ki` | `P = C (C i)` |
| H4 `lift_eq_of_res_eq` | `unamended_lift_eq_false`: the place over `(2, 3)` (`w2`, checked by `checkPlaceK (irrCertNF Pi)`), `BasisFacts` for the power basis (`check_mc2`, M1's `checkC01` over `K`, which gives `BasisFacts` by `checkMaxAt_order`'s proof), `id` and `τ` on `K(θ) = K` | agree on `α = 2`, `y₀ = 3`; differ on `i` |
| H5 `ringHom_ext_OC` (agreement on `ℚ[X]`) | `unamended_ringHom_ext_OC_false`: `τO` and `id` | agree on `ℚ[X]` and `y`; `τO(x + i) = x − i` |
| H6 `exists_checked_of_resMap` | `unamended_checked_of_resMap_false`: `φ = resW ∘ τO` at the place over `x − i` (surjective, kills `x + i`, `x ↦ i`, `y ↦ 2`) | the promised witness over `x + i` with `α = i` fails `checkPlaceK`'s root conjunct (`π(α) = 2i`, by `native_decide`). **One premise is a hypothesis:** the power basis's maximality (`hspan`), which the build proves (the generic M1-S4) |
| H8 `hom_eq_evK` | `unamended_hom_evK_false`: **no** `F` makes `ψ a = F a ξ (ψ y)` hold: the inclusion `OC → FF` and `τF` after it meet the ℚ hypothesis with the same `ξ = x` and `ψ(y)` | they differ at `x + i` |
| H9 `overPl_of_hom` | `unamended_overPl_false`: `ψ = resW ∘ τO` (`T = K(θ)`), its kernel the conjugate place `v′` (built as a `HeightOneSpectrum`) | the conclusion puts `(i, 2)` over `v′`, where `x + i` vanishes (`Place.val < 1`), but `i + i ≠ 0` |
| H10 GCInt places | `no_place_of_twisted`: for **every** realization (`toFF` maps `a ∈ K` to `σ(a)`) and `σ`-linear `g₀`, no place has `p.φ ∘ toFF = g₀ ∘ τ̃`; `twisted_x`: `g₀ ∘ τ̃` meets the ℚ hypothesis whenever `g₀` does | evaluation at `i`: `σ(i) = −σ(i)` |

All compile on `main` (`ae8ce7e9`) with no `sorry`; `#print axioms` gives `propext`,
`Classical.choice`, `Quot.sound` and `native_decide` auxiliaries (a test file, as K0AmendB).
**Three conditional gaps (v2, review L-2), each with its closure:**
1. **H6** takes the power basis's maximality (`hspan`) as a hypothesis. It is true (`x² + 5` is
   squarefree) and the build proves it as the generic M1-S4; every other premise is checked.
2. **`close_of_hom`** (H9's second member; option (b)) is not separately refuted here. Its last
   conjunct is `overPl_of_hom`'s conclusion under the same hypothesis, and its Lean text is now in
   Appendix D (K0-H9′). **The build tries the refutation instance the review proposed:** `v` the
   conjugate place (`vt`), `p = 5`, `σ_p(i) ≡ 2`, `x_A = 3`, `y_A = 2` (the point over `v` reduces to
   `(3, 2)`); the twisted `ψ` should meet every hypothesis while the last conjunct fails as in H9.
   **If the instance fails to refute, the restated text stands and the gap stays recorded** (v3,
   re-review).
3. **H10** (`no_place_of_twisted`) holds for every realization whose `toFF` is `σ`-linear and every
   `σ`-linear `g₀` with `g₀(x)` non-constant; neither is constructed here, so `¬ Unamended…` is not
   proved outright. Closure: the build's non-vacuity item, a realization over `ℚ(i)` (GIS9's over `ℚ`,
   lifted along `σ`) with a witnessed place giving `g₀`; under decision 1 only if GCInt's statements
   are ported. Its texts are now in Appendix D (K0-H10a–d).

H8 is refuted at `T = FF CK`, not at `main`'s `T = 𝕂`; K0-H8's text takes any field `T`, so that is
the statement refuted, and its `∃ F` form is stronger than needed.

**PlaceInv (`Risch/GC/Places/PlaceInv.lean`).** It has **one** `Subsingleton` use, not two (line 51,
`IsScalarTower ℚ (ℚ[X]/(π)) (Kμ w.μ)` in `placeW_natDegree_mu`). The amendments review counted two;
the second identical pattern is `Ideal.lean:266` (`placeW_inertiaDeg`), which K0-2b ported:
`Risch/GC/K/Ideal.lean:280` proves the tower from `resW_C` (amendment B) instead. PlaceInv's port
does the same. Its statements (`placeW_natDegree_mu` (class E), `placeIs_facts`, `placeIs_e_deg`)
have no other map and are unchanged.

### D-5. The proof-level uses (handled at the build)

The spike's grep (`~/scratch/adr57/k03/grep.md`: `eq_ratCast`, `map_ratCast`, `RingHom.ext_rat`,
`Subsingleton` of ring maps out of ℚ) found 80 uses on 68 lines in 32 files: 54 lines in 24 G5 files
inside option (b)'s closure (42 inside (a)'s), 14 in 8 GCInt files outside both. They are of three
kinds, each with its replacement:
1. **`p`-adic readings of rational data** (`algebraMap ℚ ℚ_[p]` through `eq_ratCast`): `SheetInt` (7),
   `PolySmall` (4), `TaylorRowSpec` (4), `DivSheet` (4), `S5Disc`, `S5Coords` (2), `ShiftSmall`,
   `RedGood`, `RedInt` (3), `NilDisc`, `PlaceWitDisc` (335–344). Over `K` the data are in `K` and the
   map is `σ_p`; `Realizes.isInt_iff`/`res_eq` replace the `.num`/`.den` facts.
2. **Constants through the function field or a place** (`map_ratCast` on `(algebraMap ℚ[X] _).comp C`):
   `InfBound` (4), `S5Prep`, `OtherSheets` (2), `OrderBranch` (140, 199), `RiemTaylor`, `ResStep`,
   `SheetZeroDiv`, `DiscPlace`. Over `K` they are `K`-linearity facts: amendments B and C
   (`eps_algebraMap`, `resW_C`, `sigK_const`) or the realization's `σ`.
3. **Uniqueness of maps out of ℚ** (`RingHom.ext_rat`, `Subsingleton.elim`): `OrderBranch:53`,
   `RiemPlace:56`, `RedCard:106,112`, `Sister:77`, `DiscRoots:41`, `RedInt:40`, `PlaceWit:102,278`,
   `PlaceWitDisc:555`, `PlaceInv:51`. Each becomes the class-A hypothesis of D-4 or the
   `σ_p`-agreement the service gives (`σ_p ∘ (ℚ → K) = (ℚ → ℚ_p)`, which is `ext_rat` and stays true).

The build re-runs the grep on the ported files. **Stop trigger T8 (below)** fires on a use of kind 3
whose replacement is not a hypothesis stated here.

### D-6. Estimate (recalibrated) and stop triggers

K0-2b's measured port ratio is 10,322 library lines for about 9,700 ℚ lines (1.06), against its
calibrated estimate of 2,700–7,200. So the copy of G5 is priced from that measurement, not from §7's
factors:

**v2 (review L-3):** the copy ratio is 1.06–1.3: its lower bound is K0-2b's one measurement (v1's 1.0
was below it), and G5 carries more `ℚ`-specific `p`-adic reasoning (D-5's kind 1: 42 lines in (a))
than K0-2b's chain did. D.1 is re-priced for H-1's fix (the exact readings' realization: Hensel's
lemma for the simple root, Newton's iteration mod `p^{k+1}`, the valuation and residue reading;
`least` and `cofinite` for `NF P`), and the GCInt texts of D.7 add to the executable row.

| item | (a) soundness + E-S2 | (b) adds completeness |
|---|---|---|
| G5 port (copy; 1.06–1.3 × ℚ lines: 15,139 for (a), 9,322 more for (b)) | 16,050–19,680 | +9,880–12,120 |
| D.1: `NF P`'s service (`nfAt` and K0-R10), `degOnePrimeQ`'s `least`, K0-P1–K0-P4 | 1,400–3,000 | |
| D.2, GCInt/GCInt5/GCInt5b executable and D.7's texts, `RatPart`/`isRatK`, the `…_toK` conversions | 1,400–2,600 | |
| statement checks (Appendix D's pins), tests (D.2's, the `NF P` reference guards, K0AmendD), the interface check's new controls | 900–1,700 | +200–400 |
| **total** | **19,750–26,980** | **+10,080–12,520** |

v1's totals were 18,000–23,900 and +9,500–11,600. §7's provisional K0-3 (5,500–14,400 calibrated) priced the generic proofs without the copy. T6's
bound becomes 1.5 × the signed-off upper bound.

**Stop triggers.** T1–T7 (§8) apply unchanged, at each G5 porting step (a step: 15–20 modules, in
dependency order), with T1's watch list amended (D-7). New:
- **T8 (v2, review M-1).** The grep on a ported file finds a kind-3 use (D-5) whose replacement is not
  a hypothesis of D-4 or the service's `σ_p`-agreement; or **the corrected scan**
  (`~/scratch/adr57/k03/scan/Scan3.lean` at the build: component-aware module matching, `→+*`, `≃+*`,
  `→ₐ`, `≃ₐ` and `Algebra`-instance binders at any depth) **and the extended scan (v3,
  `scan/Scan5.lean`: maps in the bodies of Prop-valued definitions and the theorems that use them;
  at the sign-off `scan/Scan7.lean`, also Set-valued definitions and Prop inductives)**,
  run on the ported modules, find a statement with a map or `Algebra` binder, direct or hidden, that
  is not in D-4's tables.
- **T9.** A class-O statement turns out to need agreement on `K` (its port fails without it): the
  exemption was wrong.
- **T10.** `NF P`'s service needs a condition beyond D-2's (prime, congruence, denominators, a simple
  root), or `least` fails for it (T5's analogue for the service itself).

### D-7. T1: `Adr39M4` added; the data-driven watch list (trust base; for sign-off)

**Hand-picked (the lead's sign-off for K0-3, 2026-11-24):** T1's list gains
`Test/Adr39M4.lean` (280 s in K0-2a's gate, timed out at 300.2 s in K0-2b's first gate; budget now
600 s; 146.7 s in the passing gate `34fdb57`).

**Proposal: the data-driven list.** At each T1 step, every Test file whose time in the most recent
gate run exceeds 70% of its `run_tests.py` limit is watched too, beside the hand-picked ones. Two
parts:
1. **`ci_local.sh` writes the data into the record.** Today the record (`notes/ci-runs/<sha>.md`) has
   step times only; the per-file times are in the run directory (`run_tests.tsv`,
   `kernel_examples.tsv`), outside the repository and not kept. The record gains a **headroom
   table**: every Test file (`Test/`, `Test/Kernel/`) over 50% of its limit, with its time, limit
   and ratio, and every file that did not pass. 50% so the record shows what is approaching; T1 reads
   70%.
2. **T1's harness reads the most recent passed record of `main`** (`notes/ci-runs/`, newest by the
   record's `Started` line, status `passed`), takes the rows over 70%, and adds them to its list.
   A record without the table is an error (not an empty list). The limits are `run_tests.py`'s own
   tables (`TIMED`, `BUDGET`, `DEFAULT_SECS`), imported, so the list and the gate use one source.

Controls for the build (rule 9): a record without the table → error; a file at exactly 70% → not
watched, 70.1% → watched; a `TIMEOUT` row → always watched; a `Busy: yes` record → still read (a busy
gate's times are upper bounds), and named in T1's output.

**Built and merged** (`k0-prep`, merge `aab9ca4`, record `317044f5`; the lead's sign-off in D-10):
`scripts/ci_local/headroom.py`, `scripts/t1_watch.py`, `scripts/test_t1_watch.py`. Its first record
(`aab9ca4`) carries the table.

**v2, review M-3: the list also reads the newest gate run directories, failed gates included.** A
failed gate pushes nothing to `main`, so `main`'s records never contain a timeout, and the motivating
event (`Adr39M4`'s timeout in K0-2b's first gate `9fe69a0`) was invisible to the record-only reader.
`scripts/t1_watch.py` now also reads the three newest run directories in `~/scratch/ci-local/runs`
(by the stamp in the name; `--runs`, `--last`), **whatever their outcome**; their limits are this
checkout's `run_tests.py` (a run directory's checkout is removed after its gate). A gate stopped
mid-way leaves the phase logs unmerged, so `headroom.py` reads `run_tests.parallel.tsv` and
`run_tests.timed.tsv` when `run_tests.tsv` is absent and marks the table `partial` (a failed gate's
own record then shows its timeout). On this machine the reader now lists `9fe69a0`'s
`Test/Adr39M4.lean timeout 300.2` (from its parallel log only). Branch `k0-t1runs` (`b63d1453`):
`test_t1_watch.py` has 10 new cases (a failed gate's phase log read and its timeout watched; only
the three newest runs; a run without times skipped and named; `--last 1`; a missing runs directory;
a partial table), and the four CI self-tests pass. **It goes through its own gate** (trust base).

**v3, re-review M-2′ and L-3′ (branch `k0-t1fix`, `3c0fe823`; for the lead's confirmation, not
gated).** `k0-t1runs` made the reader accept a `partial` table from the newest **passed** record, so a
passed gate that lost `kernel_examples.tsv` was read silently, weakening D-7's control "per-file times
missing → error" (the re-review's probe: exit 2 on `main` before, exit 0 after). Now a passed record
must be `ok`; `partial` and `missing` are errors (exit 2); `partial` is read only from run directories
(a gate stopped mid-way). Controls added: a passed record with one table lost → exit 2, with and
without run directories. L-3′: each run directory's busy state is named (`busy_report.awk` on its
`out/host.tsv`; `unknown` without one), with controls; the docstring says "the N newest run directories
**that have per-file times**", and that run directories' ratios are against this checkout's limits
(a row that did not pass is watched by its status whatever its ratio). `b29651b5` on `k0-t1runs`
(the two caps) was batched there by the lead's decision (D-11), not by accident.

**Today's list,** computed by the proposal's script from `34fdb57`'s run
(`python3 ~/scratch/adr57/k03/t1/watch.py ~/scratch/wt-k03 ~/scratch/ci-local/runs/34fdb57f53a2-20261124T230506Z/out`):

| file | gate s | limit s | ratio |
|---|---|---|---|
| `Test/M2IChecks.lean` | 212.9 | 300 | 0.71 |

Next below 70%: `Test/Kernel/G5NonVacK.lean` 279.3 of 400 (0.698, already hand-picked),
`Test/RouteRunSlow.lean` 200.5 of 300 (0.67), `Test/Adr39M5b.lean` 180.6 (0.60). The hand-picked
list's GCInt run files are far below (`Adr45Checks` and the rest have 600–720 s limits).

### D-8. Pre-sign-off checklist (CLAUDE.md)

**Item 1 (rule 9c).**

| input | of | kind |
|---|---|---|
| `inp.C`, `inp.s`, `inp.D` (curve, support, cited `D`) | `checkK5K`, `checkTor5K`, `rischG5K` | problem data (G5-D6, unchanged) |
| `inp.B`, `inp.mc`, `inp.Bi`, `inp.mci` | same | witnesses (checked by `checkPrinK`'s `checkSuppK`) |
| `c.p` | `checkK5K` | witness: any `p` is checked (`atPrime`); soundness holds for every service prime |
| `c.m`, `c.ext`, `c.A`, `c.E`, `c.pc`, `c.gw`, `c.L`, `c.rep`; `t.*` | `checkK5K`, `checkTor5K` | witnesses (as `main`'s) |
| `S : IrrCertSystem K W` | checkers | interface (B-D1) |
| `D : DegOnePrimeSystem K` | `checkK5K`, `discRank5K`, the run | interface (K0-R2): `find`'s output is computed, not supplied; its meaning is `realizes` |
| `prod`, `b` | `rischG5K` | producer, bounds (untrusted; G5-S7's provenance) |

**Item 2 (degenerate settings).** (v2) An element of `NF P` with non-integral coordinates and an integral image (`(θ − 2)/5` at 5, review H-1) and its relatives at every service prime below 40: `nfAt` agrees with the `p`-adic reference (guarded). `p` not a service prime (`0, 6, 8`; `2` for `n = 2`): refused
(guarded). A service whose `res` is arbitrary off integrality (`R7'`, rule 9b): `pUnitK`, `pZeroK`
refuse `1/7` (guarded; D7's mutant needs it, since ℚ's `res` is `0` there). `NF P` with a double root
mod `p` only (`x² + 1` mod 2), and with a coefficient denominator divisible by `p` whose reduction has
simple roots (`x² + x/3 − 1` mod 3): refused (guarded). `n = 1` (`max n 1`): the service works (guarded:
every prime). Nonzero `E` at a ramified place (`e = 2`): `inDiscK` refuses (guarded). A non-integral
Taylor column with an integral `L·M ≡ I` (`L = [[7]]`, `M = [[1/7]]`): refused (guarded). `K = ℚ`:
every generic check equals `main`'s on ADR 0038 amendment H's certificates and refusals (guarded).
The class-A counterexamples are the degenerate inputs for D-4 (a twisted map).

**Item 3 (honest-input controls).** The accepted certificates at `ℚ` (`cK` at `p = 7`, `tH`) pass
`checkK5K`/`checkTor5K` and the run; `inDiscK`, `leftInvPK`, `baseOKK` accept their honest inputs
(guarded); the service accepts `5, 13, …` over `ℚ(i)`.

**Item 4 (no unstated signatures).** Every stage has a stated lemma (Appendix D.4, D.5, D.6); the
service's fields are its spec.

**Item 5 (path coverage).** `rischG5K`: out of scope → `inScope5K` (K0-G7); per `p`: not a service
prime → `stepG5K` none (K0-G7); a certificate → K0-G3/G4 (sound), K0-G5 (exclusive); none in range →
`noCertificate` (K0-G7), and (b) K0-G10 (total). End-to-end at `ℚ`: the run on `cK` answers
`nonTorsion/7/1` and on `tH` `torsion/11` (guarded); on `p = 6` with a `p = 6` certificate,
`noCertificate/10` (guarded). Over `ℚ(i)`, no end-to-end G5 run exists until `NF P`'s service and the
curve data over `ℚ(i)` are built: a stand-in-free path test over `ℚ(i)` is a build item (item 6).

**Item 6 (stand-ins).** None in the draft's tests. The build adds an end-to-end run over `ℚ(i)` (a
base-changed amendment H curve, its certificate re-produced over `Ki`).

**Item 7 (failure-site table).**

| failure site | excluded by |
|---|---|
| a non-torsion certificate over `K` is accepted though `m·D` is principal for some `N` | `kprime5K`, `checkK5_soundK` |
| a torsion certificate over `K` is accepted with `m·D` not principal | `checkTor5_soundK` |
| both certificates accepted on one `D` | `checkK5_checkTor5K` |
| the run answers wrongly or cites a certificate it did not check at its own `p` | `rischG5_soundK`, `rischG5_srcK` |
| a non-prime `p`, or a prime the service does not realize, is used for reduction | `rischG5_srcK`, `exists_degOnePrimeNF` (and the service's fields prime and realizes, which `DegOnePrimeSystem` states) |
| (v2) `NF P`'s readings disagree with `σ_p` (an integral element read as non-integral, a wrong residue) | `nfAt_realizes` |
| the prime search over `K` does not terminate or finds no good prime | `exists_good_prime5K`, `exists_degOnePrimeNF`, `exists_prime_gt_root_mod_one`, `exists_prime_gt_dvd_eval` |
| (b) an honest torsion over `K` has no certificate, or the run refuses | `checkTor5_completeK`, `rischG5_total_enumK` |
| a statement's map twists the constants (a conjugate place or point) | `ffHom_extK`, `hom_polyK`, `map_eval₂₂K`, `lift_eq_of_res_eqK`, `ringHom_ext_OCK`, `exists_checked_of_resMapK`, `hom_eq_evKK`, `overPl_of_homK` |
| TD-S route (a) finds no reduced representative over `K` | `exists_reducedK` |

`python3 scripts/check_failure_sites.py notes/decisions/0057-k0-generic-stack.md --section "D-8. Pre-sign-off"
--draft ~/scratch/adr57/k03/AppD.lean --root .` (from the worktree):

```
ok   row a non-torsion certificate over `K` is accepted though `m·D` is principal for some `N`: kprime5K, checkK5_soundK
ok   row a torsion certificate over `K` is accepted with `m·D` not principal: checkTor5_soundK
ok   row both certificates accepted on one `D`: checkK5_checkTor5K
ok   row the run answers wrongly or cites a certificate it did not check at its own `p`: rischG5_soundK, rischG5_srcK
ok   row a non-prime `p`, or a prime the service does not realize, is used for reduction: rischG5_srcK, exists_degOnePrimeNF, DegOnePrimeSystem
ok   row (v2) `NF P`'s readings disagree with `σ_p` (an integral element read as non-integral, a wrong residue): nfAt_realizes
ok   row the prime search over `K` does not terminate or finds no good prime: exists_good_prime5K, exists_degOnePrimeNF, exists_prime_gt_root_mod_one, exists_prime_gt_dvd_eval
ok   row (b) an honest torsion over `K` has no certificate, or the run refuses: checkTor5_completeK, rischG5_total_enumK
ok   row a statement's map twists the constants (a conjugate place or point): ffHom_extK, hom_polyK, map_eval₂₂K, lift_eq_of_res_eqK, ringHom_ext_OCK, exists_checked_of_resMapK, hom_eq_evKK, overPl_of_homK
ok   row TD-S route (a) finds no reduced representative over `K`: exists_reducedK
failure-site check passed (10 rows, draft /home/claude/scratch/adr57/k03/AppD.lean)
exit 0
```

**Item 8 (mutation table, shared harness).** `python3 scripts/mutate_common.py
~/scratch/adr57/k03/mutants.json --root . --strict-listings` (from the worktree), on the parts amendment
D changes (`main`'s text under the rewriting is ADR 0038's table's, and equals `main`'s at `ℚ` by
D.2's compatibility guards):

```
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (11.2 s, peak 5496 MB)
D1 atPrime: the service prime is not compared with p: 5 #guard failures, 0 other errors -> caught
D2 atPrime: off by one (find p, not find (p - 1)): 6 #guard failures, 0 other errors -> caught
D3 goodRed5K: p != 2 dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the service gives p % n = 1 % n (cong, n > 0) and superF needs a valid curve (2 <= n), so p = 2 would need 2 % n = 1: impossible for n >= 2)
D4 goodRed5K: p % n == 1 dropped: 0 #guard failures, 0 other errors -> survives (equivalent: the service's cong gives (find B n).p % n = 1 % n for n > 0, and 1 % n = 1 for n >= 2 (valid curves); kept for main's text (checkK5_toK))
D5 pZeroK: residue test dropped: 4 #guard failures, 0 other errors -> caught
D6 pUnitK: residue test dropped: 2 #guard failures, 0 other errors -> caught
D7 pUnitK: integrality dropped: 1 #guard failures, 0 other errors -> caught
D8 polyIntK: all -> any: 1 #guard failures, 0 other errors -> caught
D9 nilPK: monic dropped: 1 #guard failures, 0 other errors -> caught
D10 inDiscK: e == 1 dropped: 1 #guard failures, 0 other errors -> caught
D11 leftInvPK: M's integrality dropped: 1 #guard failures, 0 other errors -> caught
D12 baseOKK: y_A a unit -> integral: 1 #guard failures, 0 other errors -> caught
D13 stepG5K: c.p == p dropped: 1 #guard failures, 0 other errors -> caught
D14 isDegOnePrime: the root need not be simple: 3 #guard failures, 0 other errors -> caught
D15 isDegOnePrime: denominators dropped: 1 #guard failures, 0 other errors -> caught
D16 isDegOnePrime: the congruence dropped: 1 #guard failures, 0 other errors -> caught
D17 isDegOnePrime: primality dropped: 2 #guard failures, 0 other errors -> caught
D18 nfAt isInt: v1's coordinate reading (review H-1): 4 #guard failures, 0 other errors -> caught
D19 henselRoot: no lift (rho = r): 4 #guard failures, 0 other errors -> caught
D20 henselRoot: one Newton step only: 3 #guard failures, 0 other errors -> caught
D21 nfK: k = 0 always: 5 #guard failures, 0 other errors -> caught
D22 nfAt isInt: divisibility by p^(k+1): 4 #guard failures, 0 other errors -> caught
D23 nfAt res: the remainder, not the quotient: 4 #guard failures, 0 other errors -> caught
D24 nfCoeffsModM: P's coefficient denominators dropped (review L-1'): 1 #guard failures, 0 other errors -> caught
summary: 22 caught, 2 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive [], 0 listed memory [], 0 unlisted memory []
exit 0
```

D7 survived the first run: ℚ's `res` is `0` off integrality, so dropping `isInt` changed nothing at
`ℚ`. The service's spec does not constrain `res` there, so the guard now uses an adversarial service
`R7'` (rule 9b).

**Item 10 (non-vacuity).** A realization of `K` exists (`exists_realization`, A.11); service primes
exist (K0-P4, K0-P2); the build adds G5-S8/S9's analogues over `ℚ(i)` with item 6's end-to-end run.

### D-9. For the lead

1. Scope: (a) or (b) (D-1, decision 1).
2. How: copy now, debt 21's fix later for both chains (recommended), or debt 21's fix first (D-1,
   decision 2).
3. Class O's exemption from the rule's letter (D-4), or add the hypothesis.
4. `RatPart` (D-R7) for GCInt5 over `K`.
5. T1's data-driven list (D-7): `ci_local.sh`'s headroom table and the harness reading it (trust base).
6. The recalibrated estimate and T8–T10 (D-6).

Not done here, for the build: K0-P1–K0-P4's proofs; `degOnePrimeQ.least`, `degOnePrimeNF`'s fields;
every D.4 statement; `close_of_hom`'s counterexample; H6's `hspan` (the generic M1-S4).

**v2, for the lead:**
1. `val_sep` (GCInt, found by the corrected scan): coefficientwise like `val_coeff_zero`; a tenth
   class-O exemption, or the hypothesis.
2. `k0-t1runs` (M-3, `b63d1453`): trust base; it goes through its own gate when you want it merged.

### D-10. The lead's decisions on draft v1 (2026-11-24), verbatim

> Decisions on amendment D: (1) soundness + exists_reduced now,
> completeness texts signed off now and built when needed; (2) copy G5
> into a generic chain, and raise debt 21's priority: deduplicate both
> chains soon after K0-3; (3) exempt the nine orders-only lemmas
> explicitly, each listed with why it holds for every map; (4) RatPart
> approved; (5) the data-driven T1 list signed off, with ci_local.sh
> writing per-file times into the gate record; (6) T8–T10 in principle.
> Signed off now: put test_k0_compat.py's and test_k0_wrappers.py's
> lake env lean calls under the rule-18 memory cap (via proclimit or
> systemd-run), with a self-test, through the next gate. The review of
> amendment D is starting.

**(3) The class-O exemption, per lemma.** Each is universally quantified over a map out of the
residue field `K(θ)` (or `Kμ`) and holds for every ring map of fields (injective), because its
conclusion reads only orders, coefficients, or a root given with the map. A `K`-linearity hypothesis
would only weaken it.

| lemma | why it holds for every map |
|---|---|
| `mem_pow_iff_spec` | `lmap σ` maps coefficients by the injective `σ`, so it preserves `orderTop`; the statement is `IsPlaceValuation`'s for `ε` itself |
| `spec_eq_zero_of_not_mem` | the same: `orderTop ((lmap σ) (ε a)) = orderTop (ε a) = 0` for `a ∉ P` |
| `spec_ge_of_mem` | the same, for `z ∈ P^k` |
| `spec_nonneg` | the same, for `z ∈ OC` |
| `e_eq_one` | `σ` is injective, so `σ(ev y₀) ≠ 0` iff `ev y₀ ≠ 0`; the rest is about `w` alone |
| `val_coeff_zero` | `lmap ρ` acts coefficientwise for any ring map `ρ`; the equation is `ρ` applied to coefficient 0 |
| `val_coeff_k` | the same, coefficient `k` |
| `val_unif` | coefficient 0 is `ρ(0) = 0`; coefficient `k` is `l · ρ(c)` with `c ≠ 0`, nonzero since `ρ` is injective |
| `val_resgen` | its map is `AdjoinRoot.lift σ θ` with `θ` a root of `μ` under `σ`: the residue generator's coefficient 0 is the root of `μ`, which the lift sends to `θ`, for every `σ` |

T9 (D-6) stays: if a port needs the hypothesis after all, the exemption was wrong, and the build
stops.

**(5) and the memory caps: built on branch `k0-prep`, through its own gate** (commits `4dcd18c2`,
`4cb01a5d`): `test_k0_compat.py` and `test_k0_wrappers.py` run Lean through `proclimit.run_lean`;
`scripts/ci_local/headroom.py` writes the record's test-headroom table; `scripts/t1_watch.py`
reads it; `scripts/test_t1_watch.py` is their self-test. The memory caps' self-test is the
existing `scripts/test_lean_caps.py` (part 3 flagged both scripts; it now flags neither).

### D-11. The lead's decisions on draft v2 (2026-11-24), verbatim

> Decisions: (1) val_sep exempted as the tenth, with its reason
> recorded, if the re-review confirms it holds for every map; otherwise
> it takes the K-linearity hypothesis. (2) k0-t1runs signed off: gate
> it now. (3) Signed off: cap test_adr50_statements.py's and
> test_adr53_statements.py's Lean compiles (rule 18), and add
> test_lean_caps.py to the gate; batch both into k0-t1runs's gate.
> Merge main into adr57-k03 before amendment D's docs-only merge. The
> targeted re-review is starting.

> Option 1, with a safeguard: add test_lean_caps.py to ci_local.sh's
> host self-tests, symlinking the shared checkout's .lake/packages
> (path overridable by an env var) into the host clone only if its
> lake-manifest.json is byte-identical to the clone's; otherwise fetch
> as usual, and say which in the record. Self-test the manifest check
> (identical → symlink; differing → fetch). Then gate k0-t1runs.

**(1) `val_sep`, the reason to be confirmed by the re-review:** its map is `ρ : Kμ →+* Ck`, universally
quantified; the conclusion is that coefficient 0 of `lsub(lmap ρ (ε z))` is `0` (resp. nonzero) for
the separating element `z`. `lmap ρ` acts coefficientwise, so coefficient 0 is `ρ` of the constant
coefficient of `ε z`; `ρ(0) = 0` for every ring map, and `ρ(c) ≠ 0` for `c ≠ 0` because a ring map out
of a field is injective. So it holds for every map, as `val_coeff_zero` does. If the re-review
confirms this, it is the tenth class-O exemption; otherwise its restatement takes `K`-linearity.

**(1), confirmed (v3):** the re-review confirms `val_sep` holds for every map (its two conjuncts
reduce through `val_coeff_zero` to `ρ(c) = 0` for `c = 0` and `ρ(c) ≠ 0` for `c ≠ 0`, by `map_zero`
and the injectivity of a ring map out of a field; the separator comes from the fibre check,
independent of `ρ`). **`val_sep` is exempted as the tenth class-O lemma**, with that reason.

**(2), (3): built on `k0-t1runs`** (`b63d1453` M-3; `b29651b5` the two caps; `a3d3c1b3`
`test_lean_caps.py` as a host self-test with `scripts/ci_local/host_packages.sh`), through its gate.

### D-12. The lead's decisions on the re-review (2026-11-24), verbatim

> ADR 0057 amendment D re-review: copy ~/scratch/review-adr57d2/REPORT.md
> into notes/reviews/ with the provenance check. val_sep exempted as
> the tenth (reason recorded). v3: M-1′ extend the scan to the bodies
> of Prop-valued definitions and their uses (RatK, ConjK, ConjPt,
> EmbOver, Fam, EmbThrough, ThroughAt); add liftDiv_ratK to class A
> (over σ_p(K); counterexample from H12's data); correct D-4 on
> riemann_core (its k := σ_p(K) instantiation, v : Fin n → k[X]) and
> liftDiv_alg (takes hK, or concludes over σ_p(K)); D-3 says "eval₂ σ_p,
> never a K-algebra instance on 𝕂"; T8 names the extended scan. M-2′ in
> k0-t1runs: accept partial only from run directories; a passed record
> with partial or missing stays an error; add that control to
> test_t1_watch.py. L-1′ add agrees guards for x² + x/3 − 1 (7, 11, 41)
> and x³ − 2 (5, 11, 31), the precision guard at each prime, refRoot
> failing loudly rather than falling back, and the denominator mutant
> D24. L-2′ record in D-1 that the irrational exit's K text keeps
> ∉ range (algebraMap ℚ Ck). L-3′ read Busy in run directories; note
> the ratio-against-today's-limits caveat; fix the "N newest" wording.
> Gap 2: if the instance fails to refute, the restated text stands and
> the gap stays recorded. Push; stop for a short confirmation of the
> extended scan, liftDiv_ratK and M-2′.

## Build notes: K0-3 (in progress; branch `adr57-k03-build`)

**Step 1 (2026-11-25).** Modules in `~/scratch/adr57/k03/deps/g5_port_order.txt`'s order (the import
closure of (a)'s 91 modules: 105 modules, 18,560 lines, of which 14 are imported but not reached;
`G5.Pad`, `Rep`, `RepExt`, `PrinComplete` already have K0-2b's copies in `Risch.GC.K` and are imported,
the other unreached ones are pruned, their imports passed through). Port script
`~/scratch/adr57/k03/build/port5.py` (K0-2b's `port.py` for G5: namespace `Risch.G5.K`; names shared
with ℚ namespaces qualified as `Risch.GC.K.x`, since the parent namespace `Risch.G5`'s ℚ names shadow
opened ones).

- `Risch/G5/K/Defs.lean`: Appendix D.1–D.3 verbatim (namespace `Risch.GC.K`); `ServiceQ.lean`:
  `degOnePrimeQ` (K0-R3) with its proofs.
- Ported: `Run` (K0-G2 `checkK5_discRankK`, K0-G4 `checkTor5_soundK`, K0-G7 `rischG5_srcK`), `RedDefs`,
  `Internal` (`G5.Defs`' internal section), `RedBasic`, `Det`, `RouteBDefs`, `TaylorPrefix`, `ValPi`,
  `GoodPrime` (K0-G9 `exists_good_prime5K`, the bound from the service's `cofinite` and `least`
  instead of `main`'s denominator size), `IntBasis`, `Branch`, `OrderBranch`. Reused unchanged
  (generic or field-free): `RiemDefs`, `HoloCount`, `Sheets`, `EvQ`; of `NormWdiv` only the generic
  `sum_zip_fin` is reached.
- **Calibration (the lead: recorded as evidence):** 2,031 K lines for 2,127 ported ℚ lines, **ratio
  0.95** (0.74 counting the 628 lines reused unchanged), against D-6's 1.06–1.3. Below because
  generic lemmas are reused rather than copied, and scope (a)'s closure is per declaration, not per
  module.
- Proof-internal K definitions (no headline statement reads them): `RedDefs` `σK`, `toKKσ`,
  `redPolyσ`, `ptsRedσ`, `redDivσ`, `pContσ` (`padicValRat` read as `Padic.valuation ∘ σ₀`), `primBσ`,
  `redFnσ`, with D.5's `InRK`, `evKσ`, `OverPlσ` verbatim; `Internal` `qpPolyσ`, `sheetExpσ`,
  `shiftQpσ`, `baseWK`, `piHatK`; `RouteBDefs` `checkK5RestK`, `discRank5RestK`; `Run`'s `rfl`
  bridges `extSK_eq`, `extDK_eq`, `scaleM_eq` (D.2's `extSK`/`extDK` duplicate `Risch.GC.K.Pad`'s
  `extS`/`extD`; D.2 unchanged).
- Checks: `lake build Risch`; no `sorry`/`admit`/`native_decide` in `Risch/G5/K`; `check_imports.py`;
  `preflight.sh`; axioms of the 340 declarations of `Risch.G5.K.*` within the three (a planted
  `sorry` caught); Appendix D's texts of K0-G2, G4, G7, G9 pinned (`~/scratch/adr57/k03/pin1.lean`;
  two perturbed pins rejected); K0-G9's `superF` is written `Risch.GC.K.superF` (spelling only).
- Scans on `Risch.G5.K.*` (`Scan3`, `Scan7`): the class-O lemmas `mem_pow_iff_spec`,
  `spec_eq_zero_of_not_mem`, `spec_ge_of_mem`, `spec_nonneg` (ported without `K`-agreement; T9 not
  hit), `map_rhoW` (class B), `val_piHat(_of)` (class E), and the binders below.

**T8 at step 1: the lead's decision (2026-11-25), verbatim.**

> T8 decision: (a). Add class "σ (kind 1)" to D-4, listing these by
> name (RedBasic's seven, order_on_branch, isInt_zero_res_zero, the
> service's Realizes fields and generated lemmas). Admission test, for
> T8 to apply at each step: the statement is the ℚ text with
> algebraMap ℚ _ replaced by an explicit embedding argument; it holds
> for every embedding; it claims nothing about the embedding (no
> K-linearity, no relation between maps); if it needs the service's own
> embedding, it says so by a Realizes hypothesis. Any binder failing
> the test stops for my sign-off. Record step 1's ratio (0.95) as
> calibration evidence. Send the T1 table when the timings finish, then
> the trust-base items for sign-off before step 1's gate (or continue
> to step 2 if you'd rather gate after several steps; your call, as
> long as nothing merges without sign-off).

**D-4, class σ (kind 1)** (added at step 1; admission test above, as extended at step 2 and widened at step 3 below (an explicit ring-hom argument out of K in place of ℚ's canonical map, into any target; or a construction lemma), applied by T8 at every step; names as renamed at step 2, `818dd06f`; steps 1–4):

| module | statements |
|---|---|
| `RedBasic` | `degK_ptsRedσ`, `degK_redDivσ`, `redDivσ_add`, `redPolyσ_X`, `redPolyσ_map_int`, `not_overPlσ_off`, `overPlσ_card_inf` |
| `OrderBranch` | `order_on_branchσ` (also class E: `PlaceIs`) |
| `GoodPrime` | `isInt_zero_res_zeroσ` (the service's embedding, by `R.Realizes σ`) |
| `Defs` (D.1) | `DegOnePrime.Realizes.isInt_iff`, `.res_eq`, `DegOnePrimeSystem.realizes`, and the generated `DegOnePrimeSystem.mk.inj`, `.injEq`, `.sizeOf_spec`; `degOnePrimeQ`'s generated proof terms |
| `NilDisc` (step 2) | `norm_embσ`, `norm_le_one_of_pIntσ`, `norm_lt_one_of_pZeroσ`, `norm_eval₂_le_oneσ`, `norm_eval₂_lt_oneσ`, `norm_le_one_of_rootσ`, `eval₂_nredσ`, `eval₂_powModσ`, `norm_lt_one_of_nilPσ` |
| `DiscRoots` (step 2) | `norm_eq_one_of_pUnitσ`, `sθσ_ev`, `mem_rootsμσ`, `card_rootsμσ`, `alpha_injOnσ`; construction lemmas (ruling below): `sθσ_comp`, `embσ_eq`, `embσ_apply` (`embσ` was `σK`) |
| `DiscFactor` (step 2) | `alpha_mem_rootsσ`, `natDegree_mu_leσ`, `map_pi_eq_prodσ` |
| `SheetInt` (step 2) | `norm_rat_le_one_of_pIntσ`, `norm_coeff_map_leσ`, `norm_xA_le_oneσ`, `intPS_sheetExpσ` |
| `DivSheet` (step 2) | `div_on_sheet0_ofσ` |
| generated (step 2) | `sθσ.eq_1`, `sθσ.congr_simp`, `embσ.eq_1`, `shiftQpσ.eq_1`, and the `_proof_` terms |
| `Sister`, `OtherSheets`, `SheetZero`, `RedCoords`, `RedBridge` (step 3) | `exists_place_of_point_ofσ`, `sheet_vanish_ofσ`, `shift_coprimeσ`, `isProdRep_toKKσ`, `evKσ_prod`, `evKσ_add`, `evKσ_polyB`, `toKKσ_polyB`, `evKσ_eq_sumσ`, `ordK_bridge_finσ` (D.5's `OverPlσ` at `embσ σ₀`) |
| `DiscPlace`, `DiscUnique`, `SheetZero2` (step 3) | `disc_place_facts_ofσ`, `disc_place_unique_ofσ`, `sheet0_vanish_ofσ` (by `R.Realizes σ₀`) |
| `OCEquiv` (step 3; ruling below: coefficient map into any field) | `evPtσ` (definition), `evPtσ_yOC`, `evPtσ_algebraMap` (`τ : K →+* L` for ℚ's `aeval`) |
| `ShiftSmall`, `PolySmall`, `Gauss`, `S5Coords` (step 4) | `shift_smallσ`, `poly_smallσ`, `gauss_normσ`, `norm_coeff_C_mul_pow_leσ`; by `R.Realizes σ₀`: `coords_finalσ` |
| `S5Prep` (step 4) | `val_const_eq_oneσ` (`ρ : K →+* F`; K's port of class-G `val_rat_eq_one`); by `R.Realizes σ₀`: `pInt_of_normσ`, `pZero_of_normσ`, `norm_lt_one_of_pZero'σ` |
| `RedInfVal`, `RedDS2` (step 4) | `ordK_bridge_infσ`, the `evIdealσ` family, `overPl_of_eqσ`, `ordK_bridgeσ`, `ordK_transcσ`, `overPl_uniqueσ` |
| `RedOverPl`, `RedPrincipal` (step 4) | the four `overPl_*σ` of `RedOverPl`, `overPl_onCurveσ` |
| `RiemPlace`, `LiftDiv` (step 4) | `exists_overPlσ`, `liftDiv_overσ`, `liftDiv_onCurveσ`, `one_le_degK_ptsKσ`; generic in `σp : K →+* T`: `ptsK_apply_finσ`, `liftDiv_applyσ`, `liftDiv_addσ`, `liftDiv_zsmulσ`, `liftDiv_singleσ`, `liftDiv_not_overσ`, `exists_over_of_liftDivσ`, `ptsKσ_apply`, `liftDivK_applyσ` |

**The lead's ruling at step 2 (2026-11-25), verbatim.**

> Ruling: admit sθK_comp (and σK_eq, σK_apply) to class σ (kind 1).
> Extend the admission test: "…or an equation between maps both
> defined from the one embedding (a construction lemma), holding for
> every embedding". Add step 2's ~22 binders and these to D-4's class σ
> table. Before the gate, make names and binders consistent:
> declarations taking an explicit embedding argument end in σ; ported
> theorems without one end in K; S implicit wherever inferable,
> explicit only where it isn't (rename in one commit; rebuild; the
> statement pins and scans re-run). Run T1 interleaved after the
> limits gate finishes; prepare step 3 read-only meanwhile.

**The admission test, as extended:** the statement is the ℚ text with `algebraMap ℚ _` replaced by an
explicit embedding argument, **or an equation between maps both defined from the one embedding (a
construction lemma), holding for every embedding**; it holds for every embedding; it claims nothing
about the embedding (no K-linearity, no relation between maps); if it needs the service's own embedding,
it says so by a `Realizes` hypothesis.

**Step 2 (2026-11-25).** 9 modules ported (`NilDisc`, `DiscRoots`, `DiscFactor`, `SheetInt`, `DivSheet`,
`RedGood`, `XMults`, `BasePt`, `PsiReg`; `bb65a4fd`–`3ecabed0`), 9 reused unchanged (`RedNorm`,
`RedNormNe`, `RiemMap`, `RiemClass`, `RedFibre`, `PSInt`, `DistProd`, `RedDisc`'s `shiftK_ne_zero`,
`RootSep`: none of their 104 reached declarations mentions ℚ in its type; two planted ℚ lemmas flagged).
1,377 K lines for ~2,110 reached ℚ lines (0.65; T6 not hit). D.5's `lift_eq_of_res_eqK` (class A) and
`lift_ev2K` (class B) verbatim (shadowed names qualified, spelling only); `lift_eq_of_res_eqK`'s proof
uses its K-agreement hypothesis and nothing more. T7–T10 not hit. Scans: 68 binder theorems (31 at
step 1); the same 159 map-hiding definitions.

**Rename (`818dd06f`, the ruling's naming rule).** 100 renames (30 to σ, 70 to K; map
`~/scratch/adr57/k03/rename/rename_map.tsv`), 14 `S` binders made implicit; build, `preflight.sh`,
axiom audit (401; planted control caught), pins (`pin1`; `pin1neg` both rejected) and scans (identical
modulo the map) re-run. Exempt as Appendix D's signed-off texts, though the rule would change them:
K0-G2/G4's `checkK5_discRankK`, `checkTor5_soundK` (S explicit, inferable); D.1's `DegOnePrime.Realizes`
(explicit σ: `Realizesσ`), with `.isInt_iff`, `.res_eq`. Scope (b): D.7b's `rootsμK`, `mem_rootsμK` take
`σ : K →+* Ck`.

**Standing exemption (lead, 2026-11-25), verbatim.**

> Keep the signed-off names and binders as signed (DegOnePrime.Realizes
> and its fields, checkK5_discRankK, checkTor5_soundK's explicit S, and
> scope (b)'s rootsμK/mem_rootsμK): the naming rule applies to new
> code; signed-off texts keep the names they were signed under. Record
> this as the standing exemption in the build notes. Start step 3 once
> the T1 table is in, unless T1 fires.

So the naming rule (σ suffix for an explicit embedding argument, K otherwise; `S` implicit where
inferable) applies to new code only. Appendix D's signed-off texts, at every scope, keep the names and
binders they were signed under.

**Step 3 (2026-11-25).** 13 modules ported (`OCEquiv`, `Points`, `RedCoords`, `Unram`, `Sister`,
`OtherSheets`, `PsiVal`, `DiscPlace`, `DiscUnique`, `SheetZero`, `SheetZero2`, `InfBound`, `RedBridge`;
`4e3d1a67`–`bc2724d3`); reused unchanged: `RedMul`, `RedCompare`, `DistCombine`, `SheetSep`, `RedSpec`'s
`ordK_eq_zero_of_not_root`, `RedBridge`'s generic section (no ℚ in any of their 28 reached declarations'
types; the same scan flags the 52 ported ℚ declarations). ~1.15× the ported reached lines (0.87× with
the reused ones; T6 not hit). Class B `ys_pow_liftK`, `lift_res_eq_evPtK`, `ker_evPtK` instantiate
`evPtσ`'s coefficient map as `σ.comp (algebraMap K (Kμ w.μ))` (no hypothesis relating maps); class O
`e_eq_oneK` needs no K-agreement (T9 not hit). `RedBridge` replaces `minpoly ℚ ξ` (a K-algebra on 𝕂, D-3)
by a least-degree polynomial over K inside the proof (`Nat.find`; no new definition). Checks as at step 2
(5099 jobs; axiom audit 462; pins; scans 104 binder rows, all in σ, B, O or auto; 159 definitions).

**The lead's ruling at step 3 (2026-11-25), verbatim.**

> Ruling: admit evPtσ, evPtσ_yOC and evPtσ_algebraMap to class σ (kind
> 1), and widen the class's wording: "an explicit ring-hom argument out
> of K in place of ℚ's canonical map (into any target)", the other
> admission conditions unchanged. Record in the build notes the prep
> rule: reach is read only from closure_names.txt (scope (a)) and
> sources only from the build worktree, never the shared checkout. Send
> the T1 table when it finishes, then prepare step 4 from the correct
> reach list unless T1 fires.

**Class σ (kind 1), as widened:** an explicit ring-hom argument out of K in place of ℚ's canonical map
(into any target); the other admission conditions (above) unchanged.

**Prep rule (from step 4 on).** Reach is read only from `~/scratch/adr57/k03/deps/closure_names.txt`
(scope (a)'s roots, `Walk.lean`), and sources only from the build worktree (`~/scratch/wt-k03build`),
never the shared checkout. Why: step 3's prep note read `closure2_names.txt` (`Walk2.lean`, two more
roots, not scope (a)) and the shared checkout's stale sources, and so called six reached modules
unreached and two unreached theorems reached; the port followed the right list.

**T1 at step 3 (2026-11-25), interleaved: no trigger.** `main` then the branch (`bc2724d3`), file by
file; gate times from `925e743a` (the latest gate with per-file times); ratios 0.992–1.012; every run
exit 0; peaks within 0.3%. Projected (all well under 80%): `Adr38Tests` 98.4/240, `Adr39M4` 236.6/480,
`Adr38HGenus` 89.5, `Adr38HGenus6` 80.7, `Adr38HGenus6b` 76.4, `Adr38CTests` 82.9, `Adr38FTests` 87.7,
`Adr29Checks` 44.5 (of 240 each), `Adr45Checks` 345.3/576, `Adr43Checks` 281.9/504, `Adr35Checks`
248.9/480, `Adr32BChecks` 46.0/240, `G5NonVacK` 197.6/520, `G5NonVacTor` 77.6/240, `Route2SqSlow01`–`04`
204.2, 200.4, 191.5, 183.5 (of 336), `M2IChecks` 140.8/240 (`~/scratch/adr57/t1/k03-step3.tsv`).

**Step 4 (2026-11-25): K0-H12, H16, H17 proved against their signed texts, no hypothesis added.**
`Risch/G5/K/LiftDiv.lean` (`5d4a9840`): `ptsKσ`, `liftDivK`, K0-H11 `evK_algHomK`, K0-H12
`overPl_conj_iffK`, K0-H16 `liftDiv_ratKK`, K0-H17 `liftDiv_algK`, Appendix D's texts (only `superF`
qualified). Axioms of the three: `propext`, `Classical.choice`, `Quot.sound`. Pinned
(`~/scratch/adr57/k03/build4/pin4.lean`: the four texts restated and proved by the ported theorems,
`ptsKσ`/`liftDivK` bodies by `rfl`; `pin4neg.lean`: H17 over ⊥, H12 with ξ, η swapped, `liftDivK` with
`2 * m`, all three rejected).
- H12: on `A = σp(K)(ξ, η)` any `σp(K)`-algebra map `τ` out of `A` has `τ ∘ ρ = σp`, so both sides are
  `e = 0` for one `e ∈ A` under two injective maps (coefficients through `hom_eval₂`); nothing assumed of
  `σp`, `K`, `T`. H16: pointwise from H12 (`ptsKσ_apply`: an indicator when finite, `0` on both sides
  otherwise). H17: a support point lies over a finite place `v`; `Ideal.under_ne_bot_of_integral_mem`
  gives a nonzero `π ∈ K[x]` in `v`, so `π.eval₂ σp ξ = 0`; then `ηⁿ = f(ξ)`, `IsIntegral.of_pow`.
- `riemann_core` and `exists_clear_poles` at `k := σp(K)` (`build4/inst.lean`): `PerfectField` by
  instance; `exists_clear_poles`'s integrality from H17's first conjunct; `riemann_core`'s `RatK` is
  H16; its other hypotheses are about the curve, for its consumer (CompMath) at a later step.
- Ported (12 files, `fe75795c`–`ef1ae89e`): ShiftSmall, PolySmall, RedInfVal, RedDS2, S5Prep, RedOverPl,
  RedPrincipal, S5Psi, S5Coords, Gauss, LiftDiv, RiemPlace. Reused unchanged: RedInfDeg, RiemWeight,
  RiemCond, RiemAux, RiemCore, RiemTorsAux, RiemTors (and five lemmas of ported modules); reuse scan 52
  clean, 64 flagged, two planted ℚ lemmas flagged. Reached ℚ lines 2,447; K lines 1,610 (0.66×; about
  1.33× of the ported modules' reached lines; T6 not hit).
- `main`'s `IsAlgClosed.lift` over ℚ (`exists_overPl`) and `minpoly ℚ ξ`/`Transcendental ℚ ξ`
  (`overPl_unique`, `ordK_transc`) would need a K-algebra on 𝕂 (D-3): replaced by a primitive element
  `K[z]/(m)` lifted through `embσ σ₀`, and by "no nonzero `q ∈ K[x]` with `(toKKσ σ₀ q).eval ξ = 0`".
- Class σ (kind 1) additions: `shift_smallσ`, `poly_smallσ`, `gauss_normσ`, `norm_coeff_C_mul_pow_leσ`,
  `val_const_eq_oneσ` (K's port of class-G `val_rat_eq_one`, `ρ : K →+* F`), `ordK_bridge_infσ`,
  `evIdealσ` family, `overPl_of_eqσ`, `ordK_bridgeσ`, `ordK_transcσ`, `overPl_uniqueσ`, RedOverPl's four
  `overPl_*σ`, `overPl_onCurveσ`, `exists_overPlσ`, `liftDiv_overσ`, `liftDiv_onCurveσ`,
  `one_le_degK_ptsKσ`, `ptsK_apply_finσ`, `liftDiv_applyσ`, `liftDiv_addσ`, `liftDiv_zsmulσ`,
  `liftDiv_singleσ`, `liftDiv_not_overσ`, `exists_over_of_liftDivσ`, `ptsKσ_apply`, `liftDivK_applyσ`;
  by `R.Realizes σ₀`: `pInt_of_normσ`, `pZero_of_normσ`, `norm_lt_one_of_pZero'σ`, `coords_finalσ`.
  Class E: `ratPt_eqK`, `phi_val_le_one_ofK`. T7–T10 not hit.
- Checks: `lake build Risch` (5111 jobs); no `sorry`; `check_imports.py`; `preflight.sh`; axiom audit
  533 (planted control caught); pins; scans 153 binder rows (all classified), 159 definitions.

**T1 at step 4 (2026-11-25), interleaved: no trigger.** Branch `ef1ae89e`; gate times from `925e743a`;
ratios 0.977–1.025; every run exit 0; peaks within 0.3%. Projected: `Adr38Tests` 97.8/240, `Adr39M4`
233.3/480, `Adr38HGenus` 87.6, `6` 81.6, `6b` 77.0, `Adr38CTests` 82.6, `Adr38FTests` 87.9, `Adr29Checks`
44.3 (of 240), `Adr45Checks` 343.9/576, `Adr43Checks` 283.6/504, `Adr35Checks` 248.3/480, `Adr32BChecks`
45.7/240, `G5NonVacK` 197.4/520, `G5NonVacTor` 76.9/240, `Route2SqSlow01`–`04` 205.5, 204.9, 191.5,
182.6 (of 336), `M2IChecks` 140.4/240 (`~/scratch/adr57/t1/k03-step4.tsv`).

**Trust-base sign-off before the gate of steps 1–4 (lead, 2026-11-25), verbatim.**

> Signed off: items 1–7 (the statement pins and their control; the
> binder, hidden-map and reuse scans with their control; t1_interleave.sh
> and its self-test; D-4's class σ table; the CI registration and
> lemma-map row RISCH-0057-2). The class labels are confirmed. Before
> the gate, narrow Test/Adr57K03Binders.lean's and HiddenMaps.lean's
> imports to what the scans read, and re-time test_adr57k03_scans.py;
> if still over a couple of minutes, run its controls 4 at a time.
> Record the auto-generated-name gap in notes/known-debt.md. Then
> gate_merge.sh adr57-k03-build, and start step 5 on the branch while
> it runs.

The items: `Test/Adr57K03Statements.lean` with `scripts/test_adr57k03_statements.py` (2 positive, 12
negative controls); `Test/Adr57K03Binders.lean` (binder and reuse scans) and
`Test/Adr57K03HiddenMaps.lean` with `scripts/test_adr57k03_scans.py` (4 positive, 13 negative);
`scripts/t1_interleave.sh` with `scripts/test_t1_interleave.sh` (13 cases); the class σ table above;
`ci.yml`/`fullsuite.sh` registration; `notes/lemma-map.md` RISCH-0057-2. No separate axiom audit:
`check_axioms.sh` (`Test/Axioms.lean`) already audits every `Risch.*` declaration. Before the gate:
the two scan files import the 48 K0-3 modules (and, for the reuse scan, the 35 modules of the reused
declarations) instead of `Risch` (23.3 s and 34.6 s alone, from 25 s and 36 s: the time is the scan, not
the imports; the same 153 and 82 rows); the control runs 4 copies at a time (144 s, from about 9 min;
`ADR57K03_SCAN_JOBS`); the auto-name gap is known debt 25.

**First gate of steps 1–4: FAILED (record `0ac1c8de`; nothing pushed).** The host self-test
`scripts/test_lean_caps.py` flagged `scripts/t1_interleave.sh:21` (`LEAN="${T1_LEAN_CMD:-lake env lean}"`):
its test-only `T1_SCOPE=0` path ran `$LEAN` without the systemd memory cap, so with `T1_LEAN_CMD` unset it
would run the real `lake env lean` uncapped. (`preflight.sh` does not run the host self-tests; they were
not run before the gate.) An earlier attempt stopped at a merge conflict in `notes/known-debt.md`
(`main`'s entry 24): `main` merged in (`f5765394`), the auto-name gap renumbered 25.

**Step 5 (2026-11-25): the last of scope (a).** K0-G1 `kprime5K`, G3 `checkK5_soundK`, G5
`checkK5_checkTor5K`, G6 `rischG5_soundK` and E2 `exists_reducedK`, Appendix D's texts, proved with no
added hypothesis (axioms `propext`, `Classical.choice`, `Quot.sound`).
- E2 (`67e38955`): `main`'s construction over K; points over `PadicAlgCl 2` through `σ :=
  IsAlgClosed.lift` (the only use of `hK`; σ is proof-internal); `riemann_core` at `k := σ(K)` with
  `RatK` from K0-H16 and `exists_clear_poles` from K0-H17 only; separability from the Bézout pair mapped
  by σ; `exists_mem_LSpaceσ`'s `v : Fin n → k[X]` read back in K by the construction lemma
  `map_rangeRestrictField_symmσ`.
- G1 (`1857404c`): `main`'s Theorem K′ route at `D.atPrime c.p n` with the service's own embedding
  (`D.realizes`; helper `atPrime_realizesK`, proof-internal). G3 from `prin_sound_of` and G1; G5 from G3
  and G4; G6 from G7, G3, G4 (`8c4d09d1`).
- `a3179ffa`: the D-S2 bridge chain (steps 3–4: RedCoords, RedBridge, RedInfVal, RedDS2, RedOverPl,
  RedPrincipal, RiemPlace; ~25 declarations) generalized from `embσ σ₀` (`σ₀ : K →+* ℚ_[p]`) to any
  `σ : K →+* PadicAlgCl p` (E2's embedding does not pass through ℚ_p); names and class unchanged;
  `redPolyσ` reads `toKKσ (embσ σ₀)`, the same value; no signed-off or pinned text touched.
- 15 modules ported (`c54fc55c`–`8c4d09d1`); DiscKernel, DiscData and 13 lemmas reused. Reached ℚ lines
  2,161, K lines 2,304 (1.07×; T6 not hit). 32 new class σ (kind 1) binders, all passing;
  `sum_fin_eq_eval₂K` class G. T7–T10 not hit.
- Trust base (`1dbde707`): pins for G1, G3, G5, G6, E2 and six perturbations (2 positive, 18 negative);
  33 binder rows, 17 reused declarations, 12 hidden-map rows; RISCH-0057-2 updated.

**The lead's sign-off (2026-11-25), verbatim.**

> Signed off: the t1_interleave.sh fix; 1dbde707's trust-base changes
> (the five new pins and six perturbations; the binder and hidden-map
> rows; lemma-map row RISCH-0057-2 updated); a3179ffa's generalization
> of the bridge lemmas (stronger, still class σ). exists_mem_LSpaceσ as
> "G, σ" confirmed. disc5_hyp and res5: add them to the reuse list as a
> named exception to the "ends in 5" rule, with the reason recorded.
> Once step 5's T1 reports clean, gate steps 1–5 together
> (gate_merge.sh adr57-k03-build): all of scope (a).

- The fix: `scripts/t1_interleave.sh` runs `lake env lean` only on the capped line (`${T1_LEAN_CMD:-lake
  env lean}` under `systemd-run … MemoryMax`); `T1_SCOPE=0` without `T1_LEAN_CMD` exits 2. Self-test
  case added (mutation: the guard removed, 2 failures); `test_lean_caps.py` 0 failures.
- The exception: `ends5Exempt` in `Test/Adr57K03Binders.lean` lets `disc5_hyp` and `res5` mention exactly
  `Risch.G5.disc5` (ADR 0023's disc over ℚ_p, ℤ_p; no ℚ). Controls added: the exception removed (the rule
  bites them), and a ℚ lemma exempted for `disc5` (still flagged: the exception is per constant).
  Reuse scan: 216 reused declarations, none reads ℚ; scans' control 4 positive, 15 negative.

**T1 at step 5 (2026-11-25), interleaved: no trigger.** Branch `1dbde707`; gate times from `925e743a`;
ratios 0.990–1.018; every run exit 0; peaks within 0.4%. Projected: `Adr38Tests` 97.8/240, `Adr39M4`
233.3/480, `Adr38HGenus` 90.6, `6` 81.6, `6b` 77.7, `Adr38CTests` 82.5, `Adr38FTests` 88.8, `Adr29Checks`
44.3 (of 240), `Adr45Checks` 342.8/576, `Adr43Checks` 286.0/504, `Adr35Checks` 249.4/480, `Adr32BChecks`
45.7/240, `G5NonVacK` 199.7/520, `G5NonVacTor` 76.6/240, `Route2SqSlow01`–`04` 205.4, 201.8, 193.1,
181.2 (of 336), `M2IChecks` 141.0/240 (`~/scratch/adr57/t1/k03-step5.tsv`).

**Gate of steps 1–5: FAILED (record `eb7e694e`, 28 min, `Busy: no`; nothing pushed).** Only
`scripts/test_t1_interleave.sh`, registered as an in-container self-test: the container has no
`/usr/bin/time` (every stub run exited 127) and no `bc`. Every other step passed (build, axiom audit,
lemma map, the parallel `Test/` phase with the new pin and scan files, the kernel examples, the
statement controls).

**The lead's fix (2026-11-25), verbatim.**

> Signed off: move test_t1_interleave.sh to ci_local.sh's HOST_TESTS
> (with the reason in a comment), remove it from ci.yml's in-container
> self-tests (fullsuite.sh keeps it), and compute its timing with awk
> instead of bc. Run the four rule-12 self-tests, all host self-tests
> and test_run_steps.py, then re-gate steps 1–5.

Done: `HOST_TESTS` gains `scripts/test_t1_interleave.sh` (H6, comment with the reason); `ci.yml`'s
self-test list drops it; its timing uses `awk`. `scripts/test_ci_local.sh` follows the new host row
(the rule-12 self-test stubs each host test): a `$T1I_STUB` stub, cases `host-rows-h6` and
`host-h6-fails`, and `host-row-lost`'s expected message "5 rows, expected 6" (was "4 rows, expected 5";
the forgery is still an ERROR). Run: `test_ci_local.sh`, `test_docs_only.sh`, `test_gate_merge.sh`,
`test_preflight.sh` (all cases ok), `test_run_steps.py` (passed), `test_host_packages.sh`,
`test_lean_caps.py` (0 failures), `test_t1_interleave.sh` (all cases ok).

Signed off (lead, 2026-11-25): "the test_ci_local.sh change (the $T1I_STUB stub, the two new H6 cases,
and the host-row count in the lost-row case's message)."

**Re-gate of steps 1–5: FAILED (record `7968e45c`, 43 min, `Busy: yes`: mean 15.9 busy cores outside;
nothing pushed).** Only `Test/RouteRunSlow.lean`, at 300.2 s of its 300 s budget in the parallel phase;
every other step passed. Its import closure (`Risch.Route.NoFlip`, 270 modules) reaches no K0-3 file.
The lead (2026-11-26): rule 12's busy exception applies, re-gate on a quiet host keeping both records;
`RouteRunSlow`'s budget raised to 420 s (about 4× solo), gated alone first (`k0-rrslow-budget`, merge
`ee5a7806`, record `e1fe58d6`, `Busy: no`), then `main` merged in (`d56970c8`).

**T1 at step 2 (2026-11-25), interleaved: no trigger.** `main` (`~/scratch/wt-k03`) then the branch
(`818dd06f`), file by file (`t1i.sh`); gate times from the latest gate, `925e743a` (the limits merge;
`Busy: yes`), limits from `main`'s `run_tests.py` after it. Ratios 0.988–1.017 (step 1's order-effect
spread, 0.925–1.067, is gone); every run exit 0; peaks within 0.3%.

| file | gate / limit | main solo | step 2 (ratio) | projected | 80% line |
|---|---|---|---|---|---|
| `Adr38Tests` | 98.0 / 300 | 72.9 | 73.0 (1.001) | 98.1 | 240 ok |
| `Adr39M4` | 233.8 / 600 | 103.8 | 104.9 (1.011) | 236.3 | 480 ok |
| `Adr38HGenus` | 89.7 / 300 | 59.5 | 59.6 (1.001) | 89.8 | 240 ok |
| `Adr38HGenus6` | 81.2 / 300 | 56.5 | 57.0 (1.010) | 82.0 | 240 ok |
| `Adr38HGenus6b` | 76.6 / 300 | 56.7 | 57.4 (1.012) | 77.5 | 240 ok |
| `Adr38CTests` | 82.7 / 300 | 63.3 | 63.1 (0.997) | 82.4 | 240 ok |
| `Adr38FTests` | 88.0 / 300 | 63.2 | 63.1 (0.999) | 87.9 | 240 ok |
| `Adr29Checks` | 44.4 / 300 | 30.1 | 30.1 (1.001) | 44.4 | 240 ok |
| `Adr45Checks` | 344.0 / 720 | 180.1 | 179.1 (0.994) | 342.1 | 576 ok |
| `Adr43Checks` | 284.3 / 630 | 138.2 | 139.4 (1.009) | 286.8 | 504 ok |
| `Adr35Checks` | 249.3 / 600 | 112.4 | 111.9 (0.995) | 248.1 | 480 ok |
| `Adr32BChecks` | 45.6 / 300 | 31.9 | 31.5 (0.988) | 45.0 | 240 ok |
| `Kernel/G5NonVacK` | 198.9 / 650 | 170.3 | 169.3 (0.994) | 197.8 | 520 ok |
| `Kernel/G5NonVacTor` | 77.0 / 300 | 55.9 | 56.1 (1.004) | 77.3 | 240 ok |
| `Route2SqSlow01` | 203.6 / 420 | 106.4 | 107.7 (1.012) | 206.0 | 336 ok |
| `Route2SqSlow02` | 199.8 / 420 | 107.9 | 109.3 (1.013) | 202.5 | 336 ok |
| `Route2SqSlow03` | 189.7 / 420 | 106.9 | 108.7 (1.017) | 192.9 | 336 ok |
| `Route2SqSlow04` | 183.0 / 420 | 107.2 | 107.5 (1.002) | 183.4 | 336 ok |
| `M2IChecks` | 141.0 / 300 | 99.8 | 99.6 (0.999) | 140.8 | 240 ok |

**T1 at step 1 (2026-11-25): fired on `main`'s own headroom.** The hand list (§8, with `Adr39M4`)
and `t1_watch.py`'s data list (`G5NonVacK`, `Route2SqSlow01`–`04`, `M2IChecks`), each timed solo
under the lock, all of `main` (`~/scratch/wt-k03`) first, then all of step 1 (`45993b4c`). Projected =
latest gate time × (step 1 / `main`); every run exit 0; peaks within 1% of `main`'s.

| file | gate / limit | main solo | step 1 (ratio) | projected | 80% line |
|---|---|---|---|---|---|
| `Adr38Tests` | 173.7 / 300 | 72.5 | 69.3 (0.955) | 166.0 | 240 ok |
| `Adr38HGenus` | 166.7 / 300 | 59.3 | 57.1 (0.963) | 160.6 | 240 ok |
| `Adr38HGenus6` | 159.9 / 300 | 56.5 | 55.0 (0.972) | 155.5 | 240 ok |
| `Adr38HGenus6b` | 160.3 / 300 | 59.3 | 54.9 (0.925) | 148.3 | 240 ok |
| `Adr38CTests` | 163.6 / 300 | 64.4 | 60.5 (0.941) | 153.9 | 240 ok |
| `Adr38FTests` | 155.4 / 300 | 63.0 | 60.8 (0.964) | 149.8 | 240 ok |
| `Adr29Checks` | 77.8 / 300 | 29.8 | 28.8 (0.968) | 75.3 | 240 ok |
| `Adr45Checks` | 454.9 / 720 | 177.4 | 172.3 (0.972) | 442.1 | 576 ok |
| `Adr43Checks` | 345.8 / 630 | 137.8 | 132.1 (0.959) | 331.5 | 504 ok |
| `Adr35Checks` | 277.5 / 600 | 111.2 | 107.8 (0.970) | 269.1 | 480 ok |
| `Adr32BChecks` | 85.1 / 300 | 31.1 | 30.4 (0.977) | 83.2 | 240 ok |
| `Kernel/G5NonVacK` | 321.4 / 400 | 163.5 | 169.9 (1.039) | 334.0 | 320 **STOP** |
| `Kernel/G5NonVacTor` | 70.5 / 300 | 56.9 | 56.6 (0.995) | 70.2 | 240 ok |
| `Route2SqSlow01` | 218.1 / 300 | 103.0 | 107.2 (1.040) | 226.9 | 240 ok |
| `Route2SqSlow02` | 216.0 / 300 | 104.3 | 104.7 (1.003) | 216.7 | 240 ok |
| `Route2SqSlow03` | 215.7 / 300 | 103.6 | 107.8 (1.041) | 224.4 | 240 ok |
| `Route2SqSlow04` | 217.4 / 300 | 103.2 | 110.2 (1.067) | 232.0 | 240 ok |
| `M2IChecks` | 212.9 / 300 | 95.3 | 99.7 (1.046) | 222.6 | 240 ok |
| `Adr39M4` | – / 600 | 103.5 | 101.9 (0.985) | – | – |

Step 1 cannot reach `G5NonVacK`: its import `Risch.G5.Run` has an import closure of 329 modules with no
`Risch.G5.K.*` file, and `main`'s own gate already had it at 0.803 of 400 s. The ratios follow the run
order, not the imports: the first twelve files ran 2–7% faster on step 1, the last six 0–7% slower.

**The lead's T1 decision (2026-11-25), verbatim.**

> T1 decision: treat it as a main issue (step 1 cannot reach
> G5NonVacK by its import closure; main was already at 0.803). Signed
> off: in run_tests.py raise Test/Kernel/G5NonVacK.lean's limit to
> ~650 s (≈4× solo) and the four Route2SqSlow0{1–4} files' limits to
> ~420 s, with the sizing rule cited; gate that change on its own
> (small, main-only). Change T1's method: interleave the timings per
> file (main then branch, file by file) so load drift cancels; record
> the reason (this run's order effect). No re-time needed for this
> trigger. Then start step 2.

- The limits: branch `k0-t1limits` (`9ac4587d`; `G5NonVacK` 400 → 650 s in `TIMED`; `Route2SqSlow01`–`04`
  given `BUDGET` entries of 420 s, from the 300 s default), gated on its own.
- **T1's method from step 2 on: interleaved.** Each watched file is timed in the `main` worktree and then
  at once in the branch worktree, file by file (`~/scratch/adr57/t1i.sh MAINWT BRANCHWT LABEL`), so load
  drift over the run falls on both sides of each ratio. Why: at step 1, with all of `main` timed before
  all of the branch, the ratios followed the run order (above), and an order effect alone took
  `G5NonVacK` over its line.

**K0-3 closed at scope (a); three D-6 rows deferred to Milestone 2 by decision (lead, 2026-11-26).**
K0-3 merged at step 5 (merge `2f28b73c`, record `a62a03e1`). D-6 priced three rows inside scope (a)
that the build did not do: D.1's number-field service (`NF P`'s `nfAt`, `degOnePrimeNF`, K0-R8–R10,
K0-P4), D.6's Schur lemmas (K0-P1–P3), and D.2/D.7's GCInt over `K` (GI-D1–D5, `RatPart`/`isRatK`
instances, the `…_toK` conversions). The lead's decision (2026-11-26, with the M2 scoping): they are
**deferred to Milestone 2**, whose ADR schedules them (route (a) needs the service and Schur; GCInt over
`K` only if M2's residue-span design uses it). Their Appendix D texts stay signed off as they are.
Scope (b) (K0-G8, K0-G10 and the class-A lemmas they need) stays as D-1 left it: built when a
consumer needs it; M2's route (a) is expected to need part of it (M2's ADR fixes which, by a K-side
closure walk).

## Appendix D (amendment D, draft v3): the Lean texts (`~/scratch/adr57/k03/AppD.lean`)

Compiles on `main` `ae8ce7e9` (`lake env lean`, no errors; `sorry` warnings for the statements the
build proves). Its tests are `~/scratch/adr57/k03/AppDTests.lean` (49 `#guard`s, all pass when
appended), the counterexamples `~/scratch/adr57/k03/K0AmendD.lean` (no `sorry`).

```lean
import Risch

/-!
# ADR 0057 amendment D (K0-3), Appendix D, draft v1: the Lean texts

Draft namespace `Risch.K0D` (at the build: `Risch.GC.K` for the executable layer, `Risch.G5.K` for the
statements). Statements are `sorry` here unless proved in the draft; the build proves them.

* D.1 the degree-1-prime service (A.1's preview, restated), ℚ's instance (A.8's preview) and
  `NF P`'s (new);
* D.2 G5's executable layer over `K`, reducing through `DegOnePrime` only;
* D.3 G5's meaning over `K`;
* D.4 G5's statements over `K` (S1–S7, the completeness statements, `exists_reduced`);
* D.5 the hom lemmas restated (the extended checklist rule);
* D.6 the Schur lemmas (A.11's preview, restated).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.K0D

open CompPoly Risch.GC Risch.GC.K
open Risch.AlgC (IrrCertSystem FactorSystem)

/-! ## D.1 The degree-1-prime service -/

/-- **K0-R1 (A.1, restated unchanged). Reduction at a degree-1 prime, computable.** -/
structure DegOnePrime (K : Type) where
  p : ℕ
  isInt : K → Bool
  res : K → ZMod p

/-- **K0-R1 (A.1, restated unchanged).** Its meaning: an embedding `σ_p : K →+* ℚ_p`. -/
structure DegOnePrime.Realizes {K : Type} [Field K] (R : DegOnePrime K) [Fact R.p.Prime]
    (σ : K →+* ℚ_[R.p]) : Prop where
  isInt_iff : ∀ a, R.isInt a = true ↔ ‖σ a‖ ≤ 1
  res_eq : ∀ a (h : ‖σ a‖ ≤ 1), PadicInt.toZMod (⟨σ a, h⟩ : ℤ_[R.p]) = R.res a

/-- **K0-R2 (A.1, restated unchanged).** The service. -/
structure DegOnePrimeSystem (K : Type) [Field K] where
  find : ℕ → ℕ → DegOnePrime K
  prime : ∀ B n, (find B n).p.Prime
  gt : ∀ B n, B < (find B n).p
  cong : ∀ B n, 0 < n → (find B n).p % n = 1 % n
  realizes : ∀ B n, letI : Fact (find B n).p.Prime := ⟨prime B n⟩
    ∃ σ : K →+* ℚ_[(find B n).p], (find B n).Realizes σ
  cofinite : ∀ n (a : K), a ≠ 0 → ∃ B₀, ∀ B, B₀ ≤ B →
    (find B n).isInt a = true ∧ (find B n).res a ≠ 0
  /-- **New in amendment D (D-R4).** `find` returns the least service prime past `B`: G5's run
  tries `p = 1, 2, …` and keeps `p` only if `find (p − 1) n` is `p` (`atPrime`), so over `ℚ` it
  tries exactly the primes `≡ 1 (mod n)`, as `main`'s run does. -/
  least : ∀ B n p, B < p → p < (find B n).p → (find p n).p = (find B n).p

/-- **D-R5.** The service prime `p` itself, if `p` is one (`find (p − 1) n = p`), else `none`. -/
def DegOnePrimeSystem.atPrime {K : Type} [Field K] (D : DegOnePrimeSystem K) (p n : ℕ) :
    Option (DegOnePrime K) :=
  let R := D.find (p - 1) n
  if R.p == p then some R else none


/-- **K0-R3 (A.8's preview, restated; `least` added).** ℚ's service: the least prime `p > B` with
`p ≡ 1 (mod max n 1)`; `isInt` reads the denominator, `res` is `num · den⁻¹` mod `p`. -/
def ratRes (p : ℕ) (a : ℚ) : ZMod p := (a.num : ZMod p) * ((a.den : ZMod p))⁻¹

theorem exists_prime_gt_mod (B n : ℕ) : ∃ p, B < p ∧ p.Prime ∧ p % max n 1 = 1 % max n 1 := by
  obtain ⟨p, hp, hB, hm⟩ := Nat.exists_prime_gt_modEq_one (k := max n 1) B (by omega)
  exact ⟨p, hB, hp, hm⟩

def findPrime (B n : ℕ) : ℕ := Nat.find (exists_prime_gt_mod B n)

def degOnePrimeQ : DegOnePrimeSystem ℚ where
  find B n := ⟨findPrime B n, fun a => a.den % findPrime B n != 0, ratRes (findPrime B n)⟩
  prime B n := (Nat.find_spec (exists_prime_gt_mod B n)).2.1
  gt B n := (Nat.find_spec (exists_prime_gt_mod B n)).1
  cong B n hn := by
    have h : findPrime B n % max n 1 = 1 % max n 1 := (Nat.find_spec (exists_prime_gt_mod B n)).2.2
    have hm : max n 1 = n := by omega
    show findPrime B n % n = 1 % n
    rwa [hm] at h
  realizes B n := by
    sorry
  cofinite n a ha := by
    sorry
  least B n p hB hp := by
    sorry

/-- **D-R7 (new).** Rationality, computable, for GCInt5's residues over `K` (`main` clears
denominators with `.num`/`.den`, GI5-D2): `ofK a = some q` iff `a` is the rational `q`. `NF P`'s
implementation reads the power-basis coordinates (all but the first zero). -/
structure RatPart (K : Type) [Field K] where
  ofK : K → Option ℚ
  spec : ∀ a q, ofK a = some q ↔ a = (q : K)

/-- **GI5-D2's `isRat` over `K` (v2, review M-2).** A residue is rational iff it is constant mod `μ`
**and** `RatPart` reads that constant as a rational. So a residue in `K ∖ ℚ` (constant mod `μ`, not
rational) is GI5b's irrational case (`firstIrr` selects it), not a new refusal of GCInt5's run. At
`K = ℚ`, `ofK = some`, and this is `main`'s `isRat`. -/
def isRatK {K : Type} [Field K] [DecidableEq K] (Rp : RatPart K) (μ v : Poly K) : Bool :=
  (nred μ v).natDegree == 0 && (Rp.ofK ((nred μ v).coeff 0)).isSome


/-! ### `NF P`'s service (K0-R8, new)

A degree-1 prime of `NF P = ℚ[θ]/(P)` (`P` monic, its lower coefficients `P.lower`) is a prime `p`
with `p ∤` every denominator of `P.lower`, and a **simple** root `r` of `P` mod `p` (`P′(r) ≠ 0`), so
that Hensel lifts `r` to a root of `P` in `ℤ_p`: `σ_p(θ)` is that root. `isInt` reads the
coordinates' denominators, `res` evaluates the coordinates at `r`. -/

section NF

open Risch.NumField CompPoly.Extension

variable (P : ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- `P`'s coefficients mod `p` (the implicit leading `1` included). -/
def nfCoeffsMod (p : ℕ) : List (ZMod p) :=
  (List.finRange P.d).map (fun i => ratRes p (P.lower.get i)) ++ [1]

def evalMod (p : ℕ) (cs : List (ZMod p)) (r : ZMod p) : ZMod p :=
  cs.foldr (fun c acc => c + r * acc) 0

def derivMod (p : ℕ) (cs : List (ZMod p)) : List (ZMod p) :=
  (cs.drop 1).zipIdx.map fun (c, k) => ((k + 1 : ℕ) : ZMod p) * c

/-- A simple root of `P` mod `p`, the least one, if any. -/
def simpleRootMod (p : ℕ) : Option ℕ :=
  (List.range p).find? fun r =>
    evalMod p (nfCoeffsMod P p) r == 0 && evalMod p (derivMod p (nfCoeffsMod P p)) r != 0

/-- `p` is a service prime for `n`: prime, `≡ 1 (mod max n 1)`, prime to `P.lower`'s denominators,
with a simple root of `P` mod `p`. -/
def isDegOnePrime (n p : ℕ) : Bool :=
  decide p.Prime && p % max n 1 == 1 % max n 1 &&
  (List.finRange P.d).all (fun i => (P.lower.get i).den % p != 0) && (simpleRootMod P p).isSome

/-- `v_p(n)` (`0` for `n = 0`), by repeated division. -/
def vpNat (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if 1 < p ∧ n ≠ 0 ∧ n % p = 0 then 1 + vpNat p fuel (n / p) else 0

/-- A rational with `p ∤ den` read in `ZMod M` (`M` a power of `p`). -/
def ratModM (M : ℕ) (q : ℚ) : ZMod M := (q.num : ZMod M) * ((q.den : ZMod M))⁻¹

/-- `P`'s coefficients in `ZMod M` (the implicit leading `1` included). -/
def nfCoeffsModM (M : ℕ) : List (ZMod M) :=
  (List.finRange P.d).map (fun i => ratModM M (P.lower.get i)) ++ [1]

/-- **D-R9 (v2, review H-1).** Hensel's lift of the simple root `r` of `P` mod `p` to `ρ_k` mod
`M = p^(k+1)`: `k + 1` Newton steps `ρ ← ρ − P(ρ)·P′(ρ)⁻¹` in `ZMod M` (`P′(ρ)` is a unit mod `p`,
hence mod `M`). `σ_p(θ)` is the limit `ρ ∈ ℤ_p`, and `ρ ≡ ρ_k (mod p^(k+1))`. -/
def henselRoot (p k r : ℕ) : ZMod (p ^ (k + 1)) :=
  let cs := nfCoeffsModM P (p ^ (k + 1))
  (List.range (k + 1)).foldl (fun ρ _ => ρ - evalMod _ cs ρ * (evalMod _ (derivMod _ cs) ρ)⁻¹) (r : ZMod _)

/-- The `p`-part exponent of `a`'s coordinate denominators: `p^k·a` has `p`-integral coordinates. -/
def nfK (p : ℕ) (a : NF P) : ℕ :=
  (List.finRange P.d).foldl (fun m i => max m (vpNat p (a.coord i).den (a.coord i).den)) 0

/-- `p^k · σ_p(a)` mod `p^(k+1)`, with `k = nfK p a`: the scaled coordinates are `p`-integral. -/
def nfScaled (p r : ℕ) (a : NF P) : ZMod (p ^ (nfK P p a + 1)) :=
  let k := nfK P p a
  let ρ := henselRoot P p k r
  ((List.finRange P.d).map fun i => ratModM (p ^ (k + 1)) ((p : ℚ) ^ k * a.coord i) * ρ ^ (i : ℕ)).sum

/-- **K0-R8 (v2, review H-1 option (a)).** `NF P`'s reading at a service prime `p` with simple root
`r`: `σ_p(a) ∈ ℤ_p` iff `p^k ∣ p^k·σ_p(a)` (read mod `p^(k+1)`, which needs `ρ` mod `p^(k+1)`);
the residue is the quotient's, mod `p`. Exact, so A.1's `isInt_iff` and `res_eq` hold as signed off. -/
def nfAt (p : ℕ) : DegOnePrime (NF P) :=
  let r := (simpleRootMod P p).getD 0
  ⟨p, fun a => (nfScaled P p r a).val % p ^ nfK P p a == 0,
    fun a => (((nfScaled P p r a).val / p ^ nfK P p a : ℕ) : ZMod p)⟩

/-- **K0-R10 (v2, review H-1).** At a service prime, `nfAt` is realized: `σ_p(θ) = ρ` (Hensel's lift
of the simple root) satisfies A.1's `isInt_iff` and `res_eq` **as signed off**. -/
theorem nfAt_realizes (n p : ℕ) (hp : isDegOnePrime P n p = true) [hpr : Fact p.Prime] :
    letI : Fact (nfAt P p).p.Prime := hpr
    ∃ σ : NF P →+* ℚ_[(nfAt P p).p], (nfAt P p).Realizes σ := by
  sorry

/-- **K0-P4 (new).** Service primes exist past every bound (K0-P2 for `P` and `Φ_n`, past the
denominators of `P.lower` and the discriminant of `P`, where every root mod `p` is simple). -/
theorem exists_degOnePrimeNF (B n : ℕ) : ∃ p, B < p ∧ isDegOnePrime P n p = true := by
  sorry

/-- **K0-R8.** -/
def degOnePrimeNF : DegOnePrimeSystem (NF P) where
  find B n := nfAt P (Nat.find (exists_degOnePrimeNF P B n))
  prime B n := by sorry
  gt B n := (Nat.find_spec (exists_degOnePrimeNF P B n)).1
  cong B n hn := by sorry
  realizes B n := by sorry
  cofinite n a ha := by sorry
  least B n p hB hp := by sorry

end NF

/-! ## D.2 G5's executable layer over `K` (G5-D1–G5-D7 under the fixed rewriting, with every
`p`-adic reading through `DegOnePrime`) -/

section Exec

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- **G5-D1 (generic).** The genus formula is unchanged (`supGenus`); the scope. -/
def inScope5K (C : Curve K) : Bool :=
  match superF C with
  | some f => Nat.gcd C.n f.natDegree == 1 && 1 ≤ G5.supGenus C.n f.natDegree
  | none => false

/-- **G5-D2 (generic, D-R6).** `p`-adic readings through the service (`main`'s `pInt` …
`polyZero` read `.num`/`.den`). -/
def pIntK (R : DegOnePrime K) (a : K) : Bool := R.isInt a
def pZeroK (R : DegOnePrime K) (a : K) : Bool := R.isInt a && R.res a == 0
def pUnitK (R : DegOnePrime K) (a : K) : Bool := R.isInt a && R.res a != 0
def polyIntK (R : DegOnePrime K) (a : Poly K) : Bool :=
  (List.range (a.natDegree + 1)).all fun i => pIntK R (a.coeff i)
def polyZeroK (R : DegOnePrime K) (a : Poly K) : Bool :=
  (List.range (a.natDegree + 1)).all fun i => pZeroK R (a.coeff i)

/-- **G5-D3 (generic).** -/
structure GoodWK (K : Type) [Zero K] where
  s : Poly K
  t : Poly K

instance {K : Type} [Zero K] : Inhabited (GoodWK K) := ⟨⟨0, 0⟩⟩

/-- **G5-D3 (generic).** Eligibility at the service prime `R` (prime by the service; odd and
`≡ 1 (mod n)` checked as in `main`). -/
def goodRed5K (R : DegOnePrime K) (n : ℕ) (f : Poly K) (w : GoodWK K) : Bool :=
  R.p != 2 && R.p % n == 1 &&
  polyIntK R f && polyIntK R w.s && polyIntK R w.t && pUnitK R (f.coeff f.natDegree) &&
  w.s * f + w.t * CPolynomial.derivative f == 1

/-! G5-D4 over `K`: the Taylor matrix (`holoIdx` is unchanged). -/

def sgetK (a : List K) (k : ℕ) : K := a.getD k 0
def sMulK (N : ℕ) (a b : List K) : List K :=
  (List.range N).map fun k => ((List.range (k + 1)).map fun i => sgetK a i * sgetK b (k - i)).sum

def shiftCK (f : Poly K) (a : K) (N : ℕ) : List K :=
  (List.range N).map fun k =>
    ((List.range (f.natDegree + 1)).map fun i =>
      if k ≤ i then f.coeff i * (Nat.choose i k : K) * a ^ (i - k) else 0).sum

/-- `F^α` to `N` terms, `α ∈ ℚ` read in `K` (the exponents `−j/n` are rational). -/
def powSerK (α : K) (F : List K) (N : ℕ) : List K :=
  (List.range N).foldl (fun s k =>
    if k + 1 < N then
      s ++ [((List.range (k + 1)).map fun (i : ℕ) =>
        (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i)).sum / ((k : K) + 1)]
    else s) [1]

def taylorRowK (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) (ij : ℕ × ℕ) : List K :=
  let fA := f.eval xA
  let F := (shiftCK f xA N).map (· / fA)
  let xi := shiftCK (pXK ^ ij.1) xA N
  sMulK N xi ((powSerK (-(ij.2 : K) / n) F N).map (· * yA⁻¹ ^ ij.2))

def taylorMK (n : ℕ) (f : Poly K) (xA yA : K) (N : ℕ) : List (List K) :=
  (G5.holoIdx n f.natDegree).map (taylorRowK n f xA yA N)

def leftInvPK (R : DegOnePrime K) (L : List (List K)) (M : List (List K)) (N : ℕ) : Bool :=
  L.length == N && L.all (fun r => r.length == M.length && r.all (pIntK R)) &&
  M.all (fun r => r.all (pIntK R)) &&
  (List.range N).all fun a => (List.range N).all fun b =>
    pZeroK R ((((L.getD a []).zip M).map fun lr => lr.1 * sgetK lr.2 b).sum - if a = b then 1 else 0)

def detK : List (List K) → K
  | [] => 1
  | r :: rs => ((List.range r.length).map fun j =>
      (if j % 2 = 0 then (1 : K) else -1) * sgetK r j * detK (rs.map fun row => row.eraseIdx j)).sum
termination_by M => M.length

def nonWeier5K (n : ℕ) (f : Poly K) (xA yA : K) : Bool :=
  detK (taylorMK n f xA yA (G5.supGenus n f.natDegree)) != 0

/-! G5-D5 over `K`: the disc check. -/

def powModK (μ a : Poly K) : ℕ → Poly K
  | 0 => nred μ 1
  | k + 1 => nred μ (powModK μ a k * a)

def nilPK (R : DegOnePrime K) (μ a : Poly K) : Bool :=
  μ.coeff μ.natDegree == 1 && polyIntK R μ && polyIntK R (nred μ a) &&
  polyZeroK R (powModK μ (nred μ a) μ.natDegree)

def inDiscK (R : DegOnePrime K) (xA yA : K) (w : PlaceWK K W) : Bool :=
  w.e == 1 && nilPK R w.μ (w.α - pCK xA) && nilPK R w.μ (lget w.ys 0 - pCK yA)

def ratPtK (w : PlaceWK K W) : K × K :=
  let r := -(w.μ.coeff 0) / w.μ.coeff 1
  ((w.α).eval r, (lget w.ys 0).eval r)

/-! G5-D6 over `K`: inputs, certificates, checks. -/

/-- **G5-D6 (generic).** The torsion question over `K`. -/
structure TorInput5K (K : Type) [Zero K] (W : Type) where
  C : Curve K
  B : OrderBasis K
  mc : MaxCert K
  Bi : OrderBasis K
  mci : MaxCert K
  s : WSuppK K W
  D : Mults

/-- **G5-D6 (generic).** The non-torsion certificate. `p` is a witness, as in `main`: the check
reads the service at `p` (`atPrime`), so a `p` that is not a service prime is refused. -/
structure KCert5K (K : Type) [Zero K] (W : Type) where
  p : ℕ
  m : ℕ
  ext : List (FibreWK K W)
  A : ℕ × ℕ
  E : Mults
  pc : PCert K
  gw : GoodWK K
  L : List (List K)
  rep : SRepK K W

structure TCert5K (K : Type) [Zero K] (W : Type) where
  m : ℕ
  ext : List (FibreWK K W)
  pc : PCert K
  rep : SRepK K W

def extSK (s : WSuppK K W) (ext : List (FibreWK K W)) : WSuppK K W := ⟨s.fins ++ ext, s.inf⟩
def extDK (D : Mults) (ext : List (FibreWK K W)) : Mults :=
  ⟨D.fin ++ ext.map fun fw => fw.places.map fun _ => 0, D.inf⟩

def degEK (s : WSuppK K W) (E : Mults) : ℤ :=
  ((s.fins.zip E.fin).flatMap fun fm => (fm.1.places.zip fm.2).map fun wk =>
    wk.2 * (wk.1.μ.natDegree : ℤ)).sum

def discAllK (R : DegOnePrime K) (xA yA : K) (s : WSuppK K W) (E : Mults) : Bool :=
  E.fin.all (·.all (0 ≤ ·)) && E.inf.all (· == 0) &&
  (s.fins.zip E.fin).all fun fm => (fm.1.places.zip fm.2).all fun wk =>
    wk.2 == 0 || inDiscK R xA yA wk.1

def baseOKK (R : DegOnePrime K) (s : WSuppK K W) (A : ℕ × ℕ) : Bool :=
  A.1 < s.fins.length && A.2 < ((s.fins.getD A.1 default).places).length &&
  let w := (s.fins.getD A.1 default).places.getD A.2 default
  w.μ.natDegree == 1 && w.e == 1 && pIntK R (ratPtK w).1 && pUnitK R (ratPtK w).2

/-- **G5-D6 (generic). The non-torsion check.** `main`'s `checkK5` with `decide p.Prime` replaced
by the service at `p` (`atPrime`), and every `p`-adic reading through it. -/
def checkK5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    (c : KCert5K K W) : Bool :=
  match superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let xA := (ratPtK w).1
    let yA := (ratPtK w).2
    let d := degEK s' c.E
    checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
    1 ≤ c.m && Nat.gcd inp.C.n f.natDegree == 1 &&
    goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    checkMults s' c.E && discAllK R xA yA s' c.E &&
    1 ≤ d && G5.notDA c.E c.A &&
    checkPrinK S inp.C inp.B inp.mc inp.Bi inp.mci s' (G5.scaleM c.m (extDK inp.D c.ext))
      (G5.xMults c.E c.A d) c.pc &&
    leftInvPK R c.L (taylorMK inp.C.n f xA yA d.toNat) d.toNat

def checkTor5K (S : IrrCertSystem K W) (inp : TorInput5K K W) (c : TCert5K K W) : Bool :=
  let s' := extSK (repS inp.s c.rep) c.ext
  checkRepOldK S inp.C inp.B inp.Bi inp.s c.rep &&
  1 ≤ c.m &&
  checkPrinK S inp.C inp.B inp.mc inp.Bi inp.mci s' (G5.scaleM c.m (extDK inp.D c.ext))
    (G5.scaleM 0 (extDK inp.D c.ext)) c.pc

/-! G5-D7 over `K`: the run (provenance bodies, `main`'s text over the generic checks). -/

inductive G5ResultK (K : Type) [Zero K] (W : Type) where
  | nonTorsion (c : KCert5K K W)
  | torsion (c : TCert5K K W)
  | refused (r : G5.G5Refuse)

abbrev Prod5K (K : Type) [Zero K] (W : Type) := TorInput5K K W → ℕ → Option (KCert5K K W ⊕ TCert5K K W)

def stepG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (p : ℕ) : Option (G5ResultK K W) :=
  match prod inp p with
  | some (.inl c) => if c.p == p && checkK5K S D inp c then some (.nonTorsion c) else none
  | some (.inr t) => if checkTor5K S inp t then some (.torsion t) else none
  | none => none

def searchG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (b : G5.Bounds5) : Option (G5ResultK K W) :=
  ((List.range (b.maxP + 1)).filterMap (stepG5K S D prod inp)).head?

def rischG5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (prod : Prod5K K W)
    (inp : TorInput5K K W) (b : G5.Bounds5) : G5ResultK K W :=
  if !inScope5K inp.C then .refused .outOfScope
  else match searchG5K S D prod inp b with
    | some r => r
    | none => .refused (.noCertificate b)

/-- The disc and rank part of `checkK5K` (G5-S1's hypothesis), generic. -/
def discRank5K (S : IrrCertSystem K W) (D : DegOnePrimeSystem K) (inp : TorInput5K K W)
    (c : KCert5K K W) : Bool :=
  match superF inp.C, D.atPrime c.p inp.C.n with
  | none, _ => false
  | _, none => false
  | some f, some R =>
    let s' := extSK (repS inp.s c.rep) c.ext
    let w := (s'.fins.getD c.A.1 default).places.getD c.A.2 default
    let d := degEK s' c.E
    checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci s' &&
    Nat.gcd inp.C.n f.natDegree == 1 && goodRed5K R inp.C.n f c.gw && baseOKK R s' c.A &&
    checkMults s' c.E && discAllK R (ratPtK w).1 (ratPtK w).2 s' c.E && 1 ≤ d && G5.notDA c.E c.A &&
    leftInvPK R c.L (taylorMK inp.C.n f (ratPtK w).1 (ratPtK w).2 d.toNat) d.toNat

end Exec

/-! ## D.3 G5's meaning over `K` (G5-D8, generic) -/

section Meaning

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **GI5-D5 (generic).** G5's pessimistic answer to the torsion question on the cited `D`. -/
def PessTorsionK (C : Curve K) [Fact (Irreducible C.toPolyK)] (s : WSuppK K W) (D : Mults) : Prop :=
  ¬ ∃ k : ℕ, 1 ≤ k ∧ ∃ (E : Risch.GC.K.Divisor C) (a : FF C),
    ⇑E = (fun P => (k : ℤ) * Risch.GC.K.wdivFun C s D P) ∧ Risch.GC.K.PrincipalRel C E 0 a

/-- **G5-D8 (generic).** -/
def G5ResultK.Holds (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)] :
    G5ResultK K W → Prop
  | .nonTorsion _ => PessTorsionK inp.C inp.s inp.D
  | .torsion c => ∃ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P) ∧
        Risch.GC.K.PrincipalRel inp.C E 0 a
  | .refused _ => True

end Meaning

/-! ## D.4 G5's statements over `K`

`main`'s texts (ADR 0038 Appendix A as amended by C, F, G and H) under the fixed rewriting, with the
service `D` beside the certificate system `S`. No statement quantifies over a ring map: the
embedding `σ_p` is in the proofs only (`DegOnePrimeSystem.realizes`). -/

section Statements

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)
variable (inp : TorInput5K K W) [Fact (Irreducible inp.C.toPolyK)]

/-- **K0-G1 (G5-S1, Theorem K′, over `K`).** -/
theorem kprime5K (c : KCert5K K W) (h : discRank5K S D inp c = true) (N : ℕ) (hN : 1 ≤ N) :
    ¬ ∃ (Y : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑Y = (fun P => (N : ℤ) * Risch.GC.K.wdivFun inp.C (extSK (repS inp.s c.rep) c.ext)
        (G5.xMults c.E c.A (degEK (extSK (repS inp.s c.rep) c.ext) c.E)) P) ∧
        Risch.GC.K.PrincipalRel inp.C Y 0 a := by
  sorry

/-- **K0-G2 (G5-S2).** -/
theorem checkK5_discRankK (c : KCert5K K W) (h : checkK5K S D inp c = true) :
    discRank5K S D inp c = true := by
  sorry

/-- **K0-G3 (G5-S3).** -/
theorem checkK5_soundK (c : KCert5K K W) (h : checkK5K S D inp c = true) :
    PessTorsionK inp.C inp.s inp.D := by
  sorry

/-- **K0-G4 (G5-S4).** -/
theorem checkTor5_soundK (c : TCert5K K W) (h : checkTor5K S inp c = true) :
    ∃ (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C),
      ⇑E = (fun P => (c.m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P) ∧
        Risch.GC.K.PrincipalRel inp.C E 0 a := by
  sorry

/-- **K0-G5 (G5-S5).** -/
theorem checkK5_checkTor5K (c : KCert5K K W) (t : TCert5K K W) :
    ¬ (checkK5K S D inp c = true ∧ checkTor5K S inp t = true) := by
  sorry

/-- **K0-G6 (G5-S6).** -/
theorem rischG5_soundK (prod : Prod5K K W) (b : G5.Bounds5) :
    (rischG5K S D prod inp b).Holds inp := by
  sorry

/-- **K0-G7 (G5-S7).** `main`'s text; `c.p = p` with `p` a service prime by `checkK5K`. -/
theorem rischG5_srcK (prod : Prod5K K W) (b : G5.Bounds5) :
    (∀ c, rischG5K S D prod inp b = .nonTorsion c →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inl c) ∧ c.p = p ∧
        checkK5K S D inp c = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (∀ t, rischG5K S D prod inp b = .torsion t →
      inScope5K inp.C = true ∧ ∃ p ≤ b.maxP, prod inp p = some (.inr t) ∧
        checkTor5K S inp t = true ∧ ∀ q < p, stepG5K S D prod inp q = none) ∧
    (rischG5K S D prod inp b = .refused .outOfScope ↔ inScope5K inp.C = false) ∧
    (rischG5K S D prod inp b = .refused (.noCertificate b) ↔
      inScope5K inp.C = true ∧ ∀ p ≤ b.maxP, stepG5K S D prod inp p = none) := by
  sorry

/-- **K0-G8 (C4-S2, over `K`).** -/
theorem checkTor5_completeK
    (hs : checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (m : ℕ) (hm : 1 ≤ m)
    (E : Risch.GC.K.Divisor inp.C) (a : FF inp.C)
    (hE : ⇑E = fun P => (m : ℤ) * Risch.GC.K.wdivFun inp.C inp.s inp.D P)
    (ha : Risch.GC.K.PrincipalRel inp.C E 0 a) :
    ∃ t : TCert5K K W, t.m = m ∧ checkTor5K S inp t = true := by
  sorry

end Statements

section Completeness

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
variable (S : IrrCertSystem K W) (D : DegOnePrimeSystem K)

/-- **F-D2 (generic).** -/
def degWK (s : WSuppK K W) (Dm : Mults) : ℤ :=
  degEK s Dm + ((s.inf.places.zip Dm.inf).map fun wk => wk.2 * (wk.1.μ.natDegree : ℤ)).sum

/-- **C5-D1 (generic).** The enumerating producer. -/
def enumProdK (dec : ℕ → Option (KCert5K K W ⊕ TCert5K K W)) (N : ℕ) : Prod5K K W := fun inp p =>
  (List.range N).findSome? fun k =>
    match dec k with
    | some (.inl c) => if c.p == p && checkK5K S D inp c then some (.inl c) else none
    | some (.inr t) => if checkTor5K S inp t then some (.inr t) else none
    | none => none

/-- **K0-G9 (G5-S10, over `K`).** Good service primes where the rank check passes exist past
every bound. The prime is a service prime (`atPrime`). -/
theorem exists_good_prime5K (C : Curve K) (f : Poly K) (hf : superF C = some f)
    (hs : inScope5K C = true) (xA yA : K) (hA : yA ^ C.n = f.eval xA) (hy : yA ≠ 0)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hW : nonWeier5K C.n f xA yA = true) (B : ℕ) :
    ∃ p R, B < p ∧ D.atPrime p C.n = some R ∧ goodRed5K R C.n f gw = true ∧
      pIntK R xA = true ∧ pUnitK R yA = true ∧
      ∀ d, 1 ≤ d → d ≤ G5.supGenus C.n f.natDegree →
        ∃ L, leftInvPK R L (taylorMK C.n f xA yA d) d = true := by
  sorry

/-- **K0-G10 (G-S6 = C5-S1, over `K`).** The run answers, for an enumeration of all certificates
(`K` countable) and a non-Weierstrass `K`-point. -/
theorem rischG5_total_enumK (dec : ℕ → Option (KCert5K K W ⊕ TCert5K K W))
    (hdec : ∀ c, ∃ k, dec k = some c) (inp : TorInput5K K W)
    [Fact (Irreducible inp.C.toPolyK)] (f : Poly K) (hf : superF inp.C = some f)
    (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hscope : inScope5K inp.C = true)
    (hs : checkSuppK S inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true)
    (hdeg : degWK inp.s inp.D = 0)
    (xA yA : K) (hyA : yA ≠ 0) (hon : yA ^ inp.C.n = (CPolynomial.toPoly f).eval xA)
    (hW : nonWeier5K inp.C.n f xA yA = true) :
    ∃ (N : ℕ) (b : G5.Bounds5), ∀ r, rischG5K S D (enumProdK S D dec N) inp b ≠ .refused r := by
  sorry

/-- **K0-E2 (E-S2 over `K`; A.7's preview restated).** -/
theorem exists_reducedK (hK : Algebra.IsAlgebraic ℚ K) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (hf : superF C = some f)
    (s t : Poly K) (hgw : s * f + t * CPolynomial.derivative f = 1)
    (hgcd : Nat.gcd C.n f.natDegree = 1) (A : Risch.GC.K.Place C) (Dv : Risch.GC.K.Divisor C) :
    ∃ (E : Risch.GC.K.Divisor C) (r : ℤ) (a : FF C),
      Risch.GC.K.IsReducedAlong C A E ∧
        Risch.GC.K.PrincipalRel C Dv (E + r • Finsupp.single A 1) a := by
  sorry

end Completeness

/-! ## D.5 The hom lemmas, restated (the extended checklist rule)

Each lemma below quantifies over a ring map between `K`-algebras. Its ℚ text pins the map on
constants through `ℚ`'s uniqueness. Over `K` it states agreement on `K` explicitly (class A), or
reads the coefficient map from the quantified map itself (class B). The counterexamples over
`ℚ(i)` are in `K0AmendD.lean`. -/

section Homs

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

open Polynomial in
/-- **K0-H1 (GCInt `ffHom_ext`, class A).** Agreement on `K`, `x` and `y`. -/
theorem ffHom_extK {C : Curve K} {T : Type*} [Field T] {g h : FF C →+* T}
    (hK : ∀ a : K, g (algebraMap K (FF C) a) = h (algebraMap K (FF C) a))
    (hx : g (xF C) = h (xF C)) (hy : g (yF C) = h (yF C)) : g = h := by
  refine AdjoinRoot.ringHom_ext ?_ hy
  refine IsLocalization.ringHom_ext (nonZeroDivisors K[X]) (Polynomial.ringHom_ext (fun a => ?_) ?_)
  · have := hK a
    simpa only [RingHom.comp_apply, IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
      IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq,
      Polynomial.algebraMap_eq] using this
  · simp only [RingHom.comp_apply, RatFunc.algebraMap_X]
    exact hx

open Polynomial in
/-- **K0-H2 (G5 `hom_polyQ`, class A).** -/
theorem hom_polyK {R : Type*} [CommRing R] [Algebra K R] (g : K[X] →+* R)
    (hg : ∀ a : K, g (Polynomial.C a) = algebraMap K R a) (a : K[X]) :
    g a = Polynomial.aeval (g Polynomial.X) a := by
  have : g = (Polynomial.aeval (R := K) (g Polynomial.X)).toRingHom :=
    Polynomial.ringHom_ext (fun b => by simp [hg]) (by simp)
  exact RingHom.congr_fun this a

open Polynomial in
/-- **K0-H3 (GCInt `map_eval₂₂`, class A).** -/
theorem map_eval₂₂K {A B : Type*} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (g : A →+* B) (hg : ∀ a : K, g (algebraMap K A a) = algebraMap K B a)
    (P : K[X][X]) (a b : A) :
    g (P.eval₂ (Polynomial.eval₂RingHom (algebraMap K A) a) b) =
      P.eval₂ (Polynomial.eval₂RingHom (algebraMap K B) (g a)) (g b) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  refine Polynomial.ringHom_ext (fun q => ?_) ?_
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, hg]
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]

variable {S : IrrCertSystem K W}

/-- **K0-H4 (G5 `lift_eq_of_res_eq`, class A).** Two maps out of the residue field `K(θ)` that
agree on `K`, `α` and `y₀` are equal. -/
theorem lift_eq_of_res_eqK {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    {ε : FF C →+* LaurentSeries (Risch.GC.K.Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (f : Poly K) (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (hmax : BasisFacts C B mc)
    (pc : PlaceCheck (S := S) C B π w) (hys : 0 < w.ys.length) {L : Type*} [Field L] [CharZero L]
    (σ σ' : Risch.GC.K.Kμ w.μ →+* L)
    (hK : ∀ a : K, σ (algebraMap K (Risch.GC.K.Kμ w.μ) a) = σ' (algebraMap K (Risch.GC.K.Kμ w.μ) a))
    (hα : σ (Risch.GC.K.ev w.μ w.α) = σ' (Risch.GC.K.ev w.μ w.α))
    (hy : σ (Risch.GC.K.ev w.μ (lget w.ys 0)) = σ' (Risch.GC.K.ev w.μ (lget w.ys 0))) : σ = σ' := by
  sorry

/-- **K0-H5 (G5 `ringHom_ext_OC`, class A: the agreement is inside the `K[X]` hypothesis).** -/
theorem ringHom_ext_OCK (C : Curve K) [Fact (Irreducible C.toPolyK)] (f : Poly K)
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {R : Type*} [CommRing R] {g₁ g₂ : OC C →+* R}
    (h₁ : ∀ a : Polynomial K, g₁ (algebraMap (Polynomial K) (OC C) a) =
      g₂ (algebraMap (Polynomial K) (OC C) a))
    (h₂ : g₁ (yOC C) = g₂ (yOC C)) : g₁ = g₂ := by
  sorry

/-- **K0-H6 (G5 `exists_checked_of_resMap`, class A).** A surjection `φ : OC → K(θ)` that is
`K`-linear has a checked witness naming its kernel. -/
theorem exists_checked_of_resMapK {C : Curve K} [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts C B mc)
    (hspan : OrderBasis.span C B = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)))
    (π : Poly K) (cπ : W) (hπ : S.check π cπ = true) (hπm : π.leadingCoeff = 1)
    (μ : Poly K) (cμ : W) (hμ : S.check μ cμ = true) (hμm : μ.leadingCoeff = 1)
    (φ : OC C →+* Risch.GC.K.Kμ μ) (hφs : Function.Surjective φ)
    (hK : ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Risch.GC.K.Kμ μ) a)
    (hπ0 : φ (algebraMap (Polynomial K) (OC C) (CPolynomial.toPoly π)) = 0)
    (α y0 : Poly K) (hx : φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = Risch.GC.K.ev μ α)
    (hy : φ (yOC C) = Risch.GC.K.ev μ y0) (hy0 : Risch.GC.K.ev μ y0 ≠ 0) (N₀ : ℕ) :
    ∃ w : PlaceWK K W, checkPlaceK S C B π w = true ∧ PlaceIs C w (RingHom.ker φ) ∧ w.e = 1 ∧
      N₀ ≤ w.ys.length ∧ w.μ = μ ∧ w.α = α ∧ Risch.GC.K.ev μ (lget w.ys 0) = Risch.GC.K.ev μ y0 := by
  sorry

/-- **K0-H7 (G5 `lift_ev2`, class B: the coefficient map is read from `σ`).** -/
theorem lift_ev2K {w : PlaceWK K W} {L : Type*} [Field L] (σ : Risch.GC.K.Kμ w.μ →+* L) (a : Polynomial K) :
    σ (Risch.GC.K.ev2 w a) = a.eval₂ (σ.comp (algebraMap K (Risch.GC.K.Kμ w.μ))) (σ (Risch.GC.K.ev w.μ w.α)) := by
  rw [Risch.GC.K.ev2, Polynomial.hom_eval₂]

/-! The `𝕂`-points over a place, with the embedding `σ : K →+* 𝕂` explicit (G5's D-D2/D-D3 over
`K`; `main`'s `toKK` is `map (algebraMap ℚ 𝕂)`). -/

/-- `z = Σ bₖ(x) yᵏ` (G5 `InR`, generic). -/
def InRK (C : Curve K) (z : FF C) (b : Fin C.n → Polynomial K) : Prop :=
  z = ∑ k, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (b k)) *
    yF C ^ (k : ℕ)

/-- Coordinates exist on `OC` (G5 `exists_inR_OC`, over `K`; the build proves it). -/
theorem exists_inR_OCK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (a : OC C) : ∃ b : Fin C.n → Polynomial K, InRK C (a : FF C) b := by
  sorry

noncomputable def coOCK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (a : OC C) : Fin C.n → Polynomial K :=
  Classical.choose (exists_inR_OCK C hf gw hgw a)

/-- G5 `evK` over `K`: the value of `Σ bₖ yᵏ` at `(ξ, η)`, coefficients through `σ`. -/
noncomputable def evKσ {T : Type*} [Field T] (σ : K →+* T) {n : ℕ} (b : Fin n → Polynomial K)
    (ξ η : T) : T :=
  ∑ k : Fin n, (b k).eval₂ σ ξ * η ^ (k : ℕ)

/-- G5 `OverPl` (D-D3) over `K`, finite places: the points of `yⁿ = f` over `T` at which every
element of `v`'s prime vanishes, coefficients through `σ`. -/
def OverPlσ {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) : Risch.GC.K.Place C → G5.PtK T → Prop
  | .inl v, some (ξ, η) =>
      η ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ ∧
      ∀ (z : FF C) (b : Fin C.n → Polynomial K), InRK C z b → Risch.GC.K.Place.val C (.inl v) z < 1 →
        evKσ σ b ξ η = 0
  | .inl _, none => False
  | .inr _, some _ => False
  | .inr _, none => True

/-- **K0-H8 (G5 `hom_eq_evK`, class A).** `ψ` agrees with `σ` on `K` (the hypothesis is over
`K[X]`, through `σ`). -/
theorem hom_eq_evKK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (ψ : OC C →+* T) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ) (a : OC C) :
    ψ a = evKσ σ (coOCK C hf gw hgw a) ξ (ψ (yOC C)) := by
  sorry

/-- **K0-H9 (G5 `overPl_of_hom`, class A).** -/
theorem overPl_of_homK {T : Type*} [Field T] (σ : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C)) (ψ : OC C →+* T)
    (hker : RingHom.ker ψ = v.asIdeal) (ξ : T)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) = a.eval₂ σ ξ)
    (hon : ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ σ ξ) :
    OverPlσ σ C f (.inl v) (some (ξ, ψ (yOC C))) := by
  sorry

end Homs

/-! ### D.5 (v2): the binders the corrected scan found (review M-1) and the remaining texts (L-1) -/

section HomsV2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- **K0-H11 (G5 `evK_algHom`, class A).** `σ` is a map over `σ_p`: `τ ∘ algebraMap K A = σ_p`. -/
theorem evK_algHomK {T A : Type*} [Field T] [Field A] [Algebra K A] (σp : K →+* T) (τ : A →+* T)
    (hτ : τ.comp (algebraMap K A) = σp) {n : ℕ} (b : Fin n → Polynomial K) (x y : A) :
    evKσ σp b (τ x) (τ y) = τ (∑ k : Fin n, ((b k).map (algebraMap K A)).eval x * y ^ (k : ℕ)) := by
  rw [evKσ, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, Polynomial.eval_map, Polynomial.hom_eval₂, hτ]

/-- **K0-H12 (G5 `overPl_conj_iff`, class A).** `OverPl` is invariant under embeddings of
`σ_p(K)(ξ, η)` **over `σ_p(K)`** (`main`'s: `ℚ`-embeddings of `ℚ(ξ, η)`). -/
theorem overPl_conj_iffK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (f : Poly K) (v : Risch.GC.K.Place C) (ξ η : T)
    (σ' : IntermediateField.adjoin σp.fieldRange ({ξ, η} : Set T) →ₐ[σp.fieldRange] T) :
    OverPlσ σp C f v (some (σ' ⟨ξ, IntermediateField.subset_adjoin _ _ (by simp)⟩,
        σ' ⟨η, IntermediateField.subset_adjoin _ _ (by simp)⟩)) ↔
      OverPlσ σp C f v (some (ξ, η)) := by
  sorry

/-- **K0-H13 (G5 `exists_resField`, the existential form).** The promised map is `K`-linear
(review M-1: the rule covers maps quantified existentially; `exists_checked_of_resMapK` needs it). -/
theorem exists_resFieldK (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      ∃ φ : OC C →+* Kμ μ, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
        ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ μ) a := by
  sorry

/-- **K0-H14 (G5 `exists_kmu_equiv`, the existential form).** A finite extension of `K` is
`K[z]/(μ)` **as a `K`-algebra**. -/
theorem exists_kmu_equivK (κ : Type*) [Field κ] [Algebra K κ] [FiniteDimensional K κ] :
    ∃ μ : Poly K, (CPolynomial.toPoly μ).Monic ∧ Irreducible (CPolynomial.toPoly μ) ∧
      Nonempty (Kμ μ ≃ₐ[K] κ) := by
  sorry

/-- **K0-H15 (G5 `exists_resMap_pi`, the existential form; option (b); amended 2026-11-29: `hpn`).** At a
service prime `R` realized by `σ₀`, with `𝕂 = ℚ̄_p` and `σ = (ℚ_p → 𝕂) ∘ σ₀`. -/
theorem exists_resMap_piK {p : ℕ} [Fact p.Prime]
    (σ₀ : K →+* ℚ_[p]) (C : Curve K) [Fact (Irreducible C.toPolyK)] {f : Poly K}
    (hf : superF C = some f) (gw : GoodWK K) (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (hpn : ‖((C.n : ℕ) : PadicAlgCl p)‖ = 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (π : Poly K) (hπm : (CPolynomial.toPoly π).Monic) (hπ : Irreducible (CPolynomial.toPoly π))
    (hv : v.asIdeal.LiesOver (Ideal.span {CPolynomial.toPoly π})) :
    ∃ φ : OC C →+* Kμ π, Function.Surjective φ ∧ RingHom.ker φ = v.asIdeal ∧
      φ (algebraMap (Polynomial K) (OC C) Polynomial.X) = AdjoinRoot.root (CPolynomial.toPoly π) ∧
      ∀ a : K, φ (algebraMap (Polynomial K) (OC C) (Polynomial.C a)) = algebraMap K (Kμ π) a := by
  sorry

/-- **K0-H9′ (G5 `close_of_hom`, class A; option (b); review L-1).** At a service prime realized by
`σ₀`, `ψ` agrees with `σ = (ℚ_p → 𝕂) ∘ σ₀` on `K[X]`. -/
theorem close_of_homK {p : ℕ} [Fact p.Prime] (σ₀ : K →+* ℚ_[p]) (C : Curve K)
    [Fact (Irreducible C.toPolyK)] {f : Poly K} (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1)
    (hfi : ∀ i, ‖σ₀ (f.coeff i)‖ ≤ 1) (xA yA : K) (hx : ‖σ₀ xA‖ ≤ 1) (hy : ‖σ₀ yA‖ = 1)
    (v : IsDedekindDomain.HeightOneSpectrum (OC C))
    (hV : ∀ P, OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) P →
      G5.redPt P = some (Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ xA)),
        Risch.JacK.rd (algebraMap ℚ_[p] (PadicAlgCl p) (σ₀ yA))))
    (ψ : OC C →+* PadicAlgCl p) (hker : RingHom.ker ψ = v.asIdeal) (ξ : PadicAlgCl p)
    (hξ : ∀ a : Polynomial K, ψ (algebraMap (Polynomial K) (OC C) a) =
      a.eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ) :
    ‖ξ‖ ≤ 1 ∧ ‖ξ - algebraMap ℚ_[p] _ (σ₀ xA)‖ < 1 ∧ ‖ψ (yOC C) - algebraMap ℚ_[p] _ (σ₀ yA)‖ < 1 ∧
      ‖ψ (yOC C)‖ = 1 ∧
      ψ (yOC C) ^ C.n = (CPolynomial.toPoly f).eval₂ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) ξ ∧
      OverPlσ ((algebraMap ℚ_[p] (PadicAlgCl p)).comp σ₀) C f (.inl v) (some (ξ, ψ (yOC C))) := by
  sorry

/-! #### v3 (review M-1′): maps hidden in Prop-valued definitions -/

open Classical in
/-- G5's `ptsK` over `K`: the points over `v`, with `OverPlσ`. -/
noncomputable def ptsKσ {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (v : Risch.GC.K.Place C) : Option (T × T) →₀ ℤ :=
  if h : {P | OverPlσ σp C f v P}.Finite then ∑ P ∈ h.toFinset, Finsupp.single P 1 else 0

/-- G5's `liftDiv` over `K`: the pullback of a divisor to the points over `T`. -/
noncomputable def liftDivK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (f : Poly K) (D : Risch.GC.K.Divisor C) : Option (T × T) →₀ ℤ :=
  D.sum fun v m => m • ptsKσ σp C f v

/-- **K0-H16 (G5 `liftDiv_ratK`, class A; v3).** The pullback is defined over `σ_p(K)` (`main`'s:
over `ℚ`; false over `K`, `unamended_liftDiv_ratK_false`). `RatK` is G5's, generic in `k`. -/
theorem liftDiv_ratKK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) :
    G5.RatK σp.fieldRange (liftDivK σp C f D) := by
  sorry

/-- **K0-H17 (G5 `liftDiv_alg`; v3, review M-1′).** The points in the pullback's support are
integral over `σ_p(K)` (`main`'s: over `ℚ`, which over `K` needs `K` algebraic over `ℚ`). This is what
`exists_clear_poles` needs at `k := σ_p(K)`, `riemann_core`'s instantiation over `K`. -/
theorem liftDiv_algK {T : Type*} [Field T] (σp : K →+* T) (C : Curve K) [Fact (Irreducible C.toPolyK)]
    {f : Poly K} (hf : superF C = some f) (gw : GoodWK K)
    (hgw : gw.s * f + gw.t * CPolynomial.derivative f = 1) (D : Risch.GC.K.Divisor C) (ξ η : T)
    (h : liftDivK σp C f D (some (ξ, η)) ≠ 0) :
    IsIntegral σp.fieldRange ξ ∧ IsIntegral σp.fieldRange η := by
  sorry

end HomsV2

/-! ### `checkK5_toK` (review L-1): ℚ's G5 checks are the generic ones at `irrQZ`, `degOnePrimeQ` -/

section ToK

abbrev WQ := Risch.GC.IrrCert × Option Risch.NumField.ZCert

def TorInput5.toK (i : G5.TorInput5) : TorInput5K ℚ WQ := ⟨i.C, i.B, i.mc, i.Bi, i.mci, WSupp.toK i.s, i.D⟩
def KCert5.toK (c : G5.KCert5) : KCert5K ℚ WQ :=
  ⟨c.p, c.m, c.ext.map FibreW.toK, c.A, c.E, c.pc, ⟨c.gw.s, c.gw.t⟩, c.L, SRep.toK c.rep⟩
def TCert5.toK (t : G5.TCert5) : TCert5K ℚ WQ := ⟨t.m, t.ext.map FibreW.toK, t.pc, SRep.toK t.rep⟩

/-- **K0-Q5 (v2).** For every `p` (prime or not): `atPrime` is `some` iff `p` is prime and
`≡ 1 (mod n)`, and the readings through `ratRes` are `main`'s when `p ∤ den`. -/
theorem checkK5_toK (inp : G5.TorInput5) (c : G5.KCert5) :
    G5.checkK5 inp c = checkK5K irrQZ degOnePrimeQ (TorInput5.toK inp) (KCert5.toK c) := by
  sorry

theorem checkTor5_toK (inp : G5.TorInput5) (t : G5.TCert5) :
    G5.checkTor5 inp t = checkTor5K irrQZ (TorInput5.toK inp) (TCert5.toK t) := by
  sorry

end ToK

/-! ## D.6 The Schur lemmas (A.11's K0-P1–K0-P3, restated unchanged; K0-P4 is in D.1) -/

theorem exists_prime_gt_dvd_eval (F : Polynomial ℤ) (hF : 0 < F.natDegree) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ ∃ m : ℤ, (p : ℤ) ∣ F.eval m := by
  sorry

theorem exists_prime_gt_root_mod_one (P : Polynomial ℤ) (hP : 0 < P.natDegree) (n : ℕ)
    (hn : 0 < n) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧
      ∃ r : ZMod p, (P.map (Int.castRingHom (ZMod p))).IsRoot r := by
  sorry

theorem exists_prime_gt_pow_root (n : ℕ) (hn : 0 < n) (a : ℚ) (ha : a ≠ 0) (B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ p % n = 1 % n ∧ ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ a.num ∧ ¬ p ∣ a.den ∧
      ∃ y : ZMod p, y ^ n * (a.den : ZMod p) = (a.num : ZMod p) := by
  sorry

/-! ## D.7 GCInt over `K` (review L-1): GI-D1–D5 under the fixed rewriting, the realization with
`σ`, and the texts of H10's lemmas and class P's restatements. Under decision 1 GCInt's statements
stay over `ℚ`; these texts are for when they are ported. -/

namespace GI

open Polynomial Risch.GC.K
open scoped Differential

universe u

variable {K : Type} [Field K] [DecidableEq K] {W : Type} [Inhabited W]

/-- G1's specialization `f(a, Y)` over `K` (`main`'s `Curve.spec` under the rewriting): the curve's
irreducibility over `K(x)` is certified by `S` on it (GI-D2's `checkIrr` reads `checkIrrQ`). -/
def specK (C : Curve K) (a : K) : Poly K :=
  pXK ^ C.n + ((List.range C.n).map fun i => pCK ((C.low.getD i 0).eval a) * pXK ^ i).sum

/-! ## GI-D1: the GI1 checkers (the spike's, verbatim) -/

/-- `∂/∂x`, coefficientwise, of a polynomial in `y` (a list of `y`-coefficients). -/
def ldx (u : List (Poly K)) : List (Poly K) := u.map CPolynomial.derivative

/-- `∂/∂y` of a polynomial in `y`. -/
def ldy (u : List (Poly K)) : List (Poly K) :=
  (List.range (u.length - 1)).map fun i => pCK ((i + 1 : ℕ) : K) * lget u (i + 1)

/-- `f = yⁿ + Σ lowᵢ yⁱ` as a list. -/
def fL (C : Curve K) : List (Poly K) := C.low ++ [1]

/-- `Σ_{k<n} g k` for lists. -/
def lsum (n : ℕ) (g : ℕ → List (Poly K)) : List (Poly K) :=
  (List.range n).foldl (fun acc k => ladd acc (g k)) []

/-- **The derivative-matrix witness**: `E · bᵢ′ = Σₖ Mᵢₖ · bₖ`. Curve K-level, produced once. -/
structure DerivW (K : Type) [Field K] [DecidableEq K] where
  E : (Poly K)
  M : Mat K

/-- **GI-D1. The derivative-matrix check.** With `bᵢ = Nᵢ(y)/dᵢ` and `y′ = −f_x/f_y`,
`f_y dᵢ² bᵢ′ = f_y (∂ₓNᵢ dᵢ − Nᵢ dᵢ′) − dᵢ ∂_yNᵢ f_x`; both sides of `E bᵢ′ = Σ Mᵢₖ bₖ` are
multiplied by `f_y dᵢ² Π_k d_k` and compared mod `f`. -/
def checkDeriv (C : Curve K) (B : OrderBasis K) (w : DerivW K) : Bool :=
  let n := C.n
  let num (j : ℕ) : List (Poly K) := B.num.getD j []
  let dall := denExcept B n n
  let fx := ldx (fL C)
  let fy := ldy (fL C)
  C.Valid && B.num.length == n && B.den.length == n && w.E != 0 &&
  (List.range n).all (fun j => lget B.den j != 0 && (num j).length ≤ n) &&
  (List.range n).all fun i =>
    let N := num i
    let d := lget B.den i
    leqN n
      (yreduce n C.low (lscale (w.E * dall)
        (ladd (lmul fy (ladd (lscale d (ldx N)) (lscale (-(CPolynomial.derivative d)) N)))
          (lscale (-d) (lmul (ldy N) fx)))))
      (yreduce n C.low (lscale (d * d)
        (lmul fy (lsum n fun k => lscale (mget w.M i k * denExcept B n k) (num k)))))

/-- An element `Σⱼ cⱼ bⱼ / d`, by coordinates over a common denominator. -/
structure BElt (K : Type) [Field K] [DecidableEq K] where
  c : List (Poly K)
  d : (Poly K)

/-- **The Hermite witness**: the rational part `h`, the remainder `r`, and `s·r.d + t·r.d′ = 1`. -/
structure HermW (K : Type) [Field K] [DecidableEq K] where
  h : BElt K
  r : BElt K
  s : (Poly K)
  t : (Poly K)

/-- Coordinate `k` of `h′`, over the denominator `h.d² · E` (with `E bⱼ′ = Σ Mⱼₖ bₖ`):
`E (Hₖ′ h.d − Hₖ h.d′) + h.d Σⱼ Hⱼ Mⱼₖ`. -/
def dcoord (n : ℕ) (w : DerivW K) (h : BElt K) (k : ℕ) : (Poly K) :=
  w.E * (CPolynomial.derivative (lget h.c k) * h.d - lget h.c k * CPolynomial.derivative h.d) +
    h.d * ((List.range n).map fun j => lget h.c j * mget w.M j k).sum

/-- **GI-D1. The Hermite check**: `g = h′ + r`, coordinate by coordinate (cross-multiplied), and
`r.d` squarefree by a Bézout pair. -/
def checkHerm (C : Curve K) (B : OrderBasis K) (w : DerivW K) (g : BElt K) (hw : HermW K) : Bool :=
  let n := C.n
  let H := hw.h
  let R := hw.r
  checkDeriv C B w && g.d != 0 && H.d != 0 && R.d != 0 &&
  hw.s * R.d + hw.t * CPolynomial.derivative R.d == 1 &&
  (List.range n).all fun k =>
    lget g.c k * (H.d * H.d * w.E * R.d) ==
      g.d * R.d * dcoord n w H k + lget R.c k * (g.d * H.d * H.d * w.E)

/-- `uᵏ` by coordinates. -/
def cpow (c : MaxCert K) (n : ℕ) (u : List (Poly K)) (k : ℕ) : List (Poly K) :=
  (List.range k).foldl (fun acc _ => cmul c n acc u) c.one

/-- **GI-D1. The nilpotency check:** `Gᵏ = D₁ · Q` coordinatewise (`r = G/D₁`). -/
def checkNil (C : Curve K) (c : MaxCert K) (R : BElt K) (k : ℕ) (Q : List (Poly K)) : Bool :=
  R.d != 0 && (List.range C.n).all fun j => lget (cpow c C.n R.c k) j == R.d * lget Q j

/-! ## GI-D2: problem data, witnesses, the remaining checks -/

/-- **GI-D2. Problem data:** the curve `f(x, y) = 0` and the integrand `g = (Σ numᵢ(x) yⁱ)/den(x)`,
given independently of every witness (rule 9c: the basis is a witness). -/
structure GInput (K : Type) [Field K] [DecidableEq K] where
  C : Curve K
  num : List (Poly K)
  den : (Poly K)

/-- The bad primes are listed: `A·f + Bc·f_y = Π πₖ^{exₖ}` over the listed fibres (polynomials in
`y` over `K[x]`). Off the listed fibres, `f(α, Y)` is separable. -/
structure CoverW (K : Type) [Field K] [DecidableEq K] where
  ex : List ℕ
  A : List (Poly K)
  Bc : List (Poly K)

/-- The linear-system witness: a solution `c` (indexed by `LIdx`, in `gIdx` order), or an
inconsistency vector `lam` (indexed by coordinate `k < n` and power `xᵐ`). -/
inductive LinW (K : Type) [Field K] [DecidableEq K] where
  | sol (c : List K)
  | incons (lam : List (List K))

/-! ## ADR 0032 amendment B, AB-D1: the Eisenstein witness (signed off by the lead, 2026-11-21) -/

/-- **AB-D1 (ADR 0032 amendment B).** An Eisenstein witness for `f = Yⁿ + Σ_{i<n} aᵢ(x) Yⁱ`
(`aᵢ = C.low[i]`): `a₀ = π·U`, `aᵢ = π·qᵢ` for `1 ≤ i < n`, `s·π + t·π′ = 1` (`π` squarefree),
`u·π + v·U = 1` (`gcd(π, U) = 1`). Witnesses only (rule 9c). The default (`π = 0`) fails `checkEis`. -/
structure EisW (K : Type) [Field K] [DecidableEq K] where
  pi : (Poly K)
  U : (Poly K)
  qs : List (Poly K)
  s : (Poly K)
  t : (Poly K)
  u : (Poly K)
  v : (Poly K)

/-- **AB-D1. The Eisenstein check:** `deg π ≥ 1`, a valid curve, `a₀ = π·U`, `π | aᵢ` for
`1 ≤ i < n` (by the quotients), and the two Bézout pairs. -/
def checkEis (C : Curve K) (w : EisW K) : Bool :=
  decide (1 ≤ w.pi.natDegree) && C.Valid &&
  lget C.low 0 == w.pi * w.U &&
  (List.range C.n).all (fun i => decide (i = 0) || lget C.low i == w.pi * lget w.qs i) &&
  w.s * w.pi + w.t * CPolynomial.derivative w.pi == 1 &&
  w.u * w.pi + w.v * w.U == 1

/-- **GI-D2. The certificate** (witnesses only, rule 9c):
* `a, irr` (G1's irreducibility); `B, mc` (`checkMax`); `Bi, mci` (`checkMaxAt` at infinity);
* `s` (the fibres over the bad primes and the fibre at infinity, ADR 0029's `(WSuppK K W)`); `A` (a listed
  place of residue degree 1, so the constant field is `K`: ADR 0029 D-S11/D-S12); `cov`;
* `dw` (derivative matrix); `g` (the integrand in the basis); `hw` (Hermite); `k, Q` (nilpotency);
* `qs` (per place over `∞`, the quotient series of the residue check); `lc` (ADR 0029's `L(D∞)`
  certificate, for the `D∞` the run computes); `lin`. -/
structure GCert (K : Type) [Field K] [DecidableEq K] (W : Type) [Inhabited W] where
  a : K
  irr : W
  B : OrderBasis K
  mc : MaxCert K
  Bi : OrderBasis K
  mci : MaxCert K
  s : (WSuppK K W)
  A : Bool × ℕ × ℕ
  cov : CoverW K
  dw : DerivW K
  g : BElt K
  hw : HermW K
  k : ℕ
  Q : List (Poly K)
  qs : List (List (Poly K))
  lc : LCert K
  lin : LinW K
  /-- **AB-D2 (ADR 0032 amendment B).** The Eisenstein witness; the default fails `checkEis`, so a
  certificate without one is checked as before the amendment. -/
  eis : EisW K := ⟨0, 0, [], 0, 0, 0, 0⟩

/-- Equality of polynomials in `y` (lists, trailing zeros ignored). -/
def leqY (u v : List (Poly K)) : Bool := (List.range (max u.length v.length)).all fun i => lget u i == lget v i

/-- **GI-D2. The cover check.** -/
def checkCover (C : Curve K) (s : (WSuppK K W)) (w : CoverW K) : Bool :=
  w.ex.length == s.fins.length &&
  leqY (ladd (lmul w.A (fL C)) (lmul w.Bc (ldy (fL C)))) [piPow (s.fins.map (·.π)) w.ex]

/-- **GI-D2. The curve check:** irreducible over `K(x)` (G1), maximal bases at the finite primes
and at infinity, a checked support, a listed place of residue degree 1 (the exact constant field)
**or an Eisenstein witness** (ADR 0032 amendment B, AB-D2: absolute irreducibility directly), and
the bad primes listed. -/
def checkCurveG (S : IrrCertSystem K W) (inp : GInput K) (c : (GCert K W)) : Bool :=
  (inp.C.Valid && S.check (specK inp.C c.a) c.irr) && checkSuppK S inp.C c.B c.mc c.Bi c.mci c.s &&
  (if c.A.1 then c.A.2.2 < c.s.inf.places.length
   else c.A.2.1 < c.s.fins.length && c.A.2.2 < ((c.s.fins.getD c.A.2.1 default).places).length) &&
  ((c.s.placeAt c.A).μ.natDegree == 1 || checkEis inp.C c.eis) &&
  checkCover inp.C c.s c.cov

/-- **GI-D2. The source check:** `g = Σⱼ gⱼ bⱼ / g.d` equals `Σ numᵢ yⁱ / den` (cross-multiplied,
mod `f`). -/
def checkSrcG (inp : GInput K) (c : (GCert K W)) : Bool :=
  let n := inp.C.n
  let B := c.B
  c.g.d != 0 && inp.den != 0 &&
  leqN n
    (yreduce n inp.C.low (lscale inp.den
      (lsum n fun j => lscale (lget c.g.c j * denExcept B n j) (B.num.getD j []))))
    (yreduce n inp.C.low (lscale (c.g.d * denExcept B n n) inp.num))

/-- The residue check at one place `w` over `∞`, for `r = vecL R.c / R.d`. With
`φ(r)·t^S·Q̃(t) = A(s, w)` (`infCoords`, `t = c·sᵉ`), the residue of `r dx` is a unit times the
coefficient of `s^{e + eS}` in `A/Q̃`; `q` is the quotient series, checked by multiplication below the
precision. -/
def checkResInfAt (C : Curve K) (B : OrderBasis K) (R : BElt K) (w : (PlaceWK K W)) (q : List (Poly K)) : Bool :=
  let (S, As) := infCoords C B (R.c.map fun c => [c]) R.d [0]
  let N := w.ys.length
  let T := max (w.M + 1) (N + 1)
  let num := (w.elemSeries C.atInf (powBK (K := K) C.n) T (As.getD 0 [])).1
  let Qd := R.d * denExcept B C.n C.n
  let den := sevalQ w.μ T (recip Qd Qd.natDegree) (w.xs T)
  let Kc : ℤ := w.e + w.e * S
  decide (Kc < 0) ||
    (decide (Kc < N) && (List.range (Kc.toNat + 1)).all (fun j =>
      nred w.μ (lget (smul' w.μ T q den) j - lget num j) == 0) &&
     nred w.μ (lget q Kc.toNat) == 0)

/-- **GI-D2. No residue at any place over `∞`.** -/
def checkResInf (C : Curve K) (c : (GCert K W)) : Bool :=
  c.qs.length == c.s.inf.places.length &&
  (c.s.inf.places.zip c.qs).all fun wq => checkResInfAt C c.B c.hw.r wq.1 wq.2

/-- **GI-D2. `D∞`**, computed by the run: `max(0, e_P − ord_P r)` at each place over `∞` (`none` if
an order is not exact within the precision), and `0` at the listed finite places; `D∞ = 0` when
`r = 0` (so an exact integrand goes through the linear system with the solution `0`). -/
def dInf (C : Curve K) (c : (GCert K W)) : Option Mults :=
  let os := c.s.inf.places.map fun w => (ordInf C c.B c.hw.r.d w c.hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)
  if c.hw.r.c.all (· == 0) then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), c.s.inf.places.map fun _ => 0⟩
  else if os.all Option.isSome then
    some ⟨c.s.fins.map (fun fw => fw.places.map fun _ => 0), os.map (·.getD 0)⟩
  else none

/-- The index list of the certified basis `{xⁱ vⱼ : j < n, 0 ≤ i ≤ dⱼ}` (ADR 0029's `LIdx`). -/
def gIdx (n : ℕ) (lc : LCert K) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun j => (List.range (lc.d.getD j 0 + 1).toNat).map fun i => (j, i)

/-- The basis element `xⁱ vⱼ` as a `BElt K` (`vⱼ = vecL Nⱼ / δ`). -/
def wElt (n : ℕ) (s : (WSuppK K W)) (lc : LCert K) (ji : ℕ × ℕ) : BElt K :=
  ⟨(colN lc.N n ji.1).map (pXK ^ ji.2 * ·), piPow (s.fins.map (·.π)) lc.dexp⟩

/-- The linear system's columns (`R.d · (xⁱvⱼ)′`, coordinate `k`, over `δ²E`) and right side
(`R.c_k · δ² E`): `Σ c_{ji} (xⁱvⱼ)′ = r` iff `Σ c_{ji} col_{ji} = rhs`. -/
def linCols (n : ℕ) (c : (GCert K W)) : List (List (Poly K)) :=
  (gIdx n c.lc).map fun ji => (List.range n).map fun k => c.hw.r.d * dcoord n c.dw (wElt n c.s c.lc ji) k

def linRhs (n : ℕ) (c : (GCert K W)) : List (Poly K) :=
  let δ := piPow (c.s.fins.map (·.π)) c.lc.dexp
  (List.range n).map fun k => lget c.hw.r.c k * (δ * δ * c.dw.E)

/-- **GI-D2. The linear-system check.** -/
def checkLinG (n : ℕ) (c : (GCert K W)) : Bool :=
  let cols := linCols n c
  let rhs := linRhs n c
  match c.lin with
  | .sol cs =>
    cs.length == cols.length &&
    (List.range n).all fun k =>
      ((cs.zip cols).map fun cc => pCK cc.1 * lget cc.2 k).sum == lget rhs k
  | .incons lam =>
    let form (u : List (Poly K)) : K :=
      ((List.range n).map fun k => ((List.range (lam.getD k []).length).map fun m =>
        (lam.getD k []).getD m 0 * (lget u k).coeff m).sum).sum
    cols.all (fun col => form col == 0) && form rhs != 0

/-! ## GI-D3: the answer type and the run -/

/-- **GI-D3.** Refusals, in the run's check order. -/
inductive GRefuse where
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | residueFinite
  | residueAtInfinity
  | boundRejected
  | linRejected
deriving DecidableEq, Repr

/-- **GI-D3.** Answers. -/
inductive GResult (W : Type) [Inhabited W] (inp : GInput K) where
  | integral (c : (GCert K W))
  | notElementary (c : (GCert K W))
  | refused (r : GRefuse)

/-- **GI-D4. The run** (a provenance body, rule 9c): every check is on the producer's witnesses
against `inp`; `D∞` is computed. -/
def rischGC (S : IrrCertSystem K W) (prod : GInput K → (GCert K W)) (inp : GInput K) : GResult W inp :=
  let c := prod inp
  let n := inp.C.n
  if !checkCurveG S inp c then .refused .notCurve
  else if !checkSrcG inp c then .refused .sourceMismatch
  else if !checkHerm inp.C c.B c.dw c.g c.hw then .refused .hermiteRejected
  else if !checkNil inp.C c.mc c.hw.r c.k c.Q then .refused .residueFinite
  else if !checkResInf inp.C c then .refused .residueAtInfinity
  else match dInf inp.C c with
    | none => .refused .boundRejected
    | some mD =>
      if !checkLK S inp.C c.B c.mc c.Bi c.mci c.s mD c.lc then .refused .boundRejected
      else if !checkLinG n c then .refused .linRejected
      else match c.lin with
        | .sol _ => .integral c
        | .incons _ => .notElementary c

/-! ## GI-D5: meaning -/

/-- **GI-D5. A realization** of the curve in `L` over the constants `Ck`: `x′ = 1`, `f(x, y) = 0`,
the constants are `Ck`, `L = Ck(x, y)`, and `[L : Ck(x)] = n` (amendment A1). -/
structure GReal (inp : GInput K) (Ck L : Type u) [Field Ck] [Field L] [Differential L] [Algebra Ck L]
    [CharZero L] where
  /-- **(amendment D, v2)** the embedding of `K` into the constants (ADR 0052: realizations of the
  `K`-stack carry `σ : K →+* Ck`, as HypK's do). -/
  σK : K →+* Ck
  x : L
  y : L
  x_deriv : x′ = 1
  curve : inp.C.toPoly.eval₂ (Polynomial.eval₂RingHom ((algebraMap Ck L).comp σK) x) y = 0
  const : ∀ k : Ck, (algebraMap Ck L k)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap Ck L).range
  gen : IntermediateField.adjoin Ck {x, y} = ⊤
  /-- **(ADR 0032 amendment A1, the lead 2026-11-15.)** `[L : Ck(x)] = n`. It holds for every curve
  the checks accept: their constant field is exactly `K` (ADR 0029 D-S10), so `f` stays irreducible
  over `Ck(x)`. Removing it needs regular-extension theory (`Ck ⊗_K FF C` a domain for every
  algebraically closed `Ck`), recorded as follow-up (a). -/
  deg : Module.finrank (IntermediateField.adjoin Ck {x}) L = inp.C.n

variable {inp : GInput K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `p(x)` in `L`. -/
noncomputable def GReal.vx (R : GReal inp Ck L) (p : (Poly K)) : L := (CPolynomial.toPoly p).eval₂ ((algebraMap Ck L).comp R.σK) R.x

/-- `Σ uᵢ(x) yⁱ` in `L`. -/
noncomputable def GReal.vy (R : GReal inp Ck L) (u : List (Poly K)) : L :=
  ∑ i ∈ Finset.range u.length, R.vx (lget u i) * R.y ^ i

/-- The integrand's value. -/
noncomputable def GReal.gVal (R : GReal inp Ck L) : L := R.vy inp.num / R.vx inp.den

/-- The basis element `bⱼ = Nⱼ(y)/dⱼ(x)` in `L`. -/
noncomputable def GReal.bL (R : GReal inp Ck L) (B : OrderBasis K) (j : ℕ) : L :=
  R.vy (B.num.getD j []) / R.vx (lget B.den j)

/-- A `BElt K`'s value `Σⱼ cⱼ bⱼ / d` in `L`. -/
noncomputable def GReal.eVal (R : GReal inp Ck L) (B : OrderBasis K) (e : BElt K) : L :=
  (∑ j ∈ Finset.range inp.C.n, R.vx (lget e.c j) * R.bL B j) / R.vx e.d

/-- The antiderivative an `integral` answer carries: `h + Σ c_{ji} xⁱ vⱼ`. -/
noncomputable def GReal.antider (R : GReal inp Ck L) (c : (GCert K W)) : L :=
  R.eVal c.B c.hw.h +
    match c.lin with
    | .sol cs => ((cs.zip (gIdx inp.C.n c.lc)).map fun cj =>
        (algebraMap Ck L).comp R.σK cj.1 * R.eVal c.B (wElt inp.C.n c.s c.lc cj.2)).sum
    | .incons _ => 0

/-- **GI-D5. What an answer means**, about the integrand `g` in `x`, `y`. `integral`: `g` is the
derivative of the certificate's antiderivative; `notElementary`: no elementary integral, new
constants allowed. Refusals claim nothing. -/
def GResult.Holds (R : GReal inp Ck L) : GResult W inp → Prop
  | .integral c => R.gVal = (R.antider c)′
  | .notElementary _ => ¬ HasElementaryIntegralAnyConstants L R.gVal
  | .refused _ => True


/-! ### D.7b The realization's map, the fibre's data over `σ`, and the texts (review L-1) -/

section RealK

variable {inp : GInput K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L] [CharZero K]

/-- `K → L` through the realization's `σ`. -/
noncomputable def GReal.σL (R : GReal inp Ck L) : K →+* L := (algebraMap Ck L).comp R.σK

/-- `x` is transcendental over `σ(K)` (`main`'s `GReal.aeval_x_ne_zero`, over `K`; the build proves
it as `main` does: `x′ = 1` and the constants contain `σ(K)`). -/
theorem GReal.eval_x_ne_zero (R : GReal inp Ck L) {p : Polynomial K} (hp : p ≠ 0) :
    p.eval₂ R.σL R.x ≠ 0 := by
  sorry

/-- `Φ₀ : K(x) → L`, `x ↦ R.x`, `a ↦ σ(a)`. -/
noncomputable def GReal.Φ₀ (R : GReal inp Ck L) : RatFunc K →+* L :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom R.σL R.x) fun p hp =>
    mem_nonZeroDivisors_of_ne_zero (R.eval_x_ne_zero (nonZeroDivisors.ne_zero hp))

theorem GReal.eval₂_toPolyK (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] :
    (inp.C.toPolyK).eval₂ R.Φ₀ R.y = 0 := by
  sorry

/-- `Φ : FF C → L`, `x ↦ R.x`, `y ↦ R.y`, `a ↦ σ(a)`: `σ`-linear by construction. -/
noncomputable def GReal.toFF (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] : FF inp.C →+* L :=
  AdjoinRoot.lift R.Φ₀ R.y R.eval₂_toPolyK

abbrev GReal.Kx (R : GReal inp Ck L) : IntermediateField Ck L := IntermediateField.adjoin Ck {R.x}

/-- `n` distinct embeddings over `τ`, pole-free at `w` (`main`'s `GReal.EmbOver`). -/
def GReal.EmbOver (R : GReal inp Ck L) (τ : R.Kx →+* LaurentSeries Ck) (w : L) : Prop :=
  ∃ σ' : Fin inp.C.n → (L →+* LaurentSeries Ck), Function.Injective σ' ∧
    (∀ i, (σ' i).comp (algebraMap R.Kx L) = τ) ∧ ∀ i, Risch.GCInt.NN (σ' i w)

end RealK

section FibreK

variable [CharZero K] {Ck : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable {S : IrrCertSystem K W} {D : Curve K} [Fact (Irreducible D.toPolyK)] {Bd : OrderBasis K}
  {fw : FibreWK K W} (σ : K →+* Ck) (hfib : checkFibreK S D Bd fw = true)

/-- G2's expansion at place `i` (chosen, `K`-linear by amendment B). -/
noncomputable def fibEpsK (i : Fin fw.places.length) :
    FF D →+* LaurentSeries (Kμ (fw.places.get i).μ) :=
  Classical.choose (exists_expansion (S := S) (C := D) Bd fw.π (fw.places.get i)
    ((checkFibre_spec hfib).1 _ (List.get_mem _ _)))

open Classical in
/-- The roots in `Ck` of `μᵢ` mapped by `σ`. -/
noncomputable def rootsμK (i : Fin fw.places.length) : Finset Ck :=
  (((CPolynomial.toPoly (fw.places.get i).μ).map σ).roots).toFinset

theorem mem_rootsμK {i : Fin fw.places.length} {θ : Ck} (h : θ ∈ rootsμK σ (fw := fw) i) :
    (CPolynomial.toPoly (fw.places.get i).μ).eval₂ σ θ = 0 := by
  sorry

/-- `ρ_θ : K(θ) → Ck`, **over `σ`** (`main`'s `lift (algebraMap ℚ Ck) θ`). -/
noncomputable def ρθK (i : Fin fw.places.length) (θ : rootsμK σ (fw := fw) i) :
    Kμ (fw.places.get i).μ →+* Ck :=
  AdjoinRoot.lift σ θ.1 (mem_rootsμK σ θ.2)

include hfib in
theorem lam_existsK (i : Fin fw.places.length) (θ : rootsμK σ (fw := fw) i) :
    ∃ l : Ck, l ≠ 0 ∧ l ^ (fw.places.get i).e = (ρθK σ i θ (ev (fw.places.get i).μ (fw.places.get i).c))⁻¹ := by
  sorry

noncomputable def lamK (i : Fin fw.places.length) (θ : rootsμK σ (fw := fw) i) : Ck :=
  Classical.choose (lam_existsK σ hfib i θ)

open Classical in
/-- The index set over `α₀` (`main`'s `FIdx`, with roots over `σ`). -/
abbrev FIdxK (α₀ : Ck) : Type _ :=
  (i : Fin fw.places.length) ×
    ((rootsμK σ (fw := fw) i).filter fun θ => (CPolynomial.toPoly (fw.places.get i).α).eval₂ σ θ = α₀) ×
    (Polynomial.nthRootsFinset (fw.places.get i).e (1 : Ck))

open Classical in
def FIdxK.θ {α₀ : Ck} (a : FIdxK σ (fw := fw) α₀) : rootsμK σ (fw := fw) a.1 :=
  ⟨a.2.1.1, (Finset.mem_filter.1 a.2.1.2).1⟩

include hfib in
theorem fσ_facts {α₀ : Ck} (a : FIdxK σ (fw := fw) α₀) {E : ℕ}
    (hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E) (hE0 : 0 < E) :
    lamK σ hfib a.1 a.θ * a.2.2.1 ≠ 0 ∧ 0 < E / (fw.places.get a.1).e := by
  sorry

end FibreK

/-! #### H10 (review L-1): the four place lemmas over `K`, with agreement on `K` (class A) -/

section H10

variable [CharZero K] {inp : GInput K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)]

/-- **K0-H10a (GCInt `GReal.exists_place_of_hom`).** `g` agrees with `σ` on `K`. -/
theorem GReal.exists_place_of_homK (g : FF inp.C →+* LaurentSeries Ck)
    (hK : ∀ a : K, g (algebraMap K (FF inp.C) a) = HahnSeries.C (R.σK a))
    (hs : ∀ r : Ck, g (xF inp.C) ≠ algebraMap Ck _ r) :
    ∃ p : Risch.GCInt.DPlace Ck L, p.φ.comp R.toFF = g := by
  sorry

/-- **K0-H10b (`…Inf`).** `g` agrees with `σ` on `K` (`phiInf` is `K`-linear, amendment C). -/
theorem GReal.exists_place_of_homInfK [Fact (Irreducible inp.C.atInf.toPolyK)]
    (g : FF inp.C.atInf →+* LaurentSeries Ck)
    (hK : ∀ a : K, g (algebraMap K (FF inp.C.atInf) a) = HahnSeries.C (R.σK a))
    (hs : ∀ r : Ck, g (xF inp.C.atInf) ≠ algebraMap Ck _ r) :
    ∃ p : Risch.GCInt.DPlace Ck L, p.φ.comp R.toFF = g.comp (phiInf inp.C).toRingHom := by
  sorry

/-- **K0-H10c (`GReal.exists_witnessedPlace`).** The lift is over the realization's `σ`. -/
theorem GReal.exists_witnessedPlaceK {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C →+* LaurentSeries (Kμ w.μ)) (hε : IsExpansion inp.C w (RingEquiv.refl _) ε)
    (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (θ : Ck)
    (hθ : (CPolynomial.toPoly w.μ).eval₂ R.σK θ = 0) :
    ∃ p : Risch.GCInt.DPlace Ck L,
      p.φ.comp R.toFF = (Risch.GCInt.lmap (AdjoinRoot.lift R.σK θ hθ)).comp ε := by
  sorry

/-- **K0-H10d (`…Inf`).** -/
theorem GReal.exists_witnessedPlaceInfK [Fact (Irreducible inp.C.atInf.toPolyK)] {w : PlaceWK K W}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)) (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    (hc : ev w.μ w.c ≠ 0) (he : 1 ≤ w.e) (θ : Ck)
    (hθ : (CPolynomial.toPoly w.μ).eval₂ R.σK θ = 0) :
    ∃ p : Risch.GCInt.DPlace Ck L,
      p.φ.comp R.toFF =
        ((Risch.GCInt.lmap (AdjoinRoot.lift R.σK θ hθ)).comp ε).comp (phiInf inp.C).toRingHom := by
  sorry

end H10

/-! #### Class P (review L-1): the seven restatements. `Φ` arbitrary → `hΦ` stated (redundant given
`hP` and amendment B, but the rule asks for it); `phiInf` is `K`-linear by amendment C. -/

section ClassP

open Classical

variable [CharZero K] {inp : GInput K} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : GReal inp Ck L)
  [Fact (Irreducible inp.C.toPolyK)] {S : IrrCertSystem K W}

/-- **K0-P-a (`GReal.descent_at_place`).** -/
theorem GReal.descent_at_placeK {D : Curve K} [Fact (Irreducible D.toPolyK)] {B' : OrderBasis K}
    {π : Poly K} {w : PlaceWK K W} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (pc : PlaceCheck S D B' π w) (ε : FF D →+* LaurentSeries (Kμ w.μ))
    (Φ : FF inp.C →+* FF D) (hΦ : ∀ a : K, Φ (algebraMap K (FF inp.C) a) = algebraMap K (FF D) a)
    (P : ∀ θ : Ck, (CPolynomial.toPoly w.μ).eval₂ R.σK θ = 0 → Risch.GCInt.DPlace Ck L)
    (hP : ∀ θ hθ, (P θ hθ).φ.comp R.toFF =
      ((Risch.GCInt.lmap (AdjoinRoot.lift R.σK θ hθ)).comp ε).comp Φ)
    {ι : Type*} [Fintype ι] (γ : ι → Ck) (hγ : letI := R.σK.toAlgebra; LinearIndependent K γ)
    (z : ι → FF inp.C) (v : L) (hvz : v = ∑ s, algebraMap Ck L (γ s) * R.toFF (z s)) (b : ℤ)
    (hb : ∀ θ hθ, ∀ n < b, ((P θ hθ).φ v).coeff n = 0) (s : ι) :
    (b : WithTop ℤ) ≤ HahnSeries.orderTop (ε (Φ (z s))) := by
  sorry

/-- **K0-P-b (`GReal.v_bound_inf`).** -/
theorem GReal.v_bound_infK (c : GCert K W) (hc : checkCurveG S inp c = true)
    (hh : checkHerm inp.C c.B c.dw c.g c.hw = true) {mD : Mults} (hD : dInf inp.C c = some mD) {v : L}
    (hv : v′ = R.eVal c.B c.hw.r) (i : Fin c.s.inf.places.length)
    [Fact (Irreducible (CPolynomial.toPoly (c.s.inf.places.get i).μ))]
    (pc : PlaceCheck S inp.C.atInf c.Bi pXK (c.s.inf.places.get i))
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ (c.s.inf.places.get i).μ)}
    (hε : IsExpansion inp.C.atInf (c.s.inf.places.get i) (RingEquiv.refl _) ε) (θ : Ck)
    (hθ : (CPolynomial.toPoly (c.s.inf.places.get i).μ).eval₂ R.σK θ = 0) (p : Risch.GCInt.DPlace Ck L)
    (hp : p.φ.comp R.toFF = ((Risch.GCInt.lmap (AdjoinRoot.lift R.σK θ hθ)).comp ε).comp
      (phiInf inp.C).toRingHom) :
    p.φ v = 0 ∨ -mD.inf.getD i 0 ≤ (p.φ v).order := by
  sorry

/-- **K0-P-c (`GReal.res_r_inf`).** -/
theorem GReal.res_r_infK {B : OrderBasis K} {mc : MaxCert K} (hmax : BasisFacts inp.C B mc)
    (hn : 0 < inp.C.n) {Bi : OrderBasis K} {r : BElt K} (hr : r.d ≠ 0) {w : PlaceWK K W}
    [Fact (Irreducible (CPolynomial.toPoly w.μ))] (pc : PlaceCheck S inp.C.atInf Bi pXK w)
    {ε : FF inp.C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion inp.C.atInf w (RingEquiv.refl _) ε)
    {q : List (Poly K)} (hq : checkResInfAt inp.C B r w q = true) (θ : Ck)
    (hθ : (CPolynomial.toPoly w.μ).eval₂ R.σK θ = 0) (p : Risch.GCInt.DPlace Ck L)
    (hp : p.φ.comp R.toFF = ((Risch.GCInt.lmap (AdjoinRoot.lift R.σK θ hθ)).comp ε).comp
      (phiInf inp.C).toRingHom) :
    p.res (R.eVal B r) = 0 := by
  sorry

variable {D : Curve K} [Fact (Irreducible D.toPolyK)] {Bd : OrderBasis K} {mcd : MaxCert K}
  {fw : FibreWK K W} (hfib : checkFibreK S D Bd fw = true) (Φ : FF inp.C ≃+* FF D)
  (P : ∀ i (θ : rootsμK R.σK (fw := fw) i), Risch.GCInt.DPlace Ck L)
  {E : ℕ} (hE : ∀ i : Fin fw.places.length, (fw.places.get i).e ∣ E) (hE0 : 0 < E)

/-- The embedding of an index (`main`'s `fσ`): `lsub(λζ, E/e) ∘ φ_{i,θ}`. -/
noncomputable def fσK {α₀ : Ck} (a : FIdxK R.σK (fw := fw) α₀) : L →+* LaurentSeries Ck :=
  (Risch.GCInt.lsub (lamK R.σK hfib a.1 a.θ * a.2.2.1) (fσ_facts R.σK hfib a hE hE0).1
    (E / (fw.places.get a.1).e) (fσ_facts R.σK hfib a hE hE0).2).comp (P a.1 a.θ).φ

/-- **K0-P-d (`card_FIdx_le`).** -/
theorem card_FIdx_leK (hmaxd : BasisFacts D Bd mcd)
    (hΦ : ∀ a : K, Φ (algebraMap K (FF inp.C) a) = algebraMap K (FF D) a)
    (hP : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((Risch.GCInt.lmap (ρθK R.σK i θ)).comp (fibEpsK hfib i)).comp Φ.toRingHom)
    (α₀ : Ck) (τ : R.Kx →+* LaurentSeries Ck)
    (hτ : ∀ a : FIdxK R.σK (fw := fw) α₀, (fσK R hfib P hE hE0 a).comp (algebraMap R.Kx L) = τ) :
    Fintype.card (FIdxK R.σK (fw := fw) α₀) ≤ inp.C.n := by
  sorry

/-- **K0-P-e (`embOver_fibre`).** -/
theorem embOver_fibreK (hmaxd : BasisFacts D Bd mcd)
    (hΦ : ∀ a : K, Φ (algebraMap K (FF inp.C) a) = algebraMap K (FF D) a)
    (hP : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((Risch.GCInt.lmap (ρθK R.σK i θ)).comp (fibEpsK hfib i)).comp Φ.toRingHom)
    (hDn : D.n = inp.C.n) (hn : 0 < inp.C.n) (w : L)
    (hNN : ∀ i θ, Risch.GCInt.NN ((P i θ).φ w)) (τ : Ck → (R.Kx →+* LaurentSeries Ck))
    (hτ : ∀ α₀ ∈ (Finset.univ : Finset (Fin fw.places.length)).biUnion (fun i =>
        (rootsμK R.σK (fw := fw) i).image fun θ => (CPolynomial.toPoly (fw.places.get i).α).eval₂ R.σK θ),
      ∀ a : FIdxK R.σK (fw := fw) α₀, (fσK R hfib P hE hE0 a).comp (algebraMap R.Kx L) = τ α₀) :
    ∀ α₀ ∈ (Finset.univ : Finset (Fin fw.places.length)).biUnion (fun i =>
        (rootsμK R.σK (fw := fw) i).image fun θ => (CPolynomial.toPoly (fw.places.get i).α).eval₂ R.σK θ),
      R.EmbOver (τ α₀) w := by
  sorry

/-- **K0-P-f (`fσ_injective`).** -/
theorem fσ_injectiveK (hmaxd : BasisFacts D Bd mcd)
    (hΦ : ∀ a : K, Φ (algebraMap K (FF inp.C) a) = algebraMap K (FF D) a)
    (hP : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((Risch.GCInt.lmap (ρθK R.σK i θ)).comp (fibEpsK hfib i)).comp Φ.toRingHom) (α₀ : Ck) :
    Function.Injective (fσK R hfib P hE hE0 (α₀ := α₀)) := by
  sorry

/-- **K0-P-g (`fσ_val`).** -/
theorem fσ_valK (hΦ : ∀ a : K, Φ (algebraMap K (FF inp.C) a) = algebraMap K (FF D) a)
    (hP : ∀ i θ, (P i θ).φ.comp R.toFF =
      ((Risch.GCInt.lmap (ρθK R.σK i θ)).comp (fibEpsK hfib i)).comp Φ.toRingHom)
    {α₀ : Ck} (a : FIdxK R.σK (fw := fw) α₀) (z : FF D) :
    fσK R hfib P hE hE0 a (R.toFF (Φ.symm z)) =
      Risch.GCInt.lsub (lamK R.σK hfib a.1 a.θ * a.2.2.1) (fσ_facts R.σK hfib a hE hE0).1
        (E / (fw.places.get a.1).e) (fσ_facts R.σK hfib a hE hE0).2
        (Risch.GCInt.lmap (ρθK R.σK a.1 a.θ) (fibEpsK hfib a.1 z)) := by
  sorry

end ClassP

end GI

end Risch.K0D
```

## Amendment H15 (2026-11-29): K0-H15 takes `main`'s `hpn`

**The defect (ADR 0058 part A S2, trigger T7).** Appendix D's K0-H15 `exists_resMap_piK` dropped
`main`'s hypothesis `hpn : ‖((C.n : ℕ) : 𝕂)‖ = 1` (`p ∤ n`), which `main`'s proof uses to separate the
`n`-th roots near `y_A` (`eq_of_pow_eq_of_norm_sub_lt`). Without it the text is false: at `K = ℚ`,
`σ₀ = algebraMap ℚ ℚ_[3]`, the curve `y³ = x + 1` (`f = x + 1`, `gw = (0, 1)`), `A = (0, 1)` and `π = X`,
the place `v` of `y² + y + 1` over `x = 0` has residue field `ℚ(ζ₃)`; its points `(0, ζ₃)`, `(0, ζ₃²)`
both reduce to `(0, 1)` (`‖ζ₃ − 1‖ = 3^{−1/2} < 1`), so every hypothesis holds, but no surjection
`OC → ℚ[z]/(z) ≅ ℚ` has kernel `v`. Machine-checked: `Test/Adr58AS2H15Counter.lean` (a permanent guard
against the unamended text).

**The lead's resolution (2026-11-29, verbatim):**
> T7 resolution, signed off: amend ADR 0057's K0-H15 exists_resMap_piK
> to add the ℚ version's hpn (‖(C.n : 𝕂)‖ = 1, i.e. p ∤ n), discharged
> at route (a)'s call sites by p ≡ 1 (mod n); record the amendment.
> Machine-check the counterexample (y³ = x + 1, p = 3, (0, ζ₃) and
> (0, ζ₃²) both reducing to (0, 1)) as a permanent guard against the
> unamended text. Add a checklist rule and, if cheap, a script: every
> hypothesis of a signed K statement's ℚ original appears in the K text
> unless the ADR records why not; run it over all of Appendix D's
> K texts now and report any others missing.

**The amended text** (Appendix D above, in place): `(hpn : ‖((C.n : ℕ) : PadicAlgCl p)‖ = 1)` after `hfi`,
as in `main`. At route (a)'s call sites the prime is a service prime, `p ≡ 1 (mod n)`, so `p ∤ n`.

**The other Appendix D texts** (`scripts/check_k_hyps.py`, CLAUDE.md checklist item 15): every other
ℚ binder absent from a K text is a renaming, a type parameter, a section variable, a class-A map
replacement, or not a ℚ original; each is listed with its reason in `scripts/check_k_hyps_0057.allow`:

| label | ℚ binders absent | why |
|---|---|---|
| K0-E1, K0-E3 | `K` | type parameter of a generic definition |
| K0-E2 (preview and restated) | `C`, `gw`, `D` | renamed; `gw` replaced by `s t` with the same `hgw` |
| K0-N1 | `n`, `T`, `hT`, `C` | not the ℚ original (an unrelated `exists_realization`) |
| K0-G8 | `inp` | a section `variable` of the K text |
| K0-H6 | `zπ`, `hcπ`, `zμ`, `hcμ`, `hπφ`, `hα` | ℚ's certificates → `S.check` + leading coefficients; renamed `hπ0`, `hx` |
| K0-H11, K0-H12 | `σ` | class A: the ℚ-embedding becomes a map over `σp` |
| K0-P-a, K0-P-c | `hv`, `hd` | renamed `hb`, `hr` |

17 texts have no ℚ original the script can find: the K-only conversions and service (K0-Q1, K0-Q2,
K0-Q3's six, K0-Q5, K0-R3's two, K0-B1–B3), K0-E8's `xSeries` (a field projection), K0-DS10 (its ℚ instance
`constField_eq_rat` has another shape) and K0-H7 (`main`'s `lift_ev2` was deleted by debt 21's S8).
