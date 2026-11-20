# ADR 0023: stage 2b-4, infinite order in genus `g ≥ 2` by residue discs (`notElementaryJac`)

**Status:** **signed off as v3 final** (lead, 2026-11-12), with M4 and M6 signed off as "required by
a statement" (`divisor_facts`), each with a build-stage verification in J5b–J5h.
- **The reviews:** v1 (`notes/reviews/2026-11-12-adr23.md`), v2 (`…-adr23v2.md`) and v3
  (`…-adr23v3.md`), by one independent top-level reviewer. None found a soundness defect.
- **v3 final** makes the short re-review's two lows (L-1″, L-2″ option (i)) and notes (N-1″ to
  N-3″). No statement changed beyond these ("Review and draft v3").
- **The harness change** (rule 7 and the summary-count fix) was merged to `main` first, through
  `gate_merge.sh` (`db1a20e`, record `134f6f2`, PASSED).
- **The first milestone is J1–J4** (the kernel theorem), per the lead's answer 3 and brief.
- **Branch:** `adr23-jacobian` (this file and the mutation spec only; no code under `Risch/`).
- **Lean draft:** Appendix A (`~/scratch/adr23/Draft.lean`, verbatim). It compiles against
  `origin/main` `9e51e78` with 0 errors and 21 `sorry`, one for each of the statements V1–V21.
- **Tests:** Appendix B, verbatim, in two parts compiled in order after the draft:
  `~/scratch/adr23/TestsCantor.lean` (Cantor sanity) and `~/scratch/adr23/Tests.lean`. 112
  guards, all passing.
- **Mutation specs:** `notes/decisions/0023-mutants.json` and `0023-mutants-cantor.json` (copies of
  `~/scratch/adr23/mutants.json` and `mutants-cantor.json`).
- **Basis:**
  - the lead's decisions of 2026-11-12, quoted under "Context";
  - the spike report and its Lean, on the backup branch `spike/jacobian` (never merged; outside
    `Risch/`). The evidence pins are under "Evidence" (v2, L-4), and the evidence is summarised
    there, since scratch is not in the repo.

Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

**What it answers.** `notElementaryJac` for integrands `A + B·y` on `y² = P`, where:
- `P ∈ ℚ[x]` is squarefree of **odd degree `2g + 1 ≥ 5`** (genus `g ≥ 2`);
- stage 2a's Hermite step leaves a remainder with simple poles;
- the residues lie in `ℚ(√d)` and are rational multiples of one `e` (rank 1, ADR 0020's residue
  witnesses, reused unchanged);
- the residue divisor's class `D` has **infinite order**, as shown by a certificate.

**How the decision is reached.**
1. **The divisor class.** The run computes `D = Σᵢ 2nᵢ·[(αᵢ, βᵢ) − ∞]` as a Mumford pair over
   `ℚ(√d)`, by Cantor's algorithm. The places come from ADR 0020's checked residue witnesses.
2. **The certificate:** one odd prime `p` with a degree-1 prime `𝔭` (`√d ↦ s`), integers `k`
   and `m`, and a **shift index** into a menu that the run computes from `P`. The menu is `0`
   plus the 2-torsion classes `(x − r, 0)`, one for each rational root `r` of `P`.
   - **Good reduction is not required** (v2, M-4). `P` must be `p`-integral with `lc(P)` a unit,
     so that `deg P̄ = 2g + 1` is odd.
   - **In the search, the run computes every `s` itself** (v2, M-1).
3. **The run computes** `B = red(kD + T)` and `E = red((k+m)D + T)`.
4. **The checker verifies:**
   - **`B` admissible mod 𝔭:** `1 ≤ deg u_B ≤ g`, `p`-integral, and `ū_B` with `deg u_B`
     distinct roots in `F_p` (so it is squarefree and split), none of them a root of `P̄`;
   - **`E ≡ B` mod 𝔭**, coefficientwise, with the same degree;
   - **`E ≠ B`.**
5. **Why that is infinite order.** `E − B ~ m·D`, and the shift cancels.
   - If `N·D` were principal for some `N ≥ 1`, then `N·(E − B)` would be too.
   - **The kernel theorem** (a p-adic "tiny Abel" theorem in residue discs) excludes that. It
     is proved in scratch Lean (`kernel_multi'`).
6. **Why that refutes elementarity.** An elementary integral gives `w` with
   `div(w) = M·D_res` (Trager's step, genus `g`), and `D_res ~ D`. That contradicts step 5.

**What is new against ADR 0020.**
- **No group law on a model and no Abel–Jacobi.** The genus-1 chain U3/U4/U6 (`E₁` torsion-free,
  the model, `toClass`) is replaced by:
  - Cantor's step relations (V1–V4);
  - descent to `ℚ(√d)` (V6);
  - the divisor facts (V8);
  - the kernel theorem (V7).
- **No totality claim.** Whether every non-torsion `D` has a certificate is **open** ("Decisions",
  item 3). The run searches within bounds the caller supplies.
  - **On exhaustion it refuses with `noCertificate b`.** That refusal is characterized exactly
    (V13, V14).
  - **The torsion side is decided by enumeration.** `torsionOrder` adds `D` once per step, for
    `n ≤ maxN`, and cites the least `n` with `(n·D).u = 1` (V17, V18).
    - It is complete within its bound, with no theorem needed.
    - Then `n·D` is principal, so the order **divides** `n` (v2, L-1).
  - **Where the refusals come from.** V19 and V20 state it unconditionally (v2, M-2).

**Corpus impact today: none.** The 2b scoping note finds no hyperelliptic genus-≥ 2 entry that
needs a refutation. This stage's value is generality: the kernel theorem replaces genus-specific
kernel lemmas. The path test is `∫ dx/((x − 1)√(x⁵ − x + 1))`, which is not a corpus entry.

**Plan:** J1–J5 (with J5j for descent, after J5b), **8,250–16,150 Lean lines**, about
**4,050** of them spiked in scratch. Stop triggers S1–S11, with caps of 32 working days
("Stages").

## Context

**The lead's decisions (2026-11-11 and 2026-11-12), in order:**
1. **Genus ≥ 2 goes ahead, on this track.** The first target is odd-degree hyperelliptic
   curves.
2. **The certificate requires a split `ū_B`.**
3. **Design (a):**
   - no totality claim for genus ≥ 2;
   - a bounded certificate search with a characterized `unknown`;
   - the torsion side by enumeration.
4. **The shifted certificate:** `T` comes from a menu the run computes from `f` (rule 9c). The
   open existence question is recorded.
5. **"Draft the J0 ADR now"** (2026-11-12). It is to cover:
   - the certificate with run-computed shifts;
   - the statement chain from the kernel theorem down to the divisor facts and Trager's step in
     genus `g`;
   - the characterized `unknown`;
   - the rule 9c table, the degenerate settings and the mutation spec;
   - the stages J1–J5 with stop triggers S1–S9;
   - the scratch work as evidence.

**ADR 0020** (genus 1, signed off as draft v2, milestone 1 built) proves infinite order on a
Weierstrass model: `m·S ∈ E₁(ℚ_p)`, and `E₁` is torsion-free. Its Abel–Jacobi step uses the group
law on the model.
- **Neither generalizes to genus ≥ 2 without a formal group of the Jacobian**, or a Néron model,
  or `Pic⁰`. Mathlib has none of these (spike report §1).
- **The spike's route avoids all three.** The genus-2 spike's own kernel lemma (its G3) was
  blocked.

## Sources (read for this ADR)

| source | what | how read |
|---|---|---|
| Coleman, "Torsion points on curves and p-adic Abelian integrals", *Annals* 121 (1985) (local, `sources/SOURCES.md`) | Thm 2.9 (the Addition Theorem, p.129); p.130 (`λ_ω` on a disc is the power-series primitive; Lemma 2.10 "still true even when `G_K` does not have good reduction"); Prop. 3.1 (p.131: `ι(P) − ι(Q)` torsion iff all `∫_Q^P ι*ω = 0`). **The tiny Abel theorem (J3): cf. Thm 2.9 / Prop. 3.1** (v2, L-2). The differences: Thm 2.9 assumes a smooth proper model on which Frobenius acts properly, and Prop. 3.1 assumes good reduction of the curve and the abelian variety; ours assumes neither. Coleman's proof uses the Néron model, ours residues in discs | page images (PDF pp.20–22) |
| Coleman, "Effective Chabauty", *Duke* 52 (1985) (local) | Lemma 2 (p.767; Newton polygon; our linear Newton step is its `k = 1`, and its `p = 2`, `n(1, ‖2‖) = 2` is our `p = 2` failure). **The kernel theorem (J4): cf. Prop. 5** (p.769; v2, L-2). The differences: Prop. 5 assumes `g ≤ p − 2` and all `g + 1` points in **one** non-Weierstrass disc, and gives every relation among them. Ours needs no bound on `g`, uses `d ≤ g` **distinct** discs with one point each, and gives one relation, `E − B` | page images (PDF pp.2–5) |
| Serre & Tate, "Good reduction of abelian varieties", *Ann. of Math.* 88 (1968) (local) | **Lemma 2, p.495**: reduction is injective on prime-to-`p` torsion. Background for the totality note only; **not used by any statement here** | page image |
| Cantor, "Computing in the Jacobian of a hyperelliptic curve", *Math. Comp.* 48 (1987) | composition and reduction of Mumford pairs | **unverified (from memory)**: not in `sources/`. Every relation used is a stated lemma (V1–V4), and V2 is prototyped against the library |
| Mumford, *Tata Lectures on Theta II* (local), Ch. IIIa | the `(u, v)` representation | **unverified**: not re-read for this draft; nothing depends on it beyond V1's definition of validity |
| ADR 0020, ADR 0011, ADR 0015 | the residue witnesses, stage 2a's places and realizations, `rischTor` | the repo at `9e51e78` |
| The spike (`spike/jacobian` `1791087`): `REPORT.md` §2.3, §5–§14, `NOTE-totality.md` | the argument, the scratch Lean, the data, the open question | this session's own work |

**The argument, in one paragraph** (*our reading*; spike report §2.3, proved in scratch).
- **The setting.** Let `B` have `d ≤ g` points, whose reductions are non-Weierstrass with pairwise
  distinct `x̄ᵢ`. Let `E` have one point in each of their residue discs, `E ≠ B`.
- **Suppose `N(E − B) = div(φ)`.** Write `φ = (A + By)/h`.
- **The divisor facts** say that on disc `i`:
  - `A + B·Yᵢ = (t − τᵢ)^M·uᵢ`;
  - `A − B·Yᵢ = t^M·uᵢ′`;
  - globally, `deg(A² − B²f) ≤ 2dM`.
- **The contradiction.** The residue theorem on `P¹`, through the trace, gives
  `Σᵢ Res(…) = 0`. The specialization lemma and a linear Newton step (`p ≥ 3`) turn this into a
  Vandermonde system in the `τᵢ`. That system forces `τ = 0`, so `E = B`.

## Scope

**In:**
- **The curves:** `y² = P`, `P ∈ ℚ[x]` squarefree, `deg P = 2g + 1`, `g ≥ 2`.
- **The residues:** as ADR 0020's, in `ℚ(√d)` with `d` a non-square, rank 1 (one `e`).
- **The certificate primes:** odd `p`, with `P` `p`-integral and `lc(P)` a unit mod `p`. For
  irrational residue data, also `p ∤ d` and `s² ≡ d`; for rational residue data, any odd `p`
  (v3). **Bad reduction is allowed** (v2, M-4): the kernel theorem needs only `deg P̄`
  odd and non-Weierstrass centres. The Appendix B control certifies `i0` at `p = 19`, which divides
  `disc(P)`.

**Out:**
- **Genus 1:** ADR 0020's, which runs first and is unchanged.
- **Even degree:** two points at `∞`, which needs a chart there. It is a later extension (spike
  §4).
- **Superelliptic curves:** later. Most of the 11 genus-2–4 entries have residues in larger
  fields.
- **Residue rank `≥ 2`, and residue fields of degree `> 2`.**
- **A totality theorem.** The open question is under "Decisions", item 3.
- **`p = 2`, a ramified `𝔭`, or a `B` whose reductions repeat an `x̄` or are Weierstrass.** These
  are refused and never silently extended (S6). The KEEP guards show why: at `p = 2`, a torsion
  divisor passes every other check.

## Decisions proposed

1. **The shifted certificate** (lead, 2026-11-12; spike §10–§11).
   - **The witnesses:** `p`, `s`, `k`, `m`, and the shift index.
   - **The residue witnesses are canonical** (v3, M-1′). `checkRes` requires `canonRes`: `d` is a
     squarefree integer, so there is one representative per quadratic field, and `gcd(nᵢ) = 1`.
     - **What that fixes:** `checkDivisor` constrains `d` only up to its square class, and
       `(nᵢ, e)` only up to `(c·nᵢ, e/c)`. So in v2 the producer chose the search space (through
       `d`) and the cited `D` (through `c`).
     - **What remains:** `D` is fixed up to sign. The sign is harmless: `−D` gives `ι`-images,
       which `admissible`, `congNe` and `torsionOrder` do not see.
     - **The guards:** the re-review's pairs (`d = −18`, `d = −261`, and the scalings by 2, 3 and 5)
       are now `badResidue`, and `n = −1` still certifies.
   - **For a rational residue class `D`, `d` plays no role** (v3, M-1′ option (a); `ratRes`).
     - **The rational case:** `ratRes` asks that the run's computed `D` (`resDiv`) have rational
       coefficients (v3 final, re-review L-2″ option (i)). That includes a Galois-stable `D` from
       irrational points. It is computed, so it gives the producer no lever, and `B` and `E` are
       then rational.
     - **The checker** drops `p ∤ d` and `s² ≡ d` in this case, and any `s` is accepted (`redQF`
       reads only real parts).
     - **The search** (`sqrtsFor`) tries every odd prime with `s = 0`.
     - **V8 needs no embedding of `ℚ(√d)` into `ℚ_p` here:** V6's rational clause gives `A`,
       `B₁ ∈ ℚ[x]`.
     - **The cost**, estimated before doing it and judged modest:
       - the draft: about 20 lines (`ratRes`, `sqrtsFor`, one disjunction in `checkJacPrime`, a
         clause in V6);
       - the build: about 100–250 more lines, in J5j (the rational clause) and J5b–J5h (V8's
         rational case);
       - the tests: about 10 guards flipped or added;
       - the forgeries: M4's and M5's evidence forgeries used rational data and were redone. M5
         has a new forgery on irrational data. For M4 none was found, and it is listed as
         `required` (below).
   - **In the search, `s` is not supplied** (v2, M-1). For irrational residue data, `sqrtsMod p d`
     computes every `s < p` with `s² ≡ d`: both degree-1 primes above a split `p`, and none for
     `p = 2` or for an inert or ramified `p`.
     - *Our reading:* with rank-1 residues, `e` is rational or lies in `ℚ·√d`. So Galois
       conjugation maps `D` to `±D`, and fixes the rational 2-torsion shifts.
     - So `(p, s)` certifies iff `(p, p − s)` does, with the same `(k, m, shift)`: the two
       reductions are `ι`-images, and `ι` preserves `u`.
     - So the second `s` adds no certificates. Its point is rule 9c, together with `canonRes`: the
       producer can no longer remove primes from the cited search. The guard pair `cIrr 1` /
       `cIrr 2` shows the symmetry on an irrational point.
     - **What the symmetry rests on** (v3, N-3′):
       - `checkDivisor`'s completeness (`#places = deg Dn`, the distinct roots of the rational
         `Dn`), which makes the residue points Galois-stable and gives `σ(e) = ±e`;
       - uniqueness of reduced representatives (the L-1 follow-up lemma), so that Cantor's outputs
         are `σ`-fixed or `ι`-images.
   - **Everything else is computed by the run:**
     - `D`, from the checked residue witnesses;
     - the menu `shiftMenu d P`, from `P`;
     - `B` and `E`, by Cantor over `ℚ(√d)`, with Bézout data from `CPolynomial.xgcd` (never
       supplied).
   - **`m` is not trusted.** Any `m ≥ 1` whose check passes is valid: a multiple of the true
     order passes, as the guard `m = 58` shows.
   - **The menu includes `0` explicitly when `P(0) = 0`.** `Poly.rationalRoots` misses the root 0;
     the shift-menu guard on `x⁵ + x` caught this.
2. **Three new definitions, J1–J3:** Mumford pairs and Cantor's algorithm, computable over any
   field with decidable equality. They are defined over `CPolynomial`, so the checker runs them
   under `#guard`, and V1–V4 state them through `CPolynomial.toPoly`.
3. **No totality claim; the `unknown` is characterized** (lead, design (a)).
   - **The refusals:**
     - `noCertificate b` (V13) means three things hold:
       - the residue witnesses passed `checkRes`;
       - `torsionOrder` found no `n ≤ b.maxN` with `n·D = 0`;
       - `searchJac b` found nothing, over every prime `p ≤ b.maxP`, every `s ∈ sqrtsMod p d`,
         every `k ≤ b.maxK` and every shift, with `m` computed by `ordMod` over `F_p` with fuel
         `ordFuel p g` (V14).
     - `torsion n` (V17, V18) cites the least `n` with `(citer n D).u = 1`, computed exactly.
       `n·D` is then principal, so the class's order divides `n`. That it equals `n` would need
       uniqueness of reduced representatives, which is a follow-up (L-1). The elementary or
       non-elementary verdict for torsion `D` belongs to ADR 0013 and ADR 0015, whose answers
       come first through `rischTor`.
     - **Both refusals are pinned unconditionally** (V19, V20; v2, M-2). Any `noCertificate b′`
       or `torsion n` answer comes after residue witnesses that passed `checkRes`, and after the
       run's own enumeration and search.
     - `badResidue`: the residue witnesses fail `checkRes`, so no `D` is cited (rule 9c).
   - **The open existence question, N(D) with shifts:** does every non-torsion `D` have some
     `(p, k, shift)` whose certificate passes? (spike §10.5)
     - It is **true on all 54 non-torsion divisors tested**.
     - It is **false without shifts**: the bielliptic `D_ell` is a counterexample.
     - It is **provable in principle** for geometrically simple `J` with `d = g`, from classical
       facts not in Mathlib (`NOTE-totality.md`).
     - It is **open in general**, and not found in the local corpus.
     - So no statement claims it.
4. **Reuse and replacement of ADR 0020** (detail under "Reuse and replacement").
   - **Reused unchanged:**
     - `TorCert`'s residue witnesses and `checkDivisor`;
     - `rischTor`, which runs first;
     - `QF` and `QF.fact_not_isSquare`;
     - `pInt` and `modP`;
     - stage 2a's places and realizations.
   - **Replaced for genus ≥ 2:**
     - U3/U4 (`E₁`, the model) are replaced by V7, V8 and V9;
     - U6 (Abel–Jacobi on the model) is replaced by V1–V4 and V6.
   - **Generalized:** U5 (Trager's step) becomes V5.
5. **New files only.**
   - **New code goes in `Risch/Jac/`.** The disc calculus goes in `Risch/Jac/Disc/`, ported from
     scratch `TinyAbel/`.
   - **No edits** to `Risch/Hyp/`, `Risch/HypK/`, `Risch/Tor/` or signed-off definitions (T4 as
     in ADR 0020).
   - **What the generalization of `Kind3`, `used_kind` and `place3_kind` needs** is restated in
     `Risch/Jac/Places.lean` for odd `n` (V5's sketch).
6. **Descent is a stated stage (J5j, V6, stop trigger S10).**
   - **Why it is needed.** Trager's step gives `w` in a realization over an arbitrary algebraically
     closed `C`. The divisor facts need `A`, `B` over `ℚ(√d) ⊂ ℚ_p`.
   - **What V6 says (v2, M-3: restated as the descent itself):**
     - **Hypotheses:** `E`, `B` valid, and `N·(E − B)` principal in one realization.
     - **Conclusion:** there are `A`, `B₁ : Poly (QF d)`, not both `0`, such that in **every**
       realization and through every `σ′`, `(A + B₁·y)/u_B^N` has divisor `N·(E − B)`.
     - V8 takes `C′ ⊇ ℚ_p` and clears denominators to get V7's `A`, `B`.
   - **The proof** (*our reading*) is linear algebra over `ℚ(√d)`. It needs J5b's `A + By`
     representation and the degree bound at `∞` first, so J5j comes after J5b (re-estimated under
     "Stages").
   - **This was not in the spike's J5 table.** It was found while writing the statement chain.
7. **The enumerations iterate** (v2, M-5).
   - **The mechanism.** `ordMod` and `torsionOrder` are `firstZero`: one `cadd` per step, with fuel
     and early exit. No list of candidates is built.
   - **The fuel for `ordMod`** is `ordFuel p g = (⌊√p⌋ + 2)^(2g)`, at least the Weil bound
     `(√p + 1)^(2g)` on `#J(F_p)`. It is untrusted: any fuel is sound, and V14 cites the computed
     value.
   - **Why.** v1's `List.range (p^(2g+2))` was measured by the review at about 43 bytes per
     element: about 6.4 GB for genus 2 at `p = 23`, and about 35 GB for genus 3 at `p = 13`.
   - **The guards:** a genus-3 run, and `ordMod` at `p = 23`.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| J1 | `MP`, `MP.zero`, `MP.neg`, `MP.Valid`, `monicize` | a Mumford pair `(u, v)` over a field; validity: `u` monic, `deg v < deg u` (or `v = 0`), `u ∣ P − v²` |
| J2 | `compose`, `reduceStep`, `reduce`, `cadd` | Cantor's composition (Bézout data by `xgcd`, computed), one reduction step `u′ = (P − v²)/u` (monic), `v′ = −v mod u′`; reduction to `deg u ≤ g` with fuel; addition |
| J3 | `cnsmul`, `czsmul`, **`citer`, `firstZero`** (v2) | `n·D` by double-and-add (`Nat.bits`); `n ∈ ℤ` through `MP.neg`; `n·D` by `n` successive additions; the least `1 ≤ n ≤ fuel` with `(citer n).u = 1`, one `cadd` per step |
| J4 | `polyQF`, `polyQ`, `genus`, `resDiv` | `P` over `ℚ(√d)` and `ℚ`; `g = (deg P − 1)/2`; the residue class `Σᵢ 2nᵢ·[(αᵢ, βᵢ) − ∞]` from ADR 0020's places |
| J5 | `shiftMenu` | `0`, then `(x − r, 0)` for each rational root `r` of `P` (`0` explicitly when `P(0) = 0`, then `Poly.rationalRoots`, deduplicated) |
| J6 | `JacPrime`, `JacCert` | witnesses only: `p`, `s`, `k`, `m`, the shift index; ADR 0020's `TorCert` (its `pr`, genus 1's prime, is unused) |
| J7 | `redQF`, `redCoeffs`, `evalList` | `a + b√d ↦ a + b·s mod p` when `p`-integral; coefficient lists mod `𝔭`; Horner |
| J8 | `admissible`, `congNe` | `B` admissible mod 𝔭 (above); `E ≡ B mod 𝔭` (same degree, `p`-integral, coefficientwise), `E ≠ B` |
| J9 | **`canonRes`, `ratRes`** (v3; `ratRes` keyed on the computed `D`, v3 final; proofs of `checkRes … = true` decide `Squarefree` through `Nat.squarefree_iff_nodup_primeFactorsList`, since the kernel cannot reduce `decide (Squarefree n)`, re-review N-2″), `checkRes`, `baseB`, `baseE`, `checkJacPrime`, `checkJac` | canonical residue witnesses (`d` a squarefree integer, `gcd(nᵢ) = 1`); rational residue data; the residue part (stage 2a's `checkCurve`, `deg P` odd and `≥ 5`, `checkSrcH`, `checkDivisor`, `d` a non-square, v3 `canonRes`); `B`, `E` computed; the prime (`p` an odd prime; unless `ratRes`, `p ∤ d` and `s² ≡ d`; `P` `p`-integral, `lc(P)` a unit (v2: the Bézout pair's integrality is dropped, M-4), `m ≥ 1`, the shift in range, `admissible`, `congNe`) |
| J10 | `SearchBounds`, `JacRefuse`, `JacResult` | the bounds `maxP`, `maxK`, `maxN`; refusals `noResidue`, `badResidue`, `torsion n`, `noCertificate b`, `checkFails`, with docstrings giving their computational meaning (v2, L-1); answers `base`, `notElementaryJac c h`, `refused` |
| J11 | `torsionOrder`, `ordMod`, **`ordFuel`, `sqrtsMod`, `pbarPoly`** (v2), **`sqrtsFor`** (v3: `[0]` at every odd `p` for rational data), `redMP`, `searchJac`, `rischJac` | the torsion enumeration and `m` by `firstZero`; the Weil-bound fuel; every square root of `d` mod `p` (empty for `p = 2`, inert, ramified); `P̄`; **the bounded search and the run are provenance bodies** (rule 9c: they fix which sub-problems are searched and cited). v2: no producer `prodS`; the search runs over every `s ∈ sqrtsMod` (M-1) |
| J12 | `JacResult.Holds`, `ptcG`, `HasDivG`, `mpDiv` | `notElementaryJac`: `hasGen = false` and no elementary integral with any constants (ADR 0011's E7, as ADR 0020's T7); refusals claim nothing. The model-free divisor language: a place's point, "`h` has divisor `D`" at stage 2a's used places, and the divisor of a Mumford pair through `σ : ℚ(√d) → C` |
| — | `checkCurve_of_checkRes`, `checkCurve_of_checkJac` | proved helpers (the curve check inside `checkRes`, `checkJac`) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| V1 | `cadd_valid` | Cantor addition of valid pairs is valid and reduced (`deg u ≤ g`), for `deg P = 2g + 1` | J5a |
| **V2** | `reduceStep_div` | one reduction step: `div(reduceStep D) − div(D)` is principal (`(y + v)/u`), for valid `D` with `deg u > g`, in every realization, through any `σ` | J5a |
| **V3** | `compose_div` | `div(D₁) + div(D₂) − div(compose D₁ D₂)` is principal | J5a |
| V4 | `chain_div` | for a checked certificate, `m·D − (E − B)` is principal (the shift cancels) | J5a |
| **V5** | `trager_step_odd` | an elementary integral gives `M ≥ 1`, `w` with divisor `M·D` (ADR 0020's U5, odd degree `2g + 1`); v2 (N-3): on `checkRes` alone | J5 (Trager) |
| **V6** | `principal_descent` | **v2 (M-3):** for valid `E`, `B` (**v3, L-1′:** with `u_E`, `u_B` coprime to `P`), `N·(E − B)` principal in one realization ⇒ `A`, `B₁` over `ℚ(√d)`, not both 0, with `(A + B₁y)/u_B^N` of divisor `N·(E − B)` in **every** realization, through every `σ′`; **v3:** rational `E`, `B` ⇒ `A`, `B₁` can be taken rational. **Amended at the build (signed off 2026-11-13):** `Odd (pdeg inp.P)` added; the coprimality hypotheses dropped (unused) | **J5j (after J5b)** |
| **V7** | `kernel_padic` | the kernel theorem over `ℤ_p`, `p` odd, in Mathlib terms (from `kernel_multi'`) | J1–J4 |
| **V8** | `divisor_facts` | for a checked certificate, `N·(E − B)` principal with `N ≥ 1` ⇒ `False` (V6's `A`, `B₁` over `ℚ(√d) ⊂ ℚ_p`, then V7) | J5b–J5h |
| V9 | `checkJac_infinite_order` | for a checked certificate, `N·D` is never principal, `N ≥ 1` (V4, V8) | J5i |
| V10 | `checkJac_not_elementary` | a checked certificate ⇒ no elementary integral (V5, V9) | J5i |
| V11 | `rischJac_sound` | every answer holds in every realization over `K`, for every producer and every bound | J5i |
| V12 | `rischJac_base` | `rischTor`'s non-refused answers are kept | J5i |
| **V13** | `rischJac_noCertificate_iff` | with checked residue witnesses: `noCertificate b` ⇔ `torsionOrder = none` ∧ `searchJac = none` | J5i |
| **V14** | `searchJac_none_iff` | **v2 (M-1):** `searchJac = none` ⇔ for every prime `p ≤ maxP`, **every `s ∈ sqrtsFor p inp res`** (v3), `D̄`, its computed `m` (fuel `ordFuel`), every shift and every `k ≤ maxK`, `checkJac` fails | J5i |
| V15 | `checkJac_consistent` | a checked certificate never coexists with a checked `integralLogK` | J5i |
| V16 | `exists_realization_jac` | realizations exist (ADR 0015's) | J5i |
| **V17** | `rischJac_torsion_iff` | with checked residue witnesses: `torsion n` ⇔ `torsionOrder = some n` | J5i |
| **V18** | `torsionOrder_spec` | `torsionOrder = some n` ⇔ `n` is the least `1 ≤ n ≤ maxN` with `(citer n D).u = 1`; and then `n·D` is principal in every realization, so the order **divides** `n` (v2, L-1) | J5i |
| **V19** | `rischJac_noCertificate_src` | **v2 (M-2), unconditional:** `noCertificate b′` ⇒ `b′ = b`, `rischTor` refused with `r`, and some `res` from `prodR` passed `checkRes`, with `torsionOrder = none` and `searchJac = none` | J5i |
| **V20** | `rischJac_torsion_src` | **v2 (M-2), unconditional:** `torsion n` ⇒ `rischTor` refused, and some `res` from `prodR` passed `checkRes`, with `torsionOrder = some n` | J5i |
| **V21** | `kernel_padic_nonvacuous` | **v2 (L-3):** V7's hypotheses are satisfiable with `τ = 0` (the `E = B` instance on `x⁵ − x + 1` at `p = 3`, `A = x − 1`, `B = 0`, `u = u′ = 1`): only `τ ≠ 0` fails | J4 |

**Proof sketches** (*our reading*).
- **V1:** the classical invariants, as polynomial identities on `CPolynomial.toPoly`, each step
  checked against `MP.Valid`.
  - The degree bound comes from `deg u′ ≤ max(2 deg v, 2g + 1) − deg u`.
  - The fuel `deg u₁ + deg u₂ + 1` suffices, because each step lowers `deg u` by at least 2 while
    `deg u > g`.
- **V2:** **prototyped against the library** (`j5a/Reduction.lean`, 278 lines, compiled against
  `Risch.*` at `9e51e78`, no `sorry`; spike §14).
  - **The identity:** `div((y + v)/u) = div(u′, v′) − div(u, v) + (deg u − deg u′)∞`, place by
    place, with multiplicities.
  - **The kinds of place:** `ord_ordinary`, `ord_weierstrass`, `ord_infinity` and the
    `ord_place_*` forms over the library's `Place`.
  - **Controls:**
    - a repeated root (order `−2`, not `−1`);
    - a Weierstrass point (the `y` term's order 1);
    - `∞` with `2 deg v > n` (order 4, not 5).
- **V3:** the same method for `u = u₁u₂/d²`: `h = d(x)` from the gcd, and `v` from the Bézout
  data. It is **not yet prototyped**; S7 guards it.
- **V4:** induction over `Nat.bits` (double-and-add), using V2 and V3 at each `cadd`, and V1 for
  validity. `E − B = (k + m)D + T − (kD + T)`, so the shift `T` cancels.
- **V5:** ADR 0020's `trager_step` with the residues kept. The genus-1 dependence measured in
  spike §13.2 is:
  - `Kind3`, `used_kind` and `place3_kind` assume `pdeg = 3`;
  - `checkTor` is used as the curve check.

  Both are restated for odd `2g + 1` in `Risch/Jac/Places.lean`. Stage 2a's `Place` is already
  genus-generic, and the residue at `∞` vanishes for any odd degree (`res_place3`'s
  anti-invariance argument).
- **V6** (J5j, after J5b; v2 restated).
  - **The function.** `φ` has divisor `N·(E − B)`, so `φ·u_B^N` has no affine poles. By J5b it is
    `A + B₁y` with `A`, `B₁` over `C`.
  - **The space** (v3, from the re-review's L-1′). `φ·u_B^N` lies in the Riemann–Roch space of
    `N(deg u_E + deg u_B)·∞ − N·E − N·ιB`, a divisor of degree 0. So the space is at most
    1-dimensional, and exactly 1-dimensional when `N(E − B)` is principal.
  - **The linear system over `ℚ(√d)`** (corrected in v3, L-1′). The conditions are:
    - `A ≡ −B₁·v_{E,N} (mod u_E^N)` (vanishing to order `N` on `E`) and `A ≡ +B₁·v_{B,N}
      (mod u_B^N)` (vanishing on `ιB`, where `y = −v_B`); signs corrected in v3 final (re-review
      L-1″), as V7's `hU`, `hι` read them, where `v_{E,N}` and
      `v_{B,N}` are the **Newton lifts** of `v_E` and `v_B` to square roots of `P` mod `u_E^N` and
      `u_B^N`. They exist because `u_E` and `u_B` are coprime to `P` (V6's v3 hypotheses);
      `v_E` alone is wrong for `N ≥ 2`;
    - the degree bound at `∞` (J5f): `deg(A² − B₁²P) ≤ N(deg u_E + deg u_B)`.

    Its coefficients are in `ℚ(√d)`, or in `ℚ` when `E` and `B` are rational (the v3 rational
    clause).
  - **Weierstrass points are excluded** by the coprimality hypotheses (v3, L-1′). V8 derives them:
    admissibility makes `ū_B` coprime to `P̄`, and `E ≡ B` gives the same for `ū_E`.
    **(Superseded at the build, 2026-11-13:** the coprimality hypotheses were dropped, and this
    sketch was replaced by the route in "Amendment during the build: V6".)
  - **The rank of a linear system is field-independent.** So a nonzero solution over `C` gives one
    over `ℚ(√d)`, or over `ℚ`.
    - **The Mathlib route** (`#check`ed, rule 1): `LinearMap.tensorKerEquiv`. The kernel of a
      linear map commutes with base change along a flat extension, and a field extension is flat.
    - **For a square subsystem:** `Matrix.exists_mulVec_eq_zero_iff` (a nonzero kernel ⇔
      `det = 0`), with `RingHom.map_det`.
  - **Every realization.** The same polynomial identities, mapped by any `σ′`, give the divisor in
    any realization, by the place computations of V2.
- **V7** follows from scratch `kernel_multi'` (`TinyAbel/J1Small.lean`):
  - `y₀ᵢ := Yᵢ(0)`, and `branch_unique` identifies `Yᵢ` with the spike's `branch`;
  - `τ ∈ (p) ⇔ toZMod τ = 0` by `PadicInt.ker_toZMod` (`#check`ed);
  - `IsUnit uᵢ` gives the inverse `vᵢ`.
- **V8** (J5b–J5h; spike §12.2's layers). The steps:
  1. V6 gives `A`, `B₁` over `ℚ(√d)`. Map them by Hensel's `√d ∈ ℤ_p` with `√d ≡ s`; any
     realization over `C′ ⊇ ℚ_p` reads the divisor.
     - **Rational residue data** (v3): `E` and `B` are rational, so V6's rational clause gives
       `A`, `B₁ ∈ ℚ[x]`, and no embedding of `ℚ(√d)` is used. `d` may be inert or ramified at `p`.
     - **The coprimality hypotheses** come from admissibility and `E ≡ B`.
  2. (J5b is used inside V6.)
  3. J5g makes `(A, B₁)` primitive in `ℤ_p[x]`. Bad reduction is harmless here: by the review's
     reading (M-4), `Ā + B̄Ȳᵢ ≢ 0` because `y² = f̄` with `deg f̄` odd is irreducible, and squarefree
     `f̄` is never used.
  4. J5c–J5e turn orders into `(t − τᵢ)^M ∣ A + BYᵢ`, using `evz`, `factor` and `dvd_of_derivs`
     (all proved in scratch).
  5. J5f gives the degree bound.
  6. J5h:
     - the centres come from `ū_B`'s roots, lifted by Hensel (split and squarefree:
       admissibility);
     - the `τᵢ` come from `E`'s points in those discs (`E ≡ B`);
     - `τ ≠ 0` because `E ≠ B`.
  7. Then V7.
- **V9:** if `N·D = div(w)`, then V4 gives `N·m·D − N·(E − B)` principal, so `N·(E − B)` is
  principal. V8 excludes that.
- **V10:** V5 with `σ`; `D_res ~ D` by the `[ιPᵢ] ~ −[Pᵢ] + 2∞` step (`x − αᵢ`); then V9.
- **V11–V20:** as ADR 0020's U7–U11.
  - V13, V14, V17–V20 unfold `rischJac`, `searchJac`, `sqrtsMod` and `firstZero` (`findSome?`,
    `find?`, induction on the fuel).
  - V18's second half is the chain of V2 and V3 over `citer`'s additions, against `MP.zero`.
- **V21:** `x₀ = 1` (`f(1) = 1`, a unit); `Y` from `exists_branch`; `A = X − 1`, so
  `A(1 + t) = t = (t − 0)·1`; `B = 0`; `deg A² = 2 ≤ 2·1·1`.

## Reuse and replacement (ADR 0020)

| ADR 0020 | here | how |
|---|---|---|
| T3 `TorPlace`, `TorCert`, T4 `checkDivisor`, `cr`, `Dn` | J6, J9 | **reused unchanged** (the residue witnesses and their check); `TorCert.pr` unused |
| T6 `rischTor`, T5 `TorResult` | J11 | **reused**: `rischJac` runs it first and keeps its non-refused answers (V12) |
| `QF`, `QF.fact_not_isSquare`, `pInt`, `modP` | everywhere | reused |
| U5 `trager_step` | V5 | **generalized** (odd degree; the place classification restated) |
| T2 `Model`, `addPt`, `nsmulPt` (the model and its group law) | J1–J3 | **replaced** by Mumford pairs and Cantor |
| U1, U2 (`model_spec`, `toPoint_addPt`) | V1–V4 | **replaced** (step relations instead of a group isomorphism) |
| U3 `kernel_torsion_free`, U4 `checkTor_infinite_order` | V7, V8, V9 | **replaced** (the kernel theorem in residue discs) |
| U6 `abel_jacobi` | V4, V6 | **replaced** (the chain of step relations, plus descent) |
| U7–U11 | V11, V12, V15, V16 | same shape |
| — | V13, V14, V17–V20 | **new**: the characterized refusals |

## Evidence: the scratch work (backup branch `spike/jacobian`)

**Pins (v2, L-4):**

| evidence | path on `spike/jacobian` | first at | unchanged through |
|---|---|---|---|
| the spike report, notes, GP experiments, `TinyAbel/`, `j5a/` | `spike/jacobian/{REPORT.md, NOTE-*.md, exp/, lean/, j5a/}` | `1791087` (`j5a/Reduction*` last changed there) | `7efc90b` |
| draft v1's scratch (draft, tests, specs, forgery searches F1–F9) | `spike/jacobian/adr23/` | `38a6f29` | `5651d7a` (v1 plus the lead's answers) |
| draft v2's scratch (forgery searches F10–F12, the M6 search `forge6/`, the review's provenance script) | `spike/jacobian/adr23/` | `7efc90b` | `049942a` |
| draft v3's scratch (forgery searches F13–F15, the re-review's provenance script, the v2 copies) | `spike/jacobian/adr23/` | `049942a` | — |

- **The branch** adds only `spike/jacobian/`, outside `Risch/`, on top of `main`. It is never
  merged.
- **What it holds:**
  - `REPORT.md` (§1–§14);
  - `STATUS-2026-11-12.md` and `NOTE-totality.md`;
  - the GP experiments `exp/t1–t8*`;
  - the Lean.
- **All the scratch Lean is `sorry`-free, with standard axioms only.**

| file(s) | lines | proves | feeds |
|---|---|---|---|
| `TinyAbel/Series`, `Decay`, `Poly`, `Main` | 975 | `res`, `resP`, `Dist`, the telescoping estimate, `tiny_abel` | J1, J3 |
| `TinyAbel/Spec`, `SpecMulti` | 465 | the specialization lemma, one and several discs (`spec_lift_multi`) | J2 |
| `TinyAbel/Trace`, `ResidueMulti` | 506 | the residue theorem through the trace, one and several discs (INF-6 partial fractions, INF-9 resultant coprimality reused) | J2 |
| `TinyAbel/Kernel`, `NewtonMulti`, `KernelMulti` | 633 | `newton`, `newton_multi`, `vdm_iso` (Vandermonde via the adjugate), `kernel_multi` | J4 |
| `TinyAbel/J1Small` | 142 | `exists_branch`, `branch_unique` (Mathlib's Hensel instance), `Wo` inverses, **`kernel_multi'`** | J1, J4, V7 |
| `TinyAbel/DivisorBridge` | 177 | `evz` (evaluation hom), `factor` (Weierstrass division), `dvd_of_derivs`, `X_pow_dvd_iff_derivs` | J5c–J5e |
| `TinyAbel/*Tests` (6 files) | 636 | controls, e.g. `no_branch_p2` (no square root of `1 + t` in `ℤ₂⟦t⟧`), `derivs_last_needed` | — |
| `j5a/OrdYV`, `OrdYVCtl` | 123 | `ord_q(y − v)` at ordinary places, **against the real library** (`Place.phi`, `phi_y`, `phi_psi`) | J5a |
| `j5a/Reduction`, `ReductionTests` | 390 | **V2's identity at every place kind**, with multiplicities, against the library | J5a, V2 |
| **total** | **≈ 4,050** | | |

**Data** (`exp/t8*`; spike §10). The certificate search was run on 54 non-torsion divisors:
- genus 1 (5), random genus 2 (20), split genus 2 (7), random genus 3 (10), bielliptic genus 3
  (10), and §2.4's 2;
- **every one got a certificate.** Shifts were needed for the 5 bielliptic `D_ell`, and for one
  random genus-3 curve;
- **in every family, every E-check failure had `d < g`**, and every admissible `d = g` base
  divisor passed;
- **sizes of `E`:** median 3,451 digits in genus 2 (maximum 290k), and 10.5k in genus 3 (maximum
  about 1M at `p = 13`). The shifted bielliptic certificates are 16–823 digits.

**Genus-1 contrast:** every good odd prime with `m_p ≥ 3` certifies, at `k = 1` or `2`. In genus
≥ 2 none of the steps that make this automatic holds.

## The certificates and their sizes (untrusted)

- **The path test** (Appendix B) is `y² = x⁵ − x + 1` with `D = 2·[(1, 1) − ∞]`, `d = −2` (the
  residue is rational), and `(p, s, k, m, shift) = (3, 1, 2, 29, 0)`.
  - `B = (x² − 9x + 8, 26x − 27)`; PARI/GP agrees (`~/scratch/adr23/path.gp`).
  - `m = 29` is `D̄`'s order mod 3. `ordMod` computes it, and `searchJac ⟨3, 2, 60⟩` finds the
    certificate.
  - Draft and tests compile in 29 s, 3.6 GB peak (most of the memory is importing `Risch`; most
    of the time is the M31 guard, which checks 80 shift-0 certificates).
- **A shifted certificate** (path test 2): `y² = x⁵ + x⁴ − x`, `D = 2·[(1, 1) − ∞]`, `d = −1`.
  Within `p ≤ 13`, `k ≤ 1`, only the shift `T = (x, 0)` certifies: `(13, 5, 1, 7, 1)`.
  `searchJac` finds it, and the run answers `notElementaryJac`.
- **An irrational residue point** (v2): `(−2, √−29)` on `y² = x⁵ − x + 1`. Both primes above 3
  (`s = 1`, `2`) certify with `(k, m) = (2, 29)`, and `s = 0` fails.
- **A bad-reduction prime** (v2, M-4): `i0` at `p = 19`, which divides `disc(P) = 2869`, with
  `(s, k, m) = (6, 2, 230)`. v1's Bézout conjuncts would have rejected it.
- **Genus 3** (v2, M-5): t8's g3-3, `y² = x⁷ − 2x⁶ + 2x⁵ − 2x⁴ + x³ + x² + 2x + 4`,
  `D = 2·[(0, 2) − ∞]`, `d = −2`.
  - The certificate is `(3, 1, 2, 25, 0)`.
  - The whole run (the torsion enumeration to 30, the search, the check) took 7.2 s and
    3.47 GB peak, most of it importing `Risch`.
- **Draft and tests** compile in 26 s, 3.48 GB peak.
- **Sizes grow** roughly like `m²`, with `m ≲ (√p + 1)^{2g}`. S5 is the trigger.
- **The producer note** (v2, N-2): `redQF` requires both coordinates `a`, `b` of `a + b√d` to be
  `p`-integral. So a coefficient that is `𝔭`-integral but not `𝔭̄`-integral (`p` split) makes
  `redCoeffs` fail. This is conservative and sound, a completeness limit only. Cantor's `B` over
  `ℚ(√d)` can have such coefficients, so the producer should try the next `k` or shift.
- **The producer order** (decision record): smallest `p` first, then `d = g`, then the shifts.

## Corpus impact

- **None today.** No corpus entry is a genus-≥ 2 hyperelliptic integrand that needs a refutation
  (2b scoping note).
- **J5i's corpus step** is therefore a set of synthetic tests, as `#guard`s with sizes measured
  against S5 and S11: the path tests, the torsion control, and a few t8 curves. Genus 3 is already
  in Appendix B.
- **Rule 14** still applies to any future entry (T3 as in ADR 0020).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | of which spiked | timebox |
|---|---|---|---|---|
| J0 | this draft; checklist; review; sign-off | ~1,000 (draft and tests) | — | 3 days |
| J1 | disc calculus: branches `Yᵢ`, `res`, `resP`, `Dist`, Weierstrass factorizations (Mathlib), log-growth series | 1,200–2,500 | ~1,100 | 3 days (port) |
| J2 | the residue theorem through the trace; the specialization lemma (several discs) | 1,000–2,000 | ~970 | 3 days (port) |
| J3 | the tiny Abel theorem: telescoping, the estimate | 500–1,200 | in J1's files | 1 day (port) |
| J4 | the kernel theorem: linear Newton, Vandermonde, `kernel_multi'`, V7; **V21, the non-vacuity witness** (v2, L-3) | 450–1,000 | ~775 | 2 days (port, the J5g refactor) |
| J5a | V1–V4: Cantor's validity and step relations, the chain (V2 prototyped; V3 not) | 1,300–2,650 | ~510 | 6 days |
| J5 (Trager) | V5: `Kind3`, `used_kind`, `place3_kind` for odd `n`, model-free `HasDivG` | 200–450 | — | 2 days |
| J5b–J5h | V8: `A + By`, orders from derivatives, the expansion hom, p-adic divisibility, the degree bound, primitivity, Hensel for the centres and `τᵢ`; v3: the rational case, with two obligations (re-review N-3″): a lemma that Cantor's operations preserve "imaginary part 0" (so that `ratRes` gives V6's rational hypothesis on `E`, `B`), and a `σ′ : ℚ(√d) →+* C′`, which exists because `C′ ⊇ ℚ_p` is algebraically closed, even when `d` is inert or ramified at `p`. **Build-stage debts (harness rule 7):** remove the M6 conjunct (`P` `p`-integral), and separately the M4 conjunct (`p ∤ d`), confirm V8's proof fails each time, and record the results | 1,150–2,450 | ~180 | 6 days |
| **J5j (after J5b; v2, M-3)** | V6: descent to `ℚ(√d)` (the linear system with the Newton-lifted `v_{E,N}`, `v_{B,N}`, field independence by `LinearMap.tensorKerEquiv`, every realization); v3: the rational clause | 550–1,300 | — | 3 days |
| J5i | V9–V20; `Risch/Jac/Check.lean`, `Run.lean`; the default `SearchBounds` in the runner; producer (Python, untrusted) and tests; `Test/JacSignedOff.lean` | 900–1,600 | the draft | 3 days |
| **total** | | **8,250–16,150** (J0's ~1,000 included; v3: +100–250 for option (a); v2's lower total was misadded as 8,100, it was 8,150, N-2′) | **~4,050** | **caps 32 working days** |

**Build-stage verification of the `required` listing (lead, 2026-11-12; harness rule 7).** At
J5b–J5h, once V8 (`divisor_facts`) is proved:
1. remove the M6 conjunct (`P` `p`-integral) from `checkJacPrime`;
2. confirm that V8's proof fails, and say where (expected: where V7 is applied with
   `f : Polynomial ℤ_[p]`, which needs `P`'s coefficients in `ℤ_p`);
3. restore the conjunct, and record the command, the error and the result in this ADR.

If V8's proof still goes through without it, the `required` listing was wrong. That is a stop
(S4): report, and the lead decides whether M6 becomes equivalent or the statement changes.

**Merges:** J1–J4 at a milestone through `gate_merge.sh` (the kernel theorem standalone, with no
run integration; the lead's answer 3). Then J5a with J5 (Trager), then J5b–J5h with J5j (J5j after
J5b), then J5i.

**Stop triggers** (S1–S6 from spike §4; S7–S9 from §12.2; S10 and S11 new):
- **T0:** no library code before sign-off.
- **S1 (J1):** if porting the disc calculus exceeds 1.5× its scratch size, or Mathlib's Weierstrass
  API changes under the pinned version, stop. Option: truncated polynomial versions with explicit
  error terms.
- **S2 (J3):** if the estimate's port is not closed in 2 days, stop and report.
- **S3 (J2):** if the specialization lemma exceeds 2,000 lines, stop. Option: restrict `B` to
  `d = 1` first.
- **S4:** a false statement, or a numerical counterexample, means stop and report (as ADR
  0020's T6).
- **S5 (sizes):** if a test certificate needs `E` above about 20,000 digits, or a test file exceeds
  300 s or the 6,144 MB cap, stop and revisit the producer's order (smallest `p`, `d = g`). v2: S5
  covers the run's own cost too. `searchJac` and `torsionOrder` run inside `rischJac`, not in an
  untrusted producer.
- **S6:** `p = 2`, a ramified `𝔭`, or a `B` whose reductions repeat an `x̄` or are Weierstrass:
  refused, never silently extended.
- **S7 (J5a):** if the genus-`g` generalization exceeds 3,000 lines, or needs a Riemann–Roch-type
  statement, stop. **V3** is the unprototyped piece: if its place-by-place proof exceeds 800
  lines, stop with options:
  1. a composition that only adds a point of `B̄`'s support at a time (`d = 1` steps);
  2. replace V3 by V2 alone, composing through `u₁u₂` and reducing.
- **S8 (J5b):** if `A + By` needs integral-closure theory beyond places, stop.
- **S9:** if a divisor fact is false as stated (a counterexample from the run's actual `φ₀`, or
  GP data), stop.
- **S10 (J5j, new):** if descent needs more than linear algebra (Galois descent, Hilbert 90), or
  exceeds 1,300 lines (the top of J5j's estimate, as the re-review notes in N-1″: the estimate is
  tight by design, and S10 stops it there) (v2: re-estimated with J5j after J5b; v3: with the rational clause), stop with
  options:
  1. state V8 for realizations over `C ⊇ ℚ_p` only, and restrict V10 and V11 to such `C`. This
     weakens the meaning, and needs the lead's decision;
  2. carry `A`, `B` as untrusted witnesses over `ℚ(√d)` in the certificate. This is a witness,
     not problem data, but makes the certificate unbounded in size.
- **S11 (J5i, new; v2, M-5):** if the J5i guards on a genus-3 curve exceed T5's memory cap (6,144
  MB), or 300 s, stop and revisit `searchJac`'s bounds and `ordFuel`. Appendix B's genus-3 run
  today takes 7.2 s and 3.47 GB.
- **T3 (rule 14), T4 (no edits outside `Risch/Jac/`), T5 (time and memory per test file):** as in
  ADR 0020.

## Open questions for the lead (answered by the lead, 2026-11-12)

1. **Totality.** Decision 3 makes no totality claim. Is the characterized `noCertificate b`, with
   V13 and V14, the wanted form? Or should `searchJac`'s bounds be fixed constants rather than
   caller-supplied?
2. **The torsion refusal.** For torsion `D`, the run refuses with `torsion n` and leaves the
   verdict to ADR 0013/0015's producers. Is that right, or should the run call their checkers
   with the computed `n`?
3. **J1–J4 as a standalone first milestone** (spike §4's recommendation): merge the kernel
   theorem before any run integration?
4. **The good-reduction conjuncts: keep or drop?** `P` `p`-integral (M6) and the Bézout `t`
   `p`-integral (M9; with M8, which is equivalent given it, this says `P̄` squarefree) **survive
   the mutation run**, and no forgery was found ("Mutation controls").
   - *Our reading:* the kernel theorem as proved (`kernel_multi'`) assumes `Odd (deg f̄)` and
     non-Weierstrass centres. It does not assume `f̄` squarefree.
   - So the squarefree conjunct may be unnecessary for soundness. That would only be confirmed
     when V8's proof is written.
   - The draft keeps all three, as conservative and cheap. Dropping them would admit primes
     dividing the discriminant.
   - `lc(P)` a unit (M7) is needed: the KEEP guard's `P̄` has even degree.

**The lead's answers (2026-11-12):**
1. **Caller-supplied bounds**, as drafted (V13, V14 unchanged). **J5i records a fixed default
   `SearchBounds` in the runner**, for reproducibility. *Our proposal*, to be fixed at J5i from the
   t8 data: `maxP = 31`, `maxK = 12`, `maxN = 60`.
2. **Keep the torsion refusal citing `n`** (V17, V18 unchanged). Calling ADR 0013/0015's checkers
   with the computed `n` is recorded under "Follow-ups".
3. **Yes: J1–J4 (the kernel theorem, standalone) is the first milestone**, merged through
   `gate_merge.sh` before any run integration (as under "Stages").
4. **Keep M6 and M9 as defensive checks, pending the review's verdict.**
   - **Superseded by the lead's v2 brief (M-4):**
     - **M8 and M9 are dropped:** they are not needed for soundness, and dropping them adds
       completeness. The honest control is at `p = 19`.
     - **M6 is kept,** with an evidence forgery to be searched for within a one-day timebox;
       if none is found, the lead decides.
     - **M7 is kept.**
   - The outcome is under "Mutation controls".

## Toward general curves (recorded; not in this ADR's scope)

This ADR is limited to odd-degree hyperelliptic curves. Below, for each part of the chain, is how
much depends on that, and what a general curve `F/K` would need, `F` a function field of genus
`g` with `x : F → K(x)` separable of degree `n`. Everything here is *our reading*, from spike
report §1–§4. Nothing in it is a decision.

| part | here (odd-degree hyperelliptic) | for general curves |
|---|---|---|
| **the kernel theorem** (J1–J4, V7, V21) | discs around non-Weierstrass points; branches `Yᵢ` with `Yᵢ² = f(xᵢ + t)` | **largely general.** Disc calculus is local in a uniformizer `t = x − xᵢ` wherever `x` is unramified mod `p` at the disc centres. The residue theorem goes through the **trace** `Tr_{F/K(x)}`, which exists for any finite separable `x`. The Newton and Vandermonde steps are per disc. The specialization lemma uses the **norm**; `A + By` becomes coordinates on an integral basis `ω₁, …, ωₙ` of `O_F` over `K[x]`, and the degree bound becomes a bound on the norm's degree |
| **divisor arithmetic** (J1–J3, V1–V4: Cantor) | Mumford pairs, Cantor's composition and reduction, with each step's divisor identity proved place by place (V2, V3) | **specific; replaced.** The producer would use Hess's reduction (Hess 2002, Thm 5.1 and §8: `L(D)` from the finite and infinite maximal orders, and unique reduced representatives). The checker would verify each step `D₁ + D₂ = D₃ + div(h)` with `h` a **witness** (rule 9c: the divisors are computed and `h` is checked). It needs no group law and no uniqueness (spike §3) |
| **places and `HasDivG`** (stage 2a's place family) | `x`- and `y`-expansions at every place of `y² = P`, including `∞` | **the main gap.** Mathlib has `FunctionField.ringOfIntegers` (Dedekind) but no infinite places, no divisors of functions, no degrees and no `L(D)` (spike §1). Estimate: 2,000–4,000 lines on top of `HeightOneSpectrum` for the infinite order, divisors and degrees |
| **Trager's step** (V5) | ADR 0020's U5 with the odd-degree place classification | general in principle (Trager 1984 treats algebraic functions), but it needs residues at every place: the same gap |
| **admissibility** (J8) | `ū_B` squarefree and split with distinct roots, none a root of `P̄` | **generalizes**: `B`'s points in distinct `x`-discs where `x` is unramified mod `𝔭`, each disc's centre `𝔭`-rational. Distinct `x̄` excludes conjugate points (spike §5.2) |
| **descent** (V6) | as built: the Cantor chain's explicit functions over `ℚ(√d)`, unique reduced representatives, J5b's `A + By` (the draft's linear system was replaced; "Amendment during the build: V6") | **general**: `L(D)` is a finite-dimensional `K`-space, stable under base change; with an integral basis it is a linear system over `K` |
| **the shift menu, totality** | rational 2-torsion; N(D) open | a menu computed from `F` (for example torsion points found by the producer and checked); N(D) remains open |

**What a general-curve route would cost.**
- **No Riemann–Roch in Lean**, if every class relation is certified per step with a witness `h`.
  The unique representatives stay in the untrusted producer (spike §3).
- **Divisors with infinite places in Lean:** 2,000–4,000 lines (spike §1).
- **The kernel theorem's generalization** (trace, norm, integral bases): *our guess*, comparable to
  J1–J4 again, 2,000–4,500 lines.
- **Total:** the spike's "10,000+ lines" for general curves (§4) stands. If a Lean `Pic⁰` were
  wanted instead, Riemann–Roch alone is estimated at 5,000–10,000 lines (Stichtenoth Thm 1.5.15,
  or Hess's appendix after F. K. Schmidt; not read in detail).

**Intermediate steps, in increasing cost** (*our reading*):
1. **Even-degree hyperelliptic.**
   - It has two points at `∞`, so it needs a chart there and a different reduction.
   - Cantor's reduced pairs are not unique representatives there; the M22 KEEP guard is the
     symptom.
   - **V6's descent** (found at the build, 2026-11-13). V6 is stated for odd degree only. Its
     proof uses the reduction and composition identities V2 and V3, which assume one place at
     `∞`. In even degree the descent needs either Galois descent (Hilbert 90 for the class of a
     `ℚ(√d)`-rational divisor) or new identities at the two places at `∞`. Recorded as a follow-up
     ("Amendment during the build: V6").
   - **The even-degree scoping spike** (2026-11-13, scratch `~/scratch/spike-evendeg/REPORT.md`;
     *our reading*, nothing machine-checked; the lead chose ADR 0020's milestone 2 for the 43
     quartic entries instead):
     - **The two-place case** (`lc(P)` a square in the constant field `K`, so `∞⁺`, `∞⁻` are
       `K`-rational). Classes are triples `(u, v, w)`, meaning `D_aff(u, v) + w·∞⁻ −
       (deg u + w)·∞⁺`, reduced relative to `∞⁺` (`deg u + w ≤ g`). Composition is unchanged at
       finite places, and its gcd part adds `deg d` to `w`. A reduction step adds the pole orders
       of `y − v` at `∞±` to the weights. These orders depend on `deg v` against `g + 1` and on
       agreement with the polynomial part of `√P` at `∞⁺` or `∞⁻`. These are V2/V3's new
       identities; stage 2a's `place4'` (`Risch/Hyp/ResInf.lean`) supplies the places. V6 then
       needs new identities, not Galois descent: the built route carries over. Its
       `reduced_principal` becomes "a principal `(u, v, w)` with `deg u + w ≤ g` is `0`", because
       `∞⁺` is not a Weierstrass point, so its gaps are `1..g`.
     - **The degree-2-place obstruction** (`lc(P)` not a square in `K`, so `∞` is one place of
       degree 2). Orders at `∞±` are then symmetric, but reduced representatives have
       `deg u ≤ g + 1` and are **not unique** at `g + 1` (`ℓ(D) = 2` for `deg D = g + 1`, `g ≤ 2`).
       The kernel theorem needs `d ≤ g` centres, because it pairs with the `g` holomorphic
       differentials `xʲdx/y`, `j ≤ g − 1` (in even degree too). With `d = g + 1`, `E ≡ B` and
       `E ≠ B` do not imply `E ≁ B`: two members of one pencil are a counterexample. In genus 1
       every nonzero class needs `deg u = 2`. So a `K`-rational `∞⁺` is required. It comes from
       a biquadratic `K = ℚ(√d, √lc)` (ADR 0021), or from a run-computed change
       `x = x₀ + 1/t` with `P(x₀)` a square in `K`; that one needs a transport lemma.
     - **The kernel theorem changes (a V7 variant, for sign-off).** The specialization lemma's
       `parity` (`Risch/Jac/Disc/Spec.lean`) uses `deg f̄` odd and the norm bound
       `deg(A² − B²f) ≤ 2dM`, which is useless in even degree (Pell units cancel leading terms).
       It is replaced by **separate degree bounds**, `deg A ≤ dM` and `deg B + g + 1 ≤ dM`
       (`ord_{∞±} ≥ −dM` at each place). They hold when the certificate also checks equal
       weights `w_E = w_B`. After dividing out `∏(x − x̄ᵢ)^M`, `deg B′ < 0`, so `B′ = 0` directly.
       `units_of_count` needs `Ā² − B̄²f̄ ≠ 0`, so it needs a new check that `P̄` is not a constant
       times a square (e.g. `P̄` squarefree).
     - **The Mumford-pair residue witness.** All 43 quartic entries have irrational poles with
       `α ∉ ℚ(√d)`, which ADR 0020's `TorPlace` (`α ∈ QF d`) cannot express. Their residue
       divisors are `E⁺ − ιE⁺` with `E⁺` a Mumford pair over the quadratic field `ℚ(√d)`,
       `d ∈ {210, 1190, −385, −15, 51}`, of rank 1. A witness `(u, v, n)` with `u ∣ Dn`
       squarefree and `u ∣ G − n·e·Dn′·v` states the residue `n·e` at every root of `u`, with no
       roots computed. It would also lift this ADR's rational-pole restriction in odd degree.
     - **The estimate:** 5,000–11,000 Lean lines, against milestone 2's 1,300–3,000 for the same
       43 entries.
2. **Superelliptic `yⁿ = T`.**
   - The trace, the norm and the basis `1, y, …, yⁿ⁻¹` are explicit, so the kernel theorem
     carries over.
   - Divisor arithmetic needs per-step witnesses.
   - The corpus has 11 genus-2–4 entries. Most have residues in fields larger than `ℚ(√d)`, so
     they also need ADR 0012/0021-style constants.
3. **General curves**, with integral bases and Hess-style divisors.

**What carries over unchanged:**
- **the certificate's shape:** `B` and `E` computed by the run; admissible `B`; `E ≡ B`; `E ≠ B`;
- **the characterized `unknown`;**
- **the torsion enumeration;**
- **the rule 9c discipline:** witnesses only.

## Follow-ups (recorded, not in this ADR)

- Even degree (two points at `∞`); superelliptic `yⁿ = T`; residue rank `≥ 2`.
- **For torsion `D`, call ADR 0013/0015's checkers with the computed `n`**, instead of only
  citing it (lead, 2026-11-12, answer 2).
- **N(D) with shifts** (the open question): a proof for geometrically simple `J`, `d = g`, would
  need facts not in Mathlib (`NOTE-totality.md`).
- **Lemma-map rows at J5i** (v2, L-2: "cf.", with the differences):
  - cf. Coleman 1985 Thm 2.9 / Prop. 3.1 → `tiny_abel`. Ours assumes no good reduction and no
    Frobenius-compatible model, and works within residue discs;
  - cf. *Effective Chabauty* Lemma 2 (`k = 1`) → `newton`;
  - cf. *Effective Chabauty* Prop. 5 → `kernel_padic`. Ours has no `g ≤ p − 2` bound, uses
    distinct discs with one point each, and gives one relation.
- **Uniqueness of reduced representatives** (v2, L-1): reduced and principal ⇒ `u = 1`, for odd
  degree. With it, `torsion n` would cite the exact order. It is roughly Riemann–Roch-free by V2's
  method, but it is new work, and S7 applies.
- **The producers' self-tests in `fullsuite.sh`** (signed off by the lead, 2026-11-13; held).
  Branch `fullsuite-producers` (`2` steps: `tor_producer.py --selftest`, `jac_producer.py
  --selftest`) failed its gate at the host self-test `test_docs_only.sh` (record `83465e6c…`, not
  pushed): the tripwire now follows `tor_producer.py`'s imports and finds four documentation-path
  mentions not in `ALLOWED`: two in `scripts/make_expcorpus.py` (`'PLAN.md Phase 3 exit
  example …'`, `'hand-written edge case (PLAN.md §6, Corpus)'`) and two in
  `scripts/run_hypcorpus.py` (`'Generated by … sources/rubi-algebraic/ …'`, `'HYP_RESULTS.md'`).
  The lead's decision (option c): hold the wiring and leave the branch unmerged. To do: check that
  none of the four is a read on the self-test path, add them to `ALLOWED` with reasons (a CI-script
  change, for sign-off), then the two steps. Until then the producer self-tests run by hand before
  front-end merges.
- `TorCert.pr` is unused here. A later cleanup could split the residue witnesses out of
  `TorCert`, but that is a change to ADR 0020's signed-off definitions, so it is not done here.

## Review and draft v2 (2026-11-12)

- **The review.** It is in `notes/reviews/2026-11-12-adr23.md`: `REPORT.md` verbatim, the
  resolutions, and the provenance check. The verdict was not ready, close, with no soundness defect.
- **The lead's brief** resolves all five medium findings, the four lows and the five notes. The
  note gives one row per finding.
- **What changed in Appendix A** (`diff Draft.v1.lean Draft.lean`):

| item | change | finding |
|---|---|---|
| J3 | **new** `citer`, `firstZero` | M-5 |
| J9 `checkJacPrime` | the two Bézout-integrality conjuncts **removed**; the docstring says good reduction is not required | M-4 |
| J10 `JacRefuse` | the docstrings of `torsion`, `noCertificate` give the computational meaning | L-1 |
| J11 | **new** `ordFuel`, `sqrtsMod`, `pbarPoly`; `ordMod`, `torsionOrder` via `firstZero`; **`searchJac` and `rischJac` (provenance bodies, signed off in the brief) lose `prodS` and search every `s ∈ sqrtsMod`** | M-1, M-5 |
| V5 | takes `checkRes` instead of `checkJac` | N-3 |
| V6 | **restated** as the descent to `ℚ(√d)` (validity hypotheses; `A`, `B₁` working in every realization) | M-3 |
| V11–V14, V17 | `prodS` dropped; V14 quantifies over every `s ∈ sqrtsMod`, with `ordFuel` and `pbarPoly` | M-1 |
| V15 | docstring only | N-4 |
| V18 | `citer` instead of `cnsmul`; the docstring says "divides" | L-1, M-5 |
| **V19, V20** | **new**: the unconditional `…_src` statements | M-2 |
| **V21** | **new**: V7's non-vacuity witness (stage J4) | L-3 |
| module docstring, section header | V1–V21 | N-1 |
| — | `checkCurve_of_checkRes` (a proved helper; v1 had it inline in V18) | — |

- **Appendix B** gains 18 guards. The v1 guards are unchanged, except that `sqrtMod` (the test's
  stand-in producer) is gone, because the run computes `s`.
- **The other v2 changes:** the stages (J5j after J5b, re-estimated; J4 gains V21), the stop
  triggers (S5 covers the run; S10 at 1,200 lines; new S11), the evidence pins (L-4), the Coleman
  rows (L-2), the producer note (N-2), and the mutation specs.

## Review and draft v3 (2026-11-12)

- **The re-review.** It is in `notes/reviews/2026-11-12-adr23v2.md`: `REPORT.md` verbatim, the
  resolutions, and the provenance check. The verdict was not ready, close, with no soundness
  defect.
- **What changed in Appendix A** (`diff Draft.v2.lean Draft.lean`):

| item | change | finding |
|---|---|---|
| J9 | **new** `canonRes` (`d` a squarefree integer, `gcd(nᵢ) = 1`), in `checkRes`; **new** `ratRes` | M-1′ |
| J9 `checkJacPrime` | for rational residue data, the embedding conjuncts `p ∤ d` and `s² ≡ d` are not required (one disjunction) | M-1′ (a) |
| J11 | **new** `sqrtsFor` (`[0]` at every odd `p` for rational data, else `sqrtsMod`); `searchJac` uses it | M-1′ (a) |
| J10 `noCertificate`, V19 | docstrings say what is canonical, how `m` is chosen, and which primes are skipped | M-1′, L-3′ |
| V6 | **new hypotheses** `IsCoprime u_E P` and `IsCoprime u_B P` (V8 derives them); **new rational clause** (rational `E`, `B` ⇒ `A`, `B₁` rational) | L-1′, M-1′ (a) |
| V14 | over `sqrtsFor p inp res` | M-1′ (a) |
| imports | `Mathlib.Data.Nat.Squarefree` (for `Decidable (Squarefree n)`) | — |
| helpers | one more projection (`checkRes` has one more conjunct) | — |

- **Appendix B:** 127 guards (v2: 112).
  - **Flipped by design (v3):**
    - `resM1` now certifies, like `res0`;
    - `res3` (`p ∣ d`, rational) is honest;
    - `s = 0` on rational data is accepted;
    - the shifted search now finds `(3, 1, 11, shift 1)`, and the M31 guard checks shift 0 at
      every prime up to 13;
    - the genus-3 certificate's `s` is now 0.
  - **New:**
    - the re-review's pairs, as `badResidue`;
    - `d = −1/2`;
    - the sign `n = −1`;
    - `sqrtsFor` on irrational data;
    - M5's new KEEP forgery on irrational data (`iIrr` at 19, `s = 8`).
- **The mutation spec** (see "Mutation controls"):
  - M3–M5 are retargeted. M3 is now equivalent through `canonRes`, and M4 is `required`
    (`divisor_facts`; approved by the lead, 2026-11-12).
  - M6's `required` names `divisor_facts` only, with V7's hypothesis in the text (L-2′).
  - M43's reason names what it rests on (N-3′).
  - M46–M52 are new (`canonRes`, `ratRes`, `sqrtsFor`).
- **The harness dependency** (L-2′):
  - **The rule-7 harness.** The tables below were made with `mutate_common.py` at `bb72050`
    (branch `mutate-required`: rule 7, signed off). **Main's exit 0 depends on merging `bb72050`
    first.** On `main`'s harness, which has no rule 7, M4 and M6 would be unexplained survivors
    (exit 1).
  - **`dd50074`** (the same branch, after `bb72050`) is a separate fix, **approved by the lead on
    2026-11-12** (after v3), to merge with `bb72050` through `gate_merge.sh` before sign-off:
    - **The defect:** the summary line's "N caught" was `total − unexplained survivors − (mutants
      listed in equivalent)`. So a mutant listed as equivalent that a guard nevertheless catches
      was subtracted, and "N caught" came out one too low for each such mutant.
    - **The fix:** count what happened (caught, survived-and-equivalent, survived-and-required).
    - **What it does not change:** no verdict, and no exit code.
    - **Its self-test:** one new check, "caught-but-listed counts as caught", which fails on
      `bb72050` and passes on `dd50074` (14/14).
    - **Its effect on this ADR:** none. No listed mutant is caught here, so the two harnesses
      print the same table.
- **After the short re-review (v3 final, 2026-11-12;** `notes/reviews/2026-11-12-adr23v3.md`**):**
  - **L-1″:** V6's sketch has its two signs swapped. The statement is unchanged.
  - **L-2″ (i):** `ratRes` is keyed on the computed `D` (`resDiv`'s coefficients), and
    `sqrtsFor` takes `inp`. M4's hypothesis text says "for irrational `D`". The re-review's `rQ2`
    input is a guard: the certificate at the inert 11 is now searched.
  - **N-2″, N-3″:** the J9 line about deciding `Squarefree` in proofs, and V8's two rational-case
    obligations in J5b–J5h's row. N-1″ is recorded at S10.
  - **No statement changed** beyond these: `sqrtsFor`'s extra argument appears in V14, and
    `ratRes`'s in `checkJacPrime`.
- **Notes:**
  - **N-1′:** the Appendix A heading and the two test docstrings now say draft v3.
  - **N-2′:** the lower total is corrected.
  - **N-4′:** recorded. The reviewer worked on copies extracted at `8d874d0`.
  - **N-5′:** recorded in the first review's note.

## Build record: milestone J1–J4, the kernel theorem (2026-11-12)

Branch `jac-m1`, from `main` `90f1433`, in its own worktree. This is the first milestone (the lead's
answer 3 and sign-off brief).

**What was built:**
- **`Risch/Jac/Disc/`:** 12 modules, ported from the spike (`spike/jacobian` `1791087`,
  `lean/TinyAbel/`):
  - `Poly`, `Decay` and `Series`: the residue calculus;
  - `TinyAbel`: the tiny Abel theorem;
  - `Spec` and `SpecMulti`: the specialization lemma;
  - `Trace` and `ResidueMulti`: the residue theorem;
  - `Kernel`, `NewtonMulti` and `KernelMulti`: Newton and the kernel theorem;
  - `Branch` (the spike's `J1Small`): the branches, and `kernel_multi'`.

  The changes from the spike:
  - the namespace is `Risch.Jac.Padic`; `Disc` is a structure name in `TinyAbel`, so `…Disc` would
    clash;
  - imports are minimized by `#min_imports`: no module imports all of Mathlib;
  - deprecated names are replaced (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`,
    `push_neg` → `push Not`);
  - unused `simp` arguments and an unused tactic are removed;
  - `mul_le_one₀` is deprecated without a replacement, so a local `le_one_mul_le_one`
    (`nlinarith`) is added.

  The proofs are otherwise unchanged.
- **`Risch/Jac/Kernel.lean`:** **V7 `kernel_padic` and V21 `kernel_padic_nonvacuous`, proved**,
  with the statements verbatim from Appendix A.
  - V7 reduces to `kernel_multi'`: `y₀ := Y(0)`, `branch_unique`, `toZMod_eq_zero_iff`,
    `IsUnit u ↦ v`, `D0 M = X^M`.
  - It is imported from `Risch.lean`.
- **Size:** 2,873 library lines; the estimate for J1–J4 was 3,150–6,700, of which about 2,850 were
  spiked.
- **Tests:**
  - `Test/JacPadic{TinyAbel,Spec,SpecMulti,Trace,Newton}.lean`: the spike's controls, about 2 s
    each;
  - `Test/Adr23Statements.lean`: V7 and V21 verbatim, with `type_of%` `rfl` and `#same_binders`;
  - `scripts/test_adr23_statements.py`: its negative control, 2 positive and 6 negative controls.
  - Total: 670 test lines and 102 script lines.
- **The lemma map:** RISCH-150 to RISCH-153.

**Checks run** (from `~/scratch/wt-jac-m1`):

| check | result |
|---|---|
| `lake build Risch` | green (3,479 jobs). The only warnings are the module-system notes `main`'s modules also get |
| `scripts/check_axioms.sh` | passed (11,909 declarations, 257 of them in `Risch.Jac`, standard axioms only) |
| `python3 scripts/check_imports.py` | passed (373 files) |
| `python3 scripts/check_lemma_map.py` | passed (210 proved rows, 231 signed-off statements, 0 warnings) |
| `scripts/ci_local/preflight.sh` | passed |
| `python3 scripts/test_adr23_statements.py` | passed |

The gate (`gate_merge.sh jac-m1`) runs next. Its record will be in `notes/ci-runs/`.

**For the lead:** `scripts/test_adr23_statements.py` is not wired into `scripts/fullsuite.sh`, where
`test_adr20_statements.py` is. Wiring it is a change to a CI script (trust base), so it is proposed,
not done.

**Remaining stages:** J5a, J5 (Trager), J5b–J5h with J5j, and J5i ("Stages"). The build-stage
verifications of M4 and M6 come at J5b–J5h.

## Build record: milestone J5a with J5 (Trager), Cantor's relations and V5 (2026-11-12)

Branch `jac-j5a`, from `main` `1ea892e`, in its own worktree (`~/scratch/wt-j5a`). This is the
second milestone ("Merges": J5a with J5).

**What was built:**
- **J1–J12, verbatim:** `Risch/Jac/Cantor.lean` (J1–J3) and `Risch/Jac/Defs.lean` (J4–J12, with
  the two proved helpers `checkCurve_of_checkRes`, `checkCurve_of_checkJac`). They are compared
  with Appendix A by `Test/Adr23Statements.lean` only through the statements that cite them.
- **V1 `cadd_valid`** (`Risch/Jac/CantorValid.lean`): `compose`, `reduceStep` (for `deg u > g`) and
  `reduce` keep pairs valid. The bridge to Mathlib is CompPoly's `xgcd_bezout`,
  `xgcd_toPoly_eq_gcd`, `div_toPoly_eq_div` and `mod_toPoly_eq_smul_mod`.
- **V2 `reduceStep_div`** (`Places.lean`, `Kinds.lean`, `ReduceDiv.lean`): the spike's prototype,
  ported; every used place of `y² = P` (`deg P` odd) is ordinary, Weierstrass or `∞` (`used_kinds`).
- **V3 `compose_div`** (`ComposeData.lean`, `ComposeDiv.lean`): the relations of one composition in
  Mathlib's terms, then place by place, with the local multiplicity `min(ν(u), ν(y − v))`. **708
  lines**, under S7's 800.
- **V4 `chain_div`** (`Chain.lean`): principal divisors form a group (`Prin`); `reduce`, `cadd` and
  `D + (−D)` change the class by a principal divisor; `cnsmul` by induction on `Nat.bits`. The
  inputs are valid: `resDiv` by `checkDivisor`'s `β² = P(α)`, the shift menu by
  `mem_rationalRoots`.
- **V5 `trager_step_odd`** (`Trager.lean`): ADR 0020's U5 in odd degree, on `checkRes` alone.
  - `res_dres`: the residue of `c_r dx/y` at every used place is `D_res(pt q)·σ(e)`. Ordinary places
    use `res_kind1`; Weierstrass places and `∞` use stage 2a's `res_place2` and `res_place3`.
  - `trager_core`: U5's Liouville argument, unchanged, gives `w` with divisor `M·D_res`.
  - `fold_rel`: `D_res − div(resDiv)` is principal.
  - ADR 0020's `denQ_separable` and `pole_is_place` are restated on `checkDivisor` alone
    (`…_of`); `Risch/Tor/` is not edited (T4).
- **All five statements are verbatim from Appendix A.** `diff` against `~/scratch/adr23/Draft.lean`
  is empty for each; `Test/Adr23Statements.lean` checks them with `type_of%` `rfl` and
  `#same_binders`. No statement or definition was changed.
- **Size:** 2,962 library lines (J5a 2,474; J5 488). The estimates were 1,300–2,650 for J5a and
  200–450 for J5. S7 (3,000 lines for J5a) did not fire.
- **Tests:** `Test/Adr23Statements.lean` now has V1–V5. Its negative control,
  `scripts/test_adr23_statements.py`, gained 10 perturbations: 16 negative and 2 positive controls.
- **The lemma map:** RISCH-153 extended; RISCH-154 (Cantor's relations; Cantor 1987 **unverified**,
  not in `sources/`) and RISCH-155 (V5).

**Checks run** (from `~/scratch/wt-j5a`):

| check | result |
|---|---|
| `lake build Risch` | green (3,489 jobs) |
| `#print axioms` on V1–V5 | `propext`, `Classical.choice`, `Quot.sound` only |
| `scripts/check_axioms.sh` | passed (12,265 declarations) |
| `python3 scripts/check_imports.py` | passed (383 files) |
| `python3 scripts/check_lemma_map.py` | passed (212 proved rows, 236 signed-off statements, 0 warnings) |
| `python3 scripts/test_adr23_statements.py` | passed (2 positive, 16 negative controls) |

**For the lead:** `scripts/test_adr23_statements.py` is a statement check's negative control (trust
base). This milestone only adds perturbation entries, as its docstring says it will ("the
perturbation list grows with the statements"); its logic is unchanged.

**Remaining stages:** J5b–J5h with J5j (V8, V6; the M4 and M6 build-stage verifications), then J5i.

## Amendment during the build: V6 (2026-11-13)

Found while proving V6 at stage J5j (branch `jac-j5b`). Signed off by the lead on 2026-11-13.

**The amendment.**
- `(hodd : Odd (pdeg inp.P))` is added after `hc`.
- `hEc` and `hBc` (`u_E`, `u_B` coprime to `P`; v3, L-1′) are dropped. The proof does not use
  them, so this is a strengthening.
- Nothing else changed. Appendix A shows the amended text, and `Test/Adr23Statements.lean`
  checks it.

**Why `hodd` is needed.**
- The signed-off text quantified over every curve passing `checkCurve`, and that includes even
  degree. An even-degree curve has two places at `∞` (stage 2a's `place4`).
- The proof below rests on V2 and V3, whose identities at `∞` hold only in odd degree.
- An even-degree V6 would need Galois descent (Hilbert 90: S10's stop condition) or new identities
  at the two places at `∞`. It is recorded as a follow-up under "Toward general curves", step 1.
- V6's only user is V8 (`divisor_facts`), where `checkJac` gives odd degree through `checkRes`.
  So no use is lost.

**The proof route differs from the draft's sketch** (statement unaffected).
- **The sketch's flaw.** The sketch solved a linear system with two separate conditions:
  `A ≡ −B₁·v_{E,N} (mod u_E^N)` and `A ≡ B₁·v_{B,N} (mod u_B^N)`. Where `E` and `ιB` share a
  point, these give only the vanishing order `N·max(m_E, m_B)` there, not `N·(m_E + m_B)`. So a
  solution of the system need not have the divisor `N·(E − B)`, and the counting argument fails.
- **The built route** (`Risch/Jac/Descent.lean`, 733 lines, under S10's 1,300):
  1. **The chain's functions.**
     - V2 and V3 are restated with their functions: `(y + v)/u` (`reduceStep_div_fn`) and the
       gcd-part `d(x)` (`compose_div_fn`). V2 and V3 themselves are corollaries, with their
       statements unchanged.
     - The Cantor computation `R = red(N·E + N·ιB)` then carries a function `Φ` over `ℚ(√d)`, as
       polynomial data `(a + b·y)/den`. In every realization, `div Φ = N·E + N·ιB − div R`.
  2. **Unique reduced representatives** (`reduced_principal`; the L-1 follow-up lemma):
     - a principal valid `R` with `deg u ≤ g` is `0`;
     - by J5b, `f = A + B·y`;
     - `B = 0` at `∞`, by parity;
     - a root of `A` gives orders `≥ 1` at both places over it, or `≥ 2` at a Weierstrass place,
       which a semi-reduced divisor never has.
  3. **So** `div(Φ/u_B^N) = N·(E − B)` in every realization.
  4. **`Φ` has no finite poles.** By J5b it is `A_C + B_C·y` over `C`, and `den ∣ a`, `den ∣ b`
     descend along `σ` (`Polynomial.map_dvd_map'`).
  5. **The rational clause, by conjugation.**
     - Normalize the first nonzero polynomial to be monic.
     - Its conjugate has the same divisor, so the two differ by a constant (`const_of_orders`).
     - Monicity forces the constant to be `1`.
- This route needs no linear algebra, no Galois descent, and no coprimality.

## Build record: J5b with V6 (J5j), 2026-11-13

Branch `jac-j5b`, from `jac-j5a` `26654de`. The lead's order (2026-11-13): J5b with V6 through the
gate after J5a.

**What was built:**
- **J5b `exists_AB`** (`Risch/Jac/Rep.lean`, 110 lines): a function with nonnegative order at every
  used finite place is `A(x) + B(x)·y`.
- **V2 and V3 with their functions** (`reduceStep_div_fn`, `compose_div_fn`). `ComposeData` now
  takes the gcd-part `composeD` as a parameter. V2's and V3's statements are unchanged.
- **V6 `principal_descent`, as amended** (`Risch/Jac/Descent.lean`, 733 lines; the route and the
  amendment are in "Amendment during the build: V6").
- **Statement checks.** `Test/Adr23Statements.lean` has V6's amended text. Its negative control
  has 3 more perturbations, including the pre-amendment text (19 negative, 2 positive).
- **The lemma map:** RISCH-153 extended; RISCH-156 (J5b, the descent).

**Checks run** (from `~/scratch/wt-j5a`, branch `jac-j5b`):

| check | result |
|---|---|
| `lake build Risch` | green (3,491 jobs) |
| `#print axioms principal_descent` | `propext`, `Classical.choice`, `Quot.sound` |
| `scripts/check_axioms.sh` | passed (12,341 declarations) |
| `python3 scripts/check_imports.py` | passed (385 files) |
| `python3 scripts/check_lemma_map.py` | passed (213 proved rows, 237 signed-off statements, 0 warnings) |
| `python3 scripts/test_adr23_statements.py` | passed (2 positive, 19 negative controls) |

S10 (J5j over 1,300 lines, or Galois descent) did not fire.

## Build record: J5c–J5h, V8 `divisor_facts` (2026-11-13)

Branch `jac-j5c`, from `jac-j5b`. V8's statement is verbatim from Appendix A (`diff` empty); its
axioms are `propext`, `Classical.choice`, `Quot.sound`.

**What was built** (1,762 lines; the estimate was 1,150–2,450):
- **`RatCantor.lean`** (the rational case's first obligation, re-review N-3″). Cantor's operations
  preserve rationality (`xgcd`, `compose`, `reduce`, `cadd`, `cnsmul`, `czsmul`). So with `ratRes`,
  the run's `B` and `E` are rational (`isRatMP_base`).
- **`Disc/Bridge.lean`** (J5c–J5e): the spike's `evz`, `factor`, `dvd_of_derivs` and
  `X_pow_dvd_iff_derivs`, ported.
- **`Disc/DerivRec.lean`** (J5d).
  - `iterate_formula`: along a branch `Y² = f(x₀ + t)`, `(2f)ᵏ Dᵏ(A + B·Y) = a_k + b_k·Y`, with
    `(a_k, b_k)` independent of the centre.
  - `transport`: vanishing order `N` at a place's expansion over `𝕂` gives `(t − τ)^N ∣ A + B·Y`
    over `ℤ_p`.
  - This replaces ADR step 4's "the expansion hom is a differential ring hom": the recursion makes
    the comparison a polynomial identity.
- **`Disc/Integral.lean`** (J5g):
  - `p`-integral rationals in `ℤ_p`;
  - integral polynomials over `ℚ_p` lifted to `ℤ_p[X]`;
  - primitive scaling.
- **`DivFacts.lean`**:
  - Hensel for simple roots (`lift_root`, `lift_roots`);
  - the places over `𝕂`, and the order at `∞` of `A + B·y`, which is `−deg(A² − B²P)` (J5f);
  - `units_of_count`: V7's units `uᵢ`, by the degree count mod `p`, the review's M-4 reading. The
    reduced norm `Ā² − B̄²f̄` is nonzero (primitive, `deg f̄` odd), and has degree `≤ 2dN`;
  - `divisor_core`: the argument over `ℤ_p`, ending in V7.
- **`V8Model.lean`, `V8.lean`** (J5h):
  - the checker's reductions as polynomials;
  - `√d ∈ ℤ_p` and the embedding `ℚ(√d) → ℚ_p` compatible with `redQF`;
  - the embedding data for both cases of `checkJacPrime`;
  - `admissible` and `congNe` read as facts;
  - then V8. It uses V6 (as amended), reads the result over `𝕂 = ℚ̄_p`, scales it primitive, and
    applies `divisor_core`.
- **Rational residue data** need no embedding of `ℚ(√d)`. In that case `σ′` is any embedding
  into `𝕂`, and the `ℚ_p`-images go through `ℚ` (`embedding_data`), as v3 (M-1′ (a)) planned.

**Build-stage verification of the `required` listing** (lead, 2026-11-12; harness rule 7). Each
check removed one conjunct from `checkJacPrime` in `Risch/Jac/Defs.lean`, in the worktree only. It
then adapted V8's destructuring of `checkJacPrime` to the shorter conjunction, so that the failure
shows where the fact is used, and ran `lake build Risch.Jac.V8`. Both files were restored with
`git checkout --`, and nothing mutated was committed.

| mutant | removed conjunct | result | where V8's proof fails |
|---|---|---|---|
| **M6** | `(List.range (pdeg inp.P + 1)).all fun i => pInt p (pcoeff inp.P i)` | **fails** (1 error) | `Risch/Jac/V8.lean:165`, `exists_ratInt' (hint i hi)`: building the `ℤ_p`-model `fz` of `P`, the `f : Polynomial ℤ_[p]` that V7 (`kernel_padic`) is applied to. This is the location the ADR expected ("Build-stage verification", item 2) |
| **M4** | `decide (modP p c.res.d ≠ 0)` | **fails** (1 error) | `Risch/Jac/V8.lean:146`: `embedding_data` needs `modP p d ≠ 0`, which `exists_sqrt_d` uses. With `p ∣ d`, `s ≡ 0` and Hensel's derivative `2s` vanishes mod `p`, so `√d ∉ ℤ_p` by this route: the embedding of `ℚ(√d)`, for irrational `D`, as the M4 entry says |

Both `required` listings are confirmed. Neither is a stop (S4).

**Tests and records.**
- `Test/Adr23Statements.lean` has V8. Its negative control has 2 more perturbations: "without
  `N ≥ 1`" (false: `w = 1`) and "`E` for `B`".
- The lemma map: RISCH-160 (renumbered from 157 at the merge with `main`, where ADR 0022 took 157–159).
- J5i (V9–V20, the checker, the run, the producer, tests) is next.

## Build record: J5i, the run (2026-11-13)

Branch `jac-j5i`, from `jac-j5c`. **All 21 statements are now proved.** Each is the text of
Appendix A, with V6 as amended. The comparison is mechanical (whitespace-normalized) for every
`theorem` of the draft's `Statements` section, and `Test/Adr23Statements.lean` checks all 21.

**What was built:**
- **`Sound.lean`:**
  - V9 `checkJac_infinite_order`: V4 and V8;
  - V10 `checkJac_not_elementary`: V5 with ADR 0020's `sigmaQF`, then V9;
  - V11 `rischJac_sound`, V12 `rischJac_base`, V15 `checkJac_consistent` and V16
    `exists_realization_jac`, as ADR 0020's U7, U8, U10 and U11.
- **`RunSpec.lean`:**
  - V18 `torsionOrder_spec`, by `firstZero_spec` (the early-exit enumeration finds the least
    `n`), and `n·D` principal by the `cadd` chain;
  - V20 and V19, where `torsion` and `noCertificate` come from;
  - V17 and V13, the `iff` forms;
  - V14 `searchJac_none_iff`, by unfolding `findSome?` and `find?`.
- **The default bounds:** `defaultJacBounds = ⟨31, 12, 60⟩` (`Risch/Jac/Bounds.lean`). These are
  the ADR's proposal, recorded as the lead's answer 1 asked. Every answer is sound for every bound
  (V11).
- **`Test/JacSignedOff.lean`:** Appendix B's tests (both parts) verbatim against the library.
  26 s, 3.65 GB peak (measured without the lock, while a gate ran).
- **`scripts/jac_producer.py`** (untrusted): ADR 0020's producer generalized to `deg P` odd
  `≥ 5`.
  - Its witnesses are canonical (`canonRes`). Rational residue data get `d = −1`, which `ratRes`
    makes irrelevant.
  - `--selftest`: 0 failures, 11 checks, including 6 negative controls (two field ranks, genus 1,
    even degree, no pole, and the `canonRes` mirror on `d = −18` and on `gcd 2`).
  - Like `tor_producer.py`'s selftest, it is not in `fullsuite.sh`. Wiring it in would be a CI
    change, for the lead.
- **`Test/JacCorpus.lean`** (generated): 4 synthetic inputs with `defaultJacBounds`, as "Corpus
  impact" planned.
  - The inputs: the path test, the irrational residue `d = −29`, the torsion control (`torsion 5`)
    and the genus-3 t8 curve.
  - 8.6 s, 3.62 GB peak: S5 and S11 do not fire.
  - Negative controls: a wrong expected answer fails its guard, and `maxN = 4` breaks the torsion
    guard.
- **Organization:** the ADR's `Check.lean` and `Run.lean` are not separate files. J4–J12 sit
  verbatim in `Defs.lean` (J5a), so only the proofs are new here.
- **The lemma map:** RISCH-161 (V9–V20).

**Checks run** (from `~/scratch/wt-j5a`, branch `jac-j5i`, after merging `main` through
`jac-j5c`):

| check | result |
|---|---|
| `lake build Risch` | green (3,516 jobs) |
| `scripts/check_axioms.sh` | passed (12,827 declarations) |
| `python3 scripts/check_imports.py` | passed (407 files) |
| `python3 scripts/check_lemma_map.py` | passed (218 proved rows, 257 signed-off statements, 0 warnings) |
| `python3 scripts/test_adr23_statements.py` | passed (2 positive, 25 negative controls) |
| `jac_producer.py --selftest` | 0 failures |

**No stop trigger fired at any stage.** The one statement change, V6's, was signed off.

## Pre-sign-off checklist (CLAUDE.md), re-run on draft v3

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp` (`P`, `src`, `A`, `B`) | all | problem data (ADR 0011's front end; `A`, `B` checked against `src` by `checkSrcH`) | — |
| `res.base` (`s`, `t`, `h`) | `checkRes` (`checkCurve`) | witness (stage 2a's Bézout pair and Hermite part) | `c_r` |
| `res.sD`, `res.tD`, `res.places`, `res.e` | `checkRes` (`checkDivisor`) | witness (ADR 0020's); **v3: `gcd(nᵢ) = 1`** (`canonRes`), so `D` is fixed up to sign | `Dn`, the roots, `β² = P(α)`, the residues |
| `res.d` | `checkRes` | witness that fixes the field: **checked non-square; v3: a squarefree integer** (`canonRes`), one per field; for rational data it plays no role (`ratRes`) | — |
| `res.pr` | — | unused (genus 1's prime) | — |
| `D` | `resDiv` | — | **computed** (Cantor over `ℚ(√d)`, from the checked places) |
| the shift `T` | `shiftMenu` | the **index** is a witness, checked `< length` | **the menu is computed from `P`** (rational roots, `0` explicit) |
| `B`, `E` | `baseB`, `baseE` | — | **computed** (`k`, `k + m` multiples, plus `T`; Bézout data by `xgcd`) |
| `p`, `s` (in a certificate) | `checkJacPrime` | witness | `p` an odd prime, `p ∤ d`, `s² ≡ d`, `P` `p`-integral, `lc(P)` a unit (v2: no Bézout integrality) |
| `k`, `m` | `checkJacPrime` | witness | `m ≥ 1`; admissibility of `B`, `E ≡ B`, `E ≠ B` |
| `n` in `torsion n` | `torsionOrder` | — | **computed** (`n·D` exactly, the least `n ≤ maxN`) |
| `b` (`maxP`, `maxK`, `maxN`) | `searchJac`, `torsionOrder` | caller's bounds (cited by `noCertificate b`; they fix the search, not a sub-problem) | — |
| `s` for each `p` in the search | `searchJac` | — | **v2 (M-1): computed**, every `s ∈ sqrtsFor p inp res` (no producer; v1's `prodS` chose the search space, review M-1); **v3:** `[0]` at every odd `p` for rational data, `sqrtsMod p d` with canonical `d` otherwise (re-review M-1′) |
| `m` in the search | `searchJac` | — | **computed** by `ordMod` over `F_p`, fuel `ordFuel p g` (untrusted, re-checked) |

- **No problem data is supplied.**
- **The sub-problems the refusals cite are computed by the run from `f` and checked witnesses:**
  `D`, `n`, the search space.
- **`noCertificate b` and `torsion n` are issued only after `checkRes`.** The guards
  `badResidue` (`e = 0`, and `d = 4`) show this, and V19 and V20 state it unconditionally (v2,
  M-2).
- **The meaning (J12) is about `src`.**

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `m = 0`; `m = 28`, `30` (not a multiple of the order 29) | rejected | three guards |
| `m = 58` (a multiple of the order) | **accepted** (`m` is not trusted to be the order) | one guard |
| `k = 0` (`B = 0`, degree 0) | rejected | one guard |
| `k = 1` (`ū_B = (x − 1)²`, not squarefree) | rejected | one guard |
| `p = 2`; `p = 9` (not prime); `s = 0` (`s² ≢ d`); the shift out of range | rejected | four guards |
| **`sqrtsMod`** (v2, M-1): split `p = 3`, `d = −2` | `[1, 2]` | one guard |
| **non-canonical residue witnesses** (v3, M-1′; the re-review's pairs): `d = −18` (`ℚ(√−2)`), `d = −261` (`ℚ(√−29)`), `d = −1/2`, `(n, e)` scaled by 2, 3 (`i0`, `i_s7`) and 5 (the torsion control, which would cite `torsion 1`) | `badResidue` / `checkRes` false | eight guards |
| `n = −1` (the sign) | canonical; certifies | one guard |
| **rational residue data with a different `d`** (`resM1`, `d = −1`, 3 inert) | the same certificate as `d = −2`; the run answers `notElementaryJac` | three guards |
| rational data, `p ∣ d` (`res3`, `d = −6`, `p = 3`) | **accepted** (v3; v2's M4 KEEP forgery) | one guard |
| rational data, `s = 0` with `s² ≢ d` | **accepted** (v3) | one guard |
| **irrational data, a wrong `s`** (`iIrr` at 19, `s = 8`): every conjunct but `s² ≡ d` passes | rejected | KEEP (M5, v3) |
| `sqrtsFor` on irrational data: an inert prime (7 for `−29`) | `[]` | one guard |
| **a rational `D` from irrational points** (the re-review's `rQ2`: `(±√2, ±√2)`, `d = 2`; v3 final, L-2″ (i)) | `ratRes` true; searched at every odd prime; the certificate at the inert 11 passes | five guards |
| `sqrtsMod` at `p = 2`, inert (`5`, `d = −2`), ramified (`3`, `d = −6`), non-integral `d` | `[]` (skipped by the search) | four guards |
| the search with only an inert prime in range (`d = −1`, `p ≤ 3`) | `none` | one guard |
| **an irrational residue point** (`(−2, √−29)`): both primes above 3 | both certify, `s = 0` fails | two guards |
| **a bad-reduction prime** (v2, M-4: `i0` at `19 ∣ disc`; v1's Bézout conjunct fails there) | **accepted** (honest input) | two guards |
| **genus 3** (t8's g3-3; v2, M-5) | `checkRes`, the search finds `(3, 1, 2, 25, 0)`, the run answers `notElementaryJac` | three guards |
| `ordMod` at `p = 23` (v1: a `23⁶`-element list), `ordFuel 23 2 = 1296`; `citer` against `cnsmul`; `firstZero` below the order | as computed | five guards (Cantor part) |
| **`p ∣ d`** (`d = −6`, `p = 3`, `s = 0`) on `i0`: every other conjunct passes | rejected (an evidence forgery) | KEEP (M4) |
| **`lc(P) ≡ 0 (mod p)`** (`5x⁵ + x² − x + 1`, `p = 5`; `P̄` of even degree): every other conjunct passes | rejected (an evidence forgery) | KEEP (M7) |
| **`p = 2` on a torsion `D`** (order 5, `x⁵ + 1`, `d = −7`): every other conjunct passes | rejected (a false-claim forgery) | KEEP (M2) |
| **`p = 4`** on `i0` with `d = −7`: every other conjunct passes | rejected (an evidence forgery) | KEEP (M1) |
| `β = −1` (the residue equation fails); `e = 0`; `d = 4` (a square) | rejected | three guards |
| residue witnesses failing `checkRes` in the run (`e = 0`; `d = 4`) | `badResidue`: no `D` cited | two guards |
| genus 1 (`deg P = 3`) with no places | rejected (ADR 0020's) | one guard |
| **genus 1** (`x³ − x + 1`, `p = 3`, `(k, m) = (1, 7)`): every other conjunct passes | rejected (an evidence forgery; genus 1 is ADR 0020's) | KEEP (M23) |
| **even degree** (`x⁶ + x² − x + 1`, `p = 5`, `(k, m) = (3, 9)`): every other conjunct passes | rejected (an evidence forgery; Cantor's pairs are not canonical with two points at `∞`) | KEEP (M22) |
| the source not the stored integrand (`iBad`: `A = B = 0`) | rejected | one guard |
| **the source alone differs** (`iSrc`: `i0`'s `A`, `B`, source `0`; ADR 0020's N8 pattern): curve and divisor checks pass | rejected | KEEP (M21) |
| admissibility: degree 0, degree `> g`, not squarefree, not split, not `p`-integral, a root of `P̄` (Weierstrass) | rejected | six guards |
| congruence: equal pairs, different degree, different mod `p` (`u`; `v`), not `p`-integral | rejected | five guards |
| **only the `√d`-coefficient non-integral** (`x − √−2/3` against `x`) | rejected | KEEP (M29) |
| `czsmul` with `n < 0` (`(−2)·D = ι(2·D)`) | computed through `ι` | two KEEP guards (M32) |
| congruence with an **irrational** coefficient: `√−2 ↦ s` at both primes above 3 (`s = 1`, `s = 2`) | accepted at the matching `s` only | three guards |
| the shift menu when `P(0) = 0` (`x⁵ + x`: `rationalRoots` misses 0) | `0` listed | three guards |
| **a torsion `D`** (`1/(x√(x⁵ + 1))`, order 5) | `torsionOrder = some 5`; the run cites `torsion 5`; the search finds nothing at primes `≤ 13`, `k ≤ 6`; with `maxN = 4`, `noCertificate` | five guards |
| characteristic `p`, the zero derivation | not in scope: realizations are ADR 0011's (`CharZero C`, `x′ = 1`) | — |

### 3. Honest-input controls

| exit | honest input that is not rejected |
|---|---|
| `notElementaryJac` (`checkJac`) | v3: `resM1` (rational, `d = −1`), `res3` (`p ∣ d`, rational), `n = −1`; the path test `checkJac i0 c0`, and the run `runJ i0 … ⟨3, 2, 60⟩`; the shifted path test (`i_s7`, shift 1), certificate and run; v2: the irrational point (`cIrr 1`, `cIrr 2`), the bad-reduction prime (`c19`), genus 3 (the run) |
| `refused … noCertificate b` | `runJ i0 … ⟨3, 1, 60⟩` (bounds too small), and the torsion control with `maxN = 4` |
| `refused … torsion n` | the torsion control (`torsion 5`) |
| `refused … badResidue` | the honest `res0` passes `checkRes`, so this exit is reached only by failing witnesses |
| `refused … noResidue` | `runJ i0 none …` |
| `refused … checkFails` | unreachable by construction (`searchJac` filters by `checkJac`); kept as a total match |
| `base` | — (`rischTor` answers first; V12; ADR 0020's corpus at J5i) |

### 4. No unstated signatures

Every stage has a stated lemma:

| stage | statements |
|---|---|
| J1–J4 | V7, V21 (v2) |
| J5a | V1–V4 |
| J5 (Trager) | V5 |
| J5j | V6 |
| J5b–J5h | V8 |
| J5i | V9–V20 |

The producer (`prodR`) is untrusted. v2 has no `prodS`: the run computes `s`.

### 5. Path coverage

- **The branches of `rischJac`:**
  - `rischTor`'s non-refused answers give `base` (V12).
  - Its refusals reach `prodR`:
    - `none` gives `noResidue`;
    - witnesses failing `checkRes` give `badResidue`;
    - otherwise `torsionOrder` runs, and a hit gives `torsion n` (V17, V18);
    - otherwise `searchJac` runs:
      - `none` gives `noCertificate b` (V13, V14);
      - a certificate gives `notElementaryJac` (V10, V11), with `checkFails` unreachable.
- **The path test:** `runJ i0 (some res0) ⟨3, 2, 60⟩ = "notElementaryJac"` on
  `∫ dx/((x − 1)√(x⁵ − x + 1))`, genus 2. Every stage of the run is exercised:
  - `checkRes` passes;
  - `torsionOrder` computes `n·D` for `n ≤ 60` (none is 0);
  - `searchJac` computes `D̄`'s order by `ordMod` (29), and finds `k = 2`;
  - `checkJac` recomputes `B`, `E` and checks them.
- **Path test 2, through a shift:** `1/((x − 1)√(x⁵ + x⁴ − x))`. The search's only certificate
  within `p ≤ 13`, `k ≤ 1` uses the menu's second entry `(x, 0)`, and the run answers
  `notElementaryJac`. Every shift-0 certificate with `k ≤ 1`, `m < 40` at `p = 13` fails (KEEP,
  M31).
- **v2, path tests 3–5:**
  - an irrational point, both primes above 3;
  - a bad-reduction prime;
  - genus 3, the whole run: `checkRes`, the torsion enumeration to 30, `sqrtsMod`, `ordMod` with
    `ordFuel`, the search, `checkJac`.
- **Each refusal has its own guard** (item 3).
- **The README:** it makes no claim about genus ≥ 2 today, so no README row is affected. J5i adds
  one.

### 6. Stand-ins

- **None for the checker or the run:**
  - the path test's certificate is the one `searchJac` finds;
  - the residue witnesses are hand-written (ADR 0020's producer format) and checked by `checkRes`.
- **The p-adic chain (V7, V8)** is a sorry'd statement here, not a stand-in. Its scratch proof is
  the evidence.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| Cantor's composition or reduction wrong (a non-valid pair, or a class not equal to the sum) | `B`, `E` are not the classes claimed; false infinite order | `cadd_valid`, `reduceStep_div`, `compose_div`, `chain_div` |
| the shift `T` does not cancel (`E − B ≠ m·D`) | the kernel theorem applied to the wrong class | `chain_div` |
| a torsion `D` certified (`E ≡ B`, `E ≠ B` with `D` of finite order) | false `notElementaryJac` | `kernel_padic`, `divisor_facts`, `checkJac_infinite_order` |
| `p = 2`, `p` composite, `p ∣ d`, `s² ≢ d` (no embedding `ℚ(√d) → ℚ_p`, or no branches) | the p-adic argument void | `divisor_facts`, `checkJac_infinite_order` |
| `lc(P) ≡ 0 (mod p)` or `P` not `p`-integral (`f̄` of even degree, or `f ∉ ℤ_p[x]`) | the kernel theorem's hypotheses fail | `kernel_padic`, `divisor_facts` |
| `B` not admissible (a repeated or conjugate `x̄`, a Weierstrass reduction, not split) | the discs are not distinct; the kernel theorem's hypotheses fail | `divisor_facts` |
| `E` not in `B`'s discs (`E ≢ B`), or `E = B` | `τ = 0` or no disc data | `divisor_facts` |
| a function over `C` but the p-adic argument needs one over `ℚ(√d)` (v2: V6 is the descent itself, with validity hypotheses) | the divisor facts unavailable | `principal_descent`, `divisor_facts` |
| residues mis-assigned, or `D_res` not `~ D` | the wrong class | `trager_step_odd`, `checkJac_not_elementary` |
| the place at `∞` or a Weierstrass place in odd degree `2g + 1` | the divisor misses a place | `trager_step_odd`, `reduceStep_div` |
| `d` a square (`QF d` not a field) | junk arithmetic | `checkJac_infinite_order`, `trager_step_odd` |
| a refusal cites an unchecked `D` | `unknown` about a chosen sub-problem (rule 9c) | `rischJac_noCertificate_src`, `rischJac_torsion_src` (v2, M-2: unconditional) |
| the producer chooses the search space or the cited `D` (v1's `prodS`; v2's free `d` and scaling of `(nᵢ, e)`, re-review M-1′) | `noCertificate b` or `torsion n` citing a search or a class that the input does not fix | `searchJac_none_iff`, `rischJac_noCertificate_src`, `rischJac_torsion_src` (v3: they cite `checkRes`, which includes `canonRes`; the search uses `sqrtsFor`) |
| the kernel theorem's hypotheses vacuous | V7 and everything above it vacuous | `kernel_padic_nonvacuous` (v2, L-3) |
| the cited torsion order wrong (v2: "order" means the least `n` with `(citer n D).u = 1`, which the class's order divides) | a false `torsion n` | `torsionOrder_spec`, `rischJac_torsion_src` |
| the search not exhaustive within its bounds | `noCertificate b` while a certificate exists in the bounds | `searchJac_none_iff`, `rischJac_noCertificate_iff` |
| a source with a generator answered | a meaning about the wrong integrand | `rischJac_sound` |
| ADR 0020's answers changed | a regression | `rischJac_base` |
| `notElementaryJac` and an `integral` answer together | inconsistency | `checkJac_consistent` |
| realizations do not exist | vacuous answers | `exists_realization_jac` |

The output of `check_failure_sites.py` is under "Commands run".

### 8. Mutation controls (the shared harness, `scripts/mutate_common.py`)

**Two specs, one harness** (re-run on v3 final). Both use the same draft and the same proved
helpers, `sorry`'d in every copy (`checkCurve_of_checkRes`, `checkCurve_of_checkJac`).
- **The harness:** `main`'s `scripts/mutate_common.py`, after the merge of `bb72050` (rule 7,
  "required by a statement") and `dd50074` (the summary-count fix) as `db1a20e`, record
  `134f6f2`, PASSED (both approved by the lead, 2026-11-12).
- **`mutants-cantor.json`** has 4 Cantor mutants (M26, M27, M28, M32), with only Appendix B part 1
  as tests.
  - **Why separate:** a wrong reduction step makes part 2's multiples explode. In v1, M28's compile
    ran past 19 minutes, and the harness's 1,800 s timeout raises rather than reporting.
- **`mutants.json`** has 48 mutants, against both test files.
- **v3 final:** M50, M51, M52 and M43 are retargeted at the new `ratRes inp res` and
  `sqrtsFor p inp res`, and the M4 and M6 hypotheses are updated.
- **v3 changes to the spec:**
  - M3–M5 are retargeted at the new `checkJacPrime` text. M3 is now equivalent through
    `canonRes`; M5 is caught by its new KEEP forgery; M4 is `required`.
  - M6's `required` entry names `divisor_facts` only (re-review L-2′).
  - M43's reason now names what it rests on (N-3′).
  - **New, M46–M52:** `canonRes` (squarefree, integer, gcd), `canonRes` dropped from `checkRes`,
    `ratRes` forced false and forced true, and `sqrtsFor` empty for rational data.
- **The test files.** The two test docstrings were changed from "draft v1" to "draft v3" (N-1′)
  after both runs had read the files. The change is comment-only; Appendix B shows the new text.

**Forgeries behind the KEEP guards** (rule 9b; `forge/RESULTS.md`, backed up):

| mutant | forgery | kind |
|---|---|---|
| M2 (`p = 2`) | order-5 `D` on `x⁵ + 1`, `d = −7`, `(p, s, k, m) = (2, 1, 2, 1)` | **false claim** |
| M1 (primality) | `i0`, `d = −7`, `(4, 1, 1, 5)` | evidence (no false-claim forgery with composite `p` found: F1–F4) |
| M5 (`s² ≡ d`; v3) | **irrational** `iIrr` (`d = −29`) at `p = 19`, `s = 8`, `(k, m) = (2, 230)` | evidence (v2's rational-data forgery is an honest input in v3) |
| M7 (`lc(P)` a unit) | `5x⁵ + x² − x + 1`, `d = −1`, `(5, 2, 5, 20)` | evidence |
| M21 (source) | `i0`'s `A`, `B` with source `0` | evidence (ADR 0020's N8) |
| M22 (odd degree) | `x⁶ + x² − x + 1`, `d = −1`, `(5, 2, 3, 9)` | evidence |
| M23 (`deg ≥ 5`) | `x³ − x + 1`, `d = −2`, `(3, 1, 1, 7)` | evidence (genus 1 is ADR 0020's) |
| M29 (`im` integral) | `x − √−2/3` against `x` | unit |
| M32 (`n < 0`) | `(−2)·D = ι(2·D)` | unit |
| M31 (only shift 0) | `x⁵ + x⁴ − x`, `d = −1`: the first certificate is `(3, 0, 1, 11, shift 1)`; shift 0 fails at every `p ≤ 13` with `k ≤ 1` | path test (honest input) |
| M40–M42 (`sqrtsMod`) | `sqrtsMod 3 (−2) = [1, 2]`; `p = 2`, ramified: `[]` | unit |
| M44, M45 (fuel) | `ordFuel 23 2 = 1296`; `i0`'s order 29 exceeds a fixed fuel of 20 | unit, path test |
| M46–M49 (`canonRes`; v3) | the re-review's pairs (`d = −18`, `d = −261`, the scalings), `d = −1/2` | the re-review's witnesses |
| M50–M52 (`ratRes`, `sqrtsFor`; v3) | `resM1` certifies like `res0`; the M5 forgery | path test, evidence |

An "evidence" forgery passes every conjunct but one, without a known false claim. The claim there
is true or unknown; the evidence is invalid.

**Equivalent mutants** (the reasons are in the spec):
- **M3 (v3):** `canonRes` makes `d` an integer, so `pInt p d` always holds;
- **M10:** `m = 0` gives `E = B`;
- **M16:** `eu = bu` already forces equal degrees;
- **M30 and M34:** the non-square check is made twice, by `checkRes`'s conjunct and by the
  `if h : ¬ IsSquare …` dispatch that supplies the `Fact` instance. Each rejects a square `d`
  without the other. Dropping both at once (a double mutant) is not tested;
- **M43 (v2; reason expanded in v3, N-3′):** only the first `s`. By Galois symmetry in this ADR's
  scope, `(p, s)` certifies iff `(p, p − s)` does ("Decisions" 1). The symmetry rests on two
  things:
  - `checkDivisor`'s completeness, which makes the residue points Galois-stable and gives
    `σ(e) = ±e`;
  - uniqueness of reduced representatives (the L-1 follow-up lemma).

  The guard pair `cIrr 1` / `cIrr 2` shows it.

**Required by a statement (rule 7):**
- **M6** (`P` `p`-integral): signed off by the lead, 2026-11-12.
  - **The statement:** `divisor_facts` (V8). V8 applies V7 with `f = P : Polynomial ℤ_[p]` in the
    certificate's `x`-coordinate. An integral model `x = t²x′` would move the discs (re-review
    L-2′).
  - **The search:** no forgery in 388 curves, the author's 340 and the reviewer's 48.
- **M4** (`p ∤ d`): **v3, signed off by the lead (2026-11-12)**, with the same build-stage
  verification as M6. Its hypothesis text says "for irrational `D`" (v3 final, L-2″ (i)).
  - **The statement:** for an irrational `D` (`ratRes` false), V8 embeds `ℚ(√d)` into `ℚ_p` by the
    Hensel lift of `s`, which needs `p ∤ 2d`. For a rational `D`, M-1′ (a) removed the need.
  - **The search on irrational data:** no forgery (F13–F15, 90 curve-and-prime pairs).
  - *Our reading:* at a ramified `p`, integral irrational points reduce to Weierstrass points, so
    `D̄ = 0` and no `B` is admissible. This assumes unique reduced representatives mod `p`, so it
    is not argued equivalent.
- **Both are build-stage debts in J5b–J5h's row:** remove the conjunct, confirm V8's proof fails,
  and record the result. If V8's proof still goes through, that is a stop (S4).

```
$ python3 scripts/mutate_common.py ~/scratch/adr23/mutants-cantor.json --root ~/scratch/wt-jacobian
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M26 reduce: stops at deg u <= g + 1 (not reduced): 1 #guard failures, 0 other errors -> caught
M27 compose: P term dropped: 6 #guard failures, 0 other errors -> caught
M28 reduceStep: v' = v (not -v): 4 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 2 #guard failures, 0 other errors -> caught
summary: 4 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors []
exit 0
```

```
$ python3 scripts/mutate_common.py ~/scratch/adr23/mutants.json --root ~/scratch/wt-jacobian
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 checkJacPrime: no primality: 1 #guard failures, 0 other errors -> caught
M2 checkJacPrime: p = 2 allowed: 1 #guard failures, 0 other errors -> caught
M3 checkJacPrime: d not p-integral allowed: 0 #guard failures, 0 other errors -> survives (equivalent: v3: canonRes (in checkRes, which checkJac runs first) makes d an integer, so pInt p d always holds)
M4 checkJacPrime: p | d allowed: 0 #guard failures, 0 other errors -> survives (required by divisor_facts: for irrational D (ratRes false) V8 embeds ℚ(√d) in ℚ_p by the Hensel lift of s, which needs p ∤ 2d (V7 is over ℤ_p); signed off by the lead, 2026-11-12, with M6's build-stage verification in J5b–J5h)
M5 checkJacPrime: no s^2 = d: 2 #guard failures, 0 other errors -> caught
M6 checkJacPrime: P not p-integral allowed: 0 #guard failures, 0 other errors -> survives (required by divisor_facts: V8 applies V7 (kernel_padic) with f = P : Polynomial ℤ_[p] in the certificate's x-coordinate, so P must be p-integral (an integral model x = t²x′ moves the discs); signed off by the lead, 2026-11-12; build-stage verification in J5b–J5h)
M7 checkJacPrime: lc(P) divisible by p allowed: 1 #guard failures, 0 other errors -> caught
M10 checkJacPrime: m = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: m = 0 gives baseE = baseB (the same computation), which congNe's E ≠ B conjunct rejects)
M11 checkJacPrime: shift out of range allowed: 1 #guard failures, 0 other errors -> caught
M12 admissible: degree 0 allowed: 1 #guard failures, 0 other errors -> caught
M13 admissible: degree > g allowed: 1 #guard failures, 0 other errors -> caught
M14 admissible: no root count (squarefree, split): 7 #guard failures, 0 other errors -> caught
M15 admissible: Weierstrass points allowed: 1 #guard failures, 0 other errors -> caught
M16 congNe: degrees may differ: 0 #guard failures, 0 other errors -> survives (equivalent: redCoeffs returns natDegree + 1 entries, so eu = bu (kept) already forces deg u_E = deg u_B)
M17 congNe: u not compared: 2 #guard failures, 0 other errors -> caught
M18 congNe: v not compared: 2 #guard failures, 0 other errors -> caught
M19 congNe: E = B allowed: 3 #guard failures, 0 other errors -> caught
M20 checkRes: no residue divisor check: 3 #guard failures, 0 other errors -> caught
M21 checkRes: no source check: 1 #guard failures, 0 other errors -> caught
M22 checkRes: even degree allowed: 1 #guard failures, 0 other errors -> caught
M23 checkRes: genus 1 allowed: 1 #guard failures, 0 other errors -> caught
M24 shiftMenu: 0 always offered: 1 #guard failures, 0 other errors -> caught
M25 resDiv: n for 2n: 28 #guard failures, 0 other errors -> caught
M26 reduce: stops at deg u <= g + 1 (not reduced): 7 #guard failures, 0 other errors -> caught
M29 redQF: im not checked p-integral: 1 #guard failures, 0 other errors -> caught
M30 checkJac: square d dispatched to true: 0 #guard failures, 0 other errors -> survives (equivalent: checkJac's else branch (d a square) is unreachable once checkRes's non-square conjunct (kept) passes)
M31 searchJac: only shift 0: 2 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 3 #guard failures, 0 other errors -> caught
M33 redQF: sqrt(d) image ignored: 2 #guard failures, 0 other errors -> caught
M34 checkRes: square d allowed: 0 #guard failures, 0 other errors -> survives (equivalent: a square d still fails the if-h dispatch in checkJac (else false) and in rischJac (else badResidue); the conjunct duplicates it so checkRes alone states the residue check)
M35 checkJac: no checkRes: 6 #guard failures, 0 other errors -> caught
M36 rischJac: D cited without checkRes: 6 #guard failures, 0 other errors -> caught
M37 rischJac: torsion enumeration skipped: 1 #guard failures, 0 other errors -> caught
M38 firstZero: off by one (returns n, not n + 1): 14 #guard failures, 0 other errors -> caught
M39 firstZero: a non-zero class taken as 0 (u of degree <= 1): 12 #guard failures, 0 other errors -> caught
M40 sqrtsMod: only one square root: 2 #guard failures, 0 other errors -> caught
M41 sqrtsMod: p = 2 allowed: 1 #guard failures, 0 other errors -> caught
M42 sqrtsMod: ramified p allowed: 1 #guard failures, 0 other errors -> caught
M43 searchJac: only the first s (one prime above p): 0 #guard failures, 0 other errors -> survives (equivalent: within this ADR's scope, Galois conjugation maps D to ±D: checkDivisor's completeness (#places = deg Dn, the distinct roots of the rational Dn) makes the residue points Galois-stable, and with rank 1 sigma(e) = ±e; with uniqueness of reduced representatives (the L-1 follow-up lemma) Cantor's outputs satisfy sigma(cnsmul D k) = cnsmul D k or its iota-image; the shifts are rational 2-torsion. So (p, s) certifies iff (p, p − s) does, with the same (k, m, shift), and findSome? tries s first. The guard pair cIrr 1 / cIrr 2 shows it; the re-review checked it computationally (symOK))
M44 ordFuel: below the Weil bound: 5 #guard failures, 0 other errors -> caught
M45 searchJac: m not from ordMod (fixed fuel 20): 8 #guard failures, 0 other errors -> caught
M46 canonRes: d need not be squarefree: 4 #guard failures, 0 other errors -> caught
M47 canonRes: d need not be an integer: 1 #guard failures, 0 other errors -> caught
M48 canonRes: gcd(n_i) not checked: 4 #guard failures, 0 other errors -> caught
M49 checkRes: canonRes dropped: 9 #guard failures, 0 other errors -> caught
M50 ratRes: always false (a rational D uses sqrtsMod): 11 #guard failures, 0 other errors -> caught
M51 ratRes: always true (an irrational D skips the embedding): 4 #guard failures, 0 other errors -> caught
M52 sqrtsFor: a rational D searched at no prime: 12 #guard failures, 0 other errors -> caught
summary: 40 caught, 6 equivalent, 2 required by a statement, 0 unexplained survivors []
exit 0
```

## Commands run (2026-11-12, v3 final)

All runs were from `~/scratch/wt-jacobian`: detached at `origin/main` `9e51e78`, `.lake/packages`
symlinked, and `.lake/build` copied from a recent worktree, as the reviewers do.

- **Compile:**
  `cat Draft.lean TestsCantor.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake
  env lean Compiled.lean`.
  - rc 0, 0 errors, 21 `declaration uses 'sorry'` warnings (V1–V21), 132 guards;
  - 24.9 s, 3.48 GB peak.
- **Control for the guard count:** `Compiled.lean` plus `#guard false` gives exactly one "did not
  evaluate to `true`" error.
- **Mutation:** the shared harness (checklist item 8), `main`'s since `db1a20e` (rule 7 and the
  count fix), on two specs:
  - `python3 ~/scratch/wt-adr23/scripts/mutate_common.py ~/scratch/adr23/mutants-cantor.json --root
    ~/scratch/wt-jacobian`;
  - the same with `mutants.json`.

  A script check that no mutant listed as equivalent or required is caught gives `[]`.

  Their tables, summaries and exit codes are under "Mutation controls".
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0023-jacobian-genus-g.md --section "7. Failure-site table" --draft
  ~/scratch/adr23/Draft.lean`: `failure-site check passed (20 rows)`, exit 0. Its negative
  controls:
  - `~/scratch/adr23/AdrMut1.md`, where the descent row cites `principal_descent_bogus`: exit 1;
  - `~/scratch/adr23/AdrMut2.md`, where the torsion-order row cites only the `def`
    `torsionOrder`: exit 1 ("names no theorem/lemma of the draft").
- **The forgery searches:** `~/scratch/adr23/forge/` (F1–F15; v3's F13–F15 searched for the M5 and M4 forgeries on irrational data; v2's F10–F12 found the irrational
  point, the bad-reduction prime and the genus-3 certificate) and `~/scratch/adr23/forge6/` (v2: M6,
  `RESULTS.md`; backed up under
  `spike/jacobian/adr23/forge/`, with `RESULTS.md`). Each is a `lake env lean` run of the draft
  plus a search file, under `timeout 900`–`1800`. The forgeries found became KEEP guards.
- **Mathlib names cited** (rule 1), `#check`ed in `~/scratch/adr23/chk/Names.lean` and (v3)
  `Names3.lean` (`LinearMap.tensorKerEquiv`, `Module.Flat.ker_lTensor_eq`,
  `Matrix.exists_mulVec_eq_zero_iff`, `RingHom.map_det`, `Nat.squarefree_iff_nodup_primeFactorsList`,
  `IsCoprime`; and that `Squarefree` on `ℕ` decides):
  - `PadicInt.ker_toZMod`;
  - `PowerSeries.exists_isWeierstrassFactorization`;
  - `Polynomial.rootMultiplicity_X_sub_C_pow`;
  - `IsIntegralClosure.isDedekindDomain`;
  - `HahnSeries.order_mul`.
- **The ADR number:** `git ls-tree` of `notes/decisions/` on `origin/main` and on every
  `origin/*` branch. `0022` is on `adr22-trig-descent`; `0023` is free.
- **Load:** no gate lock (no timing is reported as a measurement; the harness says so), no
  load-sensitive scripts.
- **Processes:** three earlier mutation runs were stopped by this session, by their task IDs. They
  were stale after draft changes. Two of them were in Cantor mutants (no reduction; M28's wrong sign)
  whose compiles would have hit the harness's 1,800 s timeout, which raises and ends the harness
  without a table. Hence the separate Cantor spec. Their temporary directories (`~/scratch/mutate-*`, mutant
  files only) were removed. No other process was touched.
- **The spike's own commands:** spike report §2.4, §5.6, §6.4, §7.4, §9.5, §10.6, §12.3, §13.5
  and §14.4 (on `spike/jacobian`).
- **v2 provenance check for the review:** `python3 ~/scratch/adr23v2/prov.py <transcript>
  ~/scratch/review-adr23/REPORT.md` (in the review note).
- **The draft diffs:** `diff Draft.v1.lean Draft.v2.lean` and `diff Draft.v2.lean Draft.lean`
  ("Review and draft v2" and "Review and draft v3" list what changed).
- **The re-review's provenance check:** `python3 ~/scratch/adr23v2/prov2.py <transcript>
  ~/scratch/review-adr23v2/REPORT.md` (in the re-review note).

## Appendix A: the Lean draft (`~/scratch/adr23/Draft.lean`, verbatim; draft v3)

```lean
import Risch.Tor.Run
import Risch.Rational.Poly
import Risch.Rational.RationalRoots
import Mathlib.Data.Nat.Squarefree

/-!
# ADR 0023 draft v3: stage 2b-4, infinite order in genus `g ≥ 2` by residue discs (`notElementaryJac`)

Odd-degree hyperelliptic curves `y² = P` (`deg P = 2g + 1 ≥ 5`), rank-1 residues over `ℚ(√d)`
(ADR 0020's residue witnesses, reused). The certificate: one odd prime `p` (degree-1 `𝔭` via
`√d ↦ s`), `k`, `m`, and a **shift index** into a menu the run computes from `P`; the run computes
the residue divisor class `D`, the shift `T`, `B = red(kD + T)` and `E = red((k+m)D + T)` by
Cantor's algorithm; the checker verifies `B` admissible mod `𝔭`, `E ≡ B mod 𝔭`, and `E ≠ B`.

Definitions J1–J12 (for sign-off) are computable where the checker uses them. Statements V1–V21
are `sorry` (the build proves them; several are proved in scratch: see the ADR's evidence).

Draft v2 (review of 2026-11-12): the run computes every square root `s` of `d` mod `p` itself
(`sqrtsMod`; the producer `prodS` is gone, M-1); unconditional forward statements for the cited
refusals (V19, V20, M-2); V6 restated as the descent to `ℚ(√d)` (M-3); the Bézout-integrality
conjuncts dropped (M-4); `ordMod` and `torsionOrder` iterate with fuel (`firstZero`, M-5); the
non-vacuity witness for V7 (V21, L-3).

Draft v3 (re-review of 2026-11-12): canonical residue witnesses in `checkRes` (`d` a squarefree
integer, `gcd(nᵢ) = 1`; M-1′); for a rational residue class `D` (v3 final: keyed on the computed `D`) the
embedding conditions are dropped and the search tries every odd prime with `s = 0` (`ratRes`,
`sqrtsFor`; option (a)); V6 gains coprimality
hypotheses and a rational clause (L-1′).
-/

namespace Risch.Jac

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor CompPoly

/-! ## J1–J3: Mumford pairs and Cantor's algorithm (computable, any field with decidable `=`) -/

section Cantor

variable {K : Type} [Field K] [DecidableEq K]

/-- **J1.** A Mumford pair `(u, v)`: the semi-reduced divisor `Σ_{u(a)=0} mult·(a, v(a)) − deg u·∞`
when `u` is monic and `u ∣ P − v²` (not enforced by the type; `MP.Valid`). -/
structure MP (K : Type) [Field K] [DecidableEq K] where
  u : Poly K
  v : Poly K

/-- The zero class `(1, 0)`. -/
def MP.zero : MP K := ⟨1, 0⟩

/-- The negation `(u, −v)` (the image under `ι`). -/
def MP.neg (D : MP K) : MP K := ⟨D.u, -D.v⟩

/-- **J1.** Validity: `u` monic, `deg v < deg u` (or `u = 1, v = 0`), `u ∣ P − v²`. -/
def MP.Valid (P : Poly K) (D : MP K) : Prop :=
  D.u.leadingCoeff = 1 ∧ (D.v = 0 ∨ D.v.natDegree < D.u.natDegree) ∧ (P - D.v * D.v) % D.u = 0

/-- Divide by the leading coefficient. -/
def monicize (p : Poly K) : Poly K := CPolynomial.C (p.leadingCoeff)⁻¹ * p

/-- **J2.** Cantor's composition (the Bézout data are computed by `xgcd` and verified by
`xgcd_toPoly_eq_xgcd`; nothing is supplied). -/
def compose (P : Poly K) (D₁ D₂ : MP K) : MP K :=
  let r₁ := CPolynomial.xgcd D₁.u D₂.u
  let r₂ := CPolynomial.xgcd r₁.1 (D₁.v + D₂.v)
  let d := r₂.1
  let s₁ := r₂.2.1 * r₁.2.1
  let s₂ := r₂.2.1 * r₁.2.2
  let s₃ := r₂.2.2
  let u := monicize ((D₁.u * D₂.u) / (d * d))
  let v := ((s₁ * D₁.u * D₂.v + s₂ * D₂.u * D₁.v + s₃ * (D₁.v * D₂.v + P)) / d) % u
  ⟨u, v⟩

/-- **J2.** One reduction step: `u′ = (P − v²)/u` (monic), `v′ = −v mod u′`. -/
def reduceStep (P : Poly K) (D : MP K) : MP K :=
  let u' := monicize ((P - D.v * D.v) / D.u)
  ⟨u', (-D.v) % u'⟩

/-- **J2.** Reduction to `deg u ≤ g` (fuel bounds the steps; each step lowers `deg u` by `≥ 2`
once `deg u > g`). -/
def reduce (g : ℕ) (P : Poly K) : ℕ → MP K → MP K
  | 0, D => D
  | n + 1, D => if D.u.natDegree ≤ g then D else reduce g P n (reduceStep P D)

/-- **J2.** Cantor addition. -/
def cadd (g : ℕ) (P : Poly K) (D₁ D₂ : MP K) : MP K :=
  reduce g P (D₁.u.natDegree + D₂.u.natDegree + 1) (compose P D₁ D₂)

/-- **J3.** `n·D` by double-and-add (most significant bit first). -/
def cnsmul (g : ℕ) (P : Poly K) (D : MP K) (n : ℕ) : MP K :=
  (Nat.bits n).foldr (fun b acc => let a2 := cadd g P acc acc; if b then cadd g P a2 D else a2)
    MP.zero

/-- **J3.** `n·D` for `n ∈ ℤ`. -/
def czsmul (g : ℕ) (P : Poly K) (D : MP K) (n : ℤ) : MP K :=
  if 0 ≤ n then cnsmul g P D n.toNat else cnsmul g P D.neg (-n).toNat

/-- **J3 (v2, M-5).** `n·D` by `n` successive additions (the representation the enumerations
compare with `(1, 0)`). -/
def citer (g : ℕ) (P : Poly K) (D : MP K) (n : ℕ) : MP K :=
  (fun acc => cadd g P acc D)^[n] MP.zero

/-- **J3 (v2, M-5).** The least `n` with `1 ≤ n ≤ fuel` and `(citer g P D n).u = 1`, found by one
`cadd` per step with early exit (no list of candidates is built). Call with `n = 0`,
`acc = MP.zero`. -/
def firstZero (g : ℕ) (P : Poly K) (D : MP K) : ℕ → ℕ → MP K → Option ℕ
  | 0, _, _ => none
  | fuel + 1, n, acc =>
    let acc' := cadd g P acc D
    if acc'.u == 1 then some (n + 1) else firstZero g P D fuel (n + 1) acc'

end Cantor

/-! ## J4–J6: the curve over `ℚ(√d)`, the residue divisor class, the shift menu -/

/-- `P` (a level-0 polynomial) over `ℚ(√d)`. -/
def polyQF (d : ℚ) [Fact (¬ IsSquare d)] (P : Lvl 0) : Poly (QF d) :=
  ((List.range (pdeg P + 1)).map fun i =>
    CPolynomial.C ((pcoeff P i : ℚ) : QF d) * CPolynomial.X ^ i).sum

/-- `P` over `ℚ`. -/
def polyQ (P : Lvl 0) : Poly ℚ :=
  ((List.range (pdeg P + 1)).map fun i => CPolynomial.C (pcoeff P i) * CPolynomial.X ^ i).sum

/-- The genus `g = (deg P − 1)/2`. -/
def genus (P : Lvl 0) : ℕ := (pdeg P - 1) / 2

/-- **J4.** The residue divisor class `D = Σᵢ nᵢ([Pᵢ] − [ιPᵢ]) ~ Σᵢ 2nᵢ([Pᵢ] − ∞)`, computed from
ADR 0020's places `(αᵢ, βᵢ, nᵢ)` by Cantor over `ℚ(√d)`. -/
def resDiv (P : Lvl 0) (c : TorCert) [Fact (¬ IsSquare c.d)] : MP (QF c.d) :=
  let g := genus P
  let PQ := polyQF c.d P
  c.places.foldl (fun acc pl =>
    cadd g PQ acc (czsmul g PQ ⟨CPolynomial.X - CPolynomial.C pl.α, CPolynomial.C pl.β⟩ (2 * pl.n)))
    MP.zero

/-- **J5.** The shift menu, computed from `P` (rule 9c): `0`, then the 2-torsion classes
`(x − r, 0)` of the rational roots `r` of `P`: `0` if `P(0) = 0`, and `Poly.rationalRoots` (sound:
every listed `r` is a root; complete only when `P(0) ≠ 0`, hence the explicit `0`). -/
def shiftMenu (d : ℚ) [Fact (¬ IsSquare d)] (P : Lvl 0) : List (MP (QF d)) :=
  let roots := ((if (polyQ P).eval 0 = 0 then [(0 : ℚ)] else []) ++
    Poly.rationalRoots (polyQ P)).dedup
  MP.zero :: (roots.map fun r =>
    (⟨CPolynomial.X - CPolynomial.C ((r : ℚ) : QF d), 0⟩ : MP (QF d)))

/-- **J6.** The witnesses of the non-torsion part (rule 9c: witnesses only). -/
structure JacPrime where
  /-- an odd prime of good reduction -/
  p : ℕ
  /-- `s² ≡ d (mod p)`: the degree-1 `𝔭` (`√d ↦ s`) -/
  s : ℕ
  /-- the base multiple -/
  k : ℕ
  /-- the order of `D mod 𝔭` (any `m ≥ 1` whose check passes; not trusted) -/
  m : ℕ
  /-- the index into `shiftMenu` -/
  shift : ℕ

/-- **J6.** The certificate: ADR 0020's residue witnesses (`res.pr`, genus 1's prime, is unused)
and the non-torsion witnesses. -/
structure JacCert where
  res : TorCert
  jp : JacPrime

/-! ## J7–J9: reduction mod `𝔭`, admissibility, the checks -/

/-- **J7.** `a + b√d ↦ a + b·s (mod p)`, if `a`, `b` are `p`-integral. -/
def redQF {d : ℚ} (p s : ℕ) (z : QF d) : Option (ZMod p) :=
  if pInt p z.re && pInt p z.im then some (modP p z.re + modP p z.im * (s : ZMod p)) else none

/-- **J7.** A polynomial's coefficients mod `𝔭` (`none` if one is not `p`-integral). -/
def redCoeffs {d : ℚ} (p s : ℕ) (f : Poly (QF d)) : Option (List (ZMod p)) :=
  ((List.range (f.natDegree + 1)).map fun i => redQF p s (f.coeff i)).mapM id

/-- Horner evaluation of a coefficient list (lowest degree first). -/
def evalList {R : Type} [CommRing R] (cs : List R) (a : R) : R := cs.foldr (fun c acc => c + a * acc) 0

/-- **J8.** Admissibility of `B` mod `𝔭`: `1 ≤ d = deg u_B ≤ g`, `p`-integral, and `ū_B` has `d`
distinct roots in `F_p` (so it is squarefree and split), none a root of `P̄` (so `ū_B` is coprime
to `P̄` and the points are not Weierstrass). Root counting by brute force over `F_p`. -/
def admissible {d : ℚ} [Fact (¬ IsSquare d)] (p s g : ℕ) (Pbar : List (ZMod p)) (B : MP (QF d)) : Bool :=
  match redCoeffs p s B.u, redCoeffs p s B.v with
  | some ub, some _ =>
    let rts := (List.range p).filter fun a => evalList ub (a : ZMod p) == 0
    decide (1 ≤ B.u.natDegree) && decide (B.u.natDegree ≤ g) &&
      decide (rts.length = B.u.natDegree) &&
      rts.all fun a => evalList Pbar (a : ZMod p) != 0
  | _, _ => false

/-- **J8.** `E ≡ B mod 𝔭` (same degree, coefficientwise, both `p`-integral) and `E ≠ B`. -/
def congNe {d : ℚ} [Fact (¬ IsSquare d)] (p s : ℕ) (E B : MP (QF d)) : Bool :=
  decide (E.u.natDegree = B.u.natDegree) &&
  (match redCoeffs p s E.u, redCoeffs p s B.u, redCoeffs p s E.v, redCoeffs p s B.v with
   | some eu, some bu, some ev, some bv =>
     decide (eu = bu) &&
       (List.range (max ev.length bv.length)).all fun i => ev.getD i 0 == bv.getD i 0
   | _, _, _, _ => false) &&
  !(decide (E.u = B.u) && decide (E.v = B.v))

/-- **J9 (v3, M-1′).** Canonical residue witnesses: `d` a squarefree integer (one representative per
quadratic field), and `gcd(nᵢ) = 1` (`D` fixed up to sign; the sign is harmless: `−D` gives `ι`-images,
which `admissible`, `congNe` and `torsionOrder` do not see). Note (re-review N-2″): `decide
(Squarefree n)` evaluates in `#guard`, but the kernel cannot reduce it (`Nat.minSqFac`); a proof of
`checkRes … = true` for a concrete input uses `Nat.squarefree_iff_nodup_primeFactorsList`. -/
def canonRes (res : TorCert) : Bool :=
  decide (res.d.den = 1) && decide (Squarefree res.d.num.natAbs) &&
  ((res.places.foldl (fun a pl => Nat.gcd a pl.n.natAbs) 0) == 1)

/-- **J9 (v3, M-1′ option (a); keyed on `D`, re-review L-2″ (i)).** The residue class `D = resDiv`
is rational: every coefficient of its Mumford pair, as computed by the run, has imaginary part 0 (no
producer lever). This includes a Galois-stable `D` from irrational points. Then `B` and `E` (Cantor
over `ℚ(√d)` from `D` and a rational shift) are rational, and `d` plays no role in the certificate. -/
def ratRes (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] : Bool :=
  let D := resDiv inp.P res
  (List.range (D.u.natDegree + 1)).all (fun i => (D.u.coeff i).im == 0 && (D.v.coeff i).im == 0)

/-- **J9.** The residue part, checked before anything cites `D` (rule 9c): stage 2a's curve check,
`deg P` odd and `≥ 5`, the source, ADR 0020's residue divisor, `d` a non-square, and (v3) the
canonical form `canonRes`. -/
def checkRes (inp : HypInput) (res : TorCert) : Bool :=
  checkCurve inp res.base && decide (Odd (pdeg inp.P)) && decide (5 ≤ pdeg inp.P) &&
  checkSrcH inp && checkDivisor inp res &&
  !(decide (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ))) && canonRes res

/-- **J9.** The base divisor and the shifted multiples, computed by the run. -/
def baseB (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  let PQ := polyQF c.res.d inp.P
  let T := (shiftMenu c.res.d inp.P).getD c.jp.shift MP.zero
  cadd (genus inp.P) PQ (cnsmul (genus inp.P) PQ (resDiv inp.P c.res) c.jp.k) T

/-- **J9.** `E = red((k+m)D + T)`. -/
def baseE (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : MP (QF c.res.d) :=
  let PQ := polyQF c.res.d inp.P
  let T := (shiftMenu c.res.d inp.P).getD c.jp.shift MP.zero
  cadd (genus inp.P) PQ (cnsmul (genus inp.P) PQ (resDiv inp.P c.res) (c.jp.k + c.jp.m)) T

/-- **J9.** The prime: `p` an odd prime; unless the residue data are rational (v3, M-1′ (a)):
`p ∤ d`, `s² ≡ d`; `P` `p`-integral with `lc(P)` a unit
mod `p` (so `deg P̄ = 2g + 1` is odd, as V7 needs; good reduction is **not** required, v2 M-4),
`m ≥ 1`, the shift in the menu, `B` admissible, `E ≡ B`, `E ≠ B`. -/
def checkJacPrime (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : Bool :=
  let p := c.jp.p
  let Pbar := (List.range (pdeg inp.P + 1)).map fun i => modP p (pcoeff inp.P i)
  decide (Nat.Prime p) && decide (p ≠ 2) &&
  (ratRes inp c.res ||
    (pInt p c.res.d && decide (modP p c.res.d ≠ 0) &&
     decide ((c.jp.s : ZMod p) ^ 2 = modP p c.res.d))) &&
  ((List.range (pdeg inp.P + 1)).all fun i => pInt p (pcoeff inp.P i)) &&
  decide (modP p (pcoeff inp.P (pdeg inp.P)) ≠ 0) &&
  decide (1 ≤ c.jp.m) && decide (c.jp.shift < (shiftMenu c.res.d inp.P).length) &&
  admissible p c.jp.s (genus inp.P) Pbar (baseB inp c) &&
  congNe p c.jp.s (baseE inp c) (baseB inp c)

/-- **J9.** The certificate: the residue part, the prime. -/
def checkJac (inp : HypInput) (c : JacCert) : Bool :=
  checkRes inp c.res &&
  if h : ¬ (IsSquare c.res.d.num ∧ IsSquare (c.res.d.den : ℤ)) then
    haveI := QF.fact_not_isSquare h
    checkJacPrime inp c
  else false

/-! ## J10–J11: the answer, the characterized `unknown`, the run -/

/-- **J10.** The producer's search record (untrusted; cited by the refusal). -/
structure SearchBounds where
  maxP : ℕ
  maxK : ℕ
  /-- the torsion enumeration's bound: `n·D` is computed for `1 ≤ n ≤ maxN` -/
  maxN : ℕ
  deriving DecidableEq, Repr

/-- **J10.** Why the genus-`g` step refused (it claims nothing). -/
inductive JacRefuse where
  /-- no residue witnesses from the producer -/
  | noResidue
  /-- the residue witnesses fail `checkRes` -/
  | badResidue
  /-- the least `1 ≤ n ≤ maxN` with `(citer g P D n).u = 1` for the computed `D`; then `n·D` is
  principal (V18), so the class's order divides `n` (computational meaning; L-1) -/
  | torsion (n : ℕ)
  /-- no `1 ≤ n ≤ maxN` has `(citer g P D n).u = 1`, and the bounded search, over every prime
  `p ≤ maxP`, every `s ∈ sqrtsFor p inp res`, every shift and every `k ≤ maxK`, **with `m` the computed
  order of `D̄` (`ordMod`, fuel `ordFuel`)**, found no passing certificate; primes where `D̄` is not
  `p`-integral or the fuel runs out are skipped (V13, V14; computational meaning; L-1, L-3′). `D` is
  the canonical residue divisor (`canonRes`: unique up to sign), so the cited search does not depend
  on the producer's choice of `d` or scaling (v3, M-1′) -/
  | noCertificate (b : SearchBounds)
  | checkFails
  deriving DecidableEq, Repr

/-- **J10.** The answer. -/
inductive JacResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : TorResult K inp)
  | notElementaryJac (c : JacCert) (h : checkJac inp c = true)
  | refused (r : TorResult K inp) (whyJ : JacRefuse)

/-- **J11.** The order of `D mod 𝔭` by Cantor over `F_p` (the search's computation of `m`;
untrusted, re-checked by `checkJac`): `firstZero`, one `cadd` per step (v2, M-5). -/
def ordMod (p g : ℕ) [Fact (Nat.Prime p)] (Pbar : Poly (ZMod p)) (Dbar : MP (ZMod p))
    (cap : ℕ) : Option ℕ :=
  firstZero g Pbar Dbar cap 0 MP.zero

/-- **J11 (v2, M-5).** The search's fuel for `ordMod`: `(⌊√p⌋ + 2)^(2g) ≥ (√p + 1)^(2g)`, the
Weil bound on `#J(F_p)` (untrusted: any fuel is sound; V14 cites the computed value). -/
def ordFuel (p g : ℕ) : ℕ := (Nat.sqrt p + 2) ^ (2 * g)

/-- **J11 (v2, M-1).** Every square root of `d` mod `p`, computed by the run: the `s < p` with
`s² ≡ d`, when `p` is odd, `d` `p`-integral and `p ∤ d` (empty for `p = 2`, a ramified or an
inert `p`). Each `s` is one degree-1 prime `𝔭` above `p`. -/
def sqrtsMod (p : ℕ) (d : ℚ) : List ℕ :=
  if decide (p ≠ 2) && pInt p d && decide (modP p d ≠ 0) then
    (List.range p).filter fun s => decide ((s : ZMod p) ^ 2 = modP p d)
  else []

/-- **J11 (v3, M-1′ (a)).** The square roots the search tries at `p`: for rational residue data
`[0]` at every odd `p` (`s` is irrelevant: `redQF` reads only real parts, which are all there is);
otherwise `sqrtsMod p d`. v3 (L-2″ (i)): "rational" is `ratRes`, keyed on the computed `D`. -/
def sqrtsFor (p : ℕ) (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] : List ℕ :=
  if ratRes inp res then (if p ≠ 2 then [0] else []) else sqrtsMod p res.d

/-- **J11.** `P mod p` as a polynomial over `F_p`. -/
def pbarPoly (p : ℕ) [Fact (Nat.Prime p)] (P : Lvl 0) : Poly (ZMod p) :=
  ((List.range (pdeg P + 1)).map fun i => CPolynomial.C (modP p (pcoeff P i)) * CPolynomial.X ^ i).sum

/-- **J11.** The torsion enumeration (complete within its bound, no theorem needed): the least
`1 ≤ n ≤ maxN` with `(citer g P D n).u = 1`, computed exactly over `ℚ(√d)` by one `cadd` per step
(v2, M-5). -/
def torsionOrder (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (maxN : ℕ) : Option ℕ :=
  firstZero (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) maxN 0 MP.zero

/-- Reduce a Mumford pair mod `𝔭` to a pair over `F_p` (none if not `p`-integral). -/
def redMP {d : ℚ} [Fact (¬ IsSquare d)] (p s : ℕ) [Fact (Nat.Prime p)] (D : MP (QF d)) : Option (MP (ZMod p)) :=
  match redCoeffs p s D.u, redCoeffs p s D.v with
  | some cu, some cv =>
    some ⟨((List.range cu.length).map fun i => CPolynomial.C (cu.getD i 0) * CPolynomial.X ^ i).sum,
          ((List.range cv.length).map fun i => CPolynomial.C (cv.getD i 0) * CPolynomial.X ^ i).sum⟩
  | _, _ => none

/-- **J11.** The bounded search (a provenance body, rule 9c: everything but the residue witnesses
is computed; v2, M-1: the run computes every `s` itself): primes `p ≤ maxP`, every `s ∈ sqrtsMod p d`
(both degree-1 primes above a split `p`), `m` from `ordMod` with fuel `ordFuel`, every shift,
`k ≤ maxK`. v3: the square roots are `sqrtsFor p inp res` (every odd `p` with `s = 0` when `D` is
rational). -/
def searchJac (b : SearchBounds) (inp : HypInput) (res : TorCert) : Option JacCert :=
  if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
  haveI := QF.fact_not_isSquare hd
  ((List.range (b.maxP + 1)).filter Nat.Prime).findSome? fun p =>
    if hp : Nat.Prime p then
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      (sqrtsFor p inp res).findSome? fun s =>
        match redMP p s (resDiv inp.P res) with
        | none => none
        | some Dbar =>
          match ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuel p (genus inp.P)) with
          | none => none
          | some m =>
            ((List.range (shiftMenu res.d inp.P).length).flatMap fun t =>
              (List.range (b.maxK + 1)).map fun k => (⟨res, ⟨p, s, k, m, t⟩⟩ : JacCert)).find?
              fun c => checkJac inp c
    else none
  else none

/-- **J11.** The run: ADR 0020's `rischTor` first (unchanged); on its refusals, the residue
witnesses `prodR` (checked by `checkRes` before `D` is used), the torsion enumeration
`torsionOrder`, then the bounded search `searchJac b` (v2: no producer for `s`). -/
def rischJac {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds)
    (inp : HypInput) : JacResult K inp :=
  match rischTor prodA prodL prodK prodT inp with
  | r@(.refused ..) =>
    match prodR inp with
    | none => .refused r .noResidue
    | some res =>
      if checkRes inp res then
        if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
          haveI := QF.fact_not_isSquare hd
          match torsionOrder inp res b.maxN with
          | some n => .refused r (.torsion n)
          | none =>
            match searchJac b inp res with
            | none => .refused r (.noCertificate b)
            | some c =>
              if h : checkJac inp c = true then .notElementaryJac c h else .refused r .checkFails
        else .refused r .badResidue
      else .refused r .badResidue
  | r => .base r

/-! ## J12: meaning -/

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **J12.** `notElementaryJac`: the source names no generator and has no elementary integral,
with any constants (ADR 0011's E7, as ADR 0020's T7). Refusals claim nothing. -/
def JacResult.Holds {inp : HypInput} (R : HypRealizationK K inp C L) : JacResult K inp → Prop
  | .base r => r.Holds R
  | .notElementaryJac .. =>
      inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused .. => True

/-! ## The divisor language over `C` (model-free; for the statements) -/

/-- **J12.** The point of a place: `(s(0), y(0))` for a finite place, `none` at `∞`. -/
noncomputable def ptcG {inp : HypInput} (q : Place inp C) : Option (C × C) :=
  if 0 ≤ q.s.order then some (q.s.coeff 0, q.yp.coeff 0) else none

/-- **J12.** `h` has divisor `D` (at the used places of stage 2a's family; model-free version of
ADR 0020's `HasDiv`). -/
def HasDivG {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) (h : L) (D : Option (C × C) → ℤ) : Prop :=
  h ≠ 0 ∧ ∀ q : Place inp C, IsUsed hc q → (q.phi hc R h).order = D (ptcG q)

open Classical in
/-- **J12.** The divisor of a Mumford pair over `ℚ(√d)`, through `σ : ℚ(√d) → C`:
`Σ_{u(a)=0} mult_a(u)·[(a, v(a))] − deg u·[∞]`. -/
noncomputable def mpDiv {d : ℚ} [Fact (¬ IsSquare d)] (σ : QF d →+* C) (D : MP (QF d)) :
    Option (C × C) → ℤ
  | none => -(D.u.natDegree : ℤ)
  | some (a, b) =>
    let uC := (CPolynomial.toPoly D.u).map σ
    let vC := (CPolynomial.toPoly D.v).map σ
    if uC.eval a = 0 ∧ vC.eval a = b then (Polynomial.rootMultiplicity a uC : ℤ) else 0

/-! ## Statements (V1–V21), `sorry` -/

section Statements

open Classical

/-- The curve check inside `checkRes` (a proved helper used by the statements). -/
theorem checkCurve_of_checkRes {inp : HypInput} {res : TorCert} (h : checkRes inp res = true) :
    checkCurve inp res.base = true := by
  simp only [checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1

/-- The curve check inside `checkJac` (a proved helper used by the statements). -/
theorem checkCurve_of_checkJac {inp : HypInput} {c : JacCert} (h : checkJac inp c = true) :
    checkCurve inp c.res.base = true := by
  simp only [checkJac, checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1

/-- **V1 (Cantor is closed).** Valid pairs stay valid under `compose`, `reduceStep` (for
`deg u > g`), `cadd`, `cnsmul`; `reduce` ends with `deg u ≤ g`. -/
theorem cadd_valid {K : Type} [Field K] [DecidableEq K] {g : ℕ} {P : Poly K}
    (hP : (CPolynomial.toPoly P).natDegree = 2 * g + 1) {D₁ D₂ : MP K}
    (h₁ : D₁.Valid P) (h₂ : D₂.Valid P) :
    (cadd g P D₁ D₂).Valid P ∧ (cadd g P D₁ D₂).u.natDegree ≤ g := by
  sorry

/-- **V2 (the reduction step's divisor identity; J5a, prototyped against the library).**
`div((y + v)/u) = div(u′, v′) − div(u, v) + (deg u − deg u′)·∞`. -/
theorem reduceStep_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D : MP (QF d)) (hD : D.Valid (polyQF d inp.P))
    (hdeg : genus inp.P < D.u.natDegree) :
    ∃ h : L, HasDivG hc R h (mpDiv σ (reduceStep (polyQF d inp.P) D) - mpDiv σ D) := by
  sorry

/-- **V3 (the composition step's divisor identity).** `div(D₁) + div(D₂) − div(compose D₁ D₂)` is
principal. -/
theorem compose_div {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P)) (R : HypRealization inp C L) {d : ℚ} [Fact (¬ IsSquare d)]
    (σ : QF d →+* C) (D₁ D₂ : MP (QF d)) (h₁ : D₁.Valid (polyQF d inp.P))
    (h₂ : D₂.Valid (polyQF d inp.P)) :
    ∃ h : L, HasDivG hc R h
      (mpDiv σ D₁ + mpDiv σ D₂ - mpDiv σ (compose (polyQF d inp.P) D₁ D₂)) := by
  sorry

/-- **V4 (the chain).** For a checked certificate, `m·D − (E − B)` is principal (the shift
cancels; `D = resDiv`). -/
theorem chain_div {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) :
    ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((c.jp.m : ℤ) • mpDiv σ (resDiv inp.P c.res) -
        (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c))) := by
  sorry

/-- **V5 (Trager's step in odd degree; ADR 0020's U5 with `Kind3`, `used_kind`, `place3_kind`
generalized).** An elementary integral gives `M ≥ 1`, `w ≠ 0` with divisor `M·D_res`, where
`D_res = Σᵢ nᵢ([Pᵢ] − [ιPᵢ])`. v2 (N-3): on checked residue witnesses alone (`checkRes`), so the
torsion side can reuse it. -/
theorem trager_step_odd {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare res.d)] (σ : QF res.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkRes hc) R w
      ((M : ℤ) • mpDiv σ (resDiv inp.P res)) := by
  sorry

/-- **V6 (descent to `ℚ(√d)`; J5j, after J5b; v2, M-3).** For valid `ℚ(√d)`-rational Mumford
pairs `E`, `B`: if `N·(E − B)` is principal in one realization (over `C`, through `σ`), then there
are `A`, `B₁` over `ℚ(√d)`, not both `0`, such that in **every** realization `R′` (over any
algebraically closed `C′` of characteristic 0) and through every `σ′`, the function
`(A + B₁·y)/u_B^N` (coefficients mapped by `σ′`) has divisor `N·(E − B)`. This is the form V8 uses
(`C′ ⊇ ℚ_p`; `A`, `B₁` give V7's `A`, `B` after clearing denominators). v3 (L-1′): `u_E`, `u_B` coprime
to `P` (no Weierstrass points; V8 derives this from admissibility and `E ≡ B`); and for rational `E`,
`B`, `A`, `B₁` can be taken rational (the linear system is over `ℚ`; used by V8 for rational residue
data, where no embedding of `ℚ(√d)` into `ℚ_p` exists in general; M-1′ (a)). **Amended at the
build (signed off by the lead, 2026-11-13):** `hodd : Odd (pdeg inp.P)` added after `hc`; `hEc`,
`hBc` dropped (unused by the proof; a strengthening). -/
theorem principal_descent {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (hodd : Odd (pdeg inp.P))
    {d : ℚ} [Fact (¬ IsSquare d)] (E B : MP (QF d)) (hE : E.Valid (polyQF d inp.P))
    (hB : B.Valid (polyQF d inp.P))
    (N : ℕ) (R : HypRealization inp C L) (σ : QF d →+* C)
    (hprin : ∃ h : L, HasDivG hc R h ((N : ℤ) • (mpDiv σ E - mpDiv σ B))) :
    ∃ A B₁ : Poly (QF d), (A ≠ 0 ∨ B₁ ≠ 0) ∧
      ((∀ i, (E.u.coeff i).im = 0 ∧ (E.v.coeff i).im = 0 ∧ (B.u.coeff i).im = 0 ∧
          (B.v.coeff i).im = 0) → ∀ i, (A.coeff i).im = 0 ∧ (B₁.coeff i).im = 0) ∧
      ∀ (C' L' : Type) [Field C'] [IsAlgClosed C'] [CharZero C'] [Field L'] [Differential L']
        [Algebra C' L'] (R' : HypRealization inp C' L') (σ' : QF d →+* C'),
        HasDivG hc R'
          ((Polynomial.aeval R'.x ((CPolynomial.toPoly A).map σ') +
              Polynomial.aeval R'.x ((CPolynomial.toPoly B₁).map σ') * R'.y) /
            Polynomial.aeval R'.x ((CPolynomial.toPoly B.u).map σ') ^ N)
          ((N : ℤ) • (mpDiv σ' E - mpDiv σ' B)) := by
  sorry

/-- **V7 (the kernel theorem, p-adic; J1–J4; proved in scratch as `TinyAbel.kernel_multi'`).**
Odd `p`, `y² = f` over `ℤ_p` with `f̄` of odd degree `2g + 1`, `d ≤ g` centres with distinct `x̄ᵢ`,
branches `Yᵢ` (`Yᵢ² = f(xᵢ + t)`, `Ȳᵢ(0) ≠ 0`), `τᵢ ∈ pℤ_p` not all `0`: no `A`, `B` over `ℤ_p` with
the divisor facts of `M(E − B)`. -/
theorem kernel_padic {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {g d M : ℕ} (hdg : d ≤ g) (hM : 1 ≤ M)
    {f A B : Polynomial ℤ_[p]} (hf : f.natDegree = 2 * g + 1)
    (hfo : Odd (f.map (PadicInt.toZMod (p := p))).natDegree)
    (x : Fin d → ℤ_[p]) (hx : Function.Injective fun i => PadicInt.toZMod (x i))
    (Y : Fin d → PowerSeries ℤ_[p])
    (hY : ∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) :
      PowerSeries ℤ_[p]))
    (hYu : ∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0)
    (τ : Fin d → ℤ_[p]) (hτ : ∀ i, PadicInt.toZMod (τ i) = 0) (hτ0 : τ ≠ 0)
    (u u' : Fin d → PowerSeries ℤ_[p]) (hu : ∀ i, IsUnit (u i))
    (hU : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) +
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        (((Polynomial.X - Polynomial.C (τ i)) ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u i)
    (hι : ∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) -
      ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * Y i =
        ((Polynomial.X ^ M : Polynomial ℤ_[p]) : PowerSeries ℤ_[p]) * u' i)
    (hinf : (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (d * M)) : False := by
  sorry

/-- **V8 (the divisor facts; J5b–J5h).** For a checked certificate: if `N·(E − B)` is principal over
`C`, the p-adic data of `V7` exist (`A`, `B` primitive integral from the descended function, the
centres from `ū_B`'s roots lifted by Hensel, the `τᵢ` from `E`'s points, the branches, `M = N`).
Stated as: principal ⇒ `False` via `V7`, i.e. the conclusion of the composition. -/
theorem divisor_facts {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N)
    (hprin : ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • (mpDiv σ (baseE inp c) - mpDiv σ (baseB inp c)))) : False := by
  sorry

/-- **V9 (infinite order).** For a checked certificate, `N·D` is never principal, `N ≥ 1`. -/
theorem checkJac_infinite_order {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C) (N : ℕ)
    (hN : 1 ≤ N) :
    ¬ ∃ w : L, HasDivG (checkCurve_of_checkJac h) R w
      ((N : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  sorry

/-- **V10 (no elementary integral).** -/
theorem checkJac_not_elementary {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  sorry

/-- **V11 (soundness).** Every answer holds in every realization over `K`, for every producer. -/
theorem rischJac_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischJac prodA prodL prodK prodT prodR b inp).Holds R := by
  sorry

/-- **V12 (the base answers are kept).** -/
theorem rischJac_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (b : SearchBounds)
    (inp : HypInput) {r : TorResult K inp} (hr : rischTor prodA prodL prodK prodT inp = r)
    (hnr : ∀ a b c t, r ≠ .refused a b c t) :
    rischJac prodA prodL prodK prodT prodR b inp = .base r := by
  sorry

/-- **V13 (the characterized `unknown`).** On `rischTor`'s refusals, with checked residue witnesses
`res`, the genus-`g` step answers `noCertificate b` exactly when the torsion enumeration finds no
`n ≤ b.maxN` with `n·D = 0` and the bounded search found no passing certificate (V14 spells the
search out). No totality claim. -/
theorem rischJac_noCertificate_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b) ↔
      torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  sorry

/-- **V19 (where `noCertificate` comes from; unconditional; v2, M-2).** Any `noCertificate b′`
answer cites the caller's bounds, comes after `rischTor`'s refusal `r`, and after residue witnesses
from `prodR` that **passed `checkRes`**, a torsion enumeration that found nothing, and a bounded
search that found nothing (rule 9c). v3 (M-1′): `checkRes` includes `canonRes`, so `D` is the
canonical residue divisor (unique up to sign, which no check sees), and `sqrtsFor` depends on `d` only
for irrational residue data, where `d` is the squarefree integer of the field: the cited `D` and
search space are then fixed by the input, not chosen by the producer. -/
theorem rischJac_noCertificate_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b b' : SearchBounds) (inp : HypInput) (r : TorResult K inp) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.noCertificate b') →
      b' = b ∧ rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d),
          torsionOrder inp res b.maxN = none ∧ searchJac b inp res = none := by
  sorry

/-- **V20 (where `torsion n` comes from; unconditional; v2, M-2).** Any `torsion n` answer comes
after `rischTor`'s refusal `r` and residue witnesses that **passed `checkRes`**, and `n` is the
torsion enumeration's value on the run's `D`. -/
theorem rischJac_torsion_src (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) (r : TorResult K inp) (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) →
      rischTor prodA prodL prodK prodT inp = r ∧
      ∃ res, prodR inp = some res ∧ checkRes inp res = true ∧
        ∃ _ : Fact (¬ IsSquare res.d), torsionOrder inp res b.maxN = some n := by
  sorry

/-- **V17 (the torsion refusal).** With checked residue witnesses, the step refuses with
`torsion n` exactly when the enumeration returns `n`. -/
theorem rischJac_torsion_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR b inp = .refused r (.torsion n) ↔
      torsionOrder inp res b.maxN = some n := by
  sorry

/-- **V18 (the cited torsion, computationally; v2, L-1).** `torsionOrder = some n` iff `n` is the
least `1 ≤ n ≤ maxN` with `(citer g P D n).u = 1`; and then `n·D` is principal in every
realization (through V1–V4's chain), so the class's order **divides** `n`. That `n` is the order
itself would need uniqueness of reduced representatives, which no statement here gives. -/
theorem torsionOrder_spec {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (maxN n : ℕ) :
    (torsionOrder inp res maxN = some n ↔
      1 ≤ n ∧ n ≤ maxN ∧
      (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u = 1 ∧
      ∀ n', 1 ≤ n' → n' < n →
        (citer (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n').u ≠ 1) ∧
    (torsionOrder inp res maxN = some n → ∀ (R : HypRealization inp C L) (σ : QF res.d →+* C),
      ∃ w : L, HasDivG (checkCurve_of_checkRes hc) R w
        ((n : ℤ) • mpDiv σ (resDiv inp.P res))) := by
  sorry

/-- **V14 (the search is exhaustive within its bounds; v2, M-1).** `searchJac` returns `none` iff
for every prime `p ≤ maxP`, **every** `s ∈ sqrtsFor p inp res` (computed by the run; v3: `[0]` at every odd
`p` for rational residue data), the reduction `D̄`
and its computed `m`, no shift and no `k ≤ maxK` passes `checkJac`. -/
theorem searchJac_none_iff (b : SearchBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] (hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ))) :
    searchJac b inp res = none ↔
      ∀ p ≤ b.maxP, ∀ (hp : Nat.Prime p), ∀ s ∈ sqrtsFor p inp res,
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        ∀ Dbar, redMP p s (resDiv inp.P res) = some Dbar →
        ∀ m, ordMod p (genus inp.P) (pbarPoly p inp.P) Dbar (ordFuel p (genus inp.P)) = some m →
          ∀ t < (shiftMenu res.d inp.P).length, ∀ k ≤ b.maxK,
            checkJac inp ⟨res, ⟨p, s, k, m, t⟩⟩ = false := by
  sorry

/-- **V15 (consistency).** A checked certificate never coexists with a checked `integralLogK`
certificate (ADR 0015). Stage 2a's and ADR 0013's `integral` answers are excluded through V11's
soundness instead, as for ADR 0020's U10 (v2, N-4: the docstring now says what the statement takes). -/
theorem checkJac_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  sorry

/-- **V16 (non-vacuity).** Realizations exist (ADR 0015's `exists_hypRealizationK`, reused). -/
theorem exists_realization_jac [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : JacCert}
    (h : checkJac inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  sorry

/-- **V21 (V7's hypotheses are satisfiable, `τ = 0`; J4; v2, L-3).** The `E = B` instance on
`y² = x⁵ − x + 1` at `p = 3`, one centre `x₀ = 1`, `M = 1`: `A = x − 1`, `B = 0`, `τ = 0`,
`u = u′ = 1`. Every hypothesis of `kernel_padic` holds except `τ ≠ 0`, so V7's hypothesis set is not
vacuous. -/
theorem kernel_padic_nonvacuous [Fact (Nat.Prime 3)] :
    ∃ (x : Fin 1 → ℤ_[3]) (Y : Fin 1 → PowerSeries ℤ_[3]) (τ : Fin 1 → ℤ_[3])
      (u u' : Fin 1 → PowerSeries ℤ_[3]) (A B : Polynomial ℤ_[3]),
      let f : Polynomial ℤ_[3] := Polynomial.X ^ 5 - Polynomial.X + 1
      f.natDegree = 2 * 2 + 1 ∧ Odd (f.map (PadicInt.toZMod (p := 3))).natDegree ∧
      (Function.Injective fun i => PadicInt.toZMod (x i)) ∧
      (∀ i, Y i ^ 2 = ((f.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) :
        PowerSeries ℤ_[3])) ∧
      (∀ i, PadicInt.toZMod (PowerSeries.constantCoeff (Y i)) ≠ 0) ∧
      (∀ i, PadicInt.toZMod (τ i) = 0) ∧ τ = 0 ∧ (∀ i, IsUnit (u i)) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) +
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          (((Polynomial.X - Polynomial.C (τ i)) ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u i) ∧
      (∀ i, ((A.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) -
        ((B.comp (Polynomial.X + Polynomial.C (x i)) : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * Y i =
          ((Polynomial.X ^ 1 : Polynomial ℤ_[3]) : PowerSeries ℤ_[3]) * u' i) ∧
      (A ^ 2 - B ^ 2 * f).natDegree ≤ 2 * (1 * 1) := by
  sorry

end Statements

end Risch.Jac
```

## Appendix B: the tests (`~/scratch/adr23/TestsCantor.lean`, then `Tests.lean`, verbatim; compiled appended to Appendix A in that order)

```lean
/-! # ADR 0023 draft v3 tests, part 1 (Appendix B): Cantor sanity, compiled appended to `Draft.lean`
before part 2 (`Tests.lean`). Kept separate so that the Cantor mutants (wrong reduction steps make
the main tests' multiples explode) run against these cheap guards alone (`mutants-cantor.json`). -/

namespace Risch.Jac.TestsCantor

open Risch Risch.Jac CompPoly

def cX : Poly ℚ := CPolynomial.X
def cC (q : ℚ) : Poly ℚ := CPolynomial.C q

/-! ## Cantor sanity over `ℚ` (PARI/GP: `exp/t4lib.gp`) -/

def P5 : Poly ℚ := cX ^ 5 - cX + 1
def D1 : MP ℚ := ⟨cX - 1, 1⟩
-- 2·((1,1) − ∞) = (x² − 2x + 1, 2x − 1)
#guard (cnsmul 2 P5 D1 2).u == cX ^ 2 - 2 * cX + 1
#guard (cnsmul 2 P5 D1 2).v == 2 * cX - 1
-- D1 + ι D1 = 0, and D1 − D1 = 0
#guard (cadd 2 P5 D1 D1.neg).u == 1
-- associativity on a sample: 3·D1 = D1 + 2·D1
#guard (cnsmul 2 P5 D1 3).u == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).u
#guard (cnsmul 2 P5 D1 3).v == (cadd 2 P5 D1 (cnsmul 2 P5 D1 2)).v
-- validity of a computed multiple: `u ∣ P − v²`, `u` monic, `deg u ≤ g`
#guard ((P5 - (cnsmul 2 P5 D1 7).v * (cnsmul 2 P5 D1 7).v) % (cnsmul 2 P5 D1 7).u) == 0
#guard (cnsmul 2 P5 D1 7).u.leadingCoeff == 1
#guard decide ((cnsmul 2 P5 D1 7).u.natDegree ≤ 2)
-- KEEP (mutation M32): `n < 0` goes through `ι`: `(−2)·D1 = ι(2·D1)`
#guard (czsmul 2 P5 D1 (-2)).u == (cnsmul 2 P5 D1 2).u
#guard (czsmul 2 P5 D1 (-2)).v == -(cnsmul 2 P5 D1 2).v
-- the order mod 3 is 29 (t4)
instance : Fact (Nat.Prime 3) := ⟨by decide⟩
def P5b : Poly (ZMod 3) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordMod 3 2 P5b ⟨CPolynomial.X - 1, 1⟩ 800 == some 29
-- v2, M-5: `ordMod` iterates (one `cadd` per step, early exit); at `p = 23`, v1's cap
-- `23^6 ≈ 1.5·10⁸` would have built that many list cells; the fuel is now the Weil-type bound
instance : Fact (Nat.Prime 23) := ⟨by decide⟩
def P5c : Poly (ZMod 23) := CPolynomial.X ^ 5 - CPolynomial.X + 1
#guard ordFuel 23 2 == 1296
#guard (ordMod 23 2 P5c ⟨CPolynomial.X - 1, 1⟩ (ordFuel 23 2)).isSome
-- `citer` and `firstZero` agree with `cnsmul` on a sample, and `firstZero` finds the order
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u == (cnsmul 2 P5b ⟨CPolynomial.X - 1, 1⟩ 7).u
#guard (citer 2 P5b ⟨CPolynomial.X - 1, 1⟩ 29).u == 1
#guard firstZero 2 P5b ⟨CPolynomial.X - 1, 1⟩ 28 0 MP.zero == none

end Risch.Jac.TestsCantor

/-! # ADR 0023 draft v3 tests (Appendix B): compiled appended to `Draft.lean`

Cantor sanity (against PARI/GP), the path test (a genus-2 input end to end), the run and its
characterized refusal, forgeries (rule 9b), degenerate witnesses (checklist item 2), the torsion
control, and admissibility units. -/

namespace Risch.Jac.Tests

open Risch Risch.G0 Risch.Hyp Risch.HypK Risch.Tor Risch.Jac CompPoly

local notation "X" => Lvl.x 0

/-- The input with the stored integrand computed by `toH` (an honest front end). -/
def inp (P : Lvl 0) (s : XYExpr) : HypInput :=
  let u := (toH P s).getD ⟨0, 0⟩
  ⟨P, s, u.a, u.b⟩

instance : Fact (¬ IsSquare (-2 : ℚ)) := QF.fact_not_isSquare (by decide)

abbrev Q2 := QF (-2)
def qX : Poly Q2 := CPolynomial.X
def qC (q : ℚ) : Poly Q2 := CPolynomial.C ((q : ℚ) : Q2)



/-! ## The path test: `1/((x − 1)·sqrt(x⁵ − x + 1))` (genus 2), end to end -/

-- the curve's Bézout pair (PARI/GP `gcdext(f, f')`)
def sP : Lvl 0 := (1600/2869 : ℚ) * X ^ 3 + (2000/2869 : ℚ) * X ^ 2 + (2500/2869 : ℚ) * X + (3125/2869 : ℚ)
def tP : Lvl 0 := (-320/2869 : ℚ) * X ^ 4 + (-400/2869 : ℚ) * X ^ 3 + (-500/2869 : ℚ) * X ^ 2 +
  (-625/2869 : ℚ) * X + (256/2869 : ℚ)
def res0 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def i0 : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat (-1))) .y))
def c0 : JacCert := ⟨res0, ⟨3, 1, 2, 29, 0⟩⟩
instance : Fact (¬ IsSquare res0.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c0.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i0 res0.base
#guard checkSrcH i0
#guard checkDivisor i0 res0
#guard checkJac i0 c0
-- the residue divisor is `2·((1,1) − ∞)` (over `ℚ(√−2)`, rational)
#guard (resDiv i0.P res0).u.natDegree == 2
#guard (resDiv i0.P res0).u.coeff 1 == (((-2 : ℚ) : QF res0.d))
#guard (resDiv i0.P res0).u.coeff 0 == (((1 : ℚ) : QF res0.d))
-- the base divisor at `k = 2` is `(x² − 9x + 8, 26x − 27)` (PARI/GP)
#guard (baseB i0 c0).u.coeff 1 == (((-9 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).u.coeff 0 == (((8 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).v.coeff 1 == (((26 : ℚ) : QF c0.res.d))
#guard (baseB i0 c0).v.coeff 0 == (((-27 : ℚ) : QF c0.res.d))

/-! ## The run: `rischJac` with only the residue producer (v2: the run computes every `s`) -/

def kindJ {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    JacResult K i → String
  | .base _ => "base"
  | .notElementaryJac .. => "notElementaryJac"
  | .refused _ w => s!"refused {repr w}"

def runJ (i : HypInput) (r : Option TorCert) (b : SearchBounds) : String :=
  kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => r) b i)

#guard runJ i0 (some res0) ⟨3, 2, 60⟩ == "notElementaryJac"
-- the characterized `unknown`: bounds too small (k ≤ 1), no residue witness
#guard runJ i0 (some res0) ⟨3, 1, 60⟩ == "refused Risch.Jac.JacRefuse.noCertificate { maxP := 3, maxK := 1, maxN := 60 }"
#guard runJ i0 none ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.noResidue"
-- residue witnesses that fail `checkRes` are refused before `D` is cited (rule 9c)
#guard runJ i0 (some { res0 with e := 0 }) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
#guard runJ i0 (some ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, 4, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the honest `D` is not torsion of order `≤ 60`
#guard (torsionOrder i0 res0 60).isNone
-- the search's certificate is `c0`'s (p = 3, k = 2, m = 29, shift 0)
#guard (searchJac ⟨3, 2, 60⟩ i0 res0).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 2, 29, 0)

/-! ## v2, M-1: every square root of `d` mod `p` is computed by the run -/

-- both degree-1 primes above a split `p`; nothing for `p = 2`, an inert, a ramified `p`, or a
-- non-integral `d`
#guard sqrtsMod 3 (-2) == [1, 2]
#guard sqrtsMod 5 (-2) == []
#guard sqrtsMod 3 (-6) == []
#guard sqrtsMod 2 (-7) == []
#guard sqrtsMod 3 (1/3) == []
-- v3 (M-1′ (a)): for **rational** residue data `d` plays no role. `resM1` differs from `res0` only in
-- `d = −1` (3 inert, where v2 found nothing); both are canonical, and the search finds the same
-- certificate (every odd prime, `s = 0`). The re-review's pair `res0` / `resM1` now agrees.
def resM1 : TorCert := ⟨res0.base, 0, 1, -1, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare resM1.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 resM1 && ratRes i0 resM1 && ratRes i0 res0
#guard (searchJac ⟨3, 2, 60⟩ i0 resM1).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift)) ==
  (searchJac ⟨3, 2, 60⟩ i0 res0).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift))
#guard runJ i0 (some resM1) ⟨3, 2, 60⟩ == "notElementaryJac"
#guard sqrtsFor 3 i0 resM1 == [0] && sqrtsFor 2 i0 resM1 == []
-- an **irrational** residue point `(−2, √−29)` on `y² = x⁵ − x + 1`: the two primes above 3
-- (`s = 1`, `s = 2`) both certify, with the same `(k, m)` (Galois conjugation maps `D` to `−D = ιD`,
-- so the two reductions are `ι`-images: the ADR's note on M-1)
def iIrr : HypInput := inp (X ^ 5 - X + 1) (.inv (.mul (.add .x (.rat 2)) .y))
def rIrr : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -29, [⟨⟨-2, 0⟩, ⟨0, 1⟩, 1⟩], ⟨0, -1/29⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rIrr.d) := QF.fact_not_isSquare (by decide)
def cIrr (s : ℕ) : JacCert := ⟨rIrr, ⟨3, s, 2, 29, 0⟩⟩
instance (s : ℕ) : Fact (¬ IsSquare (cIrr s).res.d) := inferInstanceAs (Fact (¬ IsSquare rIrr.d))
#guard checkRes iIrr rIrr && checkJac iIrr (cIrr 1) && checkJac iIrr (cIrr 2) && !checkJac iIrr (cIrr 0)
#guard (baseB iIrr (cIrr 1)).v.coeff 0 != (((baseB iIrr (cIrr 1)).v.coeff 0).re : QF rIrr.d)

/-! ## v3, M-1′: canonical residue witnesses (the re-review's producer-choice pairs, now `badResidue`)

`checkDivisor` constrains `d` only up to its square class and `(nᵢ, e)` only up to `(c·nᵢ, e/c)`.
`canonRes` requires `d` a squarefree integer and `gcd(nᵢ) = 1`, so the cited `D` and the searched primes
are the input's. Each pair: the honest witnesses answer; the re-written ones are refused. -/

def res18 : TorCert := ⟨res0.base, 0, 1, -18, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare res18.d) := QF.fact_not_isSquare (by decide)
#guard !checkRes i0 res18 && !canonRes res18
#guard runJ i0 (some res18) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the same field `ℚ(√−29)` written as `ℚ(√−261)` (`√−261 = 3√−29`), the same points
def rIrr9 : TorCert := ⟨rIrr.base, 0, 1, -261, [⟨⟨-2, 0⟩, ⟨0, 1/3⟩, 1⟩], ⟨0, -1/87⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rIrr9.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iIrr rIrr && !checkRes iIrr rIrr9
#guard runJ iIrr (some rIrr9) ⟨3, 2, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- the scaling `(n, e) ↦ (c·n, e/c)` (`D ↦ c·D`)
def resS (c : ℤ) : TorCert := { res0 with places := [⟨⟨1, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard checkRes i0 (resS 1) && !checkRes i0 (resS 2) && !checkRes i0 (resS 3)
#guard runJ i0 (some (resS 2)) ⟨3, 1, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- `d` not an integer (`−1/2`, the field `ℚ(√−2)` again): refused
def resHalf : TorCert := ⟨res0.base, 0, 1, -1/2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
#guard checkDivisor i0 resHalf && !canonRes resHalf && !checkRes i0 resHalf
-- irrational data use `sqrtsMod`: `−29` is a non-residue mod 7, so `p = 7` is skipped; at 3 both roots
#guard sqrtsFor 7 iIrr rIrr == [] && sqrtsFor 3 iIrr rIrr == [1, 2] && !ratRes iIrr rIrr
-- `n = −1` (the sign): canonical, and harmless (`−D` gives `ι`-images)
#guard checkRes i0 (resS (-1)) && runJ i0 (some (resS (-1))) ⟨3, 2, 60⟩ == "notElementaryJac"

/-! ## v3 final (re-review L-2″ (i)): `ratRes` is keyed on the computed `D`

The re-review's input `∫ dx/((x² − 2)·√(x⁵ − 4x + 2))`: places `(±√2, ±√2)` with `n = 1`, `e = 1/4`,
`d = 2`. The points are irrational but `D` is Galois-stable, so its Mumford pair is rational. Before
this change the search tried only primes where 2 splits (not 3, 5, 11, 13); now every odd prime, and
the certificate `(11, 0, 3, 49, 0)` at the inert 11 is checked and searched. -/

def sP2 : Lvl 0 := (-6400/13259 : ℚ) * X ^ 3 + (-4000/13259 : ℚ) * X ^ 2 + (-2500/13259 : ℚ) * X + (-3125/26518 : ℚ)
def tP2 : Lvl 0 := (1280/13259 : ℚ) * X ^ 4 + (800/13259 : ℚ) * X ^ 3 + (500/13259 : ℚ) * X ^ 2 + (625/26518 : ℚ) * X + (-4096/13259 : ℚ)
def iQ2 : HypInput := inp (X ^ 5 - 4 * X + 2) (.inv (.mul (.add (.mul .x .x) (.rat (-2))) .y))
def rQ2 : TorCert := ⟨⟨sP2, tP2, 0, .sol 0⟩, (-1/2 : ℚ) * X ^ 0, (1/4 : ℚ) * X, 2,
  [⟨⟨0, 1⟩, ⟨0, 1⟩, 1⟩, ⟨⟨0, -1⟩, ⟨0, -1⟩, 1⟩], ⟨1/4, 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare rQ2.d) := QF.fact_not_isSquare (by decide +kernel)
def cQ2 : JacCert := ⟨rQ2, ⟨11, 0, 3, 49, 0⟩⟩
instance : Fact (¬ IsSquare cQ2.res.d) := QF.fact_not_isSquare (by decide +kernel)
#guard checkRes iQ2 rQ2 && ratRes iQ2 rQ2 && sqrtsMod 11 rQ2.d == []
#guard sqrtsFor 11 iQ2 rQ2 == [0] && sqrtsFor 3 iQ2 rQ2 == [0]
#guard checkJac iQ2 cQ2
-- the search over `p ≤ 11` (with 3, 5 now tried) finds a certificate
#guard (searchJac ⟨11, 3, 60⟩ iQ2 rQ2).isSome
#guard runJ iQ2 (some rQ2) ⟨11, 3, 60⟩ == "notElementaryJac"

/-! ## v2, M-4: a certificate at a bad-reduction prime (honest input)

`19 ∣ disc(x⁵ − x + 1) = 2869 = 19·151`, so `P̄` has a repeated root mod 19 and the Bézout pair is not
19-integral (v1's dropped conjuncts would reject). The kernel theorem does not need good reduction;
the certificate passes. -/

def c19 : JacCert := ⟨res0, ⟨19, 6, 2, 230, 0⟩⟩
instance : Fact (¬ IsSquare c19.res.d) := QF.fact_not_isSquare (by decide)
#guard !((List.range (pdeg sP + 1)).all fun i => pInt 19 (pcoeff sP i))
#guard checkJac i0 c19

/-! ## v2, M-5: genus 3 under the memory cap (t8's g3-3, `D = 2·[(0, 2) − ∞]`)

`y² = x⁷ − 2x⁶ + 2x⁵ − 2x⁴ + x³ + x² + 2x + 4`; t8 found `p = 3`, `m = 50`, `k = 4` for `(0, 2) − ∞`,
i.e. `(k, m) = (2, 25)` for this `D`. The whole run (the torsion enumeration to 30, the search) -/

def P_g33 : Lvl 0 := (4/1 : ℚ) * X ^ 0 + (2/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (1/1 : ℚ) * X ^ 3 + (-2/1 : ℚ) * X ^ 4 + (2/1 : ℚ) * X ^ 5 + (-2/1 : ℚ) * X ^ 6 + (1/1 : ℚ) * X ^ 7
def i_g33 : HypInput := inp P_g33 (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_g33 (d : ℚ) : TorCert := ⟨⟨(6370181/26392790 : ℚ) * X ^ 0 + (-588235/5278558 : ℚ) * X ^ 1 + (-19139/2639279 : ℚ) * X ^ 2 + (321217/13196395 : ℚ) * X ^ 3 + (340347/26392790 : ℚ) * X ^ 4 + (-369803/26392790 : ℚ) * X ^ 5, (456033/26392790 : ℚ) * X ^ 0 + (-471932/13196395 : ℚ) * X ^ 1 + (398679/26392790 : ℚ) * X ^ 2 + (16634/13196395 : ℚ) * X ^ 3 + (-36786/13196395 : ℚ) * X ^ 4 + (-12743/5278558 : ℚ) * X ^ 5 + (52829/26392790 : ℚ) * X ^ 6, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(2/1 : ℚ), 0⟩, 1⟩], ⟨(1/2 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
instance : Fact (¬ IsSquare (r_g33 (-2)).d) := QF.fact_not_isSquare (by decide)
#guard genus i_g33.P == 3 && checkRes i_g33 (r_g33 (-2))
#guard (searchJac ⟨3, 2, 30⟩ i_g33 (r_g33 (-2))).map (fun c => (c.jp.p, c.jp.s, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 0, 2, 25, 0)
#guard runJ i_g33 (some (r_g33 (-2))) ⟨3, 2, 30⟩ == "notElementaryJac"

/-! ## Forgeries (rule 9b) and degenerate witnesses (checklist item 2) -/

def withJ (j : JacPrime) : JacCert := ⟨res0, j⟩
-- wrong multiplier `m ± 1`, `m = 0`, a multiple of the true order is fine
#guard !checkJac i0 (withJ ⟨3, 1, 2, 28, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 30, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 0, 0⟩)
#guard checkJac i0 (withJ ⟨3, 1, 2, 58, 0⟩)
-- `k = 0` (B = 0) and `k = 1` (ū_B = (x − 1)² not squarefree)
#guard !checkJac i0 (withJ ⟨3, 1, 0, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 1, 29, 0⟩)
-- p = 2, p not prime, s wrong, shift out of range
#guard !checkJac i0 (withJ ⟨2, 0, 2, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨9, 1, 2, 29, 0⟩)
-- v3: rational residue data, so `s` is irrelevant: `s = 0` (which `s² ≡ d` would reject) is accepted
#guard checkJac i0 (withJ ⟨3, 0, 2, 29, 0⟩)
#guard !checkJac i0 (withJ ⟨3, 1, 2, 29, 1⟩)
-- a wrong place (β = −1: the residue equation fails), `e = 0`, a square `d`
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨-1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -2, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨0, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
#guard !checkJac i0 ⟨⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, 4, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩, ⟨3, 1, 2, 29, 0⟩⟩
-- KEEP (mutation M2; rule 9b, a false-claim forgery): `p = 2` on the **order-5** divisor of
-- `1/(x·sqrt(x⁵ + 1))` with `d = −7` (unramified at 2): every conjunct but `p ≠ 2` passes
-- (`B` admissible mod 2, `E ≡ B`, `E ≠ B` at `m = 1`), yet `D` is torsion
def pbarOf (p : ℕ) (P : Lvl 0) : List (ZMod p) := (List.range (pdeg P + 1)).map fun i => modP p (pcoeff P i)
def iT5 : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
def resT7 : TorCert := ⟨⟨1, -X / 5, 0, .sol 0⟩, 0, 1, -7, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def cT2 : JacCert := ⟨resT7, ⟨2, 1, 2, 1, 0⟩⟩
instance : Fact (¬ IsSquare resT7.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cT2.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iT5 resT7 && torsionOrder iT5 resT7 60 == some 5
#guard admissible 2 1 (genus iT5.P) (pbarOf 2 iT5.P) (baseB iT5 cT2) &&
  congNe 2 1 (baseE iT5 cT2) (baseB iT5 cT2)
#guard !checkJac iT5 cT2
-- KEEP (mutation M1; an evidence forgery: no false-claim forgery with composite `p` was found,
-- see the ADR): `p = 4` on `i0` with `d = −7`, every conjunct but primality passing
def res7 : TorCert := ⟨⟨sP, tP, 0, .sol 0⟩, 0, 1, -7, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def c4 : JacCert := ⟨res7, ⟨4, 1, 1, 5, 0⟩⟩
instance : Fact (¬ IsSquare res7.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c4.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 res7
#guard admissible 4 1 (genus i0.P) (pbarOf 4 i0.P) (baseB i0 c4) &&
  congNe 4 1 (baseE i0 c4) (baseB i0 c4)
#guard !checkJac i0 c4
-- v3 (M-1′ (a)): `p ∣ d` (`d = −6`, `p = 3`, `s = 0`) on `i0`, whose residue data are rational, is
-- now an **honest** certificate (v2's M4 KEEP forgery): `d` plays no role for rational data
def res3 : TorCert := ⟨res0.base, 0, 1, -6, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def c3 : JacCert := ⟨res3, ⟨3, 0, 2, 29, 0⟩⟩
instance : Fact (¬ IsSquare res3.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c3.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 res3 && checkJac i0 c3
-- KEEP (mutation M5, v3; an evidence forgery on **irrational** data): `iIrr` (`d = −29`) at
-- `p = 19` with `s = 8` (`8² ≡ 7`, but `−29 ≡ 9`; the true roots are 3 and 16): every conjunct but
-- `s² ≡ d` passes
def cM5 : JacCert := ⟨rIrr, ⟨19, 8, 2, 230, 0⟩⟩
instance : Fact (¬ IsSquare cM5.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes iIrr rIrr && !ratRes iIrr rIrr && pInt 19 rIrr.d && modP 19 rIrr.d ≠ 0 &&
  admissible 19 8 (genus iIrr.P) (pbarOf 19 iIrr.P) (baseB iIrr cM5) &&
  congNe 19 8 (baseE iIrr cM5) (baseB iIrr cM5)
#guard !checkJac iIrr cM5
-- KEEP (mutation M7; an evidence forgery): `lc(P) ≡ 0 (mod p)`: `y² = 5x⁵ + x² − x + 1`, `p = 5`,
-- `d = −1`, `s = 2`, `(k, m) = (5, 20)`; `P̄ = x² − x + 1` has even degree, so the kernel theorem's
-- `Odd (deg f̄)` fails; every other conjunct passes
def P_m7c : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (5/1 : ℚ) * X ^ 5
def i_m7c : HypInput := inp P_m7c (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_m7c (d : ℚ) : TorCert := ⟨⟨(18127/18419 : ℚ) * X ^ 0 + (30575/36838 : ℚ) * X ^ 1 + (950/18419 : ℚ) * X ^ 2 + (-16825/36838 : ℚ) * X ^ 3, (-292/18419 : ℚ) * X ^ 0 + (-6847/36838 : ℚ) * X ^ 1 + (-6115/36838 : ℚ) * X ^ 2 + (-190/18419 : ℚ) * X ^ 3 + (3365/36838 : ℚ) * X ^ 4, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def c7 : JacCert := ⟨r_m7c (-1), ⟨5, 2, 5, 20, 0⟩⟩
instance : Fact (¬ IsSquare (r_m7c (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c7.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i_m7c (r_m7c (-1)) && admissible 5 2 (genus i_m7c.P) (pbarOf 5 i_m7c.P) (baseB i_m7c c7) &&
  congNe 5 2 (baseE i_m7c c7) (baseB i_m7c c7)
#guard !checkJac i_m7c c7
-- KEEP (mutation M21; ADR 0020's N8 pattern): the stored integrand is `i0`'s, the source is `0`;
-- every check but `checkSrcH` passes
def iSrc : HypInput := ⟨i0.P, .rat 0, i0.A, i0.B⟩
#guard checkCurve iSrc res0.base && checkDivisor iSrc res0 && !checkSrcH iSrc
#guard !checkJac iSrc c0
-- KEEP (mutation M23; an evidence forgery): genus 1, `y² = x³ − x + 1`, `d = −2`, `p = 3`, `s = 1`,
-- `(k, m) = (1, 7)`: every conjunct but `5 ≤ deg P` passes (genus 1 is ADR 0020's)
def P_g1a : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 3
def i_g1a : HypInput := inp P_g1a (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_g1a (d : ℚ) : TorCert := ⟨⟨(27/23 : ℚ) * X ^ 0 + (18/23 : ℚ) * X ^ 1, (4/23 : ℚ) * X ^ 0 + (-9/23 : ℚ) * X ^ 1 + (-6/23 : ℚ) * X ^ 2, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def cg1 : JacCert := ⟨r_g1a (-2), ⟨3, 1, 1, 7, 0⟩⟩
instance : Fact (¬ IsSquare (r_g1a (-2)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cg1.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i_g1a (r_g1a (-2)).base && checkSrcH i_g1a && checkDivisor i_g1a (r_g1a (-2)) &&
  admissible 3 1 (genus i_g1a.P) (pbarOf 3 i_g1a.P) (baseB i_g1a cg1) &&
  congNe 3 1 (baseE i_g1a cg1) (baseB i_g1a cg1)
#guard !checkJac i_g1a cg1
-- KEEP (mutation M22; an evidence forgery): even degree, `y² = x⁶ + x² − x + 1`, `d = −1`, `p = 5`,
-- `s = 2`, `(k, m) = (3, 9)`: every conjunct but `Odd (deg P)` passes (with two points at `∞`, Cantor's
-- reduced pairs are not unique representatives, so `E ≠ B` would not mean distinct classes)
def P_e6c : Lvl 0 := (1/1 : ℚ) * X ^ 0 + (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 2 + (1/1 : ℚ) * X ^ 6
def i_e6c : HypInput := inp P_e6c (.inv (.mul (.add .x (.rat (0/1 : ℚ))) .y))
def r_e6c (d : ℚ) : TorCert := ⟨⟨(37444/37423 : ℚ) * X ^ 0 + (33216/37423 : ℚ) * X ^ 1 + (-1392/37423 : ℚ) * X ^ 2 + (-23304/37423 : ℚ) * X ^ 3 + (-18492/37423 : ℚ) * X ^ 4, (21/37423 : ℚ) * X ^ 0 + (-4186/37423 : ℚ) * X ^ 1 + (-5536/37423 : ℚ) * X ^ 2 + (232/37423 : ℚ) * X ^ 3 + (3884/37423 : ℚ) * X ^ 4 + (3082/37423 : ℚ) * X ^ 5, 0, .sol 0⟩, 0, 1, d, [⟨⟨(0/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def ce6 : JacCert := ⟨r_e6c (-1), ⟨5, 2, 3, 9, 0⟩⟩
instance : Fact (¬ IsSquare (r_e6c (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare ce6.res.d) := QF.fact_not_isSquare (by decide)
#guard checkCurve i_e6c (r_e6c (-1)).base && checkSrcH i_e6c && checkDivisor i_e6c (r_e6c (-1)) &&
  admissible 5 2 (genus i_e6c.P) (pbarOf 5 i_e6c.P) (baseB i_e6c ce6) &&
  congNe 5 2 (baseE i_e6c ce6) (baseB i_e6c ce6)
#guard !checkJac i_e6c ce6
-- genus 1 (deg 3) is ADR 0020's: refused here
def i1 : HypInput := inp (X ^ 3 + 1) (.inv (.mul (.add .x (.rat 3)) .y))
#guard !checkRes i1 ⟨⟨1, -X / 3, 0, .sol 0⟩, 0, 1, -26, [], 0, ⟨0, 0, 0⟩⟩
-- a source mismatch (stored integrand not the source)
def iBad : HypInput := ⟨X ^ 5 - X + 1, .inv (.mul (.add .x (.rat (-1))) .y), 0, 0⟩
#guard !checkJac iBad c0

/-! ## Admissibility and congruence units (over `ℚ(√−2)`, `p = 3`, `s = 1`) -/

def Pbar3 : List (ZMod 3) := [1, -1, 0, 0, 0, 1]
-- admissible: (x − 1)(x − 2) mod 3, not Weierstrass
#guard admissible 3 1 2 Pbar3 ⟨qX ^ 2 - 9 * qX + 8, 26 * qX - 27⟩
-- not squarefree: (x − 1)²
#guard !admissible 3 1 2 Pbar3 ⟨qX ^ 2 - 2 * qX + 1, 2 * qX - 1⟩
-- not split: x² + 1 is irreducible mod 3
#guard !admissible 3 1 2 Pbar3 ⟨qX ^ 2 + 1, 0⟩
-- degree 0, degree 3 > g
#guard !admissible 3 1 2 Pbar3 (⟨1, 0⟩ : MP Q2)
#guard !admissible 3 1 2 Pbar3 ⟨(qX - 1) * (qX - 3) * (qX - 5), 0⟩
-- not p-integral
#guard !admissible 3 1 2 Pbar3 ⟨qX - qC (1/3), 0⟩
-- a root of P̄ (Weierstrass mod 3): P̄ = x⁵ − x + 1 has no root mod 3; use a curve that has one
def PbarW : List (ZMod 3) := [0, 1, 0, 0, 0, 1]   -- x⁵ + x, root 0
#guard !admissible 3 1 2 PbarW ⟨qX - 3, 0⟩
#guard admissible 3 1 2 PbarW ⟨qX - 1, 0⟩
-- congruence: equal, different degree, different mod p, non-integral, equal pairs
-- KEEP (mutation M29): only the `√d`-coefficient is not `p`-integral (`x − √−2/3` against `x`);
-- read as `0` it would match
#guard !congNe 3 1 (⟨qX - CPolynomial.C (⟨0, 1/3⟩ : Q2), qC 1⟩ : MP Q2) ⟨qX, qC 1⟩
#guard congNe 3 1 (⟨qX - 4, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 1, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX ^ 2 - 4, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 5, qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - 4, qC 2⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 1 (⟨qX - qC (1/3), qC 7⟩ : MP Q2) ⟨qX - 1, qC 1⟩
-- an irrational coefficient: `√−2 ↦ s`; `s = 1` and `s = 2` both satisfy `s² ≡ −2 (mod 3)` and
-- give different primes `𝔭` (the two degree-1 primes above 3)
def qS : Poly Q2 := CPolynomial.C (⟨0, 1⟩ : Q2)
#guard congNe 3 1 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard !congNe 3 2 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 1, qC 1⟩
#guard congNe 3 2 (⟨qX - qS, qC 1⟩ : MP Q2) ⟨qX - 2, qC 1⟩

/-! ## The shift menu: `0` and the rational roots of `P` -/

#guard (shiftMenu (-2) (X ^ 5 - X + 1)).length == 1
#guard (shiftMenu (-2) (X ^ 5 + X)).length == 2
#guard ((shiftMenu (-2) (X ^ 5 + X)).getD 1 MP.zero).u == qX

/-! ## A shifted certificate (KEEP, mutation M31): `1/((x − 1)·sqrt(x⁵ + x⁴ − x))`, `D = 2·[(1, 1) − ∞]`

`P` has the rational root `0`, so the menu is `[0, (x, 0)]`. Within `p ≤ 13`, `k ≤ 1`, only the shift
`T = (x, 0)` gives a certificate: `(p, s, k, m, shift) = (13, 5, 1, 7, 1)`. -/

def P_s7 : Lvl 0 := (-1/1 : ℚ) * X ^ 1 + (1/1 : ℚ) * X ^ 4 + (1/1 : ℚ) * X ^ 5
def i_s7 : HypInput := inp P_s7 (.inv (.mul (.add .x (.rat (-1/1 : ℚ))) .y))
def r_s7 (d : ℚ) : TorCert := ⟨⟨(3/283 : ℚ) * X ^ 0 + (-4/283 : ℚ) * X ^ 1 + (-1504/283 : ℚ) * X ^ 2 + (-1780/283 : ℚ) * X ^ 3, (-1/1 : ℚ) * X ^ 0 + (-3/283 : ℚ) * X ^ 1 + (4/283 : ℚ) * X ^ 2 + (372/283 : ℚ) * X ^ 3 + (356/283 : ℚ) * X ^ 4, 0, .sol 0⟩, 0, 1, d, [⟨⟨(1/1 : ℚ), 0⟩, ⟨(1/1 : ℚ), 0⟩, 1⟩], ⟨(1/1 : ℚ), 0⟩, ⟨0, 0, 0⟩⟩
def cS : JacCert := ⟨r_s7 (-1), ⟨13, 5, 1, 7, 1⟩⟩
instance : Fact (¬ IsSquare (r_s7 (-1)).d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare cS.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i_s7 (r_s7 (-1)) && (shiftMenu (r_s7 (-1)).d i_s7.P).length == 2
#guard checkJac i_s7 cS
-- v3 (M-1′): the scaled witnesses `(3n, e/3)` (`D ↦ 3D`) are refused
def rS (c : ℤ) : TorCert := { r_s7 (-1) with places := [⟨⟨1, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard !checkRes i_s7 (rS 3) && runJ i_s7 (some (rS 3)) ⟨13, 1, 30⟩ == "refused Risch.Jac.JacRefuse.badResidue"
-- v3: rational residue data, so every odd prime is tried with `s = 0`; still, at every prime `≤ 13`,
-- shift 0 with `k ≤ 1` never certifies, and the search's first certificate uses the shift
#guard [3, 5, 7, 11, 13].all fun p => (List.range 2).all fun k => (List.range 40).all fun m =>
  !checkJac i_s7 ⟨r_s7 (-1), ⟨p, 0, k, m, 0⟩⟩
#guard (searchJac ⟨13, 1, 30⟩ i_s7 (r_s7 (-1))).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 1, 11, 1)
#guard kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some (r_s7 (-1))) ⟨13, 1, 30⟩ i_s7) == "notElementaryJac"

/-! ## The torsion control: `1/(x·sqrt(x⁵ + 1))`, residue divisor of order 5: never certified -/

def resT : TorCert := ⟨⟨1, -X / 5, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
instance : Fact (¬ IsSquare resT.d) := QF.fact_not_isSquare (by decide)
#guard checkDivisor iT resT
#guard (cnsmul (genus iT.P) (polyQF (-2) iT.P) (resDiv iT.P resT) 5).u == 1
#guard checkRes iT resT
#guard (searchJac ⟨13, 6, 60⟩ iT resT).isNone
-- the torsion side: the enumeration finds the order, and the run cites it
#guard torsionOrder iT resT 60 == some 5
-- v3 (M-1′): the scaled witnesses `(5n, e/5)` would cite `torsion 1` for `5·D`; refused instead
def resTS (c : ℤ) : TorCert := { resT with places := [⟨⟨0, 0⟩, ⟨1, 0⟩, c⟩], e := ⟨1 / c, 0⟩ }
#guard !checkRes iT (resTS 5) && runJ iT (some (resTS 5)) ⟨13, 6, 60⟩ == "refused Risch.Jac.JacRefuse.badResidue"
#guard torsionOrder iT resT 4 == none
#guard runJ iT (some resT) ⟨13, 6, 60⟩ == "refused Risch.Jac.JacRefuse.torsion 5"
-- below the order, the search still finds nothing: a characterized `noCertificate`
#guard runJ iT (some resT) ⟨13, 6, 4⟩ == "refused Risch.Jac.JacRefuse.noCertificate { maxP := 13, maxK := 6, maxN := 4 }"

end Risch.Jac.Tests
```

## Mutation specs re-targeted at the library (2026-11-19)

CLAUDE.md checklist item 8 and `scripts/mutate_common.py` rules 10–12: both specs now name the
merged code instead of the scratch draft, whose `import Risch` redeclared it.

- **`0023-mutants.json`:** draft the 16 modules of `Risch/Jac/` that the scratch draft became;
  tests `Test/JacCantorSanity.lean` and `Test/JacSignedOff.lean` (Appendix B parts 1 and 2).
- **`0023-mutants-cantor.json`:** draft `Risch/Jac/Cantor.lean` and `Risch/Jac/Defs.lean` (the 4
  Cantor mutants' patterns and both helpers are there); tests `Test/JacCantorSanity.lean` only.
- **The test split:** Appendix B part 1 (Cantor sanity, 16 `#guard`s) moved verbatim out of
  `Test/JacSignedOff.lean` (now part 2 only, 116 `#guard`s; 132 in total, unchanged) into
  `Test/JacCantorSanity.lean`, with its import narrowed from `Risch.Jac.RunSpec` to
  `Risch.Jac.Defs`. Equivalence check: the same 12 constants and hashes, the same messages; peak
  memory 3502 → 3340 MB. Negative control: the same check with P5's `+ 1` changed to `+ 2` reports
  not equivalent.
- **Why the split:** §8's reason for two specs. With the full `Test/JacSignedOff.lean` as the
  Cantor spec's tests, part 2's multiples explode under M27 (the compile hit the 1,800 s limit).
  Against part 1 alone M27 is caught by 6 guards, as at sign-off.
- **Rule 12** sorries the library proofs in the executable phase: 2 (Cantor spec) and 226 (main
  spec); `mapM_some` is kept (equation-style).
- **Result:** both runs match the tables recorded at sign-off mutant for mutant (Cantor: 4 caught,
  with the same guard counts; main: 40 caught, 6 equivalent, 2 required), exit 0, with no
  survivors, timeouts, stale or orphan listings.

```
$ python3 scripts/mutate_common.py notes/decisions/0023-mutants-cantor.json --strict-listings
proofs sorried (rule 12): 2; kept: []
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (3.5 s)
M26 reduce: stops at deg u <= g + 1 (not reduced): 1 #guard failures, 0 other errors -> caught
M27 compose: P term dropped: 6 #guard failures, 0 other errors -> caught
M28 reduceStep: v' = v (not -v): 4 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 2 #guard failures, 0 other errors -> caught
summary: 4 caught, 0 equivalent, 0 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```

```
$ python3 scripts/mutate_common.py notes/decisions/0023-mutants.json --strict-listings
proofs sorried (rule 12): 226; kept: ['mapM_some (equations)']
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors (27.0 s)
M1 checkJacPrime: no primality: 1 #guard failures, 0 other errors -> caught
M2 checkJacPrime: p = 2 allowed: 1 #guard failures, 0 other errors -> caught
M3 checkJacPrime: d not p-integral allowed: 0 #guard failures, 0 other errors -> survives (equivalent: v3: canonRes (in checkRes, which checkJac runs first) makes d an integer, so pInt p d always holds)
M4 checkJacPrime: p | d allowed: 0 #guard failures, 0 other errors -> survives (required by divisor_facts: for irrational D (ratRes false) V8 embeds ℚ(√d) in ℚ_p by the Hensel lift of s, which needs p ∤ 2d (V7 is over ℤ_p); signed off by the lead, 2026-11-12, with M6's build-stage verification in J5b–J5h)
M5 checkJacPrime: no s^2 = d: 2 #guard failures, 0 other errors -> caught
M6 checkJacPrime: P not p-integral allowed: 0 #guard failures, 0 other errors -> survives (required by divisor_facts: V8 applies V7 (kernel_padic) with f = P : Polynomial ℤ_[p] in the certificate's x-coordinate, so P must be p-integral (an integral model x = t²x′ moves the discs); signed off by the lead, 2026-11-12; build-stage verification in J5b–J5h)
M7 checkJacPrime: lc(P) divisible by p allowed: 1 #guard failures, 0 other errors -> caught
M10 checkJacPrime: m = 0 allowed: 0 #guard failures, 0 other errors -> survives (equivalent: m = 0 gives baseE = baseB (the same computation), which congNe's E ≠ B conjunct rejects)
M11 checkJacPrime: shift out of range allowed: 1 #guard failures, 0 other errors -> caught
M12 admissible: degree 0 allowed: 1 #guard failures, 0 other errors -> caught
M13 admissible: degree > g allowed: 1 #guard failures, 0 other errors -> caught
M14 admissible: no root count (squarefree, split): 7 #guard failures, 0 other errors -> caught
M15 admissible: Weierstrass points allowed: 1 #guard failures, 0 other errors -> caught
M16 congNe: degrees may differ: 0 #guard failures, 0 other errors -> survives (equivalent: redCoeffs returns natDegree + 1 entries, so eu = bu (kept) already forces deg u_E = deg u_B)
M17 congNe: u not compared: 2 #guard failures, 0 other errors -> caught
M18 congNe: v not compared: 2 #guard failures, 0 other errors -> caught
M19 congNe: E = B allowed: 3 #guard failures, 0 other errors -> caught
M20 checkRes: no residue divisor check: 3 #guard failures, 0 other errors -> caught
M21 checkRes: no source check: 1 #guard failures, 0 other errors -> caught
M22 checkRes: even degree allowed: 1 #guard failures, 0 other errors -> caught
M23 checkRes: genus 1 allowed: 1 #guard failures, 0 other errors -> caught
M24 shiftMenu: 0 always offered: 1 #guard failures, 0 other errors -> caught
M25 resDiv: n for 2n: 28 #guard failures, 0 other errors -> caught
M26 reduce: stops at deg u <= g + 1 (not reduced): 7 #guard failures, 0 other errors -> caught
M29 redQF: im not checked p-integral: 1 #guard failures, 0 other errors -> caught
M30 checkJac: square d dispatched to true: 0 #guard failures, 0 other errors -> survives (equivalent: checkJac's else branch (d a square) is unreachable once checkRes's non-square conjunct (kept) passes)
M31 searchJac: only shift 0: 2 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 3 #guard failures, 0 other errors -> caught
M33 redQF: sqrt(d) image ignored: 2 #guard failures, 0 other errors -> caught
M34 checkRes: square d allowed: 0 #guard failures, 0 other errors -> survives (equivalent: a square d still fails the if-h dispatch in checkJac (else false) and in rischJac (else badResidue); the conjunct duplicates it so checkRes alone states the residue check)
M35 checkJac: no checkRes: 6 #guard failures, 0 other errors -> caught
M36 rischJac: D cited without checkRes: 6 #guard failures, 0 other errors -> caught
M37 rischJac: torsion enumeration skipped: 1 #guard failures, 0 other errors -> caught
M38 firstZero: off by one (returns n, not n + 1): 14 #guard failures, 0 other errors -> caught
M39 firstZero: a non-zero class taken as 0 (u of degree <= 1): 12 #guard failures, 0 other errors -> caught
M40 sqrtsMod: only one square root: 2 #guard failures, 0 other errors -> caught
M41 sqrtsMod: p = 2 allowed: 1 #guard failures, 0 other errors -> caught
M42 sqrtsMod: ramified p allowed: 1 #guard failures, 0 other errors -> caught
M43 searchJac: only the first s (one prime above p): 0 #guard failures, 0 other errors -> survives (equivalent: within this ADR's scope, Galois conjugation maps D to ±D: checkDivisor's completeness (#places = deg Dn, the distinct roots of the rational Dn) makes the residue points Galois-stable, and with rank 1 sigma(e) = ±e; with uniqueness of reduced representatives (the L-1 follow-up lemma) Cantor's outputs satisfy sigma(cnsmul D k) = cnsmul D k or its iota-image; the shifts are rational 2-torsion. So (p, s) certifies iff (p, p − s) does, with the same (k, m, shift), and findSome? tries s first. The guard pair cIrr 1 / cIrr 2 shows it; the re-review checked it computationally (symOK))
M44 ordFuel: below the Weil bound: 5 #guard failures, 0 other errors -> caught
M45 searchJac: m not from ordMod (fixed fuel 20): 8 #guard failures, 0 other errors -> caught
M46 canonRes: d need not be squarefree: 4 #guard failures, 0 other errors -> caught
M47 canonRes: d need not be an integer: 1 #guard failures, 0 other errors -> caught
M48 canonRes: gcd(n_i) not checked: 4 #guard failures, 0 other errors -> caught
M49 checkRes: canonRes dropped: 9 #guard failures, 0 other errors -> caught
M50 ratRes: always false (a rational D uses sqrtsMod): 11 #guard failures, 0 other errors -> caught
M51 ratRes: always true (an irrational D skips the embedding): 4 #guard failures, 0 other errors -> caught
M52 sqrtsFor: a rational D searched at no prime: 12 #guard failures, 0 other errors -> caught
summary: 40 caught, 6 equivalent, 2 required by a statement, 0 unexplained survivors [], 0 stale listings [], 0 caught by a timeout [], 0 listed inconclusive [], 0 unlisted inconclusive []
```
