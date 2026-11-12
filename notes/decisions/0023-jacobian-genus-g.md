# ADR 0023: stage 2b-4, infinite order in genus `g ≥ 2` by residue discs (`notElementaryJac`)

**Status:** **draft v1, not signed off** (2026-11-12). The lead answered the four open questions
(2026-11-12; recorded under "Open questions for the lead", with no change to any definition,
statement or test). The independent review is starting.
- **Branch:** `adr23-jacobian` (this file and the mutation spec only; no code under `Risch/`).
- **Lean draft:** Appendix A (`~/scratch/adr23/Draft.lean`, verbatim). It compiles against
  `origin/main` `9e51e78` with 0 errors and 18 `sorry`, one for each of the statements V1–V18.
- **Tests:** Appendix B, verbatim, in two parts compiled in order after the draft:
  `~/scratch/adr23/TestsCantor.lean` (Cantor sanity) and `~/scratch/adr23/Tests.lean`. 94 guards,
  all passing. Ten are KEEP guards, for mutants that survived earlier mutation runs.
- **Mutation specs:** `notes/decisions/0023-mutants.json` and `0023-mutants-cantor.json` (copies of
  `~/scratch/adr23/mutants.json` and `mutants-cantor.json`).
- **Basis:** the lead's decisions of 2026-11-12, quoted under "Context"; the spike report and its
  Lean, kept on the backup branch **`spike/jacobian` at `1791087`** (never merged; outside
  `Risch/`). The evidence is summarised under "Evidence", since scratch is not in the repo.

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
  - **The torsion side is decided by enumeration.** `torsionOrder` computes `n·D` exactly for
    `n ≤ maxN` and cites the least `n` with `n·D = 0` (V17, V18). That is complete within its
    bound, with no theorem needed.

**Corpus impact today: none.** The 2b scoping note finds no hyperelliptic genus-≥ 2 entry that
needs a refutation. This stage's value is generality: the kernel theorem replaces genus-specific
kernel lemmas. The path test is `∫ dx/((x − 1)√(x⁵ − x + 1))`, which is not a corpus entry.

**Plan:** J1–J5 (with a new J5j for descent), **7,800–15,300 Lean lines**, about **4,050**
of them spiked in scratch. Stop triggers S1–S10, with caps of 31 working days ("Stages").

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
| Coleman, "Torsion points on curves and p-adic Abelian integrals", *Annals* 121 (1985) (local, `sources/SOURCES.md`) | Thm 2.9 (the Addition Theorem, p.129); p.130 (`λ_ω` on a disc is the power-series primitive); Prop. 3.1 (p.131: `ι(P) − ι(Q)` torsion iff all `∫_Q^P ι*ω = 0`). **The tiny Abel theorem (J3) is the residue-disc case of Thm 2.9 / Prop. 3.1**; Coleman's proof uses the Néron model, ours residues | page images (PDF pp.20–22) |
| Coleman, "Effective Chabauty", *Duke* 52 (1985) (local) | Lemma 2 (p.767; Newton polygon; our linear Newton step is its `k = 1`, and its `p = 2`, `n(1, ‖2‖) = 2` is our `p = 2` failure); Prop. 5 (p.769; a sibling of the kernel theorem J4) | page images (PDF pp.2–5) |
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
- **The certificate primes:** odd `p`, with `p ∤ d`, `s² ≡ d`, and `P`, its Bézout pair and
  `lc(P)` good at `p`.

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
       - `searchJac b` found nothing, over every prime `p ≤ b.maxP` that has an `s`, every
         `k ≤ b.maxK` and every shift, with `m` computed by `ordMod` over `F_p` (V14).
     - `torsion n` (V17, V18) cites the least `n` with `n·D = 0`, computed exactly. The
       elementary or non-elementary verdict for torsion `D` belongs to ADR 0013 and ADR 0015,
       whose answers come first through `rischTor`.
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
6. **Descent is a stated stage (new: J5j, V6, stop trigger S10).**
   - **Why it is needed.** Trager's step gives `w` in a realization over an arbitrary algebraically
     closed `C`. The divisor facts need `A`, `B` over `ℚ(√d) ⊂ ℚ_p`.
   - **What V6 says** (*our reading*): a degree-0 divisor with `ℚ(√d)`-rational Mumford data is
     principal iff a linear system over `ℚ(√d)` has a nonzero solution, which is field-independent.
     So principality transfers between any two realizations.
   - **This was not in the spike's J5 table.** It was found while writing the statement chain.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | content |
|---|---|---|
| J1 | `MP`, `MP.zero`, `MP.neg`, `MP.Valid`, `monicize` | a Mumford pair `(u, v)` over a field; validity: `u` monic, `deg v < deg u` (or `v = 0`), `u ∣ P − v²` |
| J2 | `compose`, `reduceStep`, `reduce`, `cadd` | Cantor's composition (Bézout data by `xgcd`, computed), one reduction step `u′ = (P − v²)/u` (monic), `v′ = −v mod u′`; reduction to `deg u ≤ g` with fuel; addition |
| J3 | `cnsmul`, `czsmul` | `n·D` by double-and-add (`Nat.bits`); `n ∈ ℤ` through `MP.neg` |
| J4 | `polyQF`, `polyQ`, `genus`, `resDiv` | `P` over `ℚ(√d)` and `ℚ`; `g = (deg P − 1)/2`; the residue class `Σᵢ 2nᵢ·[(αᵢ, βᵢ) − ∞]` from ADR 0020's places |
| J5 | `shiftMenu` | `0`, then `(x − r, 0)` for each rational root `r` of `P` (`0` explicitly when `P(0) = 0`, then `Poly.rationalRoots`, deduplicated) |
| J6 | `JacPrime`, `JacCert` | witnesses only: `p`, `s`, `k`, `m`, the shift index; ADR 0020's `TorCert` (its `pr`, genus 1's prime, is unused) |
| J7 | `redQF`, `redCoeffs`, `evalList` | `a + b√d ↦ a + b·s mod p` when `p`-integral; coefficient lists mod `𝔭`; Horner |
| J8 | `admissible`, `congNe` | `B` admissible mod 𝔭 (above); `E ≡ B mod 𝔭` (same degree, `p`-integral, coefficientwise), `E ≠ B` |
| J9 | `checkRes`, `baseB`, `baseE`, `checkJacPrime`, `checkJac` | the residue part (stage 2a's `checkCurve`, `deg P` odd and `≥ 5`, `checkSrcH`, `checkDivisor`, `d` a non-square); `B`, `E` computed; the prime (`p` an odd prime, `p ∤ d`, `s² ≡ d`, `P` and its Bézout pair `p`-integral, `lc(P)` a unit, `m ≥ 1`, the shift in range, `admissible`, `congNe`) |
| J10 | `SearchBounds`, `JacRefuse`, `JacResult` | the bounds `maxP`, `maxK`, `maxN`; refusals `noResidue`, `badResidue`, `torsion n`, `noCertificate b`, `checkFails`; answers `base`, `notElementaryJac c h`, `refused` |
| J11 | `torsionOrder`, `ordMod`, `redMP`, `searchJac`, `rischJac` | the torsion enumeration; `m` by Cantor over `F_p`; **the bounded search and the run are provenance bodies** (rule 9c: they fix which sub-problems are searched and cited) |
| J12 | `JacResult.Holds`, `ptcG`, `HasDivG`, `mpDiv` | `notElementaryJac`: `hasGen = false` and no elementary integral with any constants (ADR 0011's E7, as ADR 0020's T7); refusals claim nothing. The model-free divisor language: a place's point, "`h` has divisor `D`" at stage 2a's used places, and the divisor of a Mumford pair through `σ : ℚ(√d) → C` |
| — | `checkCurve_of_checkJac` | a proved helper (the curve check inside `checkJac`) |

## Statements for sign-off (Appendix A)

| # | name | statement (informal) | stage |
|---|---|---|---|
| V1 | `cadd_valid` | Cantor addition of valid pairs is valid and reduced (`deg u ≤ g`), for `deg P = 2g + 1` | J5a |
| **V2** | `reduceStep_div` | one reduction step: `div(reduceStep D) − div(D)` is principal (`(y + v)/u`), for valid `D` with `deg u > g`, in every realization, through any `σ` | J5a |
| **V3** | `compose_div` | `div(D₁) + div(D₂) − div(compose D₁ D₂)` is principal | J5a |
| V4 | `chain_div` | for a checked certificate, `m·D − (E − B)` is principal (the shift cancels) | J5a |
| **V5** | `trager_step_odd` | an elementary integral gives `M ≥ 1`, `w` with divisor `M·D` (ADR 0020's U5, odd degree `2g + 1`) | J5 (Trager) |
| **V6** | `principal_descent` | `N·(E − B)` principal in one realization ⇒ in any other (`ℚ(√d)`-rational data) | **J5j (new)** |
| **V7** | `kernel_padic` | the kernel theorem over `ℤ_p`, `p` odd, in Mathlib terms (from `kernel_multi'`) | J1–J4 |
| **V8** | `divisor_facts` | for a checked certificate, `N·(E − B)` principal with `N ≥ 1` ⇒ `False` (through V6 to a realization over `ℚ̄_p`, then V7) | J5b–J5h |
| V9 | `checkJac_infinite_order` | for a checked certificate, `N·D` is never principal, `N ≥ 1` (V4, V8) | J5i |
| V10 | `checkJac_not_elementary` | a checked certificate ⇒ no elementary integral (V5, V9) | J5i |
| V11 | `rischJac_sound` | every answer holds in every realization over `K`, for every producer and every bound | J5i |
| V12 | `rischJac_base` | `rischTor`'s non-refused answers are kept | J5i |
| **V13** | `rischJac_noCertificate_iff` | with checked residue witnesses: `noCertificate b` ⇔ `torsionOrder = none` ∧ `searchJac = none` | J5i |
| **V14** | `searchJac_none_iff` | `searchJac = none` ⇔ for every prime `p ≤ maxP`, its `s`, `D̄`, its computed `m`, every shift and every `k ≤ maxK`, `checkJac` fails | J5i |
| V15 | `checkJac_consistent` | a checked certificate never coexists with a checked `integralLogK` | J5i |
| V16 | `exists_realization_jac` | realizations exist (ADR 0015's) | J5i |
| **V17** | `rischJac_torsion_iff` | with checked residue witnesses: `torsion n` ⇔ `torsionOrder = some n` | J5i |
| **V18** | `torsionOrder_spec` | `torsionOrder = some n` ⇔ `n` is the least `1 ≤ n ≤ maxN` with `(n·D).u = 1`; and then `n·D` is principal in every realization (the cited order is real) | J5i |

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
- **V6** (J5j). Let `ℓ = −ord_∞` of `N·(E − B)`'s pole part.
  - `N·(E − B)` is principal iff some `(A + By)/h`, with `h` the `u`-part, satisfies finitely many
    linear conditions over `ℚ(√d)`:
    - vanishing to given orders at the roots of `u_E`, `u_B`;
    - degree bounds.
  - **The rank of a linear system is field-independent.** So a nonzero solution over `C` gives
    one over `ℚ(√d)`, and then over `C′`.
  - The order conditions at the roots are polynomial divisibilities in `ℚ(√d)[x]` (V2's method),
    so no root of `u` needs to be adjoined.
- **V7** follows from scratch `kernel_multi'` (`TinyAbel/J1Small.lean`):
  - `y₀ᵢ := Yᵢ(0)`, and `branch_unique` identifies `Yᵢ` with the spike's `branch`;
  - `τ ∈ (p) ⇔ toZMod τ = 0` by `PadicInt.ker_toZMod` (`#check`ed);
  - `IsUnit uᵢ` gives the inverse `vᵢ`.
- **V8** (J5b–J5h; spike §12.2's layers). The steps:
  1. V6 moves to a realization over `C′ = ℚ̄_p`, with `σ′` from Hensel's `√d ∈ ℤ_p` with
     `√d ≡ s`.
  2. J5b gives `A + By`.
  3. J5g makes `(A, B)` primitive.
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
- **V11–V18:** as ADR 0020's U7–U11.
  - V13, V14, V17 and V18 unfold `rischJac`, `searchJac` and `torsionOrder` (`List.find?`,
    `findSome?`).
  - V18's second half is V4's chain for `n·D` against `MP.zero`.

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
| — | V13, V14, V17, V18 | **new**: the characterized refusals |

## Evidence: the scratch work (backup branch `spike/jacobian` at `1791087`)

- **The branch.** It has six commits (`b7866d9`, `e7747a7`, `b818e74`, `e9dd86f`, `dbcd7e3`,
  `1791087`) on top of `main` and adds only `spike/jacobian/`, outside `Risch/`. It is never
  merged. This draft's scratch (`~/scratch/adr23/`, including the forgery searches) is backed up
  there too, under `spike/jacobian/adr23/`.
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
- **Sizes grow** roughly like `m²`, with `m ≲ (√p + 1)^{2g}`. S5 is the trigger.
- **The producer order** (decision record): smallest `p` first, then `d = g`, then the shifts.

## Corpus impact

- **None today.** No corpus entry is a genus-≥ 2 hyperelliptic integrand that needs a refutation
  (2b scoping note).
- **J5i's corpus step** is therefore a set of synthetic tests: the path test, the torsion
  control, and a few t8 curves, as `#guard`s with sizes measured against S5.
- **Rule 14** still applies to any future entry (T3 as in ADR 0020).

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | of which spiked | timebox |
|---|---|---|---|---|
| J0 | this draft; checklist; review; sign-off | ~1,000 (draft and tests) | — | 3 days |
| J1 | disc calculus: branches `Yᵢ`, `res`, `resP`, `Dist`, Weierstrass factorizations (Mathlib), log-growth series | 1,200–2,500 | ~1,100 | 3 days (port) |
| J2 | the residue theorem through the trace; the specialization lemma (several discs) | 1,000–2,000 | ~970 | 3 days (port) |
| J3 | the tiny Abel theorem: telescoping, the estimate | 500–1,200 | in J1's files | 1 day (port) |
| J4 | the kernel theorem: linear Newton, Vandermonde, `kernel_multi'`, V7 | 400–900 | ~775 | 1–2 days (port, the J5g refactor) |
| J5a | V1–V4: Cantor's validity and step relations, the chain (V2 prototyped; V3 not) | 1,300–2,650 | ~510 | 6 days |
| J5 (Trager) | V5: `Kind3`, `used_kind`, `place3_kind` for odd `n`, model-free `HasDivG` | 200–450 | — | 2 days |
| J5b–J5h | V8: `A + By`, orders from derivatives, the expansion hom, p-adic divisibility, the degree bound, primitivity, Hensel for the centres and `τᵢ` | 1,100–2,300 | ~180 | 6 days |
| **J5j (new)** | V6: descent (linear algebra over `ℚ(√d)`) | 300–800 | — | 2 days |
| J5i | V9–V18; `Risch/Jac/Check.lean`, `Run.lean`; producer (Python, untrusted) and tests; `Test/JacSignedOff.lean` | 800–1,500 | the draft | 3 days |
| **total** | | **7,800–15,300** (J0's ~1,000 included) | **~4,050** | **caps 31 working days** |

**Merges:** J1–J4 at a milestone through `gate_merge.sh` (the kernel theorem standalone, with no
run integration). Then J5a with J5 (Trager), then J5b–J5j, then J5i.

**Stop triggers** (S1–S6 from spike §4; S7–S9 from §12.2; S10 new):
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
  300 s or the 6,144 MB cap, stop and revisit the producer's order (smallest `p`, `d = g`).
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
  exceeds 800 lines, stop with options:
  1. state V8 for realizations over `C ⊇ ℚ_p` only, and restrict V10 and V11 to such `C`. This
     weakens the meaning, and needs the lead's decision;
  2. carry `A`, `B` as untrusted witnesses over `ℚ(√d)` in the certificate. This is a witness,
     not problem data, but makes the certificate unbounded in size.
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
4. **Keep M6 and M9 as defensive checks, pending the review's verdict.** `checkJacPrime` is
   unchanged, and the mutation table keeps them as reported survivors.

## Follow-ups (recorded, not in this ADR)

- Even degree (two points at `∞`); superelliptic `yⁿ = T`; residue rank `≥ 2`.
- **For torsion `D`, call ADR 0013/0015's checkers with the computed `n`**, instead of only
  citing it (lead, 2026-11-12, answer 2).
- **N(D) with shifts** (the open question): a proof for geometrically simple `J`, `d = g`, would
  need facts not in Mathlib (`NOTE-totality.md`).
- **Lemma-map rows at J5i:**
  - Coleman 1985 Thm 2.9 / Prop. 3.1 (residue-disc case) → `tiny_abel`;
  - *Effective Chabauty* Lemma 2 (`k = 1`) → `newton`;
  - the kernel theorem → `kernel_padic`.
- `TorCert.pr` is unused here. A later cleanup could split the residue witnesses out of
  `TorCert`, but that is a change to ADR 0020's signed-off definitions, so it is not done here.

## Pre-sign-off checklist (CLAUDE.md), run on draft v1

### 1. Rule 9c table

| input | stage/checker | witness or problem data | computed by the run |
|---|---|---|---|
| `inp` (`P`, `src`, `A`, `B`) | all | problem data (ADR 0011's front end; `A`, `B` checked against `src` by `checkSrcH`) | — |
| `res.base` (`s`, `t`, `h`) | `checkRes` (`checkCurve`) | witness (stage 2a's Bézout pair and Hermite part) | `c_r` |
| `res.sD`, `res.tD`, `res.places`, `res.e` | `checkRes` (`checkDivisor`) | witness (ADR 0020's) | `Dn`, the roots, `β² = P(α)`, the residues |
| `res.d` | `checkRes` | witness that fixes the field: **checked non-square** | — |
| `res.pr` | — | unused (genus 1's prime) | — |
| `D` | `resDiv` | — | **computed** (Cantor over `ℚ(√d)`, from the checked places) |
| the shift `T` | `shiftMenu` | the **index** is a witness, checked `< length` | **the menu is computed from `P`** (rational roots, `0` explicit) |
| `B`, `E` | `baseB`, `baseE` | — | **computed** (`k`, `k + m` multiples, plus `T`; Bézout data by `xgcd`) |
| `p`, `s` | `checkJacPrime` | witness | `p` an odd prime, `p ∤ d`, `s² ≡ d`, `P`, `s_P`, `t_P` `p`-integral, `lc(P)` a unit |
| `k`, `m` | `checkJacPrime` | witness | `m ≥ 1`; admissibility of `B`, `E ≡ B`, `E ≠ B` |
| `n` in `torsion n` | `torsionOrder` | — | **computed** (`n·D` exactly, the least `n ≤ maxN`) |
| `b` (`maxP`, `maxK`, `maxN`) | `searchJac`, `torsionOrder` | caller's bounds (cited by `noCertificate b`; they fix the search, not a sub-problem) | — |
| `s` for each `p` (`prodS`) | `searchJac` | witness (checked by `checkJac`) | — |
| `m` in the search | `searchJac` | — | **computed** by `ordMod` over `F_p` (untrusted, re-checked) |

- **No problem data is supplied.**
- **The sub-problems the refusals cite are computed by the run from `f` and checked witnesses:**
  `D`, `n`, the search space.
- **`noCertificate b` and `torsion n` are issued only after `checkRes`.** The guards
  `badResidue` (`e = 0`, and `d = 4`) show this.
- **The meaning (J12) is about `src`.**

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `m = 0`; `m = 28`, `30` (not a multiple of the order 29) | rejected | three guards |
| `m = 58` (a multiple of the order) | **accepted** (`m` is not trusted to be the order) | one guard |
| `k = 0` (`B = 0`, degree 0) | rejected | one guard |
| `k = 1` (`ū_B = (x − 1)²`, not squarefree) | rejected | one guard |
| `p = 2`; `p = 9` (not prime); `s = 0` (`s² ≢ d`); the shift out of range | rejected | four guards |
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
| `notElementaryJac` (`checkJac`) | the path test `checkJac i0 c0`, and the run `runJ i0 … ⟨3, 2, 60⟩`; the shifted path test (`i_s7`, shift 1), certificate and run |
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
| J1–J4 | V7 |
| J5a | V1–V4 |
| J5 (Trager) | V5 |
| J5j | V6 |
| J5b–J5h | V8 |
| J5i | V9–V18 |

The producer (`prodR`, `prodS`) is untrusted.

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
| a function over `C` but the p-adic argument needs one over `ℚ(√d)` | the divisor facts unavailable | `principal_descent` |
| residues mis-assigned, or `D_res` not `~ D` | the wrong class | `trager_step_odd`, `checkJac_not_elementary` |
| the place at `∞` or a Weierstrass place in odd degree `2g + 1` | the divisor misses a place | `trager_step_odd`, `reduceStep_div` |
| `d` a square (`QF d` not a field) | junk arithmetic | `checkJac_infinite_order`, `trager_step_odd` |
| a refusal cites an unchecked `D` | `unknown` about a chosen sub-problem (rule 9c) | `rischJac_noCertificate_iff`, `rischJac_torsion_iff` |
| the cited torsion order wrong | a false `torsion n` | `torsionOrder_spec` |
| the search not exhaustive within its bounds | `noCertificate b` while a certificate exists in the bounds | `searchJac_none_iff`, `rischJac_noCertificate_iff` |
| a source with a generator answered | a meaning about the wrong integrand | `rischJac_sound` |
| ADR 0020's answers changed | a regression | `rischJac_base` |
| `notElementaryJac` and an `integral` answer together | inconsistency | `checkJac_consistent` |
| realizations do not exist | vacuous answers | `exists_realization_jac` |

The output of `check_failure_sites.py` is under "Commands run".

### 8. Mutation controls (the shared harness, `scripts/mutate_common.py`)

**Two specs, one harness.** Both use the same draft and the same proved helpers, `sorry`'d in
every copy (`checkCurve_of_checkRes`, `checkCurve_of_checkJac`).
- **`mutants-cantor.json`** has 4 Cantor mutants (M26, M27, M28, M32). Its tests are only Appendix
  B part 1 (`TestsCantor.lean`).
  - **Why separate:** a wrong reduction step makes part 2's multiples (up to `60·D`, and the
    searches) explode. M28's compile ran past 19 minutes before it was stopped, and the harness's
    1,800 s timeout raises rather than reporting.
  - M26 is also in the main spec, where it finishes and is caught.
  - M27 completed and was caught in an earlier main run (21 guard failures), after more than 11
    minutes. The final main spec leaves it out to stay clear of the timeout.
- **`mutants.json`** has 37 mutants, against both test files.

**Forgeries behind the KEEP guards** (rule 9b; `forge/RESULTS.md`, backed up):

| mutant | forgery | kind |
|---|---|---|
| M2 (`p = 2`) | order-5 `D` on `x⁵ + 1`, `d = −7`, `(p, s, k, m) = (2, 1, 2, 1)` | **false claim** |
| M1 (primality) | `i0`, `d = −7`, `(4, 1, 1, 5)` | evidence (no false-claim forgery with composite `p` found: F1–F4) |
| M4 (`p ∣ d`) | `i0`, `d = −6`, `(3, 0, 2, 29)` | evidence (rational residue data) |
| M7 (`lc(P)` a unit) | `5x⁵ + x² − x + 1`, `d = −1`, `(5, 2, 5, 20)` | evidence |
| M21 (source) | `i0`'s `A`, `B` with source `0` | evidence (ADR 0020's N8) |
| M22 (odd degree) | `x⁶ + x² − x + 1`, `d = −1`, `(5, 2, 3, 9)` | evidence |
| M23 (`deg ≥ 5`) | `x³ − x + 1`, `d = −2`, `(3, 1, 1, 7)` | evidence (genus 1 is ADR 0020's) |
| M29 (`im` integral) | `x − √−2/3` against `x` | unit |
| M32 (`n < 0`) | `(−2)·D = ι(2·D)` | unit |
| M31 (only shift 0) | `x⁵ + x⁴ − x`, `d = −1`: only `(13, 5, 1, 7, shift 1)` within the bounds | path test (honest input) |

An "evidence" forgery passes every conjunct but one, without a known false claim. The claim there
is true or unknown; the evidence is invalid.

**Equivalent mutants** (the reasons are in the spec):
- **M3:** a non-integral `d` has `modP p d = 0`, which M4's conjunct rejects;
- **M8:** given M6, M7, M9 and `checkCurve`'s Bézout identity, `s` is integral;
- **M10:** `m = 0` gives `E = B`;
- **M16:** `eu = bu` already forces equal degrees;
- **M30 and M34:** the non-square check is made twice, by `checkRes`'s conjunct and by the
  `if h : ¬ IsSquare …` dispatch that supplies the `Fact` instance. Each rejects a square `d`
  without the other. Dropping both at once (a double mutant) is not tested.

**Unexplained survivors, reported and not hidden: M6 and M9.**
- **What they are:** `P` `p`-integral, and the Bézout `t` `p`-integral (that is, `P̄` squarefree).
- **The search:** F5 and F6, on six bad-reduction curves (`m ≤ 250`), found no admissible `B`
  at all.
- *Our reading:* the kernel theorem does not assume `f̄` squarefree, so M9's conjunct may be
  unnecessary for soundness. M6's is needed for `f ∈ ℤ_p[x]` as V7 is stated, unless `y` is
  rescaled.
- **Open question 4** asks the lead whether to keep them. Because of them, the main spec's exit
  code is 1.

```
$ python3 scripts/mutate_common.py ~/scratch/adr23/mutants-cantor.json --root ~/scratch/wt-jacobian
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M26 reduce: stops at deg u <= g + 1 (not reduced): 1 #guard failures, 0 other errors -> caught
M27 compose: P term dropped: 3 #guard failures, 0 other errors -> caught
M28 reduceStep: v' = v (not -v): 1 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 2 #guard failures, 0 other errors -> caught
summary: 4 caught, 0 equivalent, 0 unexplained survivors []
exit 0
```

```
$ python3 scripts/mutate_common.py ~/scratch/adr23/mutants.json --root ~/scratch/wt-jacobian
BASE (no mutation, helpers sorry'd): 0 #guard failures, 0 other errors
M1 checkJacPrime: no primality: 1 #guard failures, 0 other errors -> caught
M2 checkJacPrime: p = 2 allowed: 1 #guard failures, 0 other errors -> caught
M3 checkJacPrime: d not p-integral allowed: 0 #guard failures, 0 other errors -> survives (equivalent: a non-p-integral d has modP p d = num * 0⁻¹ = 0 in ZMod p (ZMod's 0⁻¹ = 0), which the kept p ∤ d conjunct (M4) rejects)
M4 checkJacPrime: p | d allowed: 1 #guard failures, 0 other errors -> caught
M5 checkJacPrime: no s^2 = d: 1 #guard failures, 0 other errors -> caught
M6 checkJacPrime: P not p-integral allowed: 0 #guard failures, 0 other errors -> SURVIVES
M7 checkJacPrime: lc(P) divisible by p allowed: 1 #guard failures, 0 other errors -> caught
M8 checkJacPrime: Bezout s not p-integral allowed: 0 #guard failures, 0 other errors -> survives (equivalent: given P p-integral (M6), lc(P) a unit (M7), t p-integral (M9) and checkCurve's s*P + t*P' = 1: if v_p(s) = -e < 0 then (p^e s)‾ * P̄ = 0 in F_p[x] with both factors nonzero, impossible; so s is p-integral)
M9 checkJacPrime: Bezout t not p-integral allowed: 0 #guard failures, 0 other errors -> SURVIVES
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
M25 resDiv: n for 2n: 19 #guard failures, 0 other errors -> caught
M26 reduce: stops at deg u <= g + 1 (not reduced): 5 #guard failures, 0 other errors -> caught
M29 redQF: im not checked p-integral: 1 #guard failures, 0 other errors -> caught
M30 checkJac: square d dispatched to true: 0 #guard failures, 0 other errors -> survives (equivalent: checkJac's else branch (d a square) is unreachable once checkRes's non-square conjunct (kept) passes)
M31 searchJac: only shift 0: 2 #guard failures, 0 other errors -> caught
M32 czsmul: negative n ignored: 2 #guard failures, 0 other errors -> caught
M33 redQF: sqrt(d) image ignored: 2 #guard failures, 0 other errors -> caught
M34 checkRes: square d allowed: 0 #guard failures, 0 other errors -> survives (equivalent: a square d still fails the if-h dispatch in checkJac (else false) and in rischJac (else badResidue); the conjunct duplicates it so checkRes alone states the residue check)
M35 checkJac: no checkRes: 6 #guard failures, 0 other errors -> caught
M36 rischJac: D cited without checkRes: 1 #guard failures, 0 other errors -> caught
M37 rischJac: torsion enumeration skipped: 1 #guard failures, 0 other errors -> caught
M38 torsionOrder: n = 0 included: 9 #guard failures, 0 other errors -> caught
M39 torsionOrder: a non-zero class taken as 0 (v ignored, u of degree <= 1): 5 #guard failures, 0 other errors -> caught
summary: 29 caught, 6 equivalent, 2 unexplained survivors ['M6', 'M9']
exit 1
```

## Commands run (2026-11-12, draft v1)

All runs were from `~/scratch/wt-jacobian`: detached at `origin/main` `9e51e78`, `.lake/packages`
symlinked, and `.lake/build` copied from a recent worktree, as the reviewers do.

- **Compile:**
  `cat Draft.lean TestsCantor.lean Tests.lean > Compiled.lean; /usr/bin/time -f '%e s %M KB' lake
  env lean Compiled.lean`.
  - rc 0, 0 errors, 18 `declaration uses 'sorry'` warnings (V1–V18), 94 guards;
  - 29.5 s, 3.59 GB peak.
- **Control for the guard count:** `Compiled.lean` plus `#guard false` gives exactly one "did not
  evaluate to `true`" error.
- **Mutation:** the shared harness (checklist item 8), on two specs:
  - `python3 scripts/mutate_common.py ~/scratch/adr23/mutants-cantor.json --root
    ~/scratch/wt-jacobian`;
  - `python3 scripts/mutate_common.py ~/scratch/adr23/mutants.json --root ~/scratch/wt-jacobian`.

  Their tables, summaries and exit codes are under "Mutation controls".
- **The failure-site check:** `python3 scripts/check_failure_sites.py
  notes/decisions/0023-jacobian-genus-g.md --section "7. Failure-site table" --draft
  ~/scratch/adr23/Draft.lean`: `failure-site check passed (18 rows)`, exit 0. Its negative
  controls:
  - `~/scratch/adr23/AdrMut1.md`, where the descent row cites `principal_descent_bogus`: exit 1;
  - `~/scratch/adr23/AdrMut2.md`, where the torsion-order row cites only the `def`
    `torsionOrder`: exit 1 ("names no theorem/lemma of the draft").
- **The forgery searches:** `~/scratch/adr23/forge/` (F1–F9; backed up under
  `spike/jacobian/adr23/forge/`, with `RESULTS.md`). Each is a `lake env lean` run of the draft
  plus a search file, under `timeout 900`–`1800`. The forgeries found became KEEP guards.
- **Mathlib names cited** (rule 1), `#check`ed in `~/scratch/adr23/chk/Names.lean`:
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

## Appendix A: the Lean draft (`~/scratch/adr23/Draft.lean`, verbatim; draft v1)

```lean
import Risch.Tor.Run
import Risch.Rational.Poly
import Risch.Rational.RationalRoots

/-!
# ADR 0023 draft v1: stage 2b-4, infinite order in genus `g ≥ 2` by residue discs (`notElementaryJac`)

Odd-degree hyperelliptic curves `y² = P` (`deg P = 2g + 1 ≥ 5`), rank-1 residues over `ℚ(√d)`
(ADR 0020's residue witnesses, reused). The certificate: one odd prime `p` (degree-1 `𝔭` via
`√d ↦ s`), `k`, `m`, and a **shift index** into a menu the run computes from `P`; the run computes
the residue divisor class `D`, the shift `T`, `B = red(kD + T)` and `E = red((k+m)D + T)` by
Cantor's algorithm; the checker verifies `B` admissible mod `𝔭`, `E ≡ B mod 𝔭`, and `E ≠ B`.

Definitions J1–J12 (for sign-off) are computable where the checker uses them. Statements V1–V16
are `sorry` (the build proves them; several are proved in scratch: see the ADR's evidence).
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

/-- **J9.** The residue part, checked before anything cites `D` (rule 9c): stage 2a's curve check,
`deg P` odd and `≥ 5`, the source, ADR 0020's residue divisor, and `d` a non-square. -/
def checkRes (inp : HypInput) (res : TorCert) : Bool :=
  checkCurve inp res.base && decide (Odd (pdeg inp.P)) && decide (5 ≤ pdeg inp.P) &&
  checkSrcH inp && checkDivisor inp res &&
  !(decide (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)))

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

/-- **J9.** The prime: `p` an odd prime, `p ∤ d`, `s² ≡ d`, `P` and its Bézout pair `p`-integral
with `lc(P)` a unit mod `p` (good reduction), `m ≥ 1`, the shift in the menu, `B` admissible,
`E ≡ B`, `E ≠ B`. -/
def checkJacPrime (inp : HypInput) (c : JacCert) [Fact (¬ IsSquare c.res.d)] : Bool :=
  let p := c.jp.p
  let Pbar := (List.range (pdeg inp.P + 1)).map fun i => modP p (pcoeff inp.P i)
  decide (Nat.Prime p) && decide (p ≠ 2) &&
  pInt p c.res.d && decide (modP p c.res.d ≠ 0) &&
  decide ((c.jp.s : ZMod p) ^ 2 = modP p c.res.d) &&
  ((List.range (pdeg inp.P + 1)).all fun i => pInt p (pcoeff inp.P i)) &&
  decide (modP p (pcoeff inp.P (pdeg inp.P)) ≠ 0) &&
  ((List.range (pdeg c.res.base.s + 1)).all fun i => pInt p (pcoeff c.res.base.s i)) &&
  ((List.range (pdeg c.res.base.t + 1)).all fun i => pInt p (pcoeff c.res.base.t i)) &&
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
  /-- `n·D = 0` for the computed `D` (the least such `n ≤ maxN`): the torsion side, ADR 0013/0015's -/
  | torsion (n : ℕ)
  /-- `D` is not torsion of order `≤ maxN`, and the bounded search found no certificate -/
  | noCertificate (b : SearchBounds)
  | checkFails
  deriving DecidableEq, Repr

/-- **J10.** The answer. -/
inductive JacResult (K : Type) [Field K] [DecidableEq K] [CharZero K] (inp : HypInput) where
  | base (r : TorResult K inp)
  | notElementaryJac (c : JacCert) (h : checkJac inp c = true)
  | refused (r : TorResult K inp) (whyJ : JacRefuse)

/-- **J11.** The order of `D mod 𝔭` by Cantor over `F_p` (the search's computation of `m`;
untrusted, re-checked by `checkJac`). -/
def ordMod (p g : ℕ) [Fact (Nat.Prime p)] (Pbar : Poly (ZMod p)) (Dbar : MP (ZMod p))
    (cap : ℕ) : Option ℕ :=
  ((List.range cap).map (· + 1)).find? fun n => (cnsmul g Pbar Dbar n).u == 1

/-- **J11.** The torsion enumeration (complete within its bound, no theorem needed): the least
`1 ≤ n ≤ maxN` with `n·D = 0`, computed exactly over `ℚ(√d)`. -/
def torsionOrder (inp : HypInput) (res : TorCert) [Fact (¬ IsSquare res.d)] (maxN : ℕ) : Option ℕ :=
  ((List.range maxN).map (· + 1)).find? fun n =>
    (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u == 1

/-- Reduce a Mumford pair mod `𝔭` to a pair over `F_p` (none if not `p`-integral). -/
def redMP {d : ℚ} [Fact (¬ IsSquare d)] (p s : ℕ) [Fact (Nat.Prime p)] (D : MP (QF d)) : Option (MP (ZMod p)) :=
  match redCoeffs p s D.u, redCoeffs p s D.v with
  | some cu, some cv =>
    some ⟨((List.range cu.length).map fun i => CPolynomial.C (cu.getD i 0) * CPolynomial.X ^ i).sum,
          ((List.range cv.length).map fun i => CPolynomial.C (cv.getD i 0) * CPolynomial.X ^ i).sum⟩
  | _, _ => none

/-- **J11.** The bounded search (a provenance body, rule 9c: everything but the residue witnesses
and `s` is computed): primes `3 ≤ p ≤ maxP`, `k ≤ maxK`, every shift, `m` from `ordMod`. -/
def searchJac (b : SearchBounds) (inp : HypInput) (res : TorCert) (sOf : ℕ → Option ℕ) :
    Option JacCert :=
  if hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)) then
  haveI := QF.fact_not_isSquare hd
  ((List.range (b.maxP + 1)).filter Nat.Prime).findSome? fun p =>
    match sOf p with
    | none => none
    | some s =>
      if hp : Nat.Prime p then
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        let Pbar : Poly (ZMod p) :=
          ((List.range (pdeg inp.P + 1)).map fun i =>
            CPolynomial.C (modP p (pcoeff inp.P i)) * CPolynomial.X ^ i).sum
        match redMP p s (resDiv inp.P res) with
        | none => none
        | some Dbar =>
          match ordMod p (genus inp.P) Pbar Dbar (p ^ (2 * genus inp.P + 2)) with
          | none => none
          | some m =>
            ((List.range (shiftMenu res.d inp.P).length).flatMap fun t =>
              (List.range (b.maxK + 1)).map fun k => (⟨res, ⟨p, s, k, m, t⟩⟩ : JacCert)).find?
              fun c => checkJac inp c
      else none
  else none

/-- **J11.** The run: ADR 0020's `rischTor` first (unchanged); on its refusals, the residue
witnesses `prodR` (checked by `checkRes` before `D` is used), the torsion enumeration
`torsionOrder`, then `s` from `prodS` and the bounded search `searchJac b`. -/
def rischJac {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (prodS : ℚ → ℕ → Option ℕ) (b : SearchBounds)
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
            match searchJac b inp res (prodS res.d) with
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

/-! ## Statements (V1–V16), `sorry` -/

section Statements

open Classical

/-- The curve check inside `checkRes` (a proved helper used by the statements). -/
theorem checkCurve_of_checkRes {inp : HypInput} {res : TorCert} (h : checkRes inp res = true) :
    checkCurve inp res.base = true := by
  simp only [checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1

/-- The curve check inside `checkJac` (a proved helper used by the statements). -/
theorem checkCurve_of_checkJac {inp : HypInput} {c : JacCert} (h : checkJac inp c = true) :
    checkCurve inp c.res.base = true := by
  simp only [checkJac, checkRes, Bool.and_eq_true] at h; exact h.1.1.1.1.1.1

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
`D_res = Σᵢ nᵢ([Pᵢ] − [ιPᵢ])`. -/
theorem trager_step_odd {inp : HypInput} {c : JacCert} (h : checkJac inp c = true)
    (R : HypRealization inp C L) [Fact (¬ IsSquare c.res.d)] (σ : QF c.res.d →+* C)
    (he : HasElementaryIntegralAnyConstants L R.srcVal) :
    ∃ (M : ℕ) (w : L), 1 ≤ M ∧ HasDivG (checkCurve_of_checkJac h) R w
      ((M : ℤ) • mpDiv σ (resDiv inp.P c.res)) := by
  sorry

/-- **V6 (descent from `C` to `ℚ(√d)`; new, J5j).** If a divisor of `ℚ(√d)`-rational Mumford data
is principal over one algebraically closed `C`, a function with that divisor exists with
coefficients in `ℚ(√d)`: `A + B·y` over `ℚ(√d)[x]` divided by a `ℚ(√d)`-polynomial (degree-0 divisors:
principal ⇔ a nonzero solution of a linear system over `ℚ(√d)`, field-independent). Stated over
two fields `C`, `C'`. -/
theorem principal_descent {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    {d : ℚ} [Fact (¬ IsSquare d)] (E B : MP (QF d)) (N : ℕ)
    {C' L' : Type} [Field C'] [IsAlgClosed C'] [CharZero C'] [Field L'] [Differential L']
    [Algebra C' L'] (R : HypRealization inp C L) (R' : HypRealization inp C' L')
    (σ : QF d →+* C) (σ' : QF d →+* C') :
    (∃ h : L, HasDivG hc R h ((N : ℤ) • (mpDiv σ E - mpDiv σ B))) →
      ∃ h' : L', HasDivG hc R' h' ((N : ℤ) • (mpDiv σ' E - mpDiv σ' B)) := by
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
    (prodS : ℚ → ℕ → Option ℕ) (b : SearchBounds) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischJac prodA prodL prodK prodT prodR prodS b inp).Holds R := by
  sorry

/-- **V12 (the base answers are kept).** -/
theorem rischJac_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodR : HypInput → Option TorCert) (prodS : ℚ → ℕ → Option ℕ) (b : SearchBounds)
    (inp : HypInput) {r : TorResult K inp} (hr : rischTor prodA prodL prodK prodT inp = r)
    (hnr : ∀ a b c t, r ≠ .refused a b c t) :
    rischJac prodA prodL prodK prodT prodR prodS b inp = .base r := by
  sorry

/-- **V13 (the characterized `unknown`).** On `rischTor`'s refusals, with checked residue witnesses
`res`, the genus-`g` step answers `noCertificate b` exactly when the torsion enumeration finds no
`n ≤ b.maxN` with `n·D = 0` and the bounded search found no passing certificate (V14 spells the
search out). No totality claim. -/
theorem rischJac_noCertificate_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (prodS : ℚ → ℕ → Option ℕ) (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] :
    rischJac prodA prodL prodK prodT prodR prodS b inp = .refused r (.noCertificate b) ↔
      torsionOrder inp res b.maxN = none ∧ searchJac b inp res (prodS res.d) = none := by
  sorry

/-- **V17 (the torsion refusal).** With checked residue witnesses, the step refuses with
`torsion n` exactly when the enumeration returns `n`. -/
theorem rischJac_torsion_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodR : HypInput → Option TorCert)
    (prodS : ℚ → ℕ → Option ℕ) (b : SearchBounds) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hrr : ∃ a b c t, r = .refused a b c t)
    {res : TorCert} (hres : prodR inp = some res) (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (n : ℕ) :
    rischJac prodA prodL prodK prodT prodR prodS b inp = .refused r (.torsion n) ↔
      torsionOrder inp res b.maxN = some n := by
  sorry

/-- **V18 (the cited torsion is real and least).** `torsionOrder = some n` iff `1 ≤ n ≤ maxN`,
`n·D = 0` and no smaller positive multiple is `0`; and then `n·D` is principal in every
realization (through V1–V4's chain), so the cited order is the residue divisor's. -/
theorem torsionOrder_spec {inp : HypInput} {res : TorCert} (hc : checkRes inp res = true)
    [Fact (¬ IsSquare res.d)] (maxN n : ℕ) :
    (torsionOrder inp res maxN = some n ↔
      1 ≤ n ∧ n ≤ maxN ∧
      (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n).u = 1 ∧
      ∀ n', 1 ≤ n' → n' < n →
        (cnsmul (genus inp.P) (polyQF res.d inp.P) (resDiv inp.P res) n').u ≠ 1) ∧
    (torsionOrder inp res maxN = some n → ∀ (R : HypRealization inp C L) (σ : QF res.d →+* C),
      ∃ w : L, HasDivG (checkCurve_of_checkRes hc) R w
        ((n : ℤ) • mpDiv σ (resDiv inp.P res))) := by
  sorry

/-- **V14 (the search is exhaustive within its bounds).** `searchJac` returns `none` iff no
`(p, k, shift)` in the bounds, with `s = sOf p` and `m` the computed order, passes `checkJac`. -/
theorem searchJac_none_iff (b : SearchBounds) (inp : HypInput) (res : TorCert)
    [Fact (¬ IsSquare res.d)] (hd : ¬ (IsSquare res.d.num ∧ IsSquare (res.d.den : ℤ)))
    (sOf : ℕ → Option ℕ) :
    searchJac b inp res sOf = none ↔
      ∀ p ≤ b.maxP, ∀ (hp : Nat.Prime p), ∀ s, sOf p = some s →
        haveI : Fact (Nat.Prime p) := ⟨hp⟩
        ∀ Dbar, redMP p s (resDiv inp.P res) = some Dbar →
        ∀ m, ordMod p (genus inp.P)
            (((List.range (pdeg inp.P + 1)).map fun i =>
              CPolynomial.C (modP p (pcoeff inp.P i)) * CPolynomial.X ^ i).sum)
            Dbar (p ^ (2 * genus inp.P + 2)) = some m →
          ∀ t < (shiftMenu res.d inp.P).length, ∀ k ≤ b.maxK,
            checkJac inp ⟨res, ⟨p, s, k, m, t⟩⟩ = false := by
  sorry

/-- **V15 (consistency).** A checked certificate never coexists with a checked `integral` answer
of stage 2a, ADR 0013 or ADR 0015 (as ADR 0020's U10). -/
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

end Statements

end Risch.Jac
```

## Appendix B: the tests (`~/scratch/adr23/TestsCantor.lean`, then `Tests.lean`, verbatim; compiled appended to Appendix A in that order)

```lean
/-! # ADR 0023 draft v1 tests, part 1 (Appendix B): Cantor sanity, compiled appended to `Draft.lean`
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

end Risch.Jac.TestsCantor

/-! # ADR 0023 draft v1 tests (Appendix B): compiled appended to `Draft.lean`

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

/-! ## The run: `rischJac` with only the residue producer and `s` -/

def sqrtMod (d : ℚ) (p : ℕ) : Option ℕ :=
  (List.range p).find? fun s => decide ((s : ZMod p) ^ 2 = modP p d)

def kindJ {K : Type} [Field K] [DecidableEq K] [CharZero K] {i : HypInput} :
    JacResult K i → String
  | .base _ => "base"
  | .notElementaryJac .. => "notElementaryJac"
  | .refused _ w => s!"refused {repr w}"

def runJ (i : HypInput) (r : Option TorCert) (b : SearchBounds) : String :=
  kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => r) sqrtMod b i)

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
#guard (searchJac ⟨3, 2, 60⟩ i0 res0 (sqrtMod res0.d)).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (3, 2, 29, 0)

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
#guard !checkJac i0 (withJ ⟨3, 0, 2, 29, 0⟩)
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
-- KEEP (mutation M4; an evidence forgery): `p ∣ d` (`d = −6`, `p = 3`, `s = 0`) on `i0`, every
-- other conjunct passing (the residue data are rational, so `√d ↦ 0` changes nothing here)
def res3 : TorCert := ⟨res0.base, 0, 1, -6, [⟨⟨1, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def c3 : JacCert := ⟨res3, ⟨3, 0, 2, 29, 0⟩⟩
instance : Fact (¬ IsSquare res3.d) := QF.fact_not_isSquare (by decide)
instance : Fact (¬ IsSquare c3.res.d) := QF.fact_not_isSquare (by decide)
#guard checkRes i0 res3 && admissible 3 0 (genus i0.P) (pbarOf 3 i0.P) (baseB i0 c3) &&
  congNe 3 0 (baseE i0 c3) (baseB i0 c3)
#guard !checkJac i0 c3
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
#guard (List.range 2).all fun k => (List.range 40).all fun m => !checkJac i_s7 ⟨r_s7 (-1), ⟨13, 5, k, m, 0⟩⟩
#guard (searchJac ⟨13, 1, 30⟩ i_s7 (r_s7 (-1)) (sqrtMod (-1))).map (fun c => (c.jp.p, c.jp.k, c.jp.m, c.jp.shift)) == some (13, 1, 7, 1)
#guard kindJ (rischJac (K := Q2) (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none)
    (fun _ => some (r_s7 (-1))) sqrtMod ⟨13, 1, 30⟩ i_s7) == "notElementaryJac"

/-! ## The torsion control: `1/(x·sqrt(x⁵ + 1))`, residue divisor of order 5: never certified -/

def resT : TorCert := ⟨⟨1, -X / 5, 0, .sol 0⟩, 0, 1, -2, [⟨⟨0, 0⟩, ⟨1, 0⟩, 1⟩], ⟨1, 0⟩, ⟨0, 0, 0⟩⟩
def iT : HypInput := inp (X ^ 5 + 1) (.inv (.mul .x .y))
instance : Fact (¬ IsSquare resT.d) := QF.fact_not_isSquare (by decide)
#guard checkDivisor iT resT
#guard (cnsmul (genus iT.P) (polyQF (-2) iT.P) (resDiv iT.P resT) 5).u == 1
#guard checkRes iT resT
#guard (searchJac ⟨13, 6, 60⟩ iT resT (sqrtMod resT.d)).isNone
-- the torsion side: the enumeration finds the order, and the run cites it
#guard torsionOrder iT resT 60 == some 5
#guard torsionOrder iT resT 4 == none
#guard runJ iT (some resT) ⟨13, 6, 60⟩ == "refused Risch.Jac.JacRefuse.torsion 5"
-- below the order, the search still finds nothing: a characterized `noCertificate`
#guard runJ iT (some resT) ⟨13, 6, 4⟩ == "refused Risch.Jac.JacRefuse.noCertificate { maxP := 13, maxK := 6, maxN := 4 }"

end Risch.Jac.Tests
```
