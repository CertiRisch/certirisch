# ADR 0011: stage 2a, residue-free integrands on hyperelliptic curves `y² = P(x)`

Status: **Signed off as at `1d1c23e` (lead, 2026-11-09). Built: S1–S4 done, H1–H12 proved (build log below).** In the lead's words: "definitions as
in v1, statements H1–H12 with H7's added hypothesis hc, the checks and refusal reasons, the corpus
expectations, the stages S1–S4 with their timeboxes and stop triggers, and the recorded
follow-ups." Next: S1–S4 through `gate_merge.sh`, batching at milestones, each new test's peak
memory measured as well as its time; report at the end or at any stop trigger; if T2 fires in S2,
stop and bring the four options with a recommendation. (Draft v2 followed the independent review,
`notes/reviews/2026-11-09-adr11.md`; v1 was `339b3a8`. The only statement change from v1 is H7's
added hypothesis `hc : checkCurve inp c = true` (review R1); every definition is unchanged
(v2 changes in "Changes in v2").)

Branch `stage2-scope`. Follows `notes/research/v2-stage2-scope.md` (cited as **S2-note**) and the
lead's decisions on it (2026-11-09): (1) stage 2a first; (2) explicit hyperelliptic places,
designed so general places can come later; (3) Nagell–Lutz vs formal groups at stage 2b; (4) the
Rubi algebraic files committed under `sources/`; (5) R-exp-1096 recorded as ADR 0010's F1.
Everything marked *our reading* is this session's interpretation, not a statement of a source.

## Summary

- **What it answers.** Integrands `A(x) + B(x)·y` on `y² = P(x)`, `P ∈ ℚ[x]` squarefree of degree
  `≥ 3` (genus `≥ 1`), whose odd part `B·y dx` has **no residues**. It answers `integral` with a
  checked antiderivative of the odd part, or `notElementary` with a proof. Integrands with
  residues in the odd part are **refused** (stage 2b; the even part `A` may have residues).
Genus 0 stays with ADRs 0009/0010.
- **How.** An untrusted producer (Trager's Hermite reduction and a linear solve) supplies witnesses;
  the run checks them by multiplying and comparing:
  1. a Bézout pair `s·P + t·P′ = 1` (`P` squarefree; no gcd computed);
  2. the stored integrand is the user's source, in the basis `{1, y}`;
  3. a Hermite part `h·y` leaves `c_r / y` with `c_r = (B − h′ − h·P′/(2P))·P` a **polynomial**
     (no finite poles);
  4. no residue at infinity: `deg P` odd, or one rational number `resInfQ` is `0`;
  5. the system `2P·b′ + P′·b = 2c_r` (`deg b ≤ deg c_r + 1 − deg P`): a solution `b` gives
     `integral`, an inconsistency vector gives `notElementary`.
- **The one deep theorem** is H5, **residue-free Liouville on `y² = P`**: *a residue-free
  `c dx/y` with an elementary integral has an antiderivative in `C(x, y)`* (Trager pp.54–55,
  Ch. 5 §1, with p.49's remark that exact differentials have zero residues, specialized to zero
  residues). It needs Liouville's theorem (the project's `liouville_anyConstants`) and residues at
  the **explicit places** of `y² = P` (decision 2). H5 + H6 replace the exit of Trager's
  Theorem 1 (p.50). Everything else is identities, rational-function algebra (H6) and linear
  algebra (H7).
- **Corpus impact** (Rubi's 40 algebraic files, 5,309 parameter-free entries; untrusted triage and
  producer prototype): **483 entries answered**, 73 `integral` and 410 `notElementary`, the
  latter **proved** where Rubi's answers (`EllipticF`, `EllipticE`, `EllipticPi`,
  `Hypergeometric2F1`) only presume it. 202 entries with residues are refused. The prototype's
  answers differ from Rubi's on **0** entries.
- **Plan.** S1–S4, 5,600–15,900 Lean lines, timebox caps summing to 18 working days, calendar guess
  2–4 weeks if T2 does not fire; the explicit local theory (S2) is the risk, with a stop trigger
  at 3,500 lines (T2, with its options listed).

## Context

- **S2-note §1.1**: Trager's algorithm on `y² = P` uses the integral basis `{1, y}`, Hermite
  reduction (Ch. 4 §2) and Theorem 1 (p.50): "If `g dx` is a differential with zero residues and
  no poles at infinity, then the algorithm … computes a function `h` such that `(g − h′) dx` has no
  finite poles and is zero if `g dx` was integrable." Theorem 1 is about his Hermite algorithm's
  output, assumes no poles at infinity and uses a basis normal at infinity (its proof, pp.49–50,
  uses Lemmas 3–4 and normality). **H5 needs none of these.** Its content is Ch. 5 §1
  (pp.54–55, page images read for v2): log terms whose coefficients `b_k` are independent of the
  residues have `du_k/u_k` with zero residues everywhere, so "each `u_k` has order zero
  everywhere, is thus a constant"; and p.49: "the derivative of any algebraic function has zero
  residue everywhere". H5 is that argument with all residues zero.
- **This ADR restates the exit so that it needs no normality at infinity** (*our reading*):
  Liouville plus residues give an antiderivative in the field (H5); its poles are then bounded by
  rational-function algebra (H6), and the bounded linear system decides (H7). Hermite reduction
  becomes the producer's job: the run only checks that its remainder has no finite poles.
- **Stichtenoth §4.2** (pp.161–167): at a degree-one place the completion is `C((t))` (Thm 4.2.6),
  `d/dt` is termwise (Prop 4.2.7), the residue is the coefficient of `t⁻¹` (Def 4.2.8) and changes
  with the parameter by `ds/dt` (Prop 4.2.9). The Residue Theorem (Cor 4.3.3) is not needed.
- **Reuse:** ADR 0009's `XYExpr` (the source language, without generators), its source-check
  pattern, refusals distinct from `unknown`, the `#guard` test style; v1's `liouville`,
  `liouville_anyConstants`, `hasElementaryIntegral_of_liouville`, `liouvilleForm_map`,
  `hasElementaryIntegral_of_eq_deriv` (all in `Risch/`, found by `grep`, statements read).

## Scope

- **In:** `y² = P`, `P ∈ ℚ[x]` squarefree, `deg P ≥ 3`; integrands in `ℚ(x)(y)` given by a source
  `XYExpr` in `x` and `y`; residue-free odd part; constants of realizations algebraically closed
  of characteristic 0 (as ADRs 0009–0010).
- **Out (refused):** nonzero residues (2b); `deg P ≤ 2` (ADRs 0009/0010); radicals of index `≠ 2`,
  several radicals, nested radicals, constant radicands, exp/log over the curve (stage 3).
- **Out (not attempted):** a Lean-executable producer (the producer is untrusted Python, as
  ADR 0009's front end); integrating the even part `A` inside `rischHyp` (the lead's answer 1:
  carried alongside when cheap, S4).

## Decisions proposed

1. **Store the integrand in the basis `{1, y}` and check it against the source** (`checkSrcH`, as
   ADR 0009's `checkSrc`). The answers speak about the source evaluated in `x`, `y`.
2. **Split off the even part** (H4): `A + B·y` has an elementary integral iff `B·y` does, since
   `y ↦ −y` is a differential automorphism and `A ∈ C(x)` always has one. The run decides `B·y`.
3. **Witnesses, not instances** (rule 9c): the producer supplies `s, t` (Bézout), `h` (Hermite
   part) and `b` or `λ`. The run computes `c_r`, the system's columns `Lop(xʲ)`, its right side
   `2c_r` and the degree bound from the input and `h`. `c_r` depends on the witness `h`; the two
   verdicts that use it do not (H11 at infinity, H12 for the answer).
4. **The residue at infinity is one rational number** (`resInfQ`): for `deg P = 2m` even, the
   residues of `c dx/y` at the two places over `∞` are `±resInfQ/√lc(P)`. For `deg P` odd there is
   one, ramified, place, where the residue vanishes by parity in the local parameter. It is
   computed from a truncated `(1 + e)^{−1/2}` series in `ℚ` (two recurrences, no square roots).
5. **The answer type** `HypResult`: `integral`, `notElementary`, `refused (reason)`, six reasons in
   the run's check order (H9). No `unknown`, no internal error: the run is total by construction.
6. **Places are explicit** (decision 2): S2 builds, for each place of `y² = P` (over `x = α` with
   `P(α) ≠ 0`: two; over a root of `P`: one, parameter `y`; over `∞`: two or one), a local
   expansion `F → C((t))` compatible with the derivation, and defines `ν_p` and `res_p` through it.
   **Local parameters by binomial series only** (review R5 a): over a root `a` of `P`, with
   `P = (x − a)·Q`, the parameter `t` with `x = a + t²`, `y = t·√(Q(a + t²))` (`Q(a) ≠ 0`,
   `ν(t) = 1`, `d/dx = (1/(2t))·d/dt`); over a ramified `∞` (odd `d`), `x = t⁻²`; over an
   unramified `∞` and over a non-root, `x = t⁻¹` resp. `x = α + t` with `y` a binomial series.
   No series reversion. A parameter need not be an element of `F`: the interface H5 uses is one
   fixed expansion per place.
   **Designed for general places later:** H5's proof uses only an interface (a family of ring homs
   into `LaurentSeries C` with derivative compatibility, a residue at each, and "no zeros or poles
   at these places ⇒ constant"). It does not need the family to cover every valuation of `F`
   (review item 1); that matters only for a later general construction (valuation subrings), which
   can replace the explicit family behind the same interface.
   **Both places over `∞` for even `d`** (review R5 b): "no zeros or poles ⇒ constant" must use
   the two places separately. On `y² = x⁴ + 1`, `w = x² + y` is a unit (`(x² + y)(x² − y) = −1`)
   with divisor supported on `∞₊ − ∞₋` (`log w = asinh(x²)`, the residue of `x dx/y`); such
   units are exactly the log terms `resInfQ = 0` excludes. The degree count in `{1, y}` uses `σ`
   to bound `a = (w + σw)/2` and `b·y = (w − σw)/2` at both places.

## Definitions for sign-off (Lean text: Appendix A)

| # | name | what | why it needs sign-off |
|---|---|---|---|
| E1 | `HElt` and its arithmetic (`add`, `neg`, `mul`, `inv?`, `pow`), `toH` | `a + b·y` modulo `y² − P`; a source expression in the basis | the meaning of the stored integrand (H2) |
| E2 | `HypInput`, `HypCert`, `LinWit` | problem data `P, src, A, B`; witnesses `s, t, h, b`/`λ` | the problem a headline speaks about; the witness format (rule 9c) |
| E3 | `checkCurve`, `checkSrcH`, `crOf`, `resInfQ` (with `sqrtSeries`, `invSeries`), `checkInf`, `Lop`, `degBound`, `checkLin`; helpers `D0`, `isPoly`, `pdeg`, `pcoeff`, `xpow` | the checks | certificate language (checkers) |
| E4 | `HypRefuse`, `HypResult` | the answer type | the answer type of a headline |
| E5 | `rischHyp` | the run, for any producer | the headlines are about it |
| E6 | `HypRealization`, `HypRealization.srcVal` | `L ⊇ C`, `x′ = 1`, `y² = P(x)`, constants `C`, `L = C(x, y)` | the meaning of the problem |
| E7 | `HypResult.Holds` | `integral` / `notElementary` about the source integrand; refusals claim nothing | the meaning of answers |

**Sanity tests** (Appendix B, 48 `#guard`s, all pass; CLAUDE.md "When proposing a definition"):
- E3 `checkCurve`: `x³ + 1`, `x⁴ + 1`, `x⁵ + 1`, `x⁸ + 1` pass with their Bézout pairs; `0`, `2`, `x`,
  `x² + 1`, `x²(x + 1)`, `1/x³` and a wrong Bézout pair are refused; so are `(x³+1)/x²` with a
  polynomial Bézout pair and `x²(x+1)` with a non-polynomial one (review probes p1, p2).
- E3 `resInfQ`: `x dx/y` on `y² = x⁴ + 1` has `1` (`asinh(x²)/2` has a log); `x²`, `x³` give `0`;
  `x³` on `x⁴ + x² + 1` gives `−1/2` (not identically zero: the series is used); on curves that
  are not palindromic (review probes): `x³` on `2x⁴ + x² + 1` gives `−1/4` (`lc ≠ P(0)`), and
  `c` on `(x² + x)² + 1` gives `2`.
- E5: every exit reached by an honest input and by a forgery (below).
- E6: non-vacuity is H10, a statement.

## Statements for sign-off (Appendix A)

| # | name | statement (informal) |
|---|---|---|
| H1 | `checkCurve_irreducible` | a checked curve: `P` squarefree over every field of characteristic 0, `deg ≥ 3`, `Y² − P` irreducible over `K(x)` |
| H2 | `toH_sound` | the meaning of `toH`: a source expression's value is `ev a + ev b · y` |
| H3 | `HypRealization.deriv` | `ev` intertwines `d/dx`; `y′ = (P′/(2P))·y` |
| H4 | `hasElementaryIntegral_odd_iff` | `A + B·y` has an elementary integral iff `B·y` does; with and without new constants |
| **H5** | `residueFree_algebraic` | **residue-free Liouville on `y² = P`** (Trager pp.54–55, p.49): a polynomial `c` with no residue at infinity; if `c/y` has an elementary integral (new constants allowed), it has an antiderivative in `L` |
| H6 | `antideriv_poly_bound` | if `v′ = c/y` (`c` a polynomial), then `v = a + b·y` with `a` constant, `b ∈ C[x]`, `2P·b′ + P′·b = 2c`, `deg b ≤ deg c + 1 − deg P` |
| H7 | `checkLin_incons_sound` | **on a checked curve** (v2: `hc : checkCurve inp c = true`, review R1), an accepted inconsistency vector excludes every such `b` over `C` |
| H8 | `rischHyp_sound` | every answer holds in every realization, for every producer |
| H9 | `rischHyp_refused_iff` | each refusal reason occurs exactly when the checks fail in the run's order |
| H10 | `exists_hypRealization` | non-vacuity: a checked curve has realizations over every algebraically closed `C` of characteristic 0 |
| H11 | `checkInf_indep` | the verdict at infinity does not depend on the Hermite witness |
| H12 | `checkLin_consistent` | two fully checked certificates never give `integral` and `notElementary` |

**Proof sketches** (*our reading*):
- **H1** (S1). `s·P + t·P′ = 1` maps to every field of characteristic 0, so `P` is squarefree
  there; a squarefree `P` of positive degree has a root of multiplicity 1 in `K̄`, so it is not a
  square in `K(x)`; `Y² − P` has degree 2 and no root.
- **H2** (S1). Induction on the expression, using `rad` (`y² = P`) for `mul` and the norm for
  `inv?` (`(a + by)(a − by) = a² − b²P`).
- **H3** (S1). Two derivations of `ℚ(x)` agreeing on `x` agree (the repo's
  `Risch.deriv_eq_of_adjoin` pattern); differentiate `y² = P`: `2yy′ = P′`.
- **H4** (S3). `σ : L ≃ L` fixing `C(x)`, `y ↦ −y` (H1, `gen`), commutes with `′` (check on `y`).
  Take a Liouville form of `f` (`liouville`, or `liouville_anyConstants` with the constants
  algebraically closed), map it by `σ` (`liouvilleForm_map`), average: `B·y = (f − σf)/2` has a
  Liouville form, so an elementary integral (`hasElementaryIntegral_of_liouville`). The even part
  `A ∈ C(x)` has one over the algebraically closed `C` by **Hermite reduction over `C`** (or
  polynomial division and partial fractions) for the rational part and **`Risch.RT.rt_identity`**
  (`Risch/Rational/LogPart.lean`; Bronstein SI-I Thm 2.4.1, p.47; any field `K`, here `K := C`
  with `s :=` all roots of the resultant) for the log part `Σ a·G_a′/G_a` (review R3). Not v1's
  `integrateRational_sound`: it is over `ℚ(x)`, and its `.needsAlgebraicExtension` branch (e.g.
  `A = 1/(x² + 1)`) gives no Liouville form. Counted in S3. The converse adds the two.
- **H5** (S2, S3; Trager pp.54–55, specialized to zero residues). Liouville
  (`liouville_anyConstants`, which needs `ConstantsAlgClosed L`: the constants are `C`; so no
  algebraic extension of `L` and no trace argument, Trager p.55) gives `c/y = v₀′ + Σ cᵢ uᵢ′/uᵢ` with
  `cᵢ ∈ C`, `uᵢ, v₀ ∈ L`. Rewrite over a ℚ-basis `βⱼ` of the span of the `cᵢ`:
  `Σ cᵢ uᵢ′/uᵢ = (1/N) Σ βⱼ wⱼ′/wⱼ`, `wⱼ ∈ L`. At every place `p` (S2):
  - `res_p(v₀′ dx) = 0` (termwise derivative, Prop 4.2.7 analogue);
  - `res_p(w′/w dx) = ν_p(w)` (the parameter's own `t′/t`, times a unit);
  - `res_p(c dx/y) = 0`: at the two places over a finite non-root `α` because `c` is a polynomial
    (no pole); over a root of `P` and over a ramified `∞` by parity (`c dx/y` is even in the local
    parameter); over an unramified `∞` because `resInfQ = 0`.

  So `Σ βⱼ ν_p(wⱼ) = 0` with `ν_p(wⱼ) ∈ ℤ`, hence every `ν_p(wⱼ) = 0`; a `w` with no zeros or
  poles is constant (S2: for `y² = P`, a degree count in `{1, y}` using both places over `∞`
  when `deg P` is even, decision 6), so `wⱼ′ = 0` and `c/y = v₀′`.
- **H6** (S3). Write `v = a + b·y` (`a, b ∈ C(x)`, H1). Then `v′ = a′ + ((2P·b′ + P′·b)/(2P))·y`,
  so `a′ = 0` and `2P·b′ + P′·b = 2c`. If `b` had a pole of order `k ≥ 1` at `α`: when `P(α) ≠ 0`
  the left side has a pole of order `k + 1`; when `P(α) = 0` (simple root) its leading term is
  `(1 − 2k)·β·P′(α)·(x − α)^{−k} ≠ 0`. Either way not a polynomial: so `b ∈ C[x]`, and comparing
  degrees (leading coefficient `(2 deg b + deg P)·lc ≠ 0`) gives the bound.
- **H7** (S1). With `hc`, `P` and `c_r`'s columns `Lop P xʲ` are polynomials whose numerators are
  the columns of the operator on `num P` (without `hc` this fails: review R1's counterexample,
  `P = (x³+1)/(x+2)`, Appendix B). `λ` is a ℚ-linear form on coefficient vectors; it extends
  `C`-linearly and kills
  `Lop(b) = Σ bⱼ Lop(xʲ)` for every `b` of degree `≤ N`, but not `2c_r`. For `N < 0` only `b = 0`
  is allowed and `λ(2c_r) ≠ 0` gives `c_r ≠ 0`.
- **H8** (S4).
  - `integral`: `B·y = (h·y)′ + c_r/y` (the definition of `c_r`, H3) and `c_r/y = (b·y)′`
    (the checked identity, H3), so `B·y = ((h + b)·y)′`; then H4 and H2.
  - `notElementary`: if the source had an elementary integral with new constants, so would `B·y`
    (H4, H2), so `c_r/y = B·y − (h·y)′` (a Liouville form shifted by a derivative), so by H5 an
    antiderivative in `L`, so by H6 a bounded polynomial `b`, which H7 excludes.
- **H9** follows from the definition. **H10** (S4): `L = C(x)[Y]/(Y² − P)` (a field by H1), the
  unique extension of `d/dx` to this separable extension, and constants `C` (an algebraic
  extension of `C(x)` with `C` algebraically closed adds no constants; *to prove, small*).
- **H11** (S3). `c_r` for two witnesses differ by `((h₁ − h₂)·y)′·y`, whose residue at infinity
  is 0 (`res(dv) = 0`, S2). **H12** (S4) from H8 and H10: both answers would hold in one
  realization, and `HasElementaryIntegral` implies the any-constants version.

## Corpus impact

Source: `sources/rubi-algebraic/` (Rubi's "1 Algebraic functions", 40 files, MIT, commit
`32b79ce`; SOURCES.md). Commands: `notes/research/adr11-rubi-alg-triage.py` (untrusted triage,
self-test 11 cases, 0 failures) and `notes/research/adr11-producer-proto.py` (untrusted producer
prototype, self-test 8 cases, 0 failures), run 2026-11-09.

| class (parameter-free entries: 5,309) | entries | Rubi elementary | Rubi special function |
|---|---|---|---|
| rational (no radical) | 1,633 | 1,627 | 6 |
| genus 0, one quadratic radical (ADRs 0009/0010's class; not this ADR) | 1,272 | 1,272 | 0 |
| **one quadratic radical, genus ≥ 1 (this ADR's input class)** | **685** | 207 | 478 |
| — residue-free odd part: **answered** | **483** | 73 → `integral` | 410 → `notElementary` |
| — with residues: refused (2b) | 202 | 134 | 68 |
| several radical fields | 1,246 | 597 | 649 |
| radical of index ≠ 2 | 318 | 190 | 128 |
| nested radicals; constant radicand; `r²·P` with branch-sensitive `r` (14 entries, e.g. `√(x²)` left unsimplified: review R6); not algebraic | 155 | 144 | 11 |

- **Answers against Rubi** (producer prototype): of the 483, Rubi's elementary 73 all get
  `integral`, its special-function 410 all get `notElementary`: **0 differences**. Of the 202 with
  residues, 148 are refused by Hermite (a finite residue) and 54 at infinity. The rule-14 check
  (T3 below) is therefore expected to be quiet; S4 re-runs it in Lean.
- **Genus of the answered 483:** 418 genus 1, 43 genus 2, 22 genus 3.
- **Consistency control** (triage vs Rubi's antiderivatives): every residue-free entry Rubi
  integrates elementarily has no log/inverse-trig term in Rubi's answer (73 of 73), and every
  entry with residues that Rubi integrates has one (134 of 134).
- **Caveats.** The triage reads `√(r²·P)` as `r·y`; on entries mixing several such terms the
  branch choice is a front-end matter (S4's rule-3 cross-check, as ADR 0009). Residues are
  computed numerically (50 digits) in the triage, exactly in the prototype. The genus-0 row
  (1,272) is recorded as a follow-up for ADRs 0009/0010 (the lead's answer 3), not counted here.
  None of the 483 answered entries has a radicand `r²·P` with non-constant `r`, so the branch
  caveat is moot for them (review R6, `branch.txt`).
- **Independent checks (the review, item 6):** a generous ansatz with no Hermite reduction and no
  H6 bound agrees on 483 of 483; Chebyshev's theorem on binomial differentials (independent of
  Liouville on curves) covers 220 of them (64 `integral`, 156 `notElementary`), all agreeing.
- **Presumed → proved.** The 410 `notElementary` answers replace Rubi's presumption
  (`make_expcorpus.py`'s convention) by a proof. That is not a flip (rule 14); each is recorded at
  S4.

## What changes for users

- New entry point `rischHyp` for `y² = P` integrands; the first **proved** `notElementary`
  answers on algebraic curves (elliptic and hyperelliptic integrals such as `∫ dx/√(x³ + 1)`).
- **Refusals are not claims** (as ADR 0009's): `residueAtInfinity` and `hermiteRejected` mean
  "stage 2b's log part would be needed, or the producer failed", nothing about the integrand.
- The `integral` answer's antiderivative is `(h + b)·y` for the odd part. The even part's
  (the lead's answer 1: carry it if cheap): S4's runner also calls v1's `risch Tower.base A` and
  prints its answer next to `rischHyp`'s, so it is covered by v1's own signed-off headline; no
  definition here changes. Putting it inside `HypResult` would be a definition change, for a
  later sign-off. None of the 483 answered corpus entries has `A ≠ 0`.

## Stages, timeboxes, stop triggers

| stage | content | Lean lines | timebox (calendar) | uncertainty |
|---|---|---|---|---|
| **S0** | this draft; checklist; independent review; **sign-off** | ~540 (draft + tests, done) | — | low |
| **S1** | E1–E7 verbatim in `Risch/Hyp/Defs.lean`; H1, H2, H3, H7, H9; Appendix B as `Test/HypChecks.lean` | 600–1,500 | **3 days** | low–medium |
| **S2** | the explicit places and local expansions into `LaurentSeries C` (binomial series only: `x = a + t²` at a root, `x = t⁻²` at a ramified `∞`; no series reversion, decision 6), derivative compatibility, `ν_p`, `res_p`, `res_p(v′) = 0`, `res_p(w′/w) = ν_p(w)`, "no zeros or poles ⇒ constant" (both places over `∞` for even `d`) | 2,500–7,000 | **6 days**; **T2 at 3,500 lines** | **high** |
| **S3** | H5, H6, H4 (its even part: Hermite over `C` and `rt_identity`, review R3), H11 | 1,700–4,900 | 5 days | medium–high |
| **S4** | H8, H10, H12; the front end (Python: Rubi text → `XYExpr`, rule-3 numerical cross-check, the producer from the prototype); the corpus runner and a Lean corpus test (time and peak memory measured before gating); README section | 800–2,500 (+ Python 800–1,500) | 4 days | medium |

- **Total Lean: 5,600–15,900 lines; caps sum to 18 working days; calendar guess 2–4 weeks,
  assuming T2 does not fire.** On P10's calibration T2 is more likely than not to fire (review
  R5 c); if it does, add the chosen option's own estimate (below) to the calendar.
- **Calibration** (S2-note §5): foundational work overran (P10: about 1,200 estimated, 7,200–12,250
  built); reuse-heavy work underran (ADR 0009: 1,800–5,500 estimated, 1,495 built in about two
  days; ADR 0010: 869 lines in about a day). S1 and S4 are reuse-heavy, S2–S3 foundational.
- **Stop triggers:**
  - **T0.** No library code before sign-off.
  - **T1 (sign-off areas).** Anything under `Risch/DifferentialAlgebra/`, or a new `Differential`
    instance beyond H10's extension: stop and report.
  - **T2 (S2).** At 3,500 lines, or if the explicit expansions need general place theory
    (valuation subrings, completions of `F`): stop with these options (S2-note §5):
    (a) **continue explicitly** with a revised estimate, if the remaining items are bounded;
    (b) **general places via `ValuationSubring`** (the later construction of decision 6, built
    now behind the same interface);
    (c) **a narrower curve family** first (e.g. odd `d` only: one place over `∞`, no
    `resInfQ`; or genus 1 only), answering a subset of the 483 (odd `d`: 61 of them);
    (d) **stop stage 2a** at S1 (checks and tests only, no `notElementary` answers).
  - **T3 (rule 14).** Stop on any `integral` ↔ `notElementary` difference against Rubi's
    expected answer; record each presumed → proved entry.
  - **T4 (scope).** Number-field constants, nonzero residues, genus-0 inputs, Jacobians: refuse or
    stop, never extend this ADR silently.
  - **T5 (memory, time).** Each new test file's time and peak memory (`/usr/bin/time -v`) before
    gating, against the 6,144 MB per-job cap; anything under the gate lock gets `timeout 900`.
  - **T6 (a false statement).** If any of H1–H12 turns out false as stated, stop and report the
    counterexample before changing it.

## Lead's answers (2026-11-09, to v1's questions)

1. **The even part:** carry its antiderivative if cheap. Done at S4 without a definition change
   (v1's `risch Tower.base A` printed alongside; "What changes for users").
2. **Constants:** algebraically closed of characteristic 0 in realizations, as ADRs 0009–0010
   (E6 unchanged).
3. **Rubi's 1,272 genus-0 entries:** recorded as follow-up F2 in ADR 0010's "Follow-ups"
   (covering ADR 0009's class).
4. **Merging:** keep all 40 Rubi files; the branch merges through `gate_merge.sh`.

## Follow-ups

- **F1 (recorded 2026-11-10, lead; from ADR 0013's question 4).** Stage 2a's `integral` should
  state its antiderivative, as ADR 0013's `integralLog` now does (its F5 and G9) and ADR 0012's E9:
  E7's `Holds (.integral c ..)` is `HasElementaryIntegral L srcVal`, while the certificate gives
  the odd part's antiderivative `(h + b)·y` (H8's proof: `ev B·y = ((ev h + ev b)·y)′`). The
  meaning would be `srcVal = ev A + ((ev c.h + ev b)·y)′`, with `HasElementaryIntegral` as a
  corollary. To be done alongside ADR 0010's follow-up F3 (covering ADR 0009: strengthening G0/G0.Sub's
  `integral` to the certificate's identity; recorded at `8fa8e7e`, on `main`
  since `88eb056`), as a change to a signed-off definition
  (E7) and statement (H8) with its own sign-off. **Done: folded into Amendment F3**
  (the lead, 2026-11-10; ADR 0010, "Amendment F3", signed off and built 2026-11-10; v3 adds `inp.src.hasGen = false` to E7's `integral` and `notElementary` clauses): E7's `integral` clause,
  H8's meaning strengthened, `HasElementaryIntegral` as the corollary H8′.

## Changes in v2 (the review's R1–R6; `notes/reviews/2026-11-09-adr11.md`)

- **R1:** H7 has the hypothesis `hc : checkCurve inp c = true` (the existing `checkLin`
  hypothesis is renamed `hlin`). Checklist item 2's "outside the call-site shape" row covers H7,
  with the review's counterexample (`H7cex.lean`) in Appendix B as its negative control.
  **The only statement change.** H8's use of H7 is unaffected (the run checks `checkCurve` first).
- **R2:** the review's nine probe guards are in Appendix B (so in S1's `Test/HypChecks.lean`);
  Q1–Q5 are in the mutation table, all caught.
- **R3:** H4's even part cites Hermite over `C` and `rt_identity`, counted in S3 (+200–400 lines).
- **R4:** H5 is named "residue-free Liouville on `y² = P`" and cites Trager pp.54–55 with p.49
  (page images read). The Lean name `residueFree_algebraic` and the statement are unchanged.
- **R5:** binomial-series local parameters (decision 6, S2); the two places over `∞` for even `d`
  (decision 6, H5's sketch); T2's options listed; the calendar guess assumes T2 does not fire.
- **R6:** the inert clauses noted (checklist item 2); the mislabelled corpus row fixed; "odd part"
  in the summary.

## Pre-sign-off checklist (CLAUDE.md), run on draft v2

### 1. Rule 9c table

| input | of | kind | computed by the run from it |
|---|---|---|---|
| `P` | `HypInput` | problem data (front end) | `P′`, `deg P`, `lc`, the series `e`, `τ` |
| `src` | `HypInput` | problem data (front end, the user's integrand) | `toH P src`, compared with `(A, B)` |
| `A`, `B` | `HypInput` | problem data (the stored integrand; tied to `src` by `checkSrcH`) | `crOf` (with `h`) |
| `s`, `t` | `HypCert` | witness (Bézout) | checked: `s·P + t·P′ = 1` |
| `h` | `HypCert` | witness (Hermite part) | `c_r = crOf inp c`, then the columns `Lop(xʲ)`, the right side `2c_r`, `degBound`, `resInfQ P c_r` |
| `b` / `λ` | `HypCert.lin` | witness (solution / inconsistency vector) | checked against the run's columns and right side |

No problem data is supplied by the witness. `c_r` depends on the witness `h`; nothing cites it
(`notElementary` cites no sub-problem; refusals claim nothing), and the two verdicts computed from
it are witness-independent: H11 (at infinity) and H12 (the answer kind). Tested: `h = 1` and
`h = 0` for `∫ dx/√(x³+1)` give the same answer; `h = x` does not move `x dx/√(x⁴+1)`'s residue;
`h = x² − 1` does not move it on the non-palindromic `(x² + x)² + 1` (review probe p6).

### 2. Degenerate settings (machine-checked: Appendix B)

| setting | outcome | test |
|---|---|---|
| `P = 0`; `P = 2`; `deg P = 1`; `deg P = 2` | `notCurve` (genus 0 belongs to ADRs 0009/0010) | four guards |
| `P` with a square factor `x²(x+1)`; `P = 1/x³` (not a polynomial) | `notCurve` | two guards |
| a wrong Bézout pair (zero `t`) | `notCurve` | guard |
| a non-polynomial `P` that passes the degree and Bézout checks (`(x³+1)/x²`, pair `(x²/3, −x³/3)`) | `notCurve` (`isPoly P` refuses; v1's `1/x³` was refused by the degree check) | probe p1 |
| a non-polynomial Bézout pair (`s = 1/P`, `t = 0`) for a square factor | `notCurve` (`isPoly s` refuses) | probe p2 |
| zero integrand (`A = B = 0`) | `integral` (`b = 0`) | guard |
| an inverse of a norm-0 element in the source (`1/(y − y)`) | `sourceMismatch` (`toH` gives `none`) | guard |
| a generator in the source | `sourceMismatch` | guard |
| zero Hermite witness where one is needed | `hermiteRejected` | guard |
| a different Hermite witness (`h = 1`) | the same answer | guard |
| empty `λ`; `λ` killing the right side; `λ` on an integrable input | `linRejected` | three guards |
| `sol` with `b = 0` for `c_r ≠ 0`; a wrong `b`; a non-polynomial `b` | `linRejected` | three guards |
| `degBound < 0` (no unknowns) | handled: only `b = 0`; `incons` needs `λ(2c_r) ≠ 0` | the path test |
| genus 2 (`deg 5`), genus 3 (`deg 8`) | the same checks run | two guards |
| characteristic `p` | out: realizations have `CharZero C` (H1's Bézout argument needs `2 ≠ 0` for `y′`) | — |
| the zero derivation | out: `x′ = 1` is a field of the realization | — |
| **outside the call-site shape** (H5, H6 stated for any polynomial `c`, not only a Hermite remainder; H7 stated for any input reaching `checkLin`, not only one that passed `checkCurve`) | H5, H6: the generality holds (*our reading*; the proofs use only "`c` a polynomial", and the review's attempts to break H6 failed). **H7: the generality fails** without `checkCurve` (v1); v2 adds `hc : checkCurve inp c = true`, which every call site (H8, via the run's order) has | **negative control:** review R1's counterexample (`P = (x³+1)/(x+2)`, `λ = [0, 0, 1, −3]`): five guards show v1's hypotheses hold, `b = 1` solves the equation, and `checkCurve` is false |
| **inert clauses** (review R6) | `sol`'s `isPoly b` and its degree check are not needed for soundness: if `Lop P b = 2c_r` holds for a rational `b`, then `(h + b)·y` is an antiderivative (and H6 makes `b` a polynomial anyway). Kept for tidiness; mutants Q6, Q7 removing them survive, as expected | review's `mut-reviewer.txt` |

### 3. Honest-input controls (every reject or "no" exit)

| exit | honest input that is not rejected |
|---|---|
| `notElementary` | `x²/y`, `(y/x)′`, `0` reach `integral` |
| `notCurve` | `x³+1`, `x⁴+1`, `x⁵+1`, `x⁸+1`, `(x² + x)² + 1` with their Bézout pairs pass |
| `sourceMismatch` | every honest source passes `checkSrcH`, including `y·y` stored as `A = P` (probe p5) |
| `hermiteRejected` | `1/(x²y)` with `h = −1/x` passes |
| `residueAtInfinity` | `x²/√(x⁴+1)` passes `checkInf` (even degree, residue 0) |
| `linRejected` | honest `sol` (`2/3`, `0`) and `incons` (`[1]`, `[0, 1]`, `[0, 0, 1]`) pass |
| `noCertificate` | every test with a producer passes it |

### 4. No unstated signatures

Every function of the run has a statement: `checkCurve` (H1), `toH`/`checkSrcH` (H2), `crOf` and
`Lop` (H3, used in H8), `resInfQ`/`checkInf` (H5, H11), `checkLin` (H7, H12), `rischHyp` (H8,
H9), `HypRealization` (H10).

### 5. Path coverage

`rischHyp` on its target class (residue-free odd part on `y² = P`) has eight exits; each is
reached by a test (Appendix B). **End-to-end path test:** `∫ dx/√(x³+1)` goes through every check
(`checkCurve`, `checkSrcH`, `isPoly c_r`, `checkInf`'s odd branch, `checkLin`'s `incons` with
`degBound < 0`) to `notElementary`; `∫ x²/√(x⁴+1)` through `checkInf`'s even branch
(`resInfQ = 0`). The README has no claim about curves yet (S4 writes one).

### 6. Stand-ins

The certificates in Appendix B are written by hand: **stand-ins** for the producer. The producer
prototype (`notes/research/adr11-producer-proto.py`) computes the same witnesses for these inputs
(its self-test) and decides the 685 corpus entries; S4 re-runs the path tests with the producer's
computed certificates before signing off completeness.

### 7. Failure-site table

| failure site | wrong outcome it could give | excluded by |
|---|---|---|
| `P` not squarefree (repeated factor), so `{1, y}` is not an integral basis | finite poles misjudged; a wrong `notElementary` | `checkCurve_irreducible`, `antideriv_poly_bound` |
| `Y² − P` reducible (`P` a square) | `L` is not a field extension of degree 2; the odd/even split fails | `checkCurve_irreducible`, `hasElementaryIntegral_odd_iff` |
| the stored `A, B` are not the source | an answer about another integrand | `toH_sound`, `rischHyp_sound` |
| `y′` computed wrongly (`P′/(2P)` factor) | `c_r` and `Lop` describe another equation | `HypRealization.deriv`, `rischHyp_sound` |
| the even part changes the answer | `notElementary` for `A + B·y` when only `B·y` was decided | `hasElementaryIntegral_odd_iff` |
| a nonzero residue at a finite place passes | a log part ignored: a wrong `notElementary` | `residueFree_algebraic` (its hypothesis: the numerator is a polynomial), `rischHyp_refused_iff` |
| a nonzero residue at infinity passes (`resInfQ` wrong, or the odd-degree shortcut wrong) | a wrong `notElementary` (`x/√(x⁴+1)`) | `residueFree_algebraic`, `checkInf_indep` |
| the degree bound too small | a solution `b` outside the searched range: a wrong `notElementary` | `antideriv_poly_bound`, `checkLin_incons_sound` |
| an antiderivative with finite poles (`b` not a polynomial) missed | a wrong `notElementary` | `antideriv_poly_bound` |
| an inconsistency vector that does not exclude solutions | a wrong `notElementary` | `checkLin_incons_sound` |
| `P` not a polynomial, with the run reaching `checkLin` (v1's H7 gap, review R1) | `λ` kills the `ℚ(x)` columns without excluding a solution over `num P`: a wrong `notElementary` | `checkCurve_irreducible`, `checkLin_incons_sound` (with its curve hypothesis), `rischHyp_refused_iff` |
| the verdict depends on the chosen Hermite witness (rule 9c) | two producers, two answers | `checkInf_indep`, `checkLin_consistent` |
| realizations do not exist (vacuous answers) | every statement vacuously true | `exists_hypRealization` |
| a refusal hides an answerable input without saying why | silent loss of coverage | `rischHyp_refused_iff` |

`check_failure_sites.py` output (v2, 14 rows):

```
ok   row `P` not squarefree (repeated factor), so `{1, y}` is not an integral basis: checkCurve_irreducible, antideriv_poly_bound
ok   row `Y² − P` reducible (`P` a square): checkCurve_irreducible, hasElementaryIntegral_odd_iff
ok   row the stored `A, B` are not the source: toH_sound, rischHyp_sound
ok   row `y′` computed wrongly (`P′/(2P)` factor): HypRealization.deriv, rischHyp_sound
ok   row the even part changes the answer: hasElementaryIntegral_odd_iff
ok   row a nonzero residue at a finite place passes: residueFree_algebraic, rischHyp_refused_iff
ok   row a nonzero residue at infinity passes (`resInfQ` wrong, or the odd-degree shortcut wrong): residueFree_algebraic, checkInf_indep
ok   row the degree bound too small: antideriv_poly_bound, checkLin_incons_sound
ok   row an antiderivative with finite poles (`b` not a polynomial) missed: antideriv_poly_bound
ok   row an inconsistency vector that does not exclude solutions: checkLin_incons_sound
ok   row `P` not a polynomial, with the run reaching `checkLin` (v1's H7 gap, review R1): checkCurve_irreducible, checkLin_incons_sound, rischHyp_refused_iff
ok   row the verdict depends on the chosen Hermite witness (rule 9c): checkInf_indep, checkLin_consistent
ok   row realizations do not exist (vacuous answers): exists_hypRealization
ok   row a refusal hides an answerable input without saying why: rischHyp_refused_iff
failure-site check passed (14 rows, draft /home/claude/scratch/adr11/v2/Draft.lean)
exit=0
```

Negative control: the new row's `checkLin_incons_sound` replaced by `checkLin_incons_bogus` (`~/scratch/adr11/v2/AdrMut.md`):

```
FAIL row `P` not a polynomial, with the run reaching `checkLin` (v1's H7 gap, review R1): undeclared: checkLin_incons_bogus
exit=1
```

### Mutation controls (Appendix B's guards against checker mutants)

`python3 ~/scratch/adr11/v2/mutate.py` (under the gate lock): each mutant of `Draft.lean`, compiled
with Appendix B, must make at least one guard fail. M1–M8 are v1's; Q1–Q5 are the review's (R2),
which v1's Appendix B missed and the probe guards now kill.

| mutant | guards failing |
|---|---|
| M1 `checkCurve` without the Bézout identity | 2 |
| M2 `checkCurve` without `deg P ≥ 3` | 3 |
| M3 `checkInf` always true | 4 |
| M4 `crOf` ignores the Hermite part | 2 |
| M5 `incons` without the column check | 1 (**KEEP in Test/**: "`incons` claimed for an integrable input") |
| M6 `incons` without the right-side check | 2 |
| M7 `sol` without the identity | 2 |
| M8 the run skips `checkSrcH` | 3 |
| Q1 `checkCurve` without `isPoly P` | 1 (**KEEP**: probe p1, a false `notElementary` otherwise) |
| Q2 `checkCurve` without `isPoly s`, `isPoly t` | 1 (**KEEP**: probe p2, a false `notElementary` otherwise) |
| Q3 `resInfQ` with the coefficients reversed | 2 |
| Q4 `resInfQ` with `lc :=` the constant term | 1 (**KEEP**: probe p4) |
| Q5 `HElt.mul` without the factor `P` | 1 (**KEEP**: probe p5) |

All 13 caught. Not in the table: the review's Q6, Q7 (inert clauses, checklist item 2; they
survive, as expected) and Q8–Q15 (killed by v1's Appendix B, review R2).

## Commands run (2026-11-09, draft v2)

- `cat Draft.lean Tests.lean > Check.lean; lake env lean ~/scratch/adr11/v2/Check.lean` (in
  `~/scratch/wt-g0sub`, the Mathlib pin): 0 errors, 12 `sorry` warnings (H1–H12), all 48 guards
  pass; 2.7 s, 3.3 GB peak (`/usr/bin/time -v`).
- `python3 ~/scratch/adr11/v2/mutate.py` (under `flock ~/scratch/ci-local/lock timeout 900`):
  13 of 13 mutants caught (table above).
- `python3 scripts/check_failure_sites.py <this ADR> --section "7. Failure-site table" --draft
  ~/scratch/adr11/v2/Draft.lean`: passed, 14 rows; negative control fails as it should (above).
- Corpus (v1, unchanged in v2; reproduced by the review):
  `~/venvs/risch/bin/python -I notes/research/adr11-rubi-alg-triage.py --selftest`: 0 failures
  (11 cases); on `sources/rubi-algebraic`: the counts in "Corpus impact" (5 m 50 s).
  `~/venvs/risch/bin/python -I notes/research/adr11-producer-proto.py --selftest`: 0 failures
  (8 cases); on the triage's json: the answers in "Corpus impact", 0 differences from Rubi (20 s).

## Build log (S1–S4, 2026-11-09/10)

**All twelve signed-off statements H1–H12 are proved** (`Risch/Hyp/`), with the axioms `propext`,
`Classical.choice` and `Quot.sound` only (`#print axioms` on each; `scripts/check_axioms.sh`
passed, 8,015 declarations). The statement check `Test/HypSignedOff.lean` restates all twelve
verbatim from Appendix A (12 `example`s; 2.0 s, 3.4 GB). Its negative control: an extra hypothesis
on H7's library theorem makes it fail. Definitions E1–E7 are Appendix A verbatim
(`Risch/Hyp/Defs.lean`; `diff` against the draft: only a trailing blank line). Appendix B is
`Test/HypChecks.lean` (48 guards; 2.4 s, 3.3 GB).

| stage | content | Lean lines (estimate) | trigger |
|---|---|---|---|
| S1 | `Defs.lean` (E1–E7), `Checks.lean` (H1, H2, H3, H7, H9), `Test/HypChecks.lean`, `Test/HypSignedOff.lean` | 803 (600–1,500) | — |
| S2 | `Laurent.lean` (Leibniz, `res f′ = 0`, `res f′/f = ord f`), `Field.lean` (`L = C(x) ⊕ C(x)y`, `liftH`), `Places.lean` (places, residues), `Explicit.lean` (the explicit places; Hensel square roots), `ResInf.lean` (`resInfQ` is the residue at `∞`), `Units.lean` (no zeros or poles ⇒ constant) | 1,549 (2,500–7,000) | **T2 did not fire** (3,500) |
| S3 | `Liouville.lean` (H5), `Bound.lean` (H6), `Split.lean` (H4) | 811 (1,700–4,900) | — |
| S4 | `Sound.lean` (H8), `Exists.lean` (H10), `Indep.lean` (H11, H12); front end, producer, corpus | 457 + tests (800–2,500); Python 588 (800–1,500) | **T3: 0 differences** |

Total `Risch/Hyp/`: 3,441 lines, below the estimate's lower end (5,600). The explicit local
theory (S2) was the risk. It stayed small for three reasons: every place is built by one lift
(`liftH`); the residue facts are proved once for all places (`Place.res_deriv`,
`Place.res_logDeriv`); and the per-place work is three parity or order arguments and one series
identity.

**Deviations from the plan (no statement changed):**
- **H11 moved from S3 to S4.** Its proof needs a realization (H10). H11 and H12 are proved in a
  realization over `AlgebraicClosure ℚ`.
- **The places over `∞` for even `deg P` use the recursion's own series.** `Sq = (1 + e)^{1/2}`
  is built from `sqrtSeries`'s coefficients (`ResInf.lean`), not chosen by Hensel. That makes the
  residue `−resInfQ/h₀` (`res_place4'`) a computation, with no uniqueness argument.
- **The even part (H4) uses `exists_hermite_aux` and `rt_identity`**, as the review asked (R3).
- **H6's pole and degree arguments both use one identity in `C((t))`** (`combo_order`: the Euler
  operator `t·d/dt`), applied at `x = α + t` and at `x = t⁻¹`.

**S4: front end, producer, corpus.**
- **The front end and producer** are `scripts/hyp_frontend.py`. Their self-test is
  `scripts/test_hyp_frontend.py`: 9 honest inputs, 8 refusals, and two negative controls (a
  wrong translation rejected by rule 3, a forged `b` rejected by the witness check); 0 failures.
- **The corpus runner** is `scripts/run_hypcorpus.py --write`. It writes `Test/HypCorpus1–5.lean`,
  `Test/HypPath.lean`, `corpus/hyp_results.json` and `corpus/HYP_RESULTS.md`.
- **The corpus** (Rubi's 40 algebraic files, 5,309 parameter-free entries):
  - **483 answered:** 73 `integral` and 410 `notElementary`, with genus split 418/43/22;
  - 54 refused at infinity;
  - 148 producer refusals (a finite residue: 89 with no Hermite part, 59 with a remainder that
    is not a polynomial);
  - the rest refused by the front end.

  These are exactly "Corpus impact"'s numbers. **0 differences from Rubi (rule 14, T3).**
- **Presumed → proved.** The 410 `notElementary` answers are proved where Rubi's special-function
  answers only presumed them. Each is listed in `corpus/HYP_RESULTS.md` ("Answered entries").
- **The Lean corpus checks** are 537 guards (the 483 answers and the 54 refusals at infinity),
  6.8–11.2 s and at most 3.43 GB per file (`/usr/bin/time -v`, under the gate lock). Their
  negative control: one flipped expectation fails exactly one guard.
- **Stand-ins (checklist item 6).** `Test/HypPath.lean` re-runs Appendix B's path inputs with the
  producer's computed certificates instead of the hand-written ones. All 9 give the expected
  answers (2.1 s, 3.38 GB).

- **The front end's tests run by hand before any front-end merge**
  (`scripts/test_hyp_frontend.py`), as recorded in ADR 0009 (lead, 2026-11-10). They are not
  part of the gate.

**Lemma map:** rows RISCH-113 to RISCH-116 (Stichtenoth Prop 4.2.7 and Def 4.2.8, pp.166–167;
Trager pp.54–55 with p.49).

**README:** the section "Stage 2a: residue-free integrands on `y² = P` (ADR 0011)".

**Merges:**
- **S1–S2:** through `gate_merge.sh` at `bdcc148` (record `e15d52c`; passed in 13 m 43 s).
- **S3–S4:** this branch's next gate.

## Appendix A: the Lean draft (`~/scratch/adr11/v2/Draft.lean`, verbatim)

```lean
import Risch

/-!
# ADR 0011 draft: stage 2a, residue-free integrands on `y² = P(x)`

Definitions E1–E7 for sign-off, and statements H1–H12 as sketches (`sorry`: proofs are stages
S1–S4). The curve is `y² = P`, `P ∈ ℚ[x]` squarefree of degree `≥ 3`; the integrand is
`A + B·y` (`A, B ∈ ℚ(x)`), stored, and tied to the user's source expression by `checkSrcH`.
The odd part `B·y = c/y` (`c = B·P`) is decided:
- a Hermite witness `h` leaves `c_r/y` with `c_r = (B − (h′ + h·P′/(2P)))·P` a **polynomial**
  (no finite poles of `c_r dx/y`);
- its residue at infinity vanishes (`deg P` odd, or `resInfQ = 0`);
- then `∫ c_r/y` is elementary iff `2P·b′ + P′·b = 2·c_r` has a polynomial solution `b`
  (`deg b ≤ deg c_r + 1 − deg P`), witnessed by `b` or by an inconsistency vector.
-/

universe u

namespace Risch.Hyp

open Risch Risch.Run Risch.G0
open scoped Differential

/-! ## Computable helpers on `ℚ(x)` -/

/-- `d/dx` on `ℚ(x)`. -/
def D0 (g : Lvl 0) : Lvl 0 := Tower.base.D g

/-- A reduced fraction is a polynomial iff its (monic) denominator has degree 0. -/
def isPoly (g : Lvl 0) : Bool := (show Frac ℚ from g).1.den.natDegree == 0

/-- The numerator's degree (the degree, for a polynomial). -/
def pdeg (g : Lvl 0) : ℕ := (show Frac ℚ from g).1.num.natDegree

/-- The `i`-th coefficient of the numerator (of the polynomial, when `isPoly`). -/
def pcoeff (g : Lvl 0) (i : ℕ) : ℚ := (show Frac ℚ from g).1.num.coeff i

/-- `xʲ`. -/
def xpow (j : ℕ) : Lvl 0 := Lvl.x 0 ^ j

/-! ## E1: elements of `ℚ(x)[y]/(y² − P)` and the source -/

/-- **E1.** `a + b·y`. -/
structure HElt where
  a : Lvl 0
  b : Lvl 0

/-- **E1.** Arithmetic modulo `y² − P`. -/
def HElt.add (u v : HElt) : HElt := ⟨u.a + v.a, u.b + v.b⟩
def HElt.neg (u : HElt) : HElt := ⟨-u.a, -u.b⟩
def HElt.mul (P : Lvl 0) (u v : HElt) : HElt := ⟨u.a * v.a + u.b * v.b * P, u.a * v.b + u.b * v.a⟩
/-- The inverse through the norm `a² − b²P`; `none` if the norm is `0`. -/
def HElt.inv? (P : Lvl 0) (u : HElt) : Option HElt :=
  let n := u.a ^ 2 - u.b ^ 2 * P
  if n = 0 then none else some ⟨u.a / n, -u.b / n⟩
def HElt.pow (P : Lvl 0) (u : HElt) : ℕ → HElt
  | 0 => ⟨1, 0⟩
  | k + 1 => HElt.mul P (HElt.pow P u k) u

/-- **E1.** A source expression (ADR 0009's `XYExpr`, without generators) written in the basis
`{1, y}`; `none` on a generator or an inverse of an element of norm `0`. -/
def toH (P : Lvl 0) : XYExpr → Option HElt
  | .x => some ⟨Lvl.x 0, 0⟩
  | .y => some ⟨0, 1⟩
  | .gen _ => none
  | .rat q => some ⟨(q : Lvl 0), 0⟩
  | .add a b => do pure (HElt.add (← toH P a) (← toH P b))
  | .neg a => do pure (HElt.neg (← toH P a))
  | .mul a b => do pure (HElt.mul P (← toH P a) (← toH P b))
  | .inv a => do HElt.inv? P (← toH P a)
  | .pow a k => do pure (HElt.pow P (← toH P a) k)

/-! ## E2: the input and the witness -/

/-- **E2.** The problem: the curve `y² = P`, the user's source `src` (in `x`, `y`), and the stored
integrand `A + B·y`. All problem data, written by an untrusted front end. -/
structure HypInput where
  P : Lvl 0
  src : XYExpr
  A : Lvl 0
  B : Lvl 0

/-- **E2.** The linear-system witness: a solution `b`, or an inconsistency vector `λ` (a linear
form on coefficient vectors) for the system computed by the run. -/
inductive LinWit where
  | sol (b : Lvl 0)
  | incons (lam : List ℚ)

/-- **E2.** The witness: a Bézout pair for `gcd(P, P′) = 1` (squarefree), the Hermite part
`h·y`, and the linear-system witness. Witnesses only (rule 9c): every sub-problem (`c_r`, the
system) is computed by the run from the input and these. -/
structure HypCert where
  s : Lvl 0
  t : Lvl 0
  h : Lvl 0
  lin : LinWit

/-! ## E3: the checkers -/

/-- **E3.** The curve: `P` a polynomial of degree `≥ 3` with `s·P + t·P′ = 1`, `s`, `t`
polynomials. -/
def checkCurve (inp : HypInput) (c : HypCert) : Bool :=
  isPoly inp.P && decide (3 ≤ pdeg inp.P) && isPoly c.s && isPoly c.t &&
  decide (c.s * inp.P + c.t * D0 inp.P = 1)

/-- **E3.** The stored integrand is the source, in the basis `{1, y}`. -/
def checkSrcH (inp : HypInput) : Bool :=
  match toH inp.P inp.src with
  | some u => decide (u.a = inp.A ∧ u.b = inp.B)
  | none => false

/-- **E3.** The remainder's numerator `c_r = (B − (h′ + h·P′/(2P)))·P`, so that
`B·y − (h·y)′ = c_r / y`. Computed from the input and the witness `h`. -/
def crOf (inp : HypInput) (c : HypCert) : Lvl 0 :=
  (inp.B - (D0 c.h + c.h * D0 inp.P / (2 * inp.P))) * inp.P

/-- `(1 + e)^{1/2}` and `(1 + e)^{-1/2}` as power series, `e(u) = Σ_{k≥1} e_k uᵏ`, to order `n`. -/
def sqrtSeries (e : ℕ → ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let s := sqrtSeries e n
    let get := fun j => s.getD j 0
    let conv := ((List.range n).map fun j => get (j + 1) * get (n - j))
    s ++ [(e (n + 1) - conv.sum) / 2]

def invSeries (s : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 =>
    let t := invSeries s n
    t ++ [-(((List.range (n + 1)).map fun j => s.getD (j + 1) 0 * t.getD (n - j) 0).sum)]

/-- **E3.** The residue at infinity of `c dx / y`, up to the factor `±1/√lc(P)`, for `deg P`
even (`d = 2m`): `Σ_{i ≥ m−1} cᵢ · τ_{i−m+1}`, where `τ` is `(P/(lc·x^d))^{−1/2}` in `u = 1/x`.
For `deg P` odd it is not used (a ramified place: the residue is `0` by parity). -/
def resInfQ (P cpoly : Lvl 0) : ℚ :=
  let d := pdeg P
  let m := d / 2
  let lc := pcoeff P d
  let e : ℕ → ℚ := fun k => if k ≤ d then pcoeff P (d - k) / lc else 0
  let n := pdeg cpoly + 2
  let τ := invSeries (sqrtSeries e n) n
  ((List.range (pdeg cpoly + 1)).map fun i =>
    if m ≤ i + 1 then pcoeff cpoly i * τ.getD (i + 1 - m) 0 else 0).sum

/-- **E3.** No residue at infinity: `deg P` odd, or `resInfQ = 0`. -/
def checkInf (inp : HypInput) (c : HypCert) : Bool :=
  pdeg inp.P % 2 == 1 || resInfQ inp.P (crOf inp c) == 0

/-- The operator `b ↦ 2P·b′ + P′·b`. -/
def Lop (P b : Lvl 0) : Lvl 0 := 2 * P * D0 b + D0 P * b

/-- The degree bound `N = deg c_r + 1 − deg P` (as an integer: no unknowns when negative). -/
def degBound (inp : HypInput) (c : HypCert) : ℤ :=
  (pdeg (crOf inp c) : ℤ) + 1 - pdeg inp.P

/-- **E3.** The linear system `Lop P b = 2·c_r`, `b` a polynomial of degree `≤ N`:
- `sol b`: `b` a polynomial of degree `≤ N` and the identity holds;
- `incons λ`: `λ` annihilates every column `Lop P xʲ` (`j ≤ N`) and not the right side. -/
def checkLin (inp : HypInput) (c : HypCert) : Bool :=
  let cr := crOf inp c
  match c.lin with
  | .sol b => isPoly b && decide ((pdeg b : ℤ) ≤ degBound inp c ∨ b = 0) &&
      decide (Lop inp.P b = 2 * cr)
  | .incons lam =>
      let ev := fun g : Lvl 0 => ((lam.zipIdx).map fun p => p.1 * pcoeff g p.2).sum
      (List.range (degBound inp c).toNat.succ).all (fun j =>
        decide (degBound inp c < 0) || ev (Lop inp.P (xpow j)) == 0) &&
      ev (2 * cr) != 0

/-! ## E4–E5: the answer and the run -/

/-- Why `rischHyp` refused. A refusal makes no claim about the integrand. -/
inductive HypRefuse where
  | noCertificate
  | notCurve
  | sourceMismatch
  | hermiteRejected
  | residueAtInfinity
  | linRejected
  deriving DecidableEq, Repr

/-- **E4.** The answer. `integral` and `notElementary` carry the certificate and its checks. -/
inductive HypResult (inp : HypInput) where
  | integral (c : HypCert) (h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) &&
      checkInf inp c && checkLin inp c = true) (hb : ∃ b, c.lin = .sol b)
  | notElementary (c : HypCert) (h : checkCurve inp c && checkSrcH inp && isPoly (crOf inp c) &&
      checkInf inp c && checkLin inp c = true) (hl : ∃ lam, c.lin = .incons lam)
  | refused (why : HypRefuse)

/-- **E5.** The run, for any (untrusted) producer. The order of the checks fixes the refusal
reason (H9). -/
def rischHyp (prod : HypInput → Option HypCert) (inp : HypInput) : HypResult inp :=
  match prod inp with
  | none => .refused .noCertificate
  | some c =>
    if hcur : checkCurve inp c = true then
      if hsrc : checkSrcH inp = true then
        if hfin : isPoly (crOf inp c) = true then
          if hinf : checkInf inp c = true then
            if hlin : checkLin inp c = true then
              match hc : c.lin with
              | .sol b => .integral c (by simp [hcur, hsrc, hfin, hinf, hlin]) ⟨b, hc⟩
              | .incons lam => .notElementary c (by simp [hcur, hsrc, hfin, hinf, hlin]) ⟨lam, hc⟩
            else .refused .linRejected
          else .refused .residueAtInfinity
        else .refused .hermiteRejected
      else .refused .sourceMismatch
    else .refused .notCurve

/-! ## E6–E7: meaning -/

/-- **E6.** A realization of the curve in `L` over the constants `C`: `x′ = 1`, `y² = P(x)`,
`L = C(x, y)`. -/
structure HypRealization (inp : HypInput) (C L : Type u) [Field C] [Field L] [Differential L]
    [Algebra C L] where
  ev : Lvl 0 →+* L
  y : L
  x_deriv : (ev (Lvl.x 0))′ = 1
  rad : y ^ 2 = ev inp.P
  const : ∀ c : C, (algebraMap C L c)′ = 0
  constants : ∀ z : L, z′ = 0 → z ∈ (algebraMap C L).range
  gen : IntermediateField.adjoin C (Set.range ev ∪ {y}) = ⊤

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- The source integrand's value in a realization. -/
def HypRealization.srcVal {inp : HypInput} (R : HypRealization inp C L) : L :=
  inp.src.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0)

/-- **E7.** What an answer means, about the **source** integrand evaluated in `x` and `y`.
Refusals claim nothing. -/
def HypResult.Holds {inp : HypInput} (R : HypRealization inp C L) : HypResult inp → Prop
  | .integral .. => HasElementaryIntegral L R.srcVal
  | .notElementary .. => ¬ HasElementaryIntegralAnyConstants L R.srcVal
  | .refused _ => True

/-! ## Statements (sketches; `sorry` until S1–S4) -/

/-- **H1.** A checked curve: `P` squarefree of degree `≥ 3`, so `Y² − P` is irreducible over
`C(x)` for every field `C` of characteristic 0, and `L = C(x) ⊕ C(x)·y`. -/
theorem checkCurve_irreducible {inp : HypInput} {c : HypCert} (h : checkCurve inp c = true)
    (K : Type) [Field K] [CharZero K] :
    let Pk : Polynomial K := (Frac.toRFEquiv inp.P).num.map (algebraMap ℚ K)
    Squarefree Pk ∧ 3 ≤ Pk.natDegree ∧
      Irreducible (Polynomial.X ^ 2 - Polynomial.C (algebraMap (Polynomial K) (RatFunc K) Pk)) := by
  sorry

/-- **H2.** The meaning of `toH`: in a realization, a source expression's value is `a + b·y`. -/
theorem toH_sound {inp : HypInput} (R : HypRealization inp C L) {e : XYExpr} {u : HElt}
    (h : toH inp.P e = some u) :
    e.eval (R.ev (Lvl.x 0)) R.y (fun _ => 0) = R.ev u.a + R.ev u.b * R.y := by
  sorry

/-- **H3.** The derivation in a realization: `ev` intertwines `d/dx`, and
`y′ = (P′/(2P))·y`. -/
theorem HypRealization.deriv {inp : HypInput} (R : HypRealization inp C L)
    (hP : inp.P ≠ 0) (g : Lvl 0) :
    (R.ev g)′ = R.ev (D0 g) ∧ R.y′ = R.ev (D0 inp.P / (2 * inp.P)) * R.y := by
  sorry

/-- **H4.** The odd part decides: with a checked curve, `A + B·y` has an elementary integral iff
`B·y` does (the rational part always has one; `y ↦ −y` is a differential automorphism). -/
theorem hasElementaryIntegral_odd_iff {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) :
    (HasElementaryIntegral L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegral L (R.ev inp.B * R.y)) ∧
    (HasElementaryIntegralAnyConstants L (R.ev inp.A + R.ev inp.B * R.y) ↔
      HasElementaryIntegralAnyConstants L (R.ev inp.B * R.y)) := by
  sorry

/-- **H5 (Trager Thm 1, residue-free form).** With a checked curve, a polynomial `cp` with no
residue at infinity: if `cp/y` has an elementary integral (new constants allowed), it has an
antiderivative in `L`. -/
theorem residueFree_algebraic {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true)
    (hinf : pdeg inp.P % 2 = 1 ∨ resInfQ inp.P cp = 0)
    (he : HasElementaryIntegralAnyConstants L (R.ev cp / R.y)) :
    ∃ v : L, v′ = R.ev cp / R.y := by
  sorry

/-- **H6 (the pole and degree bound).** With a checked curve and a polynomial `cp`: if
`v′ = cp/y` for some `v ∈ L`, then `v = a + b(x)·y` with `a` constant and `b` a polynomial over
`C` with `2P·b′ + P′·b = 2·cp` and `deg b ≤ deg cp + 1 − deg P` (or `b = 0`). -/
theorem antideriv_poly_bound {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (R : HypRealization inp C L) {cp : Lvl 0} (hp : isPoly cp = true) {v : L}
    (hv : v′ = R.ev cp / R.y) :
    ∃ (a : C) (b : Polynomial C),
      v = algebraMap C L a + (b.eval₂ (algebraMap C L) (R.ev (Lvl.x 0))) * R.y ∧
      (b = 0 ∨ (b.natDegree : ℤ) ≤ (pdeg cp : ℤ) + 1 - pdeg inp.P) ∧
      2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
        + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
        = 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv cp).num := by
  sorry

/-- **H7.** On a checked curve, an inconsistency vector excludes every polynomial solution over
`C`, of the bounded degree. (`hc` is needed: for a non-polynomial `P` the columns `Lop P xʲ` are
not those of the operator on `num P`; review R1's counterexample, Appendix B.) -/
theorem checkLin_incons_sound {inp : HypInput} {c : HypCert} {lam : List ℚ}
    (hc : checkCurve inp c = true)
    (hl : c.lin = .incons lam) (hlin : checkLin inp c = true) (b : Polynomial C)
    (hb : b = 0 ∨ (b.natDegree : ℤ) ≤ degBound inp c) :
    2 * (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * Polynomial.derivative b
      + Polynomial.derivative (Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv inp.P).num) * b
      ≠ 2 * Polynomial.map (algebraMap ℚ C) (Frac.toRFEquiv (crOf inp c)).num := by
  sorry

/-- **H8 (soundness).** Every answer holds in every realization, for every producer. -/
theorem rischHyp_sound (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) : (rischHyp prod inp).Holds R := by
  sorry

/-- **H9 (refusals).** Each refusal reason occurs exactly when the run's checks fail in order. -/
theorem rischHyp_refused_iff (prod : HypInput → Option HypCert) (inp : HypInput) :
    (rischHyp prod inp = .refused .noCertificate ↔ prod inp = none) ∧
    (∀ c, prod inp = some c →
      (rischHyp prod inp = .refused .notCurve ↔ checkCurve inp c = false) ∧
      (rischHyp prod inp = .refused .sourceMismatch ↔
        checkCurve inp c = true ∧ checkSrcH inp = false) ∧
      (rischHyp prod inp = .refused .hermiteRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = false) ∧
      (rischHyp prod inp = .refused .residueAtInfinity ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = false) ∧
      (rischHyp prod inp = .refused .linRejected ↔
        checkCurve inp c = true ∧ checkSrcH inp = true ∧ isPoly (crOf inp c) = true ∧
        checkInf inp c = true ∧ checkLin inp c = false)) := by
  sorry

/-- **H10 (non-vacuity).** A checked curve has realizations over every algebraically closed `C`
of characteristic 0. -/
theorem exists_hypRealization {inp : HypInput} {c : HypCert} (hc : checkCurve inp c = true)
    (C : Type) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealization inp C L) := by
  sorry

/-- **H11 (the residue refusal does not depend on the witness).** Two Hermite witnesses that both
leave polynomial numerators give the same verdict at infinity. -/
theorem checkInf_indep {inp : HypInput} {c₁ c₂ : HypCert} (h₁ : checkCurve inp c₁ = true)
    (hp₁ : isPoly (crOf inp c₁) = true) (hp₂ : isPoly (crOf inp c₂) = true) :
    checkInf inp c₁ = checkInf inp c₂ := by
  sorry

/-- **H12 (the linear verdict does not depend on the witness).** If two checked certificates
both pass every check, they agree on the answer kind: no `sol` next to an `incons`. -/
theorem checkLin_consistent {inp : HypInput} {c₁ c₂ : HypCert}
    (h₁ : checkCurve inp c₁ && checkSrcH inp && isPoly (crOf inp c₁) && checkInf inp c₁ &&
      checkLin inp c₁ = true)
    (h₂ : checkCurve inp c₂ && checkSrcH inp && isPoly (crOf inp c₂) && checkInf inp c₂ &&
      checkLin inp c₂ = true)
    {b : Lvl 0} (hb : c₁.lin = .sol b) : ∀ lam, c₂.lin ≠ .incons lam := by
  sorry

end Risch.Hyp
```

## Appendix B: the tests (`~/scratch/adr11/v2/Tests.lean`, verbatim; compiled appended to Appendix A)

```lean
/-! # ADR 0011 draft tests (Appendix B): compiled appended to `Draft.lean`

Every exit of `rischHyp` with an honest input, the forgeries (rule 9b), the degenerate rows
(checklist item 2), and the path test (`∫ dx/√(x³+1)`, every check). Certificates are written by
hand here (stand-ins, checklist item 6); S3's producer computes them. -/

namespace Risch.Hyp.Tests

open Risch Risch.G0 Risch.Hyp

local notation "X" => Lvl.x 0

def kind {inp : HypInput} : HypResult inp → String
  | .integral .. => "integral"
  | .notElementary .. => "notElementary"
  | .refused r => s!"refused {repr r}"

def run (inp : HypInput) (c : HypCert) : String := kind (rischHyp (fun _ => some c) inp)

-- curves and Bézout pairs: s·P + t·P′ = 1
def P3 : Lvl 0 := X ^ 3 + 1          -- genus 1, deg odd
def P4 : Lvl 0 := X ^ 4 + 1          -- genus 1, deg even
def bz3 : Lvl 0 × Lvl 0 := (1, -X / 3)
def bz4 : Lvl 0 × Lvl 0 := (1, -X / 4)

def cert (bz : Lvl 0 × Lvl 0) (h : Lvl 0) (l : LinWit) : HypCert := ⟨bz.1, bz.2, h, l⟩

-- sources
def sInvY : XYExpr := .inv .y                                           -- 1/y
def sX2InvY : XYExpr := .mul (.pow .x 2) (.inv .y)                      -- x²/y
def sXInvY : XYExpr := .mul .x (.inv .y)                                -- x/y
def sInvX2Y : XYExpr := .inv (.mul (.pow .x 2) .y)                      -- 1/(x²y)
def sDyx : XYExpr := .add (.mul (.rat (3/2)) (.mul .x (.inv .y)))       -- (y/x)′
                          (.neg (.mul .y (.inv (.pow .x 2))))

def inp (P : Lvl 0) (s : XYExpr) (A B : Lvl 0) : HypInput := ⟨P, s, A, B⟩

def R (r : HypRefuse) : String := s!"refused {repr r}"

/-! ## Honest inputs: every answer -/

-- the path test: ∫ dx/√(x³+1), not elementary (every check runs; incons with degBound < 0)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [1])) == "notElementary"
-- ∫ x²/√(x³+1) = (2/3)√(x³+1): integral, b = 2/3
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol (2/3))) == "integral"
-- ∫ x²/√(x⁴+1): residue-free at infinity (deg even), no b: not elementary
#guard run (inp P4 sX2InvY 0 (X ^ 2 / P4)) (cert bz4 0 (.incons [0, 0, 1])) == "notElementary"
-- ∫ 1/(x²√(x³+1)): Hermite part h = −1/x, remainder x/(2y): not elementary
#guard run (inp P3 sInvX2Y 0 (1 / (X ^ 2 * P3))) (cert bz3 (-1 / X) (.incons [0, 1])) ==
  "notElementary"
-- ∫ (y/x)′ = y/x: Hermite part h = 1/x, remainder 0, b = 0: integral
#guard run (inp P3 sDyx 0 (3 / 2 * X / P3 - 1 / X ^ 2)) (cert bz3 (1 / X) (.sol 0)) == "integral"
-- the zero integrand: integral (b = 0)
#guard run (inp P3 (.rat 0) 0 0) (cert bz3 0 (.sol 0)) == "integral"
-- an even part is allowed: x + 1/y (A = x)
#guard run (inp P3 (.add .x sInvY) X (1 / P3)) (cert bz3 0 (.incons [1])) == "notElementary"

/-! ## Honest refusals -/

-- ∫ x/√(x⁴+1) = asinh(x²)/2: a nonzero residue at infinity (2b): refused, not answered
#guard run (inp P4 sXInvY 0 (X / P4)) (cert bz4 0 (.incons [1])) == R .residueAtInfinity
-- ∫ 1/(x²√(x³+1)) without its Hermite part: refused (the producer's job), not answered
#guard run (inp P3 sInvX2Y 0 (1 / (X ^ 2 * P3))) (cert bz3 0 (.incons [1])) == R .hermiteRejected
-- no certificate
#guard kind (rischHyp (fun _ => none) (inp P3 sInvY 0 (1 / P3))) == R .noCertificate

/-! ## Forgeries (rule 9b): each must be rejected -/

-- a wrong Bézout pair
#guard run (inp P3 sInvY 0 (1 / P3)) (cert (1, 0) 0 (.incons [1])) == R .notCurve
-- a square factor: P = x²(x+1); no Bézout pair exists, a forged one fails
#guard run (inp (X ^ 2 * (X + 1)) sInvY 0 (1 / (X ^ 2 * (X + 1)))) (cert (1, -X / 3) 0 (.incons [1]))
  == R .notCurve
-- a non-polynomial P (with a Bézout pair over ℚ(x))
#guard run (inp (1 / X ^ 3) sInvY 0 (X ^ 3)) (cert (X ^ 3, 0) 0 (.incons [1])) == R .notCurve
-- the stored integrand is not the source (2/y stored for 1/y)
#guard run (inp P3 sInvY 0 (2 / P3)) (cert bz3 0 (.incons [1])) == R .sourceMismatch
-- a source with a generator (not a curve integrand)
#guard run (inp P3 (.gen 0) 0 0) (cert bz3 0 (.sol 0)) == R .sourceMismatch
-- `sol` with a wrong b
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol 1)) == R .linRejected
-- `sol` with b = 0 when c_r ≠ 0
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.sol 0)) == R .linRejected
-- `incons` claimed for an integrable input: λ fails on a column
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.incons [0, 0, 1])) == R .linRejected
-- `incons` with λ annihilating the right side
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [0])) == R .linRejected
-- `sol` with a non-polynomial b
#guard run (inp P3 sX2InvY 0 (X ^ 2 / P3)) (cert bz3 0 (.sol (1 / X))) == R .linRejected
-- a Hermite part chosen to move the residue at infinity (H11): still refused
#guard run (inp P4 sXInvY 0 (X / P4)) (cert bz4 X (.incons [1])) == R .residueAtInfinity
-- another Hermite part for ∫ dx/√(x³+1) (h = 1): the same answer (H12)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 1 (.incons [1])) == "notElementary"

/-! ## Degenerate settings (checklist item 2) -/

-- P = 0, P constant, deg P = 1, 2 (genus 0: ADRs 0009/0010): refused
#guard run (inp 0 sInvY 0 0) (cert (0, 0) 0 (.sol 0)) == R .notCurve
#guard run (inp 2 sInvY 0 (1 / 2)) (cert (1 / 2, 0) 0 (.sol 0)) == R .notCurve
#guard run (inp X sInvY 0 (1 / X)) (cert (0, 1) 0 (.sol 0)) == R .notCurve
#guard run (inp (X ^ 2 + 1) sInvY 0 (1 / (X ^ 2 + 1))) (cert (1, -X / 2) 0 (.sol 0)) == R .notCurve
-- an inverse of an element of norm 0 in the source (1/(y − y)): sourceMismatch
#guard run (inp P3 (.inv (.add .y (.neg .y))) 0 0) (cert bz3 0 (.sol 0)) == R .sourceMismatch
-- an empty λ (a degenerate witness)
#guard run (inp P3 sInvY 0 (1 / P3)) (cert bz3 0 (.incons [])) == R .linRejected
-- genus 2 (deg 5) and 3 (deg 8): the same checks
#guard run (inp (X ^ 5 + 1) sInvY 0 (1 / (X ^ 5 + 1))) (cert (1, -X / 5) 0 (.incons [1])) ==
  "notElementary"
#guard run (inp (X ^ 8 + 1) sInvY 0 (1 / (X ^ 8 + 1))) (cert (1, -X / 8) 0 (.incons [1])) ==
  "notElementary"

/-! ## The residue at infinity, directly -/

#guard resInfQ P4 X == 1          -- x dx/y on y² = x⁴+1: residue ±1
#guard resInfQ P4 (X ^ 2) == 0    -- x² dx/y: none
#guard resInfQ P4 (X ^ 3) == 0    -- x³ dx/y: τ₂ = 0 for (1 + u⁴)^{−1/2}
#guard resInfQ (X ^ 4 + X ^ 2 + 1) (X ^ 3) == -1/2  -- τ₂ = −1/2 for (1 + u² + u⁴)^{−1/2}

/-! ## Review probes (ADR 0011 review R2, `Probe.lean`; rule 9b: permanent)

Each kills a checker mutant that Appendix B v1 missed (Q1–Q5, mutation table). Every v1 curve
was palindromic with `lc = P(0)`; (p3), (p4), (p6) are not. -/

-- (p1) P = (x³+1)/x² is not a polynomial, but has a polynomial Bézout pair (x²/3, −x³/3).
--      x/y here is x²/√(x³+1), elementary. Must be refused (notCurve), never notElementary. [Q1]
def Pq : Lvl 0 := (X ^ 3 + 1) / X ^ 2
#guard decide ((X ^ 2 / 3) * Pq + (-X ^ 3 / 3) * D0 Pq = 1)
#guard run (inp Pq sXInvY 0 (X / Pq)) ⟨X ^ 2 / 3, -X ^ 3 / 3, 0, .incons [0, 1]⟩ == R .notCurve

-- (p2) P = x³ + x² = x²(x+1) with the non-polynomial pair s = 1/P, t = 0.
--      1/y = 1/(x√(x+1)), elementary. Must be refused. [Q2]
def Psq : Lvl 0 := X ^ 3 + X ^ 2
#guard run (inp Psq sInvY 0 (1 / Psq)) ⟨1 / Psq, 0, 0, .incons [1]⟩ == R .notCurve

-- (p3) P = (x²+x)² + 1 (not palindromic), c = Q′ + (4/11)·Lop(x)/2:
--      ∫ c/y = asinh(x² + x) + (4/11)·x·y, elementary with a residue at ∞ (resInfQ = 2). [Q3]
def Pa : Lvl 0 := X ^ 4 + 2 * X ^ 3 + X ^ 2 + 1
def ca : Lvl 0 := 12/11 * X ^ 4 + 20/11 * X ^ 3 + 8/11 * X ^ 2 + 2 * X + 15/11
def sca : XYExpr := .mul (.add (.add (.add (.add (.mul (.rat (12/11)) (.pow .x 4))
  (.mul (.rat (20/11)) (.pow .x 3))) (.mul (.rat (8/11)) (.pow .x 2))) (.mul (.rat 2) .x))
  (.rat (15/11))) (.inv .y)
def bza : HypCert := ⟨4/17 * X ^ 2 + 4/17 * X + 1, -X ^ 3 / 17 - 3/34 * X ^ 2 - 9/34 * X - 2/17, 0,
  .incons [-2, -3, 1]⟩
#guard checkCurve (inp Pa sca 0 (ca / Pa)) bza
#guard resInfQ Pa ca == 2
#guard run (inp Pa sca 0 (ca / Pa)) bza == R .residueAtInfinity

-- (p4) lc ≠ constant term: (1 + u²/2 + u⁴/2)^{−1/2} has u²-coefficient −1/4 [Q4]
#guard resInfQ (2 * X ^ 4 + X ^ 2 + 1) (X ^ 3) == -1/4

-- (p5) y·y in the source is P: stored A = P, B = 0 [Q5]
#guard run (inp P3 (.mul .y .y) P3 0) (cert bz3 0 (.sol 0)) == "integral"

-- (p6) H11 on a non-palindromic curve: another Hermite witness, same verdict at ∞
#guard run (inp Pa sca 0 (ca / Pa)) { bza with h := X ^ 2 - 1 } == R .residueAtInfinity

/-! ## H7 without `checkCurve` is false (review R1, `H7cex.lean`; checklist item 2's negative
control for the "outside the call-site shape" row)

`P = (x³+1)/(x+2)` is not a polynomial (`num P = x³+1`); `B` is chosen so that `c_r = 3x²/2`
(`h = 0`). `λ = [0, 0, 1, −3]` passes `checkLin`, yet `b = 1` solves the equation on `num P`. So
H7 needs `checkCurve` (v2), which refuses this input. -/

def Pn : Lvl 0 := (X ^ 3 + 1) / (X + 2)
def Bn : Lvl 0 := (3 / 2 * X ^ 2) / Pn
def inpn : HypInput := ⟨Pn, .rat 0, 0, Bn⟩
def cn : HypCert := ⟨0, 0, 0, .incons [0, 0, 1, -3]⟩
-- v1's H7 hypotheses hold: c.lin = incons λ, checkLin = true, degBound = 0
#guard checkLin inpn cn
#guard degBound inpn cn == 0
#guard crOf inpn cn == 3 / 2 * X ^ 2
-- b = 1 solves 2·(x³+1)·b′ + 3x²·b = 2·num(c_r): v1's H7 conclusion fails
#guard decide (D0 (X ^ 3 + 1) * 1 = 2 * crOf inpn cn)
-- v2's added hypothesis fails here, and the run never reaches checkLin
#guard !checkCurve inpn cn

end Risch.Hyp.Tests
```
