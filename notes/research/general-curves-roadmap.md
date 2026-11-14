# General curves `F(x, y) = 0`: a roadmap of stages

> **Research roadmap, not a signed-off plan.** Each stage needs its own ADR, an independent review
> and the lead's sign-off before work on it counts. Estimates and stage boundaries are proposals.
> Citations marked *unverified* have not been checked against a PDF.

2026-11-13; landed docs-only at the lead's request (2026-11-13). Its evidence is on the backup
branch `spike/general-curves` (`spike/general-curves/`), not on `main`.
- **The lead's decision (2026-11-13):** general curves are a major track, required for a complete
  algorithm and by the mixed case. Corpus reach is not the measure.
- **Basis:**
  - the scoping spike (`spike/general-curves/SCOPING-REPORT.md` on that branch);
  - the even-degree findings (ADR 0023, "Toward general curves");
  - the foundation-1 prototype (`spike/general-curves/REPORT.md` on that branch).
- Everything marked *our reading* is this session's interpretation. Estimates are *our guesses*,
  calibrated on ADR 0023's build: 8,947 lines against its 8,250–16,150 estimate.

## Principles (as for every track)

- **Certificates, not computations, in the trust base (rule 9c).** Integral bases, Puiseux
  expansions, reduced bases and reduction steps come from untrusted producers. The checkers only
  multiply and compare (no gcd, no HNF, no factoring in Lean), with Bézout-, Smith- and
  inverse-type witnesses.
- **Each stage is an ADR,** with definitions and statements for sign-off, the pre-sign-off
  checklist and the shared mutation harness. **Adversarial forgeries** (rule 9b) are designed
  against each checker *before* sign-off. The prototype's `g = 1` forgery shows why: a checker
  that missed one witness certified a non-maximal order.
- **Generic in the base:**
  - the abstract theorems over any integrally closed domain `A`, which serves for `ℚ[x]`, for
    `ℚ[1/x]_(1/x)` at `∞`, for `K[x]` with ADR 0012/0021 constant fields, and for `F_p[x]`
    (G5's reduction);
  - the computable checkers over a computable field `K`.

## Foundation stages

### G1. Integral bases as checked certificates (van Hoeij as the untrusted producer)

- **Definitions** (sign-off):
  - the curve: `f ∈ K[x][y]` monic in `y`;
  - the function field `L = K(x)[y]/(f)`, a field once `f` is irreducible;
  - the order `O = ⊕ A·bᵢ` from basis data;
  - the maximality certificate language: (c0)–(c5) of `maxcert.py`;
  - its computable checker.
- **Statements:**
  - `eq_integralClosure`: a passing certificate gives `O = integralClosure A L`. Its core is
    **proved in the prototype**: Round 2, the discriminant bound and the trace radical,
    `MaxOrder.lean`, standard axioms;
  - the bridge from the checker's witness checks to the theorem's hypotheses. Two of the three
    are **proved** (`Bridge.lean`: the Smith witness gives the trace radical, and `Ψ` gives
    injectivity). The third, generator products ⇒ `Iᵏ ⊆ pO`, is multilinearity, not yet written;
  - the same at `∞` (`A = ℚ[t]_(t)`, `t = 1/x`; one prime, `t`).
- **Irreducibility of `f` over `K(x)`** (needed for `L` to be a field), as a certificate:
  - specialize `x = a` with the `y`-degree kept. A monic factorization over `K[x]` specializes, so
    irreducibility of `f(a, y)` over `K` suffices;
  - then `f(a, y)` mod a prime `q`, irreducible over `F_q` (Mathlib's
    `Monic.irreducible_of_irreducible_map`);
  - irreducibility over `F_q` by Rabin's test (*unverified*: the test as recalled, no source read), which needs a proof (`GaloisField`,
    `roots_X_pow_card_sub_X`); *our estimate* 300–700 lines;
  - a fallback for curves with no such `a`, `q`: a factor-degree pattern argument, or refuse.
- **The producer:** the Round-2 iteration (prototyped in `maxcert.py`, 6 curves) or van Hoeij's
  Puiseux-based algorithm (JSC 18, 1994, §2, pp.354–357, read from the page images: triangular `b_d`, candidates `(Σ aᵢbᵢ)/(x − α)` at
  the `α` with `(x − α)² ∣ D`, decided by Puiseux expansions, §2.4).
- **Estimate:** 2,500–4,500 Lean lines (≈ 400 done in the prototype); Python 500–1,000 (≈ 500
  done).
- **Stop triggers:** a forgery passes the checker; any `Test/` certificate check over 300 s or
  6 GB; Rabin's test over 1,000 lines; a needed statement change.

### G2. Places via checked Puiseux witnesses; each fibre complete via `Ideal.sum_ramification_inertia`

- **Places:**
  - finite places are the maximal ideals of `O`, which is Dedekind by
    `IsIntegralClosure.isDedekindDomain` once G1 gives `O = integralClosure`;
  - places at `∞` are those of `O∞`.
- **The witnesses:** for a fibre `x = α` (`α` in a computable extension of `K`), each place's
  Puiseux data:
  - the ramification `e`;
  - the residue degree `f`, via the field of the coefficients;
  - a truncated expansion `x = α + c·tᵉ`, `y = Y(t)`, with a Newton-polygon certificate that it
    lifts uniquely (a simple root after the transform, then Hensel in `K′⟦t⟧`, as ADR 0023's
    `exists_branch`).
- **The checks:**
  - `f(α + c tᵉ, Y) ≡ 0 mod t^N`;
  - the places are distinct maximal ideals above `(x − α)`, by the expansions' valuations on the
    basis;
  - **completeness:** `Σ e_P f_P = n`, compared with Mathlib's `Ideal.sum_ramification_inertia`
    (the lead's requirement) to show that no place is missing.
  - The bridge: a Puiseux expansion is a valuation on `L` extending `ord_{x−α}`, with ring `O_P`,
    so its `e` is Mathlib's `ramificationIdx`. That is the heavy part.
  - **Fallback** (*our reading*): `n` distinct Hensel-liftable roots of `f` in the Puiseux field
    also prove completeness, by degree, without the ideal theory.
- **Estimate:** 3,000–6,000.
- **Stop triggers:** the valuation ↔ maximal-ideal bridge over 2,500 lines; Newton–Puiseux needed
  as a theorem rather than per-witness.

### G3. Riemann–Roch spaces by Hess's constructive method

- **Divisors** are pairs of fractional ideals `(D_S, D^S)` of `O` and `O∞`.
- **Hess Thm 5.1** (JSC 33, 2002, p.431; page checked against the PDF's text layer): `{xʲvᵢ : 0 ≤ j ≤ dᵢ + r}` is a `k`-basis of
  `L(D + r(x)∞)`, from a reduced basis over `k[x]` (§4, p.428: "reduced bases" over `k[x]`, after Paulus 1998 (*unverified*, not read); Cor. 4.3–4.4, p.430).
  - Its proof is constructive and uses no Riemann–Roch. It is checkable as a certificate: the
    basis, the transformation matrices and their unimodularity, and a leading-coefficient matrix
    invertible over `k` (reducedness).
- **Statements:**
  - the `L(D)`-basis theorem;
  - the dimension formula from the invariants;
  - optionally **Riemann–Roch itself**, by Hess's appendix (pp.443–445; Cor. 9.1 p.443, Lemma 9.2 p.444, Lemma 9.3 p.445; checked against the text layer). It needs only norms of
    ideals (`deg_k D = deg N(D_S) − deg N(D^S)`), Cor. 9.1 (`Σ|D|ᵢ = deg D + c − n`), the
    complementary ideals `a# = {α : Tr(α a) ⊆ A}` (Mathlib: `Submodule.traceDual`, `differentIdeal`; both `#check`ed),
    Lemma 9.2 (`|D#|ᵢ = −|D|ᵢ`) and Lemma 9.3. It also gives the genus as `c_{k,x}` data.
- **Estimate:** 3,000–6,000, plus Riemann–Roch 1,500–3,000 if wanted.
- **Stop triggers:** reducedness of a basis (Hess §4) not checkable by multiplication; the dimension theorem
  over 4,000 lines.

### G4. `Pic⁰` arithmetic with a degree-1 place (Hess Prop. 8.2)

- **Representatives:** divisors maximally reduced along a `K`-rational degree-1 place `A` (Def.
  8.1, p.437).
  - **Uniqueness** (Prop. 8.2, p.438) is the general form of ADR 0023's even-degree obstruction:
    along `deg A > 1` the reductions form a projective space, and `E ≡ B` certificates become
    unsound.
  - So a curve with no rational degree-1 place is refused, or the constants are extended.
- **Arithmetic:**
  - addition is an ideal product, exact;
  - reduction is the elementary reduction with a witness function `a`, `D = D̃ + rA − (a)`
    (double-and-add as in (8.3)), checked as an ideal equality.
  - These are the analogues of V1–V4, with the step functions kept (as V6's built route needs).
- **Statements:**
  - each step's relation;
  - uniqueness (Prop. 8.2: "principal and maximally reduced ⇒ 0"), the analogue of
    `reduced_principal`.
- **Estimate:** 2,500–5,000.
- **Stop triggers:** uniqueness needs Riemann–Roch beyond G3's dimension theorem (then G3's
  optional Riemann–Roch becomes required).

### G5. The kernel theorem over general curves

- **Reused unchanged:** the disc calculus (`Poly`, `Decay`, `Series`, `TinyAbel`, ≈ 1,000 lines).
- **Generalized:**
  - Hensel branches for `F` (`F_y` a unit at the centre);
  - `NewtonMulti`: the Vandermonde becomes `[ωⱼ(P̄ᵢ)]`, checked invertible mod `p`.
- **New:**
  - **The holomorphic differentials** `ωⱼ = hⱼ·dx/F_y`: a reduced basis of the complementary
    module (G3's `D#` for `D = 0`, the different), regular at `∞`.
  - **The residue step:** the trace over the `n` sheets, computed algebraically from G1's
    multiplication matrices, replacing `y ↦ −y`.
  - **The specialization lemma:** "`φ̄` regular everywhere on the reduced curve ⇒ constant", via a
    reduced basis mod `p`.
    - **The good-reduction checks:** G1's maximality certificate **reduced mod `p`**, the same
      Round-2 theorem over `F_p[x]` (Round 2 over `A = F_p[x]` needs `(p)` radical, and its trace
      argument needs no characteristic 0); and geometric irreducibility mod `p`.
- **Statement:** a restated V7, for sign-off.
- **Estimate:** 3,000–6,000.
- **Stop triggers:** the specialization needs more than reduced bases mod `p`; the kernel proof
  over 1.5× its estimate.

## After the foundations (for the record; separate ADRs)

- **G6, Trager's step and residue-free Liouville on general curves** (stage 2a and V5's
  analogues): residues at G2's places; residue witnesses as ideal-represented divisors with
  `res = n·e` per factor (the Mumford-pair witness generalized). 2,500–6,000.
- **G7, the run:** descent (V6) via G4's step functions or by linear algebra over `K`
  (`LinearMap.tensorKerEquiv`); the divisor facts (V8); the certificate (`p`, the degree-1 prime,
  `k`, `m`, shift; `B̄`'s points good, distinct, off `A`; `E ≡ B` on reduced bases); the
  characterized refusals (V13–V20 in shape). 2,500–5,000.
- **G8, the producers** (Python): Round 2 or van Hoeij; Puiseux/Newton polygons; Hess's reduced
  bases and reduction; the certificate search. 3,000–6,000.
- **The positive side** (needed by the mixed case and the 85 Rubi-elementary entries): Trager's
  Hermite reduction with integral bases, and log parts from torsion in `Pic⁰`. It builds on
  G1–G4. It is not scoped here.

**Totals (*our guess*):**
- **G1–G5:** 14,000–27,500 Lean lines (plus 1,500–3,000 if Riemann–Roch is proved);
- **G6–G7:** 5,000–11,000 more.

This is consistent with the scoping spike's 15,000–35,000.

## Order and gates

- **G1, then G2,** as one ADR, "orders and places" (both are foundations of every later stage).
  G1's checker alone is a useful milestone: it lets the hyperelliptic code drop the "`P`
  squarefree" restriction.
- **G3 and G4** as one ADR, "divisors and `Pic⁰`".
- **G5** as its own ADR (the kernel theorem; its V7 is a statement change).
- **The mixed case** consumes G1–G4.

Each ADR goes through review, sign-off and stop triggers, with milestones merged through
`gate_merge.sh`.
