# v2 scoping: the algebraic case (draft, for the lead's review)

Status: research and design note, 2026-11-08, branch `v2-scope`. **No library change, nothing
proved, no definition proposed for sign-off yet.** The lead's decisions on §7 are recorded at the
end of §7; the first target goes on as ADR 0009 (`notes/decisions/0009-g0q-genus0-radicals.md`),
which supersedes §6's sketches. Everything marked *our reading* is this
session's interpretation, not a statement of a source. Estimates are guesses (§6.5).

Builds on: `algebraic-case-bronstein-1990.md` (cited below as **B90-note**),
`v2-structure-theorems.md`, `rosenlicht-1976-read.md` §3, `literature-check-2026-11.md`,
`tower-construction-scope.md` §4.3 and its decisions, `notes/feasibility.md` §2.2, §4–5.

## Summary

1. **The mathematics.** Trager 1984 is a complete algorithm for purely algebraic integrands over a
   constant field finitely generated over ℚ. Its proofs are complete for most steps: integral
   bases, absolute irreducibility, Hermite reduction, the residue resultant, the principality
   test. The **torsion step rests on a cited theorem**: good reduction is injective on prime-to-p
   torsion (Trager p.67, cited to Risch and Dwork–Baldassarri; Davenport 1981 p.108: "essentially
   well-known"; Bronstein 1990 Props 1.16–1.17). Bronstein 1990's mixed case is a reduction with
   cited leaves and one unproved step (B90-note §2). Davenport 1981's parametric (Gauss–Manin)
   torsion route has a claim that Davenport himself retracted (Davenport 2016, "meis culpis").
2. **Genus-0 radicals.** Over an algebraically closed `C`, a genus-0 curve is `ℙ¹`, every
   degree-0 divisor is principal, and **torsion never arises**. Every purely algebraic genus-0
   integrand is elementary, so for those the "decision" is trivial; the content is constructing
   the integral. The case splits in two (*our reading*):
   - **genus-0 radicals at the bottom of the tower** (`yⁿ = a`, `a ∈ ℚ(x)`) with a
     **ℚ-rational parametrization**. A checked change of variable turns these into a v1 problem
     over `ℚ(t)`, reusing all of v1, including `checkTower` and the `unknown` analysis;
   - **genus-0 radicals over a transcendental monomial** (`y² = log x`). These do **not** reduce
     to v1 (`(1/y)′ = −(1/y)³/(2x)` is a nonlinear monomial). They are Bronstein 1990 territory.
3. **Recommended first target: G0-Q.** Bottom-level genus-0 radicals with a certified
   ℚ-parametrization, plus an optional "`x`-free over `exp`/`log`" substitution lemma. An
   untrusted triage of `corpus/explog_excluded.json` (§2.4) finds 79 entries with radicals:
   - 33 bottom-level: 27 single genus-0 radicals (23 with `n = 2` and a ℚ-point, 2 with
     `n = 3`, 2 conics with no ℚ-point) and 6 composita;
   - 46 with the radical above an exp/log step, 28 of which become purely algebraic in `θ` after
     the substitution, 25 of those genus 0.

   So G0-Q plausibly covers **49–56 of the 79** (after the R-log-369 correction in §2.4; first
   recorded as 50–57), with no function-field theory. It is not the
   real algebraic algorithm (no integral bases, no divisors). The first "genuinely Trager" target
   would be stage 2: hyperelliptic curves over ℚ, residue-free integrands (no torsion) and
   genus 1 with ℚ-rational residues (torsion by Nagell–Lutz).
4. **Dependencies.**
   - **Number-field constants: not a prerequisite for G0-Q.** They are needed for conics with
     no ℚ-point (2 corpus entries), for Trager's log part with irrational residues, and for
     torsion over the residue field.
   - **Structure theorems with algebraic steps:** none needed for G0-Q (the transported tower is
     a v1 tower over `ℚ(t)`). Needed for the mixed case.
   - **Tower construction (ADR 0008):** soft. Its `algebraic` report is the input format G0-Q
     needs, but G0-Q can take hand-given towers, as v1 does.
5. **Mathlib v4.35.0** has function fields, Dedekind domains, class groups, the
   Weierstrass-curve group law (with `Point.toClass` into a class group), good reduction for
   Weierstrass curves, **Lüroth** and `RatFunc.finrank_eq_max_natDegree`. It has no genus,
   Riemann–Roch, places of a function field, Puiseux series, residues of differentials,
   Jacobians, reduction of points, Nagell–Lutz or Hasse–Weil (`#check`ed, §4).
6. **Certificates.** Positive answers are always checkable by differentiation in the function
   field: no theory needed beyond the identity. Negative answers need theorems:
   - residue-free cases: Trager's Hermite theorem;
   - non-torsion: the good-reduction theorem, or Nagell–Lutz for elliptic curves over ℚ;
   - the mixed case: Bronstein 1990's resultant criterion.

   For G0-Q the only new certificate is the parametrization, which is checked by polynomial
   identities.
7. **Design and plan (§6).** G0-Q as a future ADR, in five stages, with timeboxes and stop
   triggers. **2,000–6,000 lines, 7–18 focused weeks**, calendar guess 1–3 weeks. Stage 2
   (Trager on hyperelliptic curves) is 15,000–40,000 lines. Good reduction in general, and the
   mixed case, are research.

---

## 0. Sources

### 0.1 Read for this note

| Source | Where | How read |
|---|---|---|
| Trager, *Integration of Algebraic Functions*, PhD thesis, MIT 1984 | `~/sources-local/trager1984-thesis.pdf` (83-page scan, **no text layer**: OCR'd locally with Tesseract, `~/scratch/v2scope/trager1984-thesis.txt`; printed page = scan page) | **read** pp.1–80 (all chapters, Appendix A); OCR formulas checked only where quoted |
| Bronstein, "Integration of elementary functions", JSC 9 (1990) | `~/sources-local/bronstein-1990.pdf` | B90-note (2026-11-05) as the basis; re-read pp.117–118, 128–131, 171–172 |
| Davenport, *On the Integration of Algebraic Functions*, LNCS 102 (1981) | `~/sources-local/davenport-…pdf` (OCR) | **read** contents, pp.5–6, Ch. 5 pp.64–68, Ch. 7 pp.92–99, Ch. 8 pp.106–108, Ch. 9 pp.119–123. Ch. 2–4, 6 and Appendix 2 **not read** |
| Davenport, ICMS 2016 slides | `~/sources-local/davenport2016.pdf` | read the "Algebraic Functions" and "Special Values" slides (no page numbers; cited by slide title) |
| Bronstein, *Symbolic Integration Tutorial* (1998) | `~/sources-local/bronstein1998-tutorial.pdf` | read §2 (pp.9–20) |
| Risch, Bull. AMS 1970 | `~/sources-local/risch1970.pdf` | skimmed (torsion paragraphs) |
| Risch 1979, *Amer. J. Math.* | `~/sources-local/` | abstract and intro only |
| Kauers 2008 | `~/sources-local/kauers2008.pdf` | abstract only |
| Bronstein, *SI-I* (2005) | `~/sources-local/` | not re-read. Its monomial framework is used in §2.3 from the project's existing notes |

### 0.2 Not available (checked `sources/`, `~/sources-local/`, `bibliography/references.bib`)

| Work | Needed for | Verdict |
|---|---|---|
| Silverman, *The Arithmetic of Elliptic Curves* (Nagell–Lutz VIII.7; reduction injective on torsion VII.3.1, via formal groups IV) | stage 2 (genus 1) | **needed** before stage 2's ADR (*chapter numbers from memory, unverified*) |
| Serre & Tate, "Good reduction of abelian varieties", Ann. Math. 88 (1968) | the torsion step in genus ≥ 2 (Bronstein Prop 1.16; Davenport Ch. 8 Thm 1) | **needed** before any general torsion work |
| Stichtenoth, *Algebraic Function Fields and Codes*, or Chevalley 1951 (Trager's and Bronstein's reference for places and differentials) | formalizing places, residues, the residue theorem, Riemann–Hurwitz | **needed** for stage 2 (one of the two) |
| Bronstein, "The Risch differential equation on an algebraic curve", ISSAC 1991 | the RDE on curves (mixed case) | needed for stage 3 (mixed), not before |
| Davenport, "The Risch differential equation problem", SIAM J. Comput. 15 (1986) | the RDE over **transcendental** exp/log towers, not on curves (*correction, 2026-11-09, from `v2-stage2-scope.md` §0.3*): p.904 points to Davenport 1984 for algebraic functions | a v1-side source; not needed for stages 2–3 |
| Masser & Zannier, "Torsion points, Pell's equation, and integration in elementary terms", Acta Math. 225 (2020) | torsion with **transcendental parameters**; the corrections to Davenport 1981 Ch. 6 | needed only if constants beyond number fields are ever in scope. Not for G0-Q or stage 2 |
| Miller, PhD thesis, Texas Tech 2012 | an untrusted solver for log parts of **purely algebraic** integrands on nonsingular curves (Ch. 3–4, Gröbner bases, after Kauers 2008); its Ch. 6 is transcendental (*correction, 2026-11-09, from `v2-stage2-scope.md` §0.3*) | nice to have (stage 2b) |
| van Hoeij, "An algorithm for computing an integral basis in an algebraic function field", JSC 18 (1994) | untrusted integral bases for non-radical curves | nice to have. Radicals have Trager's formula (p.30) |
| Hess, "Computing Riemann–Roch spaces…", JSC 33 (2002) | `L(D)` bases, principality | nice to have. Trager's ideal method (Ch. 6) suffices |
| Bertrand 1995 / Cantor 1987 (hyperelliptic Jacobian arithmetic; Bronstein's tutorial ref. [1]) | fast divisor arithmetic on `y² = P` | useful for stage 2 |
| Eichler, *Introduction to the Theory of Algebraic Numbers and Functions* (Trager's [19]) | Trager's citations: genus formula (p.29), ideal/divisor correspondence (p.65), good reduction at almost all p (p.66) | useful for checking Trager's citations |
| Chen, Kauers & Koutschan, ISSAC 2016 (Hermite reduction for algebraic functions, with proofs) | a second proof source for Trager's Hermite reduction | nice to have |

## 1. The mathematics

### 1.1 Trager's algorithm (purely algebraic integrands)

Setting (p.5): `K` finitely generated over ℚ, `y` algebraic over `K(x)` with monic minimal
polynomial `f(x, y)`, integrand in `K(x, y)`. Stages, with Trager's pages:

1. **Integral basis** (Ch. 2, pp.15–29). A basis of the integral closure of `K[x]` in `K(x,y)`,
   computed Ford–Zassenhaus style:
   - Theorem 1 (p.18): `V` is integrally closed iff the idealizer of every prime containing the
     discriminant is `V`. Proved via Lemmas 1–4, citing Atiyah–Macdonald and [27] for two steps.
   - Corollary 2 (p.20): enough to idealize the radical of the discriminant.
   - The radical is the "p-trace-radical" (Theorem 2, p.23), which needs characteristic 0 or
     `> n`. It is computed by Hermite row reduction (pp.23–25).
   - Then the basis is made **normal at infinity** (§3, pp.27–29; a terminating
     row-combination argument, proved).
   - Genus from the two discriminants (§4, p.29, formula cited to [19] p.134).
   - **Simple radicals** (§5, pp.30–31). For `yⁿ = Π pᵢ^i` (`pᵢ` squarefree), the basis is
     `yⁱ/dᵢ` with `dᵢ = Π_j p_j^{⌊ij/n⌋}`. It is normal everywhere, proved by the projectors
     `Tᵢ = (1/n) Σ_j ω^{−ij} σ^j` (p.30).
2. **Absolute irreducibility, exact constant field** (Ch. 3, pp.32–39).
   - Theorem 1 (p.35): `f` is absolutely irreducible iff `k` is algebraically closed in
     `k(x, y)`. Proved.
   - A specialization algorithm (p.37) finds an absolutely irreducible factor.
   - Binomials (§3, pp.38–39): `yⁿ − g` via squarefree factorization and Lang's theorem
     (p.221 of Lang).
   - Quick test: if `gcd(deg_x f, deg_y f) = 1`, then `f` is absolutely irreducible (p.36).
3. **Hermite reduction** (Ch. 4, pp.40–50).
   - Move a non-singular point to infinity (`x = a + 1/z`, p.44).
   - The linear congruence system (11) (p.48) has a unique solution modulo `V` for `k > 0`. The
     proof (pp.45–47) uses **local expansions at places** (Lemma 2, p.46: `ν_p(u′) = ν_p(u) − r`
     at finite places, via the `p`-adic completion).
   - **Theorem 1 and Corollary (p.50):**
     - a differential with zero residues and no poles at infinity reduces to one with no finite
       poles, which is zero iff the original was integrable;
     - if new poles at infinity appear, the input was not integrable.
4. **Residues and the log part** (Ch. 5, pp.51–63).
   - Liouville's form; the minimal constant field is generated by the residues (trace/norm
     argument, p.55).
   - **Residues by a resultant** (Theorem p.57; eq. (7), p.58):
     `R(Z) = res_X(res_Y(Z·D′ − G, F), D)`. Its roots are the residues divided by branch
     indices; it is computed over `K` with no extension.
   - A ℚ-basis of the residues by linear algebra over the splitting field (pp.58–59). This needs
     explicit arithmetic in the splitting field.
   - Divisors as two-generator ideals `(G − rD′, B)` (Proposition p.60), with a randomized
     simple-zero normalization and a "lucky" test (p.61).
   - Branch places at poles are moved away by `X ↦ X + mY` (§4, pp.62–63). For a single
     unnested radical, branch places never carry residues (proved, pp.62–63).
5. **Principality and torsion** (Ch. 6, pp.64–70).
   - **Principality** (Theorem p.65): `D` (degree 0, no places at infinity) is principal iff a
     normal basis of its ideal has an element regular at infinity. The proof rests on the
     fractional-ideal/divisor correspondence, cited to [19].
   - **Good reduction** (§2, pp.66–67). "The homomorphism between divisor class groups under
     good reduction is an isomorphism when restricted to divisors whose orders are relatively
     prime to the characteristic" (Theorem p.67). It is **stated without proof**, attributed to
     Risch [40] and Dwork–Baldassarri [4].
     - The Corollary (p.67) follows from it.
     - Two primes `p ≠ q` determine the exact order, or prove non-torsion (p.67).
     - "Good reduction at all but finitely many primes" is cited to [19] (p.66).
   - **Testing good reduction** (§3, p.68): the integral basis stays an integral basis, and no
     non-constant function has no poles. Trager says this implies an unchanged genus and absolute
     irreducibility (p.68). That this is good reduction in the sense the injectivity theorem
     needs is **asserted, not proved** (*our reading*). Bronstein's tutorial gives a different
     sufficient test: the discriminant of the discriminant does not vanish mod `p` (p.19), also
     unproved there.
   - Divisor models are reduced as Cartier divisors (pp.69–70).
6. **Mixed towers** (Appendix A, pp.73–80). These are only partial.
   - §1 (p.74): a compositum of simple radicals splits the integrand into independently
     integrable `y`-monomials. Proved.
   - §2 (pp.74–79): Hermite-type reductions for an unnested radical over a primitive, log or exp
     monomial.
   - p.80: "We have not worked out the details of the logarithmic part of the integral."

### 1.2 Bronstein 1990 (the mixed case)

See B90-note for the full read. In short:
- **Theorems 1–2 (p.120):** integration and the Risch equation on algebraic extensions of
  `k(θ)` (`θ` liouvillian), assuming both are solvable on every algebraic extension of `k`.
- **Leaves:**
  - an external monomial test (p.171, Risch 1979);
  - an explicit transcendence basis of the constants (p.171);
  - Trager's integral bases and regularity (p.128);
  - principality (Bliss–Coates or Trager, p.129);
  - torsion by good reduction, with Props 1.16 (Serre–Tate) and 1.17 (= Trager's Corollary
    p.67) **cited** (pp.129–130);
  - Puiseux expansions at special places and at infinity (p.171).
- **Claimed without proof:** `μ(u)` (Def. 3.2, p.160), which is the parametric logarithmic
  derivative question in radical form (B90-note, R1).
- **Self-declared open (pp.171–172):** a formula for `τ_p` at special places; avoiding Puiseux
  in `v′ = f`; a rational algorithm for the Risch equation.
- **"Rational" when all algebraic extensions are n-th roots** (p.118).

### 1.3 Davenport 1981, and the 2016 corrections

- Davenport's route is Puiseux expansions and Coates' algorithm for `L(D)` (Ch. 3; not read
  here).
- **Genus 0** (p.64): "FIND-ORDER can always return 1, because all divisors of degree 0 are
  linearly equivalent to 0 … such a curve can always be rationalised, and hence the problem is
  reducible to that of integrating a rational function."
- **Elliptic curves over number fields** (Ch. 7):
  - Weierstrass form via Baker–Coates (p.67);
  - Theorem 8 (p.96), integrality of torsion points (Lang 1978);
  - Lutz–Nagell (Corollary 9, p.97) and the algorithm LUTZ_NAGELL (pp.97–99), which answers
    INFINITE when some multiple has a non-integral `X`.
- **General genus over number fields** (Ch. 8, pp.106–108):
  - Theorem 1, injectivity on non-p torsion under good reduction, is "essentially
    well-known", **no proof**;
  - "there are no well-developed algorithms for this case" (p.106);
  - Ch. 8 was not implemented (p.120).
- **Conclusions (p.119):** "the integration problem for algebraic functions is completely
  solved".
- **Corrections (Davenport 2016, slides "Special Values; two meis culpis" 1–4):**
  - Lemma 6, p.90 (special values of a parameter) is retracted;
  - the claim that the case of a transcendental parameter `u` is trivial "is certainly not
    trivial, and probably false, if we also allow transcendental constants in `f`";
  - the slides cite Masser (private communication, 2016) and Masser–Zannier for this.

  So the **parametric (Gauss–Manin) torsion route of Ch. 6 is not reliable as published**
  (*our reading*; Ch. 6 itself not read).
- Mazur's bound 12 applies to divisors defined over ℚ, "not just f" (2016, "Don't we know about
  the torsion?").

### 1.4 What is complete and proved

| Piece | Algorithm | Proof in the sources | Notes |
|---|---|---|---|
| Integral basis (general) | complete (Trager Ch. 2; van Hoeij 1994, not read) | Trager Thm 1–2, Cors 1–2 (pp.18–23), citing Atiyah–Macdonald | char 0 or `> n` |
| Integral basis, simple radicals | explicit formula | Trager p.30 (short) | — |
| Normal at infinity | complete | Trager pp.27–29 | — |
| Genus | formula | cited ([19] p.134) | Riemann–Hurwitz for radicals is standard; not in Mathlib |
| Absolute irreducibility | complete | Trager Thm 1 p.35; binomials via Lang | — |
| Hermite on curves | complete | Trager pp.45–50, via local expansions at places | needs places, ramification, completions |
| Residue resultant | complete | Trager Thms pp.56–58 | needs residues of differentials at places |
| Minimal constant field = residues' field | complete | Trager p.55 (trace/norm) | — |
| Principality | complete (Trager Ch. 6 §1; Coates; Hess) | Trager p.65, citing the ideal/divisor correspondence | needs the divisor theory |
| **Torsion over number fields** | complete as an algorithm (two good primes) | **the key theorem is cited, not proved** (Trager p.67; Davenport p.108; Bronstein Prop 1.16) | standard algebraic geometry (Serre–Tate; formal groups for elliptic curves). Large to formalize |
| Torsion, elliptic over ℚ | Nagell–Lutz or Mazur's bound | Nagell–Lutz is textbook; Mazur is deep | Nagell–Lutz is formalizable; Mazur is not realistically |
| Torsion with transcendental parameters | Davenport Ch. 6 | **partly retracted** (Davenport 2016) | research (Masser–Zannier) |
| Mixed case (Bronstein 1990) | a reduction | leaves cited; `μ` (Def. 3.2) unproved; three open items (pp.171–172) | research |
| Implementations | — | FriCAS has the purely algebraic case; the mixed case is partial (`feasibility.md` §2.2) | — |

**Bottom line.** The purely algebraic case over a number field is a complete algorithm whose
proofs exist in the literature, with one deep cited theorem (good reduction). The mixed case is
not a finished algorithm.

## 2. The first target

### 2.1 Making "genus-0 radical extensions" precise

**Definition (radical step, *our wording*).**
- Let `k` be a field of characteristic 0 (here `ℚ(x)`, or `k(θ)`), `n ≥ 2`, and `a ∈ k*`.
- Write `a = c·Π Pᵢ^{eᵢ}` with the `Pᵢ` squarefree, pairwise coprime and irreducible over `k`.
- The step `y` with `yⁿ = a` is **geometrically irreducible** when `gcd(n, e₁, …, e_r) = 1`
  (Trager pp.38–39, Lang). Then `yⁿ − a` stays irreducible over `k̄(θ)`, by Capelli's theorem.

**Genus** (Riemann–Hurwitz for the cyclic cover; standard, not in the sources read; *unverified
against a text*). Over `k = K(x)`, counting `∞` with `v_∞(a) = −deg a`:

    2g − 2 = −2n + Σᵢ deg(Pᵢ)·(n − gcd(n, eᵢ)) + (n − gcd(n, v_∞(a))).

- `g = 0` iff the cover has **exactly two branch points over `K̄`, both totally ramified**. The
  only cyclic covers `ℙ¹ → ℙ¹` are `z ↦ zⁿ` up to Möbius transformations.
- Concretely, `a = c·L₁^{i}·L₂^{j}·hⁿ` with `L₁, L₂` linear over `K̄` (or one of the branch
  points at `∞`), `gcd(i, n) = gcd(j, n) = 1`, and `i + j ≡ 0 (mod n)` when both are finite.
- For `n = 2`: the squarefree part of `a` has degree 1 or 2.

**Two classes that the name covers, with very different difficulty:**

| class | example | what the decision is |
|---|---|---|
| **G0-bottom**: `yⁿ = a`, `a ∈ ℚ(x)`, genus 0, possibly with exp/log steps above | `√(x²+1)`, `x^{1/3}·log x`, `exp(√(3x+5))`, `eˣ/√x` | reduce to v1 by a rational parametrization (§2.2) |
| **G0-over-θ**: `yⁿ = a`, `a ∈ k(θ)`, `θ` a log/exp monomial, genus 0 over `k̄` | `1/(x·√log x)`, `√(1 − e^{2x})` | Bronstein 1990's machinery, restricted to genus 0 (§2.3) |

### 2.2 G0-bottom: the decision procedure

**Fact (*our reading*; Davenport p.64 says the same for the purely algebraic case).** Suppose
`ℚ(x, y)` has genus 0 and a ℚ-rational place. Then `ℚ(x, y) = ℚ(t)` for some `t`, with
`x = X(t)`, `y = Y(t)` (`X, Y ∈ ℚ(t)`, `max(deg num X, deg den X) = n`) and `t = T(x, y)`.

- Put `δ = d/dt`. Then `D = (1/X′(t))·δ` on `ℚ(t)`.
- `θ` is a log of `u` for `D` iff it is one for `δ`: `δθ = X′·Dθ = X′·Du/u = δu/u`.
- `θ` is an exp of `b` for `D` iff it is one for `δ`: `δθ = X′·θ·Db = θ·δb`.
- Algebraic steps and constants are unchanged.
- **So:** `f` has an elementary integral over `(ℚ(x,y)(θ₁…θ_m), D)` iff `f·X′(t)` has one over
  `(ℚ(t)(θ₁…θ_m), δ)`, where the tower's arguments are substituted by `x ↦ X(t)`,
  `y ↦ Y(t)`.

**Algorithm.**
1. Check the step (`n ≥ 2`, `a ≠ 0`).
2. **Untrusted producer:** find `(X, Y, T)`.
   - `n = 2`, linear squarefree part `q`: `X = (t² − q₀)/q₁`.
   - `n = 2`, quadratic `q`: a ℚ-point on `w² = q(x)` (at `∞` if the leading coefficient is a
     square; otherwise by search, or by Legendre's algorithm), then the pencil of lines through
     it.
   - `n ≥ 3` with rational branch points: `c·(x − α)/(x − β) = wⁿ` gives
     `x = (αc − βwⁿ)/(c − wⁿ)` after normalizing exponents, so no extension of ℚ is needed
     (*our reading*, to be confirmed in S3).
   - Otherwise: report `unsupportedAlgebraic`.
3. **Checker:** the identities `Y(t)ⁿ = a(X(t))` and `T(X(t), Y(t)) = t` in `ℚ(t)`;
   `X(T) = x` and `Y(T) = y` modulo `yⁿ − a`; and `max deg X = n`.
4. Transport the tower and the integrand. Run v1's `risch` on `(T′, f·X′)`.
5. Return its answer. `integral` certificates can be pulled back through `t = T(x, y)` for
   display.

**Torsion: does not arise.** Over `C` algebraically closed, `Pic⁰(ℙ¹) = 0`. The log part is
v1's (Rothstein–Trager over `ℚ(t)`, with root sums). Purely algebraic genus-0 integrands always
answer `integral` (rational integration). With exp/log above, the decision is exactly v1's:
- a decision on log towers;
- on exp towers, an `unknown` with the cited questions (ADR 0006/0007).

**Number fields enter only when there is no ℚ-point.** `y² = 3 − 4x²` (the triage's
R-exp-1051, after the exp substitution) has none: `3` is not a sum of two rational squares. Its
parametrization needs `ℚ(√3)` or `ℚ(i)`.

### 2.3 G0-over-θ is not a reduction to v1

Take `y² = θ`, `θ = log x`. Then:
- `k(θ, y) = k(y)` with `Dy = 1/(2xy)`;
- `Dy ∉ k[y]`, so `y` is not a monomial in Bronstein's sense;
- `s = 1/y` has `Ds = −s³/(2x)`: a **nonlinear** monomial.

v1 handles only primitive and hyperexponential monomials. Bronstein's book covers Hermite
reduction and the residue criterion for general monomials, but its RDE and complete algorithm
cover only the hypertangent among the nonlinear ones (*from the project's reading of SI-I; not
re-checked*). Otherwise this is Bronstein 1990, Part 2 (log/exp case) and Part 3 (RDE on the
curve), with genus 0 removing only the torsion step. **So G0-over-θ is not a good first target**
(*our reading*).

The exception is when the integrand does not involve `x` (§2.4). For `θ = e^{qx}` and
`f ∈ ℚ(θ, y)`:
- `D = qθ·d/dθ` on `ℚ(θ, y)`;
- `ℚ(x, θ, y)` is a log extension of `ℚ(θ, y)` (`x = (1/q)·log θ`);
- so `f` has an elementary integral iff `f/(qθ)` does over `(ℚ(θ, y), d/dθ)`;
- that is purely algebraic in `θ`, and G0-bottom applies when it has genus 0.

The proof uses Liouville's theorem and its converse (`Risch.liouville`,
`hasElementaryIntegral_of_liouville`). It is the "derivative divides" substitution, made exact.

### 2.4 Corpus triage (untrusted)

Script `notes/research/v2-scope-triage.py`, next to this note (SymPy 1.14, run on
`corpus/explog_excluded.json`, 124 entries; **untrusted research prototype**, genus by the
formula above, ℚ-points by a bounded search; usage in its docstring):

| category | entries |
|---|---|
| no radical (new constants, `aˣ`, non exp/log; or algebraic only as `exp(log(·)/n)`) | 45 |
| **bottom level, genus 0, n = 2, ℚ-point found**, with exp/log above | 23 |
| bottom level, genus 0, n = 2, ℚ-point found, "purely algebraic" (`2^{√x}/√x`, `10^{√x}/√x`: need the constants `log 2`, `log 10`) | 2 |
| bottom level, genus 0, n = 3 (`x^{1/3}·log x`, `e^{x^{1/3}}/x^{2/3}`) | 2 |
| bottom level, several radicals (`√x` and `√(x(x−1))` inside a log; genus-0 compositum by hand) | 6 |
| radical above an exp/log step | 46 |
| … of which `x`-free after `θ = e^{qx}` or `x·f` after `θ = log x` | 28 |
| … … genus 0, ℚ-point found / no ℚ-point found / n = 3 / n = 4 / genus 3 (`t³/√(t⁸+16)`: genus 3, but the integrand lies in a genus-0 subfield, `s = t⁴`) | 23 / 2 / 1 / 1 / 1 |
| … of which neither | 18 |

- Radical entries: 79 here, against the tower-construction prototype's 78 `algebraic` reports.
  The off-by-one is not investigated.
- **Coverage:**
  - G0-bottom without the substitution: 24–30 of 79 (the 23 `n = 2` and 2 `n = 3` entries less
    R-log-369, which contains `sin` (correction below),
    plus the 6 compositum entries if composita are handled; Trager App. A §1 splits composita of
    radicals). The two `2^{√x}`, `10^{√x}` entries need the constants `log 2`, `log 10` and are
    not counted;
  - with the substitution: 49 (adding the 25 genus-0 `n ≤ 4` entries with a ℚ-point) up to 56
    (adding the composita and the genus-3 entry whose integrand lies in a genus-0 subfield). The
    2 entries with no ℚ-point need number-field constants.

  - **With and without the substitution, for the lead's decision 4** (single radicals only,
    ℚ-point found, the two new-constant entries excluded):

    | | bottom level | `x`-free after `θ = e^{qx}` | `x`-free after `θ = log x` | total |
    |---|---|---|---|---|
    | without the substitution | 24 (22 `n = 2`, 2 `n = 3`) | — | — | **24** |
    | with it | 24 | 15 (13 `n = 2`, 1 `n = 3`, 1 `n = 4`) | 10 (`n = 2`) | **49** |

    The substitution doubles the count (24 → 49). **Correction (ADR 0009, 2026-11-08):** R-log-369,
    `log(sin(√x))`, was counted in the bottom-level row (first recorded as 25 → 50) but contains
    `sin`, which is not an exp/log step (the triage checks only for `exp`/`log` nodes). Every count
    in this note is now after the correction. Composita (6) and the genus-3 entry (1) are
    outside both rows.

  The Rubi suite is biased towards integrable inputs, so this says nothing about how often
  `notElementary` arises.
- **Caveat:** the genus of the field is not the right invariant for every integrand (the
  genus-3 entry). A subfield search is a producer heuristic, not a checker concern.

### 2.5 Is there a better first target?

| candidate | new mathematics | torsion | reuses v1 | corpus value | verdict |
|---|---|---|---|---|---|
| **G0-Q** (G0-bottom with a ℚ-point, plus the `x`-free substitution) | none beyond a transfer lemma | none | fully | ≈ 49–56 of 79 | **recommended first** |
| G0-bottom over number fields (no ℚ-point) | number-field constants | none | needs `Lvl 0 = K(x)` | 2–4 entries | after number-field constants |
| **Residue-free algebraic integrands**, any genus, `y² = P(x)` over ℚ | places, valuations of derivatives, Trager's Hermite theorem | none (the remainder is holomorphic; integrable iff it is 0) | rational part only | first `notElementary` answers on curves (`∫ x/√(1−x³)`, Bronstein tutorial ex. 5, p.20) | **stage 2a** |
| Genus 1 over ℚ with ℚ-rational residues | the above, plus divisors on elliptic curves and Nagell–Lutz | yes, via Nagell–Lutz | — | `∫ dx/(x√(1−x³))` (order 3, tutorial ex. 6, p.20) | **stage 2b** |
| General Trager over number fields | everything in §1.1 plus good reduction | general | — | — | research-scale formalization (v3) |
| G0-over-θ, mixed | Bronstein 1990 | none in genus 0 | partly | 18 entries | after stage 2 (v3) |

**Recommendation.** G0-Q first. It is cheap, it turns most of the algebraic exclusions into
answered entries, and it forces the **statements** for algebraic steps:
- the tower type with an algebraic step;
- realizations of algebraic steps;
- the new refusal answer.

It does this without any of the function-field theory. Be clear that it is a change of variable,
**not** an implementation of Trager. The first target that exercises the actual algebraic
algorithm is stage 2a (residue-free hyperelliptic integrands), which needs places and residues on
a curve, none of which Mathlib has.

## 3. Dependencies

**Number-field constants (the lead's decision 6 in `tower-construction-scope.md`).**
- **Not a prerequisite for G0-Q.** It needs only ℚ-parametrizations. v1's root sums already
  express algebraic residues.
- **Prerequisite for:**
  - G0-bottom without a ℚ-point (a quadratic constant field);
  - Trager's log part whenever residues are irrational. The ℚ-basis of the residues and the
    divisor construction need **explicit arithmetic in the splitting field** (Trager pp.58–59).
    Root sums do not suffice, because the divisors are built per basis element;
  - torsion over that field (reduction modulo prime ideals of `K′`).
- A stage-2 target restricted to **ℚ-rational residues** avoids it.
- Two different things should be distinguished: number fields as the **constants of the tower**
  (`Lvl 0 = K(x)`), and number-field **arithmetic for residues**. The first is the lead's
  planned item. The second is a library (a computable `ℚ[z]/(m)` with inverses by extended gcd,
  as in ADR 0005's option (a)).

**Structure theorems with algebraic steps.**
- **G0-Q needs none.** The transported tower is an exp/log tower over `ℚ(t)`, exactly v1's base
  `ℚ(x)` renamed, so `checkTower` and ADR 0006's descent apply unchanged.
- The algebraic step adds no constants: over an algebraically closed `C`, constants of an
  algebraic extension are algebraic over `C` (*standard; to be proved, small*).
- **Needed for G0-over-θ and the mixed case:** an exp/log step above an algebraic step, over
  `k(θ, y)`, needs a regularity test there. Bronstein 1990 defers it (p.171, Risch 1979).
  `rosenlicht-1976-read.md` §3 and `v2-structure-theorems.md` §1: the descent does not carry over
  (averaging loses the given `v`), so compare the general route before committing.

**Tower construction (ADR 0008, parked).**
- Its `algebraic` report (`exp(a)ᴺ = z`, at a cited subterm) is the natural input format: a
  radical step `yᴺ = z`.
- **Soft dependency.** G0-Q can take explicit towers with an algebraic step, as v1 takes SymPy
  towers. Corpus coverage then needs `scripts/make_expcorpus.py` to emit radical steps; that is a
  script change, not the builder.
- The `x`-free substitution is the same kind of untrusted rewrite as ADR 0008's ordering pass,
  but it changes the field, so its lemma must be proved.

## 4. Lean infrastructure (Mathlib v4.35.0, `#check`ed 2026-11-08)

Commands and outputs: Appendix. All names below exist unless marked absent. The absent ones
were each confirmed with `#check` (unknown identifier) and a grep of `Mathlib/`.

| area | present (`#check`ed) | absent |
|---|---|---|
| function fields | `FunctionField`, `FunctionField.ringOfIntegers`, `RatFunc.inftyValuation`, `FunctionField.classNumber` (finite fields; finite places only) | `FunctionField.genus`, `FunctionField.Place`; places over a **non-constant**, differential base |
| rational function fields | **`RatFunc.finrank_eq_max_natDegree`** (`[K(X) : K(f)] = max deg`), **`RatFunc.Luroth.algEquiv`** (Lüroth), `RatFunc.transcendental_of_ne_C` | — |
| Dedekind, valuations | `IsDedekindDomain.HeightOneSpectrum`, `.valuation`, `ClassGroup`, `ClassGroup.fintypeOfAdmissibleOfFinite`, `FractionalIdeal`, `FractionalIdeal.count`, `IsIntegralClosure`, `IsIntegralClosure.isDedekindDomain`, `integralClosure`, `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `ValuationSubring`, `ValuationRing`, `IsDiscreteValuationRing`, `Valuation` | divisors including infinite places; residues of differentials; the residue theorem |
| series | `LaurentSeries`, `LaurentSeries.derivative` (*correction, 2026-11-09, from `v2-stage2-scope.md` §0.3*), `HahnSeries`, `PowerSeries` | `PuiseuxSeries`, Newton polygons (grep: no hits for "Puiseux", "NewtonPolygon") |
| discriminants, resultants | `Algebra.discr`, `Algebra.trace`, `Algebra.norm`, `Polynomial.resultant`, `Polynomial.discr` | integral-basis algorithms (computable) |
| radicals | `X_pow_sub_C_irreducible_of_prime`, `X_pow_sub_C_irreducible_iff_of_odd`, `AdjoinRoot`, `IsAdjoinRoot`, `Field.exists_primitive_element`, `AlgebraicClosure`, `IsAlgClosed` | Capelli for even `n` in general (only the odd and prime-power-not-2 cases found: `KummerExtension.lean` ll.117–156) |
| number fields | `NumberField`, `NumberField.RingOfIntegers`, `NumberField.classNumber`, `NumberField.InfinitePlace` | computable number-field arithmetic |
| elliptic curves | `WeierstrassCurve`, `.IsElliptic`, `WeierstrassCurve.Affine.Point` with `AddCommGroup` (needs `DecidableEq`), **`WeierstrassCurve.Affine.Point.toClass`** (injective, `toClass_injective`, into `ClassGroup W.CoordinateRing`), `WeierstrassCurve.HasGoodReduction`, `WeierstrassCurve.reduction` (of the curve), division polynomials `WeierstrassCurve.ψ`, `.Φ` | reduction of **points**; injectivity on torsion; the formal group of `E` (Mathlib has a basic `FormalGroup`, `Mathlib/RingTheory/FormalGroup/Basic.lean`, 345 lines: the structure, `𝔾ₐ`, `𝔾ₘ`, `map`, `Point` as a monoid; no inverse series, no torsion results (*correction, 2026-11-09, from `v2-stage2-scope.md` §0.3*)); Nagell–Lutz (`WeierstrassCurve.nagell_lutz` unknown; grep "Nagell": no hits); Hasse–Weil |
| curves in general | — | genus, Riemann–Roch (`riemannRoch` unknown; grep: no hits), Jacobians (`AlgebraicGeometry.Jacobian` unknown; "Jacobian" occurs only in measure theory and étale algebra) |
| torsion, finite fields | `addOrderOf`, `IsOfFinAddOrder`, `AddMonoid.IsTorsion`, `GaloisField`, `GaloisField.card` | — |
| differential algebra | `Differential`, `Differential.logDeriv`, `IsLiouville`, `isLiouville_of_finiteDimensional`, `Differential.uniqueDifferentialAlgebraFiniteDimensional`, `KaehlerDifferential` | derivation scaling and differential isomorphisms as API (project-side; S1 below) |

**Computability.** Mathlib's objects are specifications (`RatFunc`, `Polynomial`, `ClassGroup`
are noncomputable or unusable for evaluation). The project computes with its own `RatFn`/`Lvl`
and CompPoly and transfers to Mathlib (README). G0-Q needs:
- composition `RatFn ∘ RatFn` at level 0;
- arithmetic modulo `yⁿ − a` over `ℚ(x)` (polynomials in `y` with `RatFn` coefficients; the
  checker only multiplies and compares, in the spirit of ADR 0003 §6).

**What carries over from v1.** All of it, for G0-Q: `risch` runs unchanged on the transported
input. For stage 2:
- `FastResultant` (Trager's `R(Z)` is a double resultant);
- rational Hermite (as the model for the curve version);
- `Risch.residue_criterion` (the monomial analogue of Bronstein's Prop 2.9);
- ConstantSystem;
- `Risch.liouville`, which already allows algebraic steps (`IsElementaryOver`'s first disjunct,
  `Risch/DifferentialAlgebra/Elementary.lean`).

## 5. Certificates

**Positive answers (`integral`).** Always a checked identity `f = v₀′ + Σ cᵢ·vᵢ′/vᵢ`. For curves
this is arithmetic in `K′(x)[y]/(F)`:
- `K′ = ℚ[z]/(m)` presented by a polynomial;
- the identity is checked modulo `m` and `F`, with invertibility witnesses for the `vᵢ`;
- soundness needs no irreducibility of `m`: the identity holds at every root (*our reading*).

**No theory is needed for soundness**: no divisors, no torsion. An untrusted solver (Trager's
algorithm, FriCAS, Kauers' heuristic, Miller's Gröbner method) suffices for `yes`. This is the
`RischResult.integral` pattern.

**Negative answers.** Each needs a proved theorem; certificates make the instance check cheap
but cannot replace the theorem.

| negative answer | certificate (witnesses) | theorem it rests on | formalization size (*guess*) |
|---|---|---|---|
| G0-Q: v1's `notElementary` after transport | the parametrization | the transfer lemma (§6), plus v1 | small |
| residue-free, nonzero holomorphic remainder (stage 2a) | the Hermite data (witnessed and checkable); the remainder `≠ 0`; `R(Z) = c·Zᵐ` | Trager Thm 1, p.50: Liouville on the curve, `ν_p(du) = ν_p(u) − 1`, residues of exact and logarithmic differentials | large: places and residues |
| "no `vᵢ` with the required divisor" for one `jD` | a normal basis of the ideal of `jD` with no element regular at `∞` | Trager p.65 (ideal/divisor correspondence, normality) | medium–large |
| non-torsion, elliptic over ℚ (stage 2b) | `k` with `kP` non-integral (LUTZ_NAGELL, Davenport pp.97–99) | Nagell–Lutz | medium (*guess* 1,500–4,000 lines) |
| non-torsion, general | two good primes `p, q`; good-reduction witnesses; the orders (or multiples) of the reductions; non-principality of the candidate multiples | injectivity of reduction on prime-to-p torsion (Serre–Tate, cited only) | **research-scale formalization** |
| mixed case: `R(Z)` has non-constant coefficients | `R(Z)` | Bronstein Prop 2.9 | large: places over a differential base |

**Riemann–Roch bounds.**
- ~~Coates/Hess-style principality computes `L(D)` and would need Riemann–Roch (not in Mathlib)
  to certify `dim L(D) = 0`.~~ (*correction, 2026-11-09, from `v2-stage2-scope.md` §0.3*): Hess 2002's Theorem 5.1 (p.431) gives a basis of `L(D)` from
  a reduced basis of two ideals, with a constructive proof by lattice reduction and no
  Riemann–Roch (which Hess derives from it, §9); so a reduced basis with every `dᵢ < 0` certifies
  `L(D) = 0`, like Trager's test. Trager's ideal method (Ch. 6) also avoids Riemann–Roch: the "not principal"
  witness is a normal basis, checked by matrices over `K[x]` and a determinant at `∞`.
- The Weil bound `(√q + 1)^{2g}` (Bronstein p.129) is not needed in a certificate. A multiple of
  the order of a reduction is witnessed by a principal generator over `𝔽_q`, and only
  divisibility is used.

**Where untrusted plus checker works, and where the algorithm must be verified.**
- Untrusted plus checker:
  - parametrizations (G0-Q);
  - antiderivatives;
  - integral bases for radicals (formula; for general curves a certificate of maximality needs
    Trager's Thm 1 as a checked theorem);
  - Hermite data;
  - torsion orders (positive);
  - principal generators.
- Must be verified as a theorem: every negative answer's step from "this computation came out
  so" to "not elementary". These are the Hermite theorem, the residue resultant's meaning,
  principality and non-torsion.

## 6. A design for the first target (G0-Q)

Style of ADRs 0006/0007: definitions and statements first, for sign-off; nothing below is
proposed text yet. Name: **ADR 0009** if numbered next (0008 is the parked tower-construction
ADR).

### 6.1 Definitions (sketches; each needs sign-off, CLAUDE.md "Definitions need human sign-off")

- **D1 `RadStep`:** `n : ℕ` with `2 ≤ n`, `a : Lvl 0`, `a ≠ 0`. A tower `ATower` is a
  `RadStep` followed by a v1 `Tower` over `ℚ(x)(y)`, whose arguments are in the ring generated
  by `x, y` and the earlier steps.
  - Representation: arguments as polynomials in `y` of degree `< n` over the v1 levels.
  - Alternative: allow the radical only at level 0 and **store the transported tower**, so the
    statement speaks about `ℚ(t)` directly. This is simpler but less honest about the input.
- **D2 realization of an `ATower`:** a v1 realization (ADR 0005), plus `y ∈ L` with
  `yⁿ = a(x)`.
  - No irreducibility hypothesis: the certificate proves it (S2).
  - Over an algebraically closed `C`, all `n` choices of root give isomorphic realizations.
- **D3 `ParamCert`** (witnesses only, rule 9c): `X Y : RatFn ℚ` (in `t`) and `T` (a polynomial
  in `y` over `ℚ(x)`). **Checks** (no problem data supplied: `n, a` come from the input):
  - (i) `Y ⁿ = a ∘ X` in `ℚ(t)`;
  - (ii) `T(X, Y) = t`;
  - (iii) `X ∘ T ≡ x` and `Y ∘ T ≡ y` modulo `yⁿ − a`, with denominators' non-vanishing
    witnessed;
  - (iv) `max(deg num X, deg den X) = n`.
- **D4 the answer type:** `RischResult` plus `unsupportedAlgebraic (reason)`. Reasons: not
  genus 0, no ℚ-point found, not at the bottom. This is a **refusal, not a mathematical claim**:
  the producer found no certificate.

### 6.2 Headline statements (sketches)

- **G1 (`paramCert_sound`).** If `checkParam n a c = true`, then in every realization the element
  `t := T(x, y)` satisfies `C(x, y) = C(t)`, `x = X(t)`, `y = Y(t)`, and `yⁿ − a` is
  irreducible over `C(x)`.
  - Uses `RatFunc.finrank_eq_max_natDegree` with (iv): `[C(t) : C(X(t))] = n`, and `Y(t)`
    generates.
- **G2 (`hasElementaryIntegral_scale_iff`, generic).** For a differential field `F`, a unit
  `w ∈ F`, and `F_w` (the same field with `w·D`): `HasElementaryIntegral F f ↔
  HasElementaryIntegral F_w (w·f)`. Plus invariance under differential isomorphisms.
  - Generic differential algebra. It touches `Differential` instances on type synonyms, so it
    needs care with the global-instance rule.
- **G3 (`rischAlg_sound`, `rischAlg_correct_logTower`).** `rischAlg T f` either refuses, or its
  answer holds in every realization of `T`, exactly as `risch_sound`. On log towers it never
  answers `unknown`. `unknown` carries cited questions about the **transported** tower, computed
  from `f` and the certificate (rule 9c: the certificate is a witness, the transported
  sub-problems are computed).
- **G4 (`rischAlg_ne_internal`):** totality, as `risch_ne_internal`.
- **G5 (optional, completeness of the producer).** For `n = 2` with a squarefree part of
  degree ≤ 1, and for degree 2 with a square leading coefficient, `rischAlg` never refuses.
  This makes the refusal partly honest. Full Legendre-based completeness is research-light but
  not needed.
- **Examples** (`Examples/`, per-instance theorems through the algorithm):
  - `∫ √(x²+1)` integral;
  - `∫ eˣ/√x` not elementary (it transports to `∫ 2e^{t²} dt`, the Gaussian);
  - `∫ x^{1/3}·log x` integral;
  - `∫ dx/√(x³+1)` refused (genus 1).

### 6.3 Sanity tests and degenerate settings (preview of the pre-sign-off checklist)

- **Non-vacuity:**
  - `y² = x`: `X = t²`, `Y = t`, `T = y`;
  - `y² = x² + 1`: `X = (t² − 1)/(2t)`, `Y = (t² + 1)/(2t)`, `T = x + y`;
  - `y³ = x`;
  - `y³ = x/(x − 1)` (branch points 0 and 1, unramified at `∞`; genus 0);
  - a realization exists for each.
- **Rule 9b forgeries:**
  - `X` constant (degree 0);
  - `X = t⁴` with `Y = t²` for `y² = x` (degree 4 ≠ 2; then (ii) cannot hold);
  - `Y` with `Yⁿ = a∘X` but `T(X, Y) ≠ t`;
  - (iii) failing only modulo `yⁿ − a` (a true polynomial identity off the curve);
  - zero denominators in `T`;
  - trailing zeros in `RatFn`s;
  - `a` a perfect power (`y² = x²`: geometrically reducible; must be refused or rejected).
- **Degenerate:**
  - `n = 1`; `a` constant (`y² = 2`: a constant step, a number field; refuse);
  - `a = 0`;
  - characteristic `p` (statements are characteristic 0; record why);
  - the zero derivation (not applicable: `x′ = 1` is built in).
- **Path test:** `∫ exp(√(3x+5))` (R-exp-345) through every stage, with the computed
  certificate, not a stand-in.

### 6.4 Staged plan, timeboxes, stop triggers

| stage | content | lines | focused weeks | uncertainty |
|---|---|---|---|---|
| **S0** | ADR: D1–D4, G1–G5 as compiling sketches; checklist (rule 9c table, degenerate rows as `#guard`s, failure-site table); **sign-off** | 300–700 | 1–2 | low |
| **S1** | G2: scaling by a unit and differential isomorphisms preserve `HasElementaryIntegral` (via `liouville` and its converse) | 300–900 | 1–3 | **medium** (instances on type synonyms) |
| **S2** | `RadStep`, realizations, `ParamCert`, `checkParam`, G1 (irreducibility through `finrank_eq_max_natDegree`); forgeries | 500–1,500 | 2–4 | medium |
| **S3** | producer: `n = 2` (linear; conic with a point found by search or at `∞`), `n ≥ 3` with rational branch points; Lean-executable | 300–800 | 1–3 | low–medium |
| **S4** | transport of the tower and integrand (level-0 substitution as a ring map on `Lvl k`, intertwining derivations up to `X′`); G3–G4; examples | 600–2,000 | 2–5 | **medium–high** (representation of arguments with `y`) |
| *S5 (optional)* | the `x`-free substitution lemma and its producer; corpus: `make_expcorpus.py` emits radical steps; run the ≈ 49 entries | 300–900 | 1–3 | medium |

- **Subtotal S0–S4: 2,000–5,900 lines, 7–17 focused weeks; with S5, 2,300–6,800 lines.**
- **Calibration:**
  - P10 was estimated at about 1,200 lines and grew to 7,200–12,250 (ADR 0006 "Calibration").
  - `feasibility.md` §5 put v0+v1 at 20k–50k lines and 1.5–2.5 years. `Risch/` is 58,471 lines
    today (`wc -l`), after ten calendar days of commits (2026-10-29 to 2026-11-08). So line
    counts run high and calendar time runs far short.
  - Widen the lines (×2–3 is consistent with ADR 0006's own revisions). Calendar guess for
    S0–S4: 1–3 weeks.
- **Stop triggers:**
  - **T0.** No Lean code before S0's sign-off.
  - **T1 (S1 timebox, 3 days).** If the scaling lemma needs re-proving tower machinery (more
    than 600 lines), or the `Differential`-instance handling forces a change to
    `Risch/DifferentialAlgebra/` (sign-off area), stop and report options.
  - **T2 (S4).** If transporting arguments needs a new `Lvl` representation with `y`, or touches
    P11b's provenance bodies, stop. The fallback is the "store the transported tower" variant of
    D1.
  - **T3 (rule 14).** Corpus entries move from excluded to answered. That is not a flip, but
    record each. Stop on any `integral` ↔ `notElementary` difference against an expected
    answer.
  - **T4 (scope).** Anything needing places, divisors, number-field constants or algebraic
    steps above transcendental ones stops and comes back.

### 6.5 What is formalization and what is research

- **Formalization (known mathematics, proofs in hand):**
  - G0-Q;
  - Trager's integral bases for radicals;
  - Hermite reduction on curves, the residue resultant and principality (Trager Ch. 4–6, with
    function-field foundations from Stichtenoth/Chevalley);
  - Nagell–Lutz.

  Stage 2a/2b (hyperelliptic, residue-free; genus 1 with rational residues) is formalization,
  but large: **guess 15,000–40,000 lines**, mostly places, residues and divisors, which Mathlib
  lacks.
- **Formalization of cited deep theorems (research-scale effort, known mathematics):**
  - injectivity of good reduction on prime-to-p torsion (Serre–Tate; formal groups for elliptic
    curves);
  - that Trager's good-reduction test implies good reduction of the Jacobian (asserted, p.68).
- **Research (open or unproved in the sources):**
  - the mixed case's `μ` (Bronstein Def. 3.2) and its three open items (pp.171–172);
  - structure theorems over algebraic function fields;
  - torsion with transcendental parameters (Davenport 2016's retraction; Masser–Zannier);
  - completeness of the G0 producer over ℚ (Legendre's theorem as an algorithm is classical but
    a proof would be new to the project).

## 7. Questions for the lead

1. **First target.** G0-Q (a certified change of variable to v1) as v2's first stage, with
   stage 2a (residue-free hyperelliptic integrands, the first real Trager step) as the second?
   Or go straight to 2a because G0-Q does not exercise the algebraic algorithm?
2. **Representation (D1).** Algebraic step in the tower type, or store the transported tower?
3. **Refusals.** Is `unsupportedAlgebraic` acceptable as an answer with no mathematical claim,
   with only G5's partial completeness?
4. **The `x`-free substitution (S5).** In scope for the first ADR? It roughly doubles coverage.
5. **Number fields.** Keep "number-field constants" (tower constants) separate from
   "number-field arithmetic for residues" (a library for stage 2)?
6. **Sources.** Obtain Silverman (AEC), Serre–Tate 1968 and Stichtenoth before stage 2. Bronstein
   1991 and Davenport 1986 only before stage 3.

---

### Decisions (lead, 2026-11-08)

1. **First target: G0-Q.** Stage 2 gets its own scoping later.
2. **Representation:** store the transformed tower, with a checked parametrization certificate.
   Prove that the original integrand has an elementary integral iff the transformed one does.
   Algebraic tower steps are a stage-2 question.
3. **Refusals** are acceptable if clearly distinct from `unknown` and documented, like
   `invalidTower`.
4. **The substitution lemma** is out of the first ADR unless it adds substantially. The counts
   with and without it are in §2.4 (24 → 49 after the R-log-369 correction; recorded at the
   decision as 25 → 50); ADR 0009 records them and leaves the lemma as a
   separable option.
5. **Number-field constants stay separate from residue arithmetic.**
6. **Stage 2's candidate first item: the good-reduction theorem**, the one step of the purely
   algebraic algorithm that every source cites without proof (§1.1 item 5, §1.4, §5): reduction
   modulo a prime of good reduction is injective on torsion of order prime to `p` (Trager p.67;
   Davenport p.108; Bronstein 1990 Props 1.16–1.17, from Serre–Tate 1968), together with
   Trager's claim that his test (p.68) detects good reduction. For elliptic curves the textbook
   route is via formal groups (Silverman, *unverified* chapter numbers, §0.2). Mathlib has
   `WeierstrassCurve.HasGoodReduction` but no reduction of points (§4).
7. The triage scripts are committed with this note (`v2-scope-triage.py`), as the
   tower-construction prototype was.

## 8. Future items (recorded, not scheduled)

### 8.1 Special functions in answers (lead, 2026-11-10)

Recorded as the lead wrote it (citations from memory; checked against the papers below):

> Special functions in answers, reading 1: abelian (elliptic/hyperelliptic) integrals on the
> integrand's own curve, using stages 2a/2b's decomposition, certified by differentiation, with
> Legendre-form presentation untrusted. Reading 2 (abelian integrals as tower steps) depends on
> the mixed case and a structure theory for abelian integrals (Abel, Ax): v3 research. Also
> erf/Ei/li (Cherry; Singer–Saunders–Caviness 1985; Raab 2013).

**Citations, checked against the papers' first pages (2026-11-10; files in `sources/SOURCES.md`):**
- **Ax** is three papers. Only their first pages were read for this note; which of their results
  the item needs is not yet checked:
  - "On Schanuel's conjectures", *Ann. of Math.* (2) 93 (1971) 252–268 (`ax1971.pdf`);
  - "Some topics in differential algebraic geometry I: Analytic subgroups of algebraic groups",
    *Amer. J. Math.* 94 (1972) 1195–1204 (`ax-i-1972.pdf`);
  - "… II: On the zeros of theta functions", *Amer. J. Math.* 94 (1972) 1205–1213
    (`ax-ii-1972.pdf`).
- **Cherry** is two papers, one per function, not one:
  - erf: "Integration in finite terms with special functions: the error function",
    *J. Symbolic Computation* 1 (1985) 283–302 (`cherry1985.pdf`);
  - li: "… the logarithmic integral", *SIAM J. Comput.* 15 (1986) 1–21 (`cherry1986.pdf`).
- **Singer–Saunders–Caviness 1985:** the year is right. "An extension of Liouville's theorem on
  integration in finite terms", *SIAM J. Comput.* 14 (1985) 966–990
  (`singer-saunders-caviness-1985.pdf`).
- **Ei is not covered directly.** Neither paper's class contains the exponential integral; both
  reach it through `Ei(u) = li(eᵘ)`:
  - Singer–Saunders–Caviness exclude Ei (and the dilogarithm) from their special functions: the
    abstract, p.966, says "but not the dilogorithm [sic] or exponential integral". On p.968 they
    add: "Of course, Ei(u) = li(eᵘ), so the exponential integral is implicitly covered by our
    analysis."
  - Cherry 1986 applies its Theorem 5.4 to Ei through the same identity (p.18).
- **Abel:** no source in the repo yet; still unverified.

Where each reading stands today, for whoever scopes it:

- **Reading 1 (answers on the integrand's own curve).** Today stage 2a's `notElementary` answers
  (ADR 0011; 410 of Rubi's entries, `corpus/HYP_RESULTS.md`) say only that no elementary integral
  exists. Reading 1 would return the integral as an elementary part plus a combination of abelian
  integrals on the same curve `y² = P`.
  - **What exists:** the decomposition stages 2a and 2b compute. Stage 2a gives the Hermite part
    `h` and the residue-free remainder (ADR 0011). Stage 2b-1 gives the log part (ADR 0013).
  - **Certification:** by differentiation. That would be the same kind of identity check as
    stage 2a's `integral` answers, with a new answer type for the abelian terms.
  - **Untrusted:** the presentation in Legendre form (`EllipticF`, `EllipticE`, `EllipticPi`)
    or another normal form, so Lean checks only the identity, not the reduction to a normal form.
- **Genus ≥ 2: the reference** (lead, 2026-11-11). Mumford, *Tata Lectures on Theta* I–III
  (`mumford-theta-i.pdf`, `-ii`, `-iii`; `sources/SOURCES.md`). In reading 1's answers on a curve
  of genus ≥ 2:
  - the **abelian integrals are the certified primitives**, checked by differentiation as above;
  - **theta-function and Kleinian σ-function forms are a presentation layer**: untrusted, like
    the Legendre form in genus 1, so Lean checks only the identity.

  Only the volumes' title, copyright and contents pages have been read so far. Volume II's
  Chapter IIIa, an elementary construction of hyperelliptic Jacobians, is the part closest to
  stage 2a's curves `y² = P`.
- **Reading 2 (abelian integrals as tower steps).** An abelian integral would be a new kind of
  tower step, next to `log` and `exp`. It depends on two things: the mixed algebraic–
  transcendental case (Bronstein 1990, §1.2 above; beyond ADR 0010's one first step, not
  started), and a structure theory for
  abelian integrals, analogous to ADR 0006's structure theorems for exp/log (Abel, unverified;
  Ax 1971, 1972 I–II, above). This is v3 research (§2.5's table).
- **erf, Ei, li.** These are special functions outside the algebraic track.
  - **Sources:** Cherry 1985 (erf) and 1986 (li); Singer–Saunders–Caviness 1985; Raab 2013
    (`raab2013.pdf`, in `sources/`; not re-read for this note).
  - **Ei** comes only through `li`, as above.

**The intended final output: three tiers** (lead, 2026-11-10). For an integrand in the supported
classes, the answer is one of:
1. **An elementary antiderivative, proved.** This is today's `integral`.
2. **`notElementary`, proved, plus a special-function antiderivative certified by
   differentiation.** The special-function form (reading 1's abelian integrals on the curve, or
   erf, Ei, li) is checked as an identity: its derivative is the integrand. How it was found stays
   untrusted.
3. **`notElementary`, proved, with "no form in the supported special-function classes found".**
   This is a report, not a proof that none exists. Proving that no such form exists would need a
   Singer–Saunders–Caviness-type theorem for that class: a Liouville theorem extended to the
   class, as their 1985 paper does for erf, li and the Fresnel integrals (with Ei through `li`,
   above).

Tiers 2 and 3 both keep tier 1's `notElementary` proof. They differ only in what is added to
it: a certified special-function form, or a report that none was found.

**Tier 1's alternative presentations** (lead, 2026-11-11). A tier-1 answer may also carry
alternative presentations, each certified by differentiation like tier 2's forms:
- **A special-function form**, when it is markedly more compact or is uniform in a parameter.
  For example, ∫ x¹⁰⁰e⁻ˣ dx = −Γ(101, x) instead of the elementary answer's 101-term sum, and
  ∫ xⁿeˣ dx in one form for all n.
- **A real-arctangent form** for answers with complex logarithms (Rioboo's algorithm; Bronstein,
  *Symbolic Integration I*, §2.8 "Rioboo's Algorithm for Real Rational Functions", pp. 59–70,
  checked against the local PDF; Bronstein cites Rioboo's 1991 Paris 6 thesis, ref. [72], which
  is not in `sources/` or `~/sources-local/`).

The elementary antiderivative and its proof stay primary; an alternative presentation adds to
them and never replaces them. "Nicer" needs a measure (size, uniformity in a parameter), to be
decided when the work starts.

## Appendix: commands run (2026-11-08)

- `git fetch origin`; the worktree was already at `origin/main` (`ba1996f`), nothing committed.
- Symlinked `.lake/packages` from `/home/claude/risch` (CLAUDE.md rule 13); not committed.
- `pdftoppm -r 200 -gray` and `tesseract` on `sources/trager1984-thesis.pdf` (no text layer) →
  `~/scratch/v2scope/trager1984-thesis.txt`. `pdftotext -layout` on the other PDFs.
- `lake env lean ~/scratch/v2scope/lean/Checks.lean`: **0 errors**. Every name in §4's "present"
  column, including `RatFunc.finrank_eq_max_natDegree`, `RatFunc.Luroth.algEquiv`,
  `WeierstrassCurve.Affine.Point.toClass(_injective)`, `WeierstrassCurve.HasGoodReduction`,
  `FunctionField.classNumber`, and `AddCommGroup W.Point` under `[DecidableEq F]` (the instance
  query fails without it).
- `lake env lean ~/scratch/v2scope/lean/Absent.lean`: unknown, as expected, for
  `FunctionField.genus`, `Polynomial.puiseux`, `PuiseuxSeries`,
  `WeierstrassCurve.Affine.Point.reduction`, `WeierstrassCurve.nagell_lutz`,
  `Polynomial.newtonPolygon`, `FunctionField.Place`, `AlgebraicGeometry.Jacobian`, `riemannRoch`.
- `grep -rli` over `Mathlib/` for Puiseux, NewtonPolygon, Riemann–Roch, genus, Nagell,
  Hasse–Weil: no hits. "good reduction" only in `EllipticCurve/Reduction.lean` and
  `LFunction.lean`.
- `~/venvs/risch/bin/python -I notes/research/v2-scope-triage.py corpus/explog_excluded.json`
  (§2.4 numbers; the two scratch scripts it merges gave the same counts).
- `find Risch -name '*.lean' | xargs wc -l`: 58,471 lines; `git log --format=%ad --date=short`
  for the date range.
