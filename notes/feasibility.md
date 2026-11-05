# Feasibility memo: what exactly are we proposing?

**Status:** working note, 2026-10-29
**Audience:** project lead / collaborators
**One-line summary:** the project is worthwhile, but the sentence "a decision
procedure for *any* elementary function" is stronger than what is known to
exist. The defensible, still-groundbreaking target is a verified Risch
procedure for the transcendental elementary case, with explicit,
machine-checked certificates of non-elementarity — and a clearly separated
research track for the algebraic case.

---

## 1. The claim, made precise

Informally: given an elementary function `f`, either produce an elementary
`F` with `F' = f`, or prove that no such `F` exists.

To make this a theorem we need:

1. a definition of "elementary function";
2. a definition of "elementary antiderivative";
3. a computable input representation;
4. a statement of what the algorithm returns when it cannot decide.

The standard formalization is differential-algebraic. A differential field
`(K, D)` has a derivation `D : K → K` satisfying `D(fg) = D(f)g + fD(g)` and
`D(f+g) = D(f)+D(g)`. An **elementary extension** of `K` is a tower

```
K = K₀ ⊂ K₁ ⊂ ... ⊂ Kₙ
```

where each `K_{i+1} = K_i(t_i)` and `t_i` is one of:

- algebraic over `K_i`;
- a logarithm: `D(t_i) = D(a_i)/a_i` for some `a_i ∈ K_i`;
- an exponential: `D(t_i) = D(a_i) · t_i` for some `a_i ∈ K_i`.

`f ∈ K` **has an elementary integral** if there is an elementary extension
`L/K` and `F ∈ L` with `D(F) = f`.

Liouville's theorem then says: if `f ∈ K` has an elementary integral, then
there are `v ∈ K`, constants `c_1,...,c_m`, and `u_1,...,u_m ∈ K` such that

```
f = D(v) + Σ_i c_i · D(u_i)/u_i .
```

This is the theorem the Risch algorithm makes effective. The algorithm
searches for `v`, `c_i`, `u_i` in a controlled tower, and the search is
finite because degree/residue bounds are known.

**The key point for formalization:** Liouville's theorem reduces a statement
quantified over *all* elementary extensions to a statement about the specific
field `K` containing `f`. That is what makes a machine-checked
non-elementarity proof possible.

---

## 2. Three independent difficulties

### 2.1 The constant problem (a genuine undecidability obstruction)

The Risch algorithm needs to decide whether certain field elements are zero.
In a monomial tower this reduces to zero-testing in the constant field `C =
ker D`. For `C = ℚ` or a number field, zero-testing is decidable. For a field
containing `π`, `e`, or `exp(exp(1))`, it is not known in general.

Richardson (1968) proved that the identity problem for a natural class of
elementary expressions is undecidable. Consequently:

> There is no total algorithm that, for every elementary expression,
> correctly decides "identically zero" — and hence no total algorithm that
> decides elementary integrability in the unrestricted sense.

This is not a defect of Risch's algorithm; it is a limit on the problem
statement. The honest theorem is conditional:

> For a differential field `K` with a decidable zero test on constants, the
> Risch procedure terminates on every `f ∈ K` with either an elementary
> antiderivative or a proof that none exists.

For `K = ℚ(x)` or `K = ℚ(i)(x)`, this is a real decision procedure. For
fields with transcendental constants, one must either restrict the constant
field, assume Schanuel, or allow a verified "unknown" answer.

**Consequence for the project:** we should not promise "any elementary
function" full stop. We should promise a verified procedure for a precisely
defined class, with a documented frontier. That is still a major result.

### 2.2 The algebraic case (a research gap, not just an engineering gap)

Risch's 1970 announcement covers algebraic extensions. The procedure reduces
the integration problem to:

- computing with algebraic function fields (divisors, Jacobians);
- bounding torsion in the Jacobian of a curve;
- deciding principality of divisors.

These are deep algebraic-geometry problems. Risch's announcement is not a
turnkey algorithm. Davenport (1981), Trager (1984), and Bronstein (1990)
made large parts effective, but:

- **Bronstein (1990) is conditional** (read 2026-11-05;
  `notes/research/algebraic-case-bronstein-1990.md`). It claims a decision
  procedure for algebraic extensions of `k(θ)`, `θ` a liouvillian monomial
  (Theorems 1–2, p.120). That claim is relative to:
  - an external test that each `θ` is a monomial (p.171);
  - an explicit transcendence basis of the constants (p.171);
  - torsion and principality algorithms cited from Serre–Tate, Trager and
    Davenport (pp.129–130);
  - Puiseux expansions over `k̄` (p.171).

  One step is claimed without proof: `μ(u)`, the parametric logarithmic
  derivative question at special places (Def. 3.2, p.160). Bronstein's 2005
  book treats that question only heuristically (§7.3). The paper lists three
  open obstacles to a fully "rational" algorithm (pp.171–172).
- *Correction:* the bibliography (`bibliography/`) called Bronstein (1990) "the decision
  procedure for the transcendental case". It is the mixed
  algebraic–transcendental case; for the transcendental algorithm it cites
  Risch (1969b) (p.120).

- Bronstein's planned second volume on algebraic functions was never
  completed;
- no computer algebra system implements the full mixed
  transcendental–algebraic case;
- FriCAS's own status page lists major unimplemented branches in the
  algebraic case;
- Bronstein himself said Axiom can hit "unimplemented branch" and cannot
  conclude.

So "the full Risch algorithm for arbitrary elementary functions" is not a
known-complete algorithm waiting to be typed into Lean. It is a research
program with open effectiveness questions. A verified implementation should
therefore be staged:

- **v1:** transcendental case (exp/log towers), complete and verified;
- **v2:** algebraic case for restricted classes (genus 0, simple radicals,
  single extensions), with explicit hypotheses;
- **v3:** the general algebraic case, as research.

### 2.3 Formalization cost (Mathlib now has more than expected)

As of Mathlib `v4.35.0` (October 2026), Mathlib has:

- `Derivation R A M`, with the Leibniz rule and standard constructions;
- `Differential R`: a derivation `R → R` over `ℤ`, with the `x′` notation,
  `DifferentialAlgebra`, and `Differential.ContainConstants`;
- `Differential.logDeriv`, with the product, power, and algebraic-extension
  lemmas;
- `IsLiouville F K`: the property that Liouville's theorem holds for a field
  extension, and a proof that **every finite-dimensional extension is
  Liouville** (`isLiouville_of_finiteDimensional`) — this covers the
  algebraic case of Liouville's theorem;
- differential structures on `AdjoinRoot p` and on finite-dimensional
  intermediate fields;
- polynomial arithmetic, resultants, gcd, squarefree factorization;
- field extensions, `IntermediateField`, `Algebraic`, `Transcendental`;
- linear algebra and basic algebraic geometry (in progress).

Mathlib does **not** have:

- the derivation on the rational function field `K(X)` (the localization step
  is missing, so this is a small library-building task);
- transcendental monomial extensions and elementary towers;
- the *transcendental* case of Liouville's theorem (the `IsLiouville`
  instances currently cover algebraic extensions only);
- Hermite reduction / Rothstein–Trager;
- the Risch differential equation solver;
- algebraic function fields, divisors, Jacobians, torsion bounds.

One definitional trap, found while bootstrapping: `Derivation K K K` is
degenerate. It is `K`-linear and the algebra map `K → K` is the identity, so
it kills every element and the only such derivation is zero. The correct
base ring is `ℤ` (or `ℚ` in characteristic zero), which is what Mathlib's
`Differential` uses. The project therefore builds on `Differential`, not on a
custom `HasDerivation` wrapper.

One consequence for the plan: the "Liouville in Lean" milestone is smaller
than originally estimated, because the algebraic case and the `IsLiouville`
frastructure are already in Mathlib. The transcendental tower and the
algorithm remain the hard parts.

The remaining milestones are genuine library-building, but the differential
algebra foundations and the algebraic Liouville case are already available.
This lowers the cost of v0 and shifts the work toward the transcendental
tower and the algorithm itself.

---

## 3. What "verified" should mean

There are three levels, and it is worth being explicit about which one a
given artifact claims:

**Level A — verified checker.** An untrusted program (Lean, Python, a CAS)
produces a certificate; a small Lean checker verifies it. The trusted base is
the checker plus Lean's kernel. This is the fastest route to useful results
and is the standard pattern in verified computer algebra.

**Level B — verified algorithm.** The algorithm itself is written in Lean and
proved correct; running it produces a proof term. Stronger, slower to build,
and the natural long-term goal for a reference implementation.

**Level C — verified algorithm + verified complexity/termination.** Adds
complexity bounds and a proof that the implementation terminates within
them. This is a research contribution in its own right.

**Recommendation:** build Level A first, with a certificate format designed so
that Level B can replace the producer later. Keep the checker small and
auditable. Use `#print axioms` in CI to ensure no `sorryAx`.

A certificate for a positive answer is easy: `F`, plus a proof that `F' = f`.
A certificate for a negative answer is a Risch derivation: a trace of the
degree/residue/RDE arguments that ends in a contradiction. Designing this
format is part of the mathematical work, not an afterthought.

---

## 4. Recommended scope

### v0 — "Liouville in Lean" (first paper / first release)

- Differential fields, constants, monomial extensions, elementary towers.
- Liouville's theorem, following Rosenlicht (1972) and Churchill (2006).
- Corollary: a clean criterion for non-elementarity in a monomial extension.
- Worked example: `∫ exp(-x²) dx` is not elementary, proved in Lean.
- No full Risch algorithm yet.

This is already novel and publishable. It forces the foundational definitions
to be right before the algorithm work begins.

### v1 — "Verified transcendental Risch"

- Base field: `ℚ(x)` or `ℚ(i)(x)` (decidable constants).
- Towers of exp/log monomials.
- Rational integration: Hermite reduction + Rothstein–Trager.
- Risch: polynomial part, residue criterion, Risch differential equation,
  limited integration.
- Output: `some F` with proof `F' = f`, or `none` with a proof of
  non-elementarity (relative to the tower).
- Test corpus: a few thousand integrals from Bronstein, SymPy, and Rubi;
  every positive answer checked by differentiation, every negative answer
  checked by the certificate.

### v2 — "Algebraic extensions, restricted"

- Simple radical extensions (`√p(x)`, `x^{1/n}`), genus 0 and elliptic
  cases where the divisor theory is effective.
- Trager resultant and the logarithmic part.
- Explicit hypotheses instead of a total algorithm.

### v3 — "General algebraic case" (research)

- Algebraic function fields, divisor class groups, torsion bounds.
- This is where the open problems live; plan for papers, not a sprint.

---

## 5. Effort estimate (rough, for planning only)

Assumes one strong Lean user plus AI assistance, or a small team of 2–3.

| Milestone | Calendar | Lean LOC (est.) | Risk |
|---|---|---|---|
| v0: differential algebra + Liouville | 3–6 months | 5k–15k | Medium: proofs are intricate but well documented |
| v1a: rational integration | 2–4 months | 3k–8k | Low–medium: algorithms are standard |
| v1b: transcendental Risch | 9–18 months | 10k–25k | High: RDE solver and termination proof |
| v1c: certificates + examples + paper | 2–4 months | 2k–5k | Medium |
| **v1 total** | **~1.5–2.5 years** | **20k–50k** | |
| v2: restricted algebraic | 6–18 months | 5k–15k | High |
| v3: general algebraic | open-ended | — | Research |

These are guesses, not commitments. The main uncertainty is not lines of code
but the cost of the first correct formal statement of each theorem. A wrong
definition discovered in month 9 can cost months.

---

## 6. De-risking and publication strategy

The project should produce papers/artifacts at each stage, not only at the
end:

1. **Paper 1:** *Liouville's theorem on integration in finite terms, formalized
   in Lean 4.* Target: ITP/CPP. Artifact: the `DifferentialAlgebra` library.
2. **Paper 2:** *Certified non-elementarity of the Gaussian integral and
   friends.* Target: CPP/ITP. Artifact: certificate checker + examples.
3. **Paper 3:** *A verified Risch algorithm for transcendental elementary
   functions.* Target: ISSAC/JSC/CPP. Artifact: executable + test corpus.
4. **Paper 4+:** algebraic extensions; complexity; integration with CAS.

Each paper is independently useful and independently verifiable. If the full
vision takes longer than expected, the earlier artifacts still stand.

---

## 7. How AI changes (and does not change) the project

AI is genuinely useful here for:

- reading and cross-linking the literature (this bibliography is an example);
- drafting Lean statements and proof skeletons;
- searching Mathlib (`loogle`, `exact?`, `apply?`) and repairing proofs;
- generating test integrals and counterexamples;
- translating paper proofs into structured proof plans;
- refactoring and maintaining a large formalization.

AI does **not** remove:

- the need to choose the right definitions;
- the constant problem and the algebraic-case research gaps;
- the need for a human to check that a formal statement says what we mean;
- the cost of a large, coherent library.

The working rule should be: **AI proposes, Lean disposes.** Every claim is
checked by the kernel; every theorem statement is reviewed by a human; every
"the algorithm is complete" claim is backed by a theorem with explicit
hypotheses.

---

## 8. Bottom line

- The project is worth doing, and a verified transcendental Risch algorithm
  would be a genuine first.
- "For any elementary function" is too strong as stated; the constant problem
  and the algebraic case are real obstructions.
- The right first target is Liouville's theorem plus certified
  non-elementarity, then rational integration, then transcendental Risch.
- A full formalization is a multi-year effort, not a weekend project. AI can
  compress the routine work substantially, but the mathematical bottlenecks
  remain human/research bottlenecks.
- The bibliography and source archive in this repo are the starting point;
  the next step is to pin the definitions and write the first Lean file.
