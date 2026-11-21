# Literature check: formally verified symbolic integration, 2026-11-06

> **Unreviewed research output.** Written by a separate read-only research session on
> 2026-11-06 (`~/scratch/lit-check/REPORT.md`, its canonical copy) and copied verbatim below the
> rule, on the lead's instruction. Its claims (what each cited work verifies, the absence of prior
> work, the assessment of the README) are the session's own and have not been independently
> reviewed. It was written against `origin/main` before ADR 0006 Part A: its §3.2 item 3 says that
> regularity is assumed, not checked. On `structure-descent` regularity is checked (`invalidTower`,
> H2 `rischV_invalidTower_iff`).

---

# Literature check: formally verified symbolic integration and the Risch algorithm

Session: research, read-only on the repo. Date: 2026-11-06.
Scratch directory: `~/scratch/lit-check/`. This file is the canonical copy.

## 0. Method and how far to trust it

- About 30 web searches (standard and extended) covering Lean, Coq/Rocq,
  Isabelle (AFP), HOL Light, HOL4, Mizar, ACL2 and PVS. I combined "Risch",
  "Liouville", "symbolic integration", "antiderivative", "Hermite reduction",
  "Rothstein–Trager", "subresultant", "differential field" and "certificate".
- Primary texts I read myself (marked **[read]** below): the Mathlib source of
  `Mathlib/FieldTheory/Differential/Liouville.lean`, plus a `#check` of its
  names on the repo's pinned Mathlib; the Kaliszyk–Wiedijk 2007 PDF (text
  extracted); the Lewis–Wu 2021 arXiv PDF (text extracted); the Xu–Li–Zhan
  2021 PDF in `sources/`; the Alkahest Lean-certificate page; the 2021–22
  Lean Zulip "antiderivative" thread; the Radboud project-proposal page.
- Items marked **[abstract/snippet]** were checked only through abstracts,
  catalogue pages or search snippets, not the full text. The bibliographic
  details are reliable; "what exactly was verified" is as stated by the
  authors' abstract.
- **Limits.** A null result from web searches is evidence, not proof. I did
  not browse the full AFP entry index (the topics page shows only counts),
  the Rocq opam index, or Lean's Reservoir package list entry by entry. I
  did not search Chinese- or Japanese-language venues, or theses that are
  not indexed. Paywalled venues (JAR, LNCS) were checked by abstract only.

## 1. Headline finding

**I found no formal verification, in any proof assistant, of the Risch
algorithm or of any decision procedure for elementary integration, not even
the rational-function case** (Hermite reduction plus Rothstein–Trager or
Lazard–Rioboo–Trager). I also found no formalization of the Risch structure
theorems (Rosenlicht, Risch 1979, Bronstein Ch. 9). Outside our repo, the
only formalized Liouville theorem is Mathlib's algebraic-extension core
(Weber 2024). Every prior "verified integration" result is one of two kinds:

1. checking a CAS-supplied antiderivative by differentiation (positive
   answers only, no non-elementarity), or
2. a verified table or rule set for specific integrals or definite integrals.

Neither kind decides anything.

Researchers in the field also describe the problem as open:

- a Radboud (Nijmegen) formal-proofs student-project list proposes "a version
  of [the Risch algorithm], or as a start just the underlying theory, in a
  proof assistant" **[read]**;
- in the Lean Zulip thread of 6 Jan 2022, Kevin Buzzard says Liouville's
  theorem "seemed in scope but nobody was working on it" and asks whether Coq
  has it; nobody gives an example **[read]**.

## 2. Results found, by category

### 2.1 Liouville's theorem / differential algebra

| Work | System | What exactly is verified | Citation / link |
|---|---|---|---|
| D. Weber, `Mathlib.FieldTheory.Differential.Liouville` (2024) **[read]** | Lean 4 / Mathlib | Defines `IsLiouville F K`, a descent property: if `a ∈ F` is `∑ cᵢ·logDeriv uᵢ + v′` with data in `K`, then it is such a sum with data in `F`. The main theorem is `isLiouville_of_finiteDimensional` (`[CharZero F] [FiniteDimensional F K] : IsLiouville F K`), proved via the Galois case by averaging. Also proves `IsLiouville.trans` and `IsLiouville.equiv`. Following Rosenlicht 1972. The classical statement about elementary towers is **not** in the file, nor are transcendental extensions. | https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/FieldTheory/Differential/Liouville.lean (names `#check`ed on the repo's pinned Mathlib, see §5) |
| Mathlib `Differential`, `Differential.logDeriv`, `DifferentialAlgebra` **[read, #check]** | Lean 4 | Basic differential rings and fields, and logarithmic derivative. | `Mathlib/RingTheory/Derivation/*`, `Mathlib/FieldTheory/Differential/Basic.lean` |
| Coq/Rocq, Isabelle, HOL Light, Mizar | none found | Searches for differential fields or rings in MathComp/Rocq, Liouville's integration theorem, and the non-elementarity of `exp(−x²)` found nothing. (Hits for "Liouville" in the 100-theorems list and the Isabelle library are the transcendental-number theorem and Liouville's theorem on bounded entire functions, which are different results.) | https://www.cs.ru.nl/~freek/100/ |

### 2.2 Symbolic integration in proof assistants

| Work | System | What exactly is verified | Citation / link |
|---|---|---|---|
| Harrison & Théry, "A Skeptic's Approach to Combining HOL and Maple" **[abstract/snippet]** | HOL (HOL88/HOL Light era) | Maple is used as an untrusted oracle and HOL checks its results. One running example is antiderivatives: HOL differentiates Maple's answer. The paper notes cases (∫sin³u) where the check fails because neither system can simplify the derivative back to the integrand. Positive answers only, case by case. | J. Automated Reasoning 21 (1998) 279–294; https://www.cl.cam.ac.uk/~jrh13/papers/cas.html. Earlier version: "Reasoning about the reals: the marriage of HOL and Maple", LPAR 1993, LNCS 698. |
| Adams, Dunstan, Gottliebsen, Kelsey, Martin, Owre **[abstract/snippet]** | PVS | A Maple–PVS interface. PVS checks side conditions of Maple computations (e.g. continuity or validity conditions for definite-integral evaluation). Not an integration algorithm. | TPHOLs 2001, LNCS 2152, pp. 27–42; https://www.csl.sri.com/users/owre/papers/tphols01/ |
| Kaliszyk & Wiedijk, "Certified Computer Algebra on top of an Interactive Theorem Prover" **[read]** | HOL Light | A prototype CAS inside HOL Light in which every step produces a proof. It defines `diff` (via Hilbert choice) and a functional definite-integration operator `dint`. Its examples are `dint (1,2) sin` and `dint (1,2) (λx. x pow n)`. The authors note that their definitions "do not work well with partial functions". This is table-driven integration of simple cases. There is no algorithm for an integrand class and no non-elementarity. | Calculemus 2007, LNAI 4573, pp. 94–105; https://ckaliszyk.github.io/d/07/ckfw-calculemus07.pdf. Extended in Kaliszyk's PhD thesis *Correctness and Availability* (Radboud, 2009). |
| Lewis & Wu, "A bi-directional extensible interface between Lean and Mathematica" **[read]** | Lean 3 | A Lean ↔ Mathematica bridge with Mathematica as an untrusted oracle. Antiderivatives come up only as an example of the relation to check ("we would expect the derivative of the result to be equal to the original input", §4.2). No integration procedure is verified. | J. Automated Reasoning (2022); arXiv:2101.07758. Earlier workshop version: Lewis 2017, arXiv:1712.09288. |
| Xu, Li & Zhan, "Verified Interactive Computation of Definite Integrals" **[read: abstract and introduction]** | HolPy (a Python-based HOL prover) | The user computes **definite** integrals step by step (substitution, by parts, etc.) in a GUI, and each step is translated into a proof in higher-order logic. SymPy is used for untrusted subcomputations. Heuristic methods; undergraduate-level examples. No decision procedure, no indefinite integration theory, no non-elementarity. | CADE-28 (2021), LNCS 12699, doi:10.1007/978-3-030-79876-5_28; copy in `~/sources-local/xu2021-verified-integrals.pdf`. |
| Li, Ma, Liang, *Integrability Formulas* Parts I–III; Li, Zhuang, Xie, Wang (2009) **[abstract/snippet]** | Mizar | Formalized proofs of specific differentiation and integrability formulas: trigonometric, polynomial and composite functions. A verified integral table. | *Formalized Mathematics* 17(1) (2009) 11–21 (INTEGRA9); 18(2) (2010) 129–141 (INTEGR13); INTEGR12, INTEGR14. |
| Alkahest CAS, Lean certificates **[read]** | Lean 4 / Mathlib (pinned v4.9) | A CAS that emits Lean proofs for some operations. Its CI corpus covers indefinite and definite integrals of `sin`, `cos`, `exp`, `log` and `xⁿ`, certified through FTC/`HasDerivAt`, plus Gosper/Zeilberger certificates and resultants up to 7×7. Other integration exports "must remain unverified". Risch is not certified, and its non-elementary refusals carry no proof. | https://alkahest-cas.github.io/alkahest/lean-certs.html (no date on the page) |
| Mathlib `Mathlib/Analysis/SpecialFunctions/Integrals*.lean` (not separately audited) | Lean 4 | Closed-form definite integrals of standard functions, as theorems. A table, not an algorithm. The 2022 Zulip thread confirms that Mathlib has no antiderivative-computing tactic. | Zulip: https://leanprover-community.github.io/archive/stream/217875-Is-there-code-for-X%3F/topic/antiderivative.html |

### 2.3 Verified computer-algebra components relevant to Risch

| Work | System | What exactly is verified | Citation / link |
|---|---|---|---|
| Mahboubi, "Proving formally the implementation of an efficient gcd algorithm for polynomials" **[abstract/snippet]** | Coq | The structure theorem for subresultants, and the correctness of a Coq implementation of the subresultant algorithm on sparse Horner polynomials. | IJCAR 2006, LNCS 4130, doi:10.1007/11814771_37; https://hal.archives-ouvertes.fr/inria-00001270 |
| Joosten, Thiemann, Yamada, *Subresultants* **[abstract/snippet]** | Isabelle/HOL (AFP) | Brown–Traub subresultant theory, giving certified, efficient algorithms for resultants and polynomial gcds. | AFP 2017, https://www.isa-afp.org/entries/Subresultants.html; CPP 2017 paper |
| Thiemann & Yamada, *Polynomial_Factorization*; Divasón, Joosten, Thiemann, Yamada, *Berlekamp_Zassenhaus* **[abstract/snippet]** | Isabelle/HOL (AFP) | Yun's square-free factorization over fields (and adapted to ℤ), Kronecker factorization, and verified Berlekamp–Zassenhaus factorization of integer polynomials. | AFP; JAR 2019 (PMC7115093); https://www.isa-afp.org/entries/Polynomial_Factorization.html |
| Thiemann & Yamada, *Algebraic Numbers in Isabelle/HOL* **[abstract/snippet]** | Isabelle/HOL | Resultants and verified algebraic-number arithmetic (built on Subresultants). | ITP 2016; JAR 2018 (PMC7089722) |
| Eberl, `Partial_Fraction_Decomposition` (in AFP *Linear_Recurrences*) **[abstract/snippet]** | Isabelle/HOL | Partial fraction decomposition over Euclidean rings, specialised to polynomials; used for a verified linear-recurrence solver. | https://www.isa-afp.org/browser_info/current/AFP/Linear_Recurrences/Partial_Fraction_Decomposition.html |
| Mathlib `Polynomial.resultant`, `Polynomial.discr`, `Squarefree` and UFD factor theory **[#check]** | Lean 4 | Resultant and discriminant (noncomputable specifications), with theory. | `Mathlib/RingTheory/Polynomial/Resultant/Basic.lean` |
| CompPoly (Verified-zkEVM) **[read: README]** | Lean 4 | Computable uni-, bi- and multivariate polynomials, with `RingEquiv`s to Mathlib's polynomials. Its stated aim is zero-knowledge circuit verification. (Our repo depends on it.) | https://github.com/Verified-zkEVM/CompPoly |
| Hermite reduction, Rothstein–Trager, Lazard–Rioboo–Trager, the Risch differential equation, the parametric logarithmic derivative problem | none found | No formalization found in any system. Searches for these names together with each prover returned only algorithm papers (e.g. SymbolicIntegration.jl, Corless et al.). | — |

### 2.4 Certificate-checking approaches to integration

- **Positive certificates (antiderivative checked by differentiation):**
  Harrison–Théry 1998 (HOL/Maple), Kaliszyk–Wiedijk 2007 (HOL Light),
  Lewis–Wu (Lean/Mathematica, as a stated pattern), Alkahest (Lean, FTC
  fragment), Xu–Li–Zhan (HolPy, definite integrals step by step). All are
  "skeptical" or "ad hoc" checking in Harrison's sense: they certify only a
  `yes` answer that someone supplied.
- **Negative certificates (non-elementarity):** none found in any system.
  Rubi's and the Desmond 2026 integration benchmark's "verified" antiderivatives are checked by
  differentiation inside a CAS, not in a proof assistant
  (https://rulebasedintegration.org/, https://zenodo.org/records/23279393).
- General verified certificate checking for univariate polynomial problems
  (Li, Passmore, Paulson, "Deciding univariate polynomial problems using
  untrusted certificates in Isabelle/HOL", arXiv:1506.08238) is the same
  pattern applied to real-root problems, not integration.

## 3. Assessment of the claim

**Claim:** "the first formally verified Risch decision procedure for
transcendental elementary integration", attributed in the task to `README.md`.

**Where the wording appears.** The exact phrase is **not in `README.md`**,
neither in the shared checkout (`1b09cdf`, which is behind `origin/main`),
nor on `origin/main` (`50e8b18`), the tag `v1.0`, or any remote branch
(`git grep` on `origin/main` and a grep of `README.md` on every branch). What
`README.md` on `origin/main` says is:

- "no complete formal verification of it exists in Lean, Coq, or Isabelle"
  (line 16–17);
- "Phase 3 headline (2026-11-05, tag `v1.0`): the Risch algorithm for exp/log
  towers, verified" (line 157).

I assess the phrase as given, and both README statements, against what
`origin/main` proves (`Risch/Run/Headline.lean`, `Risch/Run/UnknownIff.lean`,
README "Status").

### 3.1 "first": holds, to the depth searched

No prior verified decision procedure, or verified procedure of any kind, for
elementary integration was found, not even for rational functions. Every
earlier system that does "verified integration" (§2.2) certifies
CAS-supplied or table-driven positive answers. None of them can ever say
"not elementary".

The prior formal work our project builds on should be credited explicitly:

- Mathlib's Liouville core (Weber 2024);
- Mathlib's differential-algebra basics;
- CompPoly;
- the Coq and Isabelle subresultant and factorization lines (Mahboubi 2006;
  Thiemann–Yamada et al.), as earlier verified components of the kind Risch
  needs.

README's "no complete formal verification of it exists in Lean, Coq, or
Isabelle" is **accurate but under-claims**: I found no *partial* one either,
and no work in HOL Light, HOL4, Mizar, ACL2 or PVS. It could truthfully say
that no formal verification of any part of the Risch algorithm is known to
us in any proof assistant, beyond Mathlib's algebraic Liouville theorem and
verified polynomial components. A "first" claim should keep the qualifier
"to our knowledge", given the limits in §0.

### 3.2 "decision procedure for transcendental elementary integration": needs qualifying

What is proved, from `Risch/Run/Headline.lean`, `Risch/Run/UnknownIff.lean`
and README "Status" on `origin/main`:

1. **Log towers (regular):** a genuine verified decision procedure.
   - `risch_correct_logTower`: realizations exist, every answer holds in
     every realization, and the answer is never `unknown`;
   - `risch_ne_internal`: it never answers `internalError` or
     `notYetImplemented`.
2. **Towers with exponentials:** sound and total, but **not a decision
   procedure**. `risch` may answer `unknown` when Bronstein's §7.3
   parametric-logarithmic-derivative heuristic fails. The corpus has one such
   case out of 172. `unknown` comes with:
   - `risch_cited_undecided`: the undecided questions it cites;
   - `risch_unknown_sound`: if every cited question has no solution, `f` is
     not elementary;
   - `risch_unknown_iff`: the oracle-relative iff.

   This makes it a verified *semi-decision with certified residue*, or a
   decision procedure *relative to an oracle* for the cited questions. It is
   not an unconditional decision procedure. The README itself says the Ch. 9
   structure theorems "would close this gap".
3. **Hypotheses that narrow "transcendental elementary":**
   - Base field `ℚ(x)` only (constants `ℚ`), realized over an algebraically
     closed `C` of characteristic 0. The general "field with decidable
     constants" of the design (README obstruction 1) is not what the theorems
     state.
   - **`IsRegularTower T` is assumed, not checked.** README documents an
     irregular tower that yields a wrong `notElementary`
     (`Test/IrregularTower.lean`). So the procedure is verified only on an
     input class that it does not itself recognise. A decision procedure for
     a class whose membership the user must establish is a legitimate claim,
     but it must say so.
   - Exp/log steps only. That is the standard meaning of "transcendental
     elementary" (with trig via complex exponentials), so this is fine, but
     worth one clause.
4. **"Verified" and execution.** The theorems are about the Lean definition
   `Risch.risch`, with axioms `propext`, `Classical.choice` and `Quot.sound`
   (CLAUDE.md rule 3). Per-example answers are kernel-computed only for small
   cases (`Test/Kernel/ExitExamples.lean`, ~85 s, 13 GB). Corpus runs use
   compiled native code, which trusts Lean's compiler. This is a standard
   caveat, not a defect, but a careful paper should state it. Speed and
   negative *certificates* are explicitly not claimed (README "Not claimed").
   That is consistent: `notElementary` is proved by theorem, not checkable by
   certificate.

### 3.3 Verdict

**Needs qualifying, not false.** The "first" part holds as far as this search
can establish. The "decision procedure for transcendental elementary
integration" part overstates the exp case and omits the regularity and
base-field hypotheses. Suggested wording, each part backed by a named
theorem:

> To our knowledge, the first formally verified implementation of the Risch
> algorithm for transcendental elementary functions: a decision procedure on
> regular towers of logarithms over ℚ(x) (`risch_correct_logTower`), and on
> towers that also contain exponentials, a sound and total procedure whose
> only incompleteness is an explicit `unknown`. That answer cites the
> parametric-logarithmic-derivative questions it left undecided, and it is
> proved exact relative to those questions (`risch_unknown_sound`,
> `risch_unknown_iff`). Tower regularity is a hypothesis, not yet checked.

Shorter, if one line is needed: "to our knowledge the first formally
verified Risch procedure for transcendental elementary integration (a
decision procedure on log towers; on exp towers, complete up to a certified
`unknown`)".

The unqualified phrase becomes accurate once two things land: the Ch. 9
structure-theorem milestone, which removes `unknown` on exp towers, and the
P7 tower check, which removes the regularity hypothesis or turns it into an
`invalidTower` answer. At that point, still with "to our knowledge" and
"over ℚ(x)".

## 4. Other observations (not fixed; read-only session)

- The shared checkout `/home/claude/risch` is on `main` at `1b09cdf`, behind
  `origin/main` (`50e8b18`). Its `README.md` still lists v1 as "planned"
  while `origin/main` says "done (tag `v1.0`)". This is expected for a
  shared checkout that is not pulled, but worth knowing when quoting the
  README.
- README line 18–21 says Mathlib has "the algebraic case of Liouville's
  theorem". That matches `isLiouville_of_finiteDimensional`. Strictly, it is
  the finite-dimensional descent property `IsLiouville`, not the classical
  statement about elementary integrals, which Mathlib does not state.
- Candidates for `bibliography/references.bib` and a related-work section, if
  wanted: Harrison–Théry 1998; Kaliszyk–Wiedijk 2007; Lewis–Wu 2022;
  Xu–Li–Zhan 2021 (already in `sources/`); Mahboubi 2006; Joosten–Thiemann–
  Yamada 2017; Weber 2024 (Mathlib).

## 5. Commands run

- `grep -n -i "first formally verified" README.md`: no match (shared
  checkout). Also `git grep -n -i "first formally verified\|first verified"
  origin/main -- '*.md'`: no match. The same grep run on `README.md` of every
  remote branch and on `v1.0`: no match.
- `git show origin/main:README.md > ~/scratch/lit-check/README-origin-main.md`
  (the copy quoted above).
- `lake env lean ~/scratch/lit-check/chk.lean`, using the repo's pinned
  toolchain:
  - `Polynomial.resultant`, `IsLiouville`, `isLiouville_of_finiteDimensional`,
    `Differential.logDeriv` and
    `UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors` exist;
  - `Polynomial.discriminant` and `Polynomial.separable_iff_squarefree` are
    unknown constants;
  - the discriminant is `Polynomial.discr`, found by grep in
    `Mathlib/RingTheory/Polynomial/Resultant/Basic.lean:935`.
- `pdftotext` on the fetched Kaliszyk–Wiedijk and Lewis–Wu PDFs (text saved
  as `kw07.txt` and `lw21.txt` here) and on `~/sources-local/xu2021-verified-integrals.pdf`.
- No repo files were changed.
