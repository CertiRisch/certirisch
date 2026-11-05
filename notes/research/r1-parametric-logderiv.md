# R1: the parametric logarithmic derivative problem since Bronstein §7.3

Literature search; read-only on the repo. Scratch: `~/scratch/r1/` (text extracts of the local
PDFs; downloads in `dl/`). Date: 2026-11-04.

**Question.** Is there a complete decision procedure for the parametric logarithmic derivative
(PLD) problem of Bronstein (7.37), p.250: given `f` and a hyperexponential `θ`, find integers `n ≠ 0`, `m`
and `v ∈ K*` with `n f = Dv/v + m Dθ/θ`? For which towers, and under which assumptions?

## Answer in brief

- **Yes, proved complete (modulo one omitted gluing proof), for a broad class:** Raab's 2012 PhD
  thesis, §4.3.1, Theorem 4.21 (p.81), with Lemmas 4.22–4.24 and Theorem 4.25 (pp.82–84).
  - **Problem solved:** the *parametric, radical* form. For given `f₀,…,f_m`, it computes a ℚ-basis of
    all `c ∈ ℚ^{m+1}` with `Dg/(kg) = Σ cᵢfᵢ` for some `g ∈ F*` and `k ≠ 0`.
  - **Towers:** "admissible" towers `C(t₁,…,tₙ)` (Def. 3.3, pp.38–39):
    - the `tᵢ` are algebraically independent;
    - `Const(F) = C`;
    - each `tᵢ` is either a Liouvillian monomial (primitive or hyperexponential) or a nonlinear
      monomial with no special polynomials.
  - **Computability assumptions:**
    - the usual arithmetic and zero testing (p.14);
    - **factorization into irreducibles in `K[t]`** at every level;
    - **ℚ-rational solutions of linear systems** over `K` (Problem 2.27, p.16). This needs either
      `F` finitely generated over ℚ, or a ℚ-vector-space representation of `C`.
  - **Not needed:** Schanuel's conjecture and structure theorems.
  - **The one omitted proof:** Theorem 4.25 is proved only by "completely analogous to Theorems
    3.16–3.19 … so we omit it" (p.84). The three lemmas it combines are proved.
  - **Raab's own novelty claim (p.71):** "To our knowledge no complete algorithm has been presented
    in this generality in the literature."
- **Earlier complete routes, under stronger hypotheses:**
  - **Bronstein's structure-theorem method:** Bronstein §7.3, pp.251, 255; Ch. 9 (Thm 9.3.1 p.283,
    Cor 9.3.1 p.284, Thm 9.4.1 p.293). It needs:
    - an elementary, or log-explicit Liouvillian, tower over `C(x)` with `Dx = 1`;
    - `Const = C`;
    - known E/L index sets;
    - a ℚ-basis of `C` containing 1;
    - `f` having an elementary integral (stated without proof as "always the case" for the
      problems that arise in integration).
  - **Risch 1969:** a sketch (pp.186–187), for `K(z, θ₁,…,θₙ)` with `K` finitely generated over ℚ.
- **Bronstein's own algorithm (p.253) is a heuristic.** He says so himself (pp.251, 253). SymPy
  1.14 implements only that heuristic (local check, below).
- **Schanuel's conjecture** enters only one level lower: in deciding the *constant field* when
  the constants are elementary numbers such as `log 2` or `e`. Richardson (ISSAC '92, p.108; ISSAC '94,
  p.285) gives a zero test for elementary constants that is always sound and terminates unless the
  input contains a counterexample to Schanuel. None of the PLD sources assumes Schanuel: every
  one assumes computable constants. For constants in ℚ or a number field (the project's case),
  Schanuel is irrelevant.
- **Caveat for the project (not settled by any source I read):**
  - The project's `unknown` guarantee uses the **element form** (`k = 1`, `notes/paper-notes.md`;
    `Test/UnknownIffControl.lean`).
  - Raab's §4.3.1 decides the **radical form**. He uses it (Lemma 4.13, p.78) to define a set
    `Λ = {n | ∃g ∈ K: Dg/g = −u + n Dt/t}` (element form), and asserts that `Λ` is finite.
  - In the lines I read, he does not spell out how `Λ` is computed from the radical-form output.
  - Going from radical to element form needs one more step (is some `k`-th root of `g·const` in
    `K`?). I have not verified that it is in the thesis. **Check before relying on it.**

## Classification of claims

| Source | What it claims about PLD | Towers / assumptions | Status |
|---|---|---|---|
| Bronstein, *Symbolic Integration I*, 2nd ed., §7.3, pp.250–255 | Lemma 7.3.1 gives a method that "is not a complete algorithm since it may fail to determine m/n" (p.251). The algorithm is titled "Parametric Logarithmic Derivative **Heuristic**" and returns `"failed"` (p.253) | `k(t)`, `t` a monomial, `Const(k(t)) = Const(k)`, char 0 (p.251) | **Heuristic** (proved sound: "no solution" and solutions are correct; failure possible) |
| same, p.252–253 (analysis) | When `θ` is exponential over `k(t)` and `S^irr = S¹`, the method fails only if `η ∈ k` (with `Dθ/θ = Dη`). If `f = Dg`, it fails only if `f ∈ k` and `θ` is exponential over `k`. It then reduces to (7.40) over `k` with an extra integer unknown `q`, and the iteration "stops when we reach the constant field" (p.253). It recommends structure theorems "in practice" | as above; the reduction is an argument in prose ("an analysis similar to … Sect. 5.12 shows"), and the generalization of Lemma 7.3.1 is left as Exercise 7.1 (pp.255–256) | **Claimed** (sketched; not given as an algorithm) |
| same, p.251 and p.255 | "the structure theorems of Chap. 9 provide a complete solution to this problem whenever they are applicable. In fact they provide the only known complete solution" (p.251). Method: solve (7.44) `Σ rᵢ Dtᵢ + Σ rᵢ Daᵢ/aᵢ = f` (sums over the exp and log index sets E, L; which sum goes with which set is illegible in the OCR, not checked against the page image) for `rᵢ ∈ ℚ` via Lemma 7.1.2, then project onto a ℚ-basis | `F = C(x)(t₁…tₙ)` with each `tᵢ` algebraic, elementary, real elementary or nonelementary primitive. Requires `f` to have an elementary integral over `K`, "which turns out always to be the case in the parametric logarithmic problems that arise from the integration of elementary functions" (p.255, no proof). Requires a "vector space basis containing 1 for C over Q" | **Complete when applicable** (the structure theorems are proved in Ch. 9). The "always the case" premise is **claimed** |
| same, Ch. 9: Thm 9.3.1 (Risch) p.283, Cor 9.3.1(ii) p.284, algorithm p.285; Thm 9.4.1 (Rothstein–Caviness) p.293, Cor 9.4.1 p.296 | `Db` is the log-derivative of a `K`-radical **iff** rational `rᵢ` satisfy (9.9) / (9.22) | elementary (9.3) or log-explicit Liouvillian (9.4) extension of `(C(x), d/dx)` with `Const(K) = C`; E/L sets known. Footnote p.285: projecting onto a ℚ-basis "may cause undecidability problems in general, but we usually compute in cases where C is a finitely generated extension of Q" | **Proved** (theorems); the algorithm is complete given computable `C` with a ℚ-basis |
| Risch, "The problem of integration in finite terms", *Trans. AMS* 139 (1969), Main Theorem p.179; Case 2 pp.186–187 | The exp case's degree bound needs "is `f B₀ = α + log A`" decided "by our induction hypothesis (for (a))". On p.187, deciding `∫f = (1/m) log h` in an exp tower is sketched: factor `h`; the residues `qᵢ = kᵢ/m` are determined by `qᵢ pᵢ′ = Aᵢ(pᵢ)`; reduce to the field below with `q₀ ∈ ℚ`. "These are simple variants of (a)" | `K(z, θ₁…θₙ)`, `K` constants finitely generated over ℚ, `z′ = 1`, each `θᵢ` a log/exp monomial (regular) | **Claimed, sketched** (the idea Raab later completes; his p.81 credits "[Ris69, p.187]") |
| Raab, *Definite Integration in Differential Fields*, PhD thesis, JKU Linz, Aug 2012 (downloaded: `www3.risc.jku.at/people/ppaule/theses/phd_raab.pdf`) | Problem 4.20 (p.81): parametric radical PLD over ℚ. **Theorem 4.21 (p.81): "Let (F, D) = (C(t₁,…,tₙ), D) be an admissible differential field. Then we can solve the parametric logarithmic derivative problem over (F, D)."** Proved by induction from Thm 4.25 (p.84). Base case: the constant field, where `Dg/(kg) = 0`. Ingredients: Lemma 4.22 (p.82; the polynomial-part and normality constraints, a variant of Bronstein's Exercise 7.1); Lemma 4.23 (p.83; factor the normal denominator and demand rational residues, by adding `Dpⱼ/pⱼ` with unknowns `rⱼ` and keeping only ℚ-solutions); Lemma 4.24 (p.84; the polynomial remainder lies in `K`, and in the hyperexponential case `f − c Dt/t` with `c = ν_t(g)/k ∈ ℚ`, a new rational parameter). The parametric formulation is what removes Bronstein's failure case: the unknown exponent `q` of (7.40) just becomes one more ℚ-parameter | **Admissible** (Def. 3.3, pp.38–39): algebraically independent generators, `Const(F) = C`, each `tᵢ` Liouvillian (primitive or hyperexponential) or nonlinear with `S^irr = ∅`; all of §2.4 computable over each `F_{i−1}`, **including factorization**; ℚ-solutions of linear systems (p.16: either `F` finitely generated over ℚ, or Bronstein's ConstantSystem then a ℚ-representation of `C`). Lemma 4.23 needs `gcd(b, Db) = 1` (normal denominator) and irreducible factorization in `K[t]` | **Proved complete**, except that Thm 4.25's gluing proof is omitted ("completely analogous … so we omit it", p.84). Raab p.71: "a complete algorithm for the parametric logarithmic derivative problem in admissible differential fields … Bronstein gave a heuristic method … To our knowledge no complete algorithm has been presented in this generality." p.72: "the procedure for solving the parametric logarithmic derivative problem … [in Bronstein] is not complete, we will complete this in Section 4.3.1" |
| Raab, poster "Integration in finite terms for Liouvillian functions" (DART4, MMRC Beijing; undated, year unverified) | "a decision procedure for parametric integration over transcendental Liouvillian extensions and also decides the auxiliary parametric logarithmic derivative problem … the parametric logarithmic derivative heuristic from [Bronstein] has been turned into a decision procedure along the idea sketched in [Risch 1969]" (p.2) | transcendental Liouvillian extensions of `(C, 0)` | **Claimed** (poster; the proof is the thesis) |
| Raab, "Generalization of Risch's Algorithm to Special Functions", arXiv:1305.1481 (2013), local `raab2013.pdf` | Survey. No separate PLD claim; notes that algorithms for special-part ODEs "exist only for certain types of monomials" | — | not relevant beyond the thesis |
| Raab & Singer (eds.), *Integration in Finite Terms: Fundamental Sources* (2022), Singer's commentary §3.2 "Structure Theorems", pp.23–25 | Structure theorems (Epstein–Caviness, Risch 1979, Rothstein–Caviness) "lead to algorithms to determine the structure of elementary/Liouvillian towers as one builds these towers" (p.25). The parallel (Risch–Norman) approach "still contains heuristic elements" (p.25). Schanuel's conjecture is mentioned only as motivation for Ax's theorem (p.24), not as an assumption of any algorithm. No mention of PLD by name (searched the whole text layer; the Rosenlicht and Ritt facsimiles are image-only and were not searched) | `K` elementary over `C(x)`, `x′ = 1`, same constants | **Survey**; the theorems are proved in the cited papers |
| Du, Gao, Li & Li, "Complete Reduction for Derivatives in a Primitive Tower", ISSAC '25 (arXiv:2510.13456v1), local | Cites PLD "[8, §7.3]" once (p.2) as a step of the Risch approach to in-field integrability. Their own setting (primitive towers) needs no PLD | primitive towers | **No claim** about PLD |
| Chen, Du, Gao, Huang, Li & Li, "Complete Reduction for Derivatives in a Transcendental Liouvillian Extension", arXiv:2602.03592v3 (Aug 2026), downloaded | Uses Raab §4.3.1 for both log-derivative recognition and PLD (pp.5, 7, 15). "these two algorithms are well developed for transcendental Liouvillian extensions, while they cannot be guaranteed to work for general differential fields" (p.15). Remark 7.3 (p.33): "such algorithms (see [32, Section 4.3.1]) can be implemented provided that a Q-basis of C is available." Calls Raab's method elementary integration over admissible fields "subject to some mild restrictions" (p.5) | transcendental Liouvillian extensions; ℚ-basis of `C` | **Cites** Raab's result as complete (independent acceptance, not a new proof). Preprint |
| Richardson, "The elementary constant problem", ISSAC '92, p.108 (abstract); Richardson & Fitch, ISSAC '94, p.285 | Zero test for elementary constants: never wrong; fails to terminate only on inputs containing a counterexample to Schanuel's conjecture | elementary numbers | **Proved conditional on Schanuel** (termination); bears on "decidable constants", not on PLD itself |
| SymPy 1.14 `sympy/integrals/prde.py` (local venv), l.951–957 | `parametric_log_deriv` calls only `parametric_log_deriv_heu` (Bronstein p.253). The structure-theorem code (l.976–1160) raises `NotImplementedError` for "Nonelementary extensions" and "non-rational coefficients"; comment: "TODO: Write the full algorithm using the structure theorems." | — | **Heuristic only** in practice |

## Not obtained or not checked (marked unverified)

- **Bronstein's later papers.** I did not read "Structure theorems for parallel integration",
  *JSC* 42 (2007) 757–769 (paywalled; it concerns parallel integration, not PLD as far as the
  abstract shows), or "Integration of elementary functions", *JSC* 9 (1990), Raab's "[Bro90a]".
  I found no later Bronstein paper that completes §7.3. Bronstein died in 2005, the year of the
  2nd edition. **Unverified.**
- **Gao, *Additive Decomposition and Elementary Integration over Exponential Extensions*,** PhD
  thesis, CAS 2024. It is cited by both Du et al. and Chen et al.; I did not obtain it, and it
  may treat PLD over exponential towers. **Unverified.**
- **Risch, "Algebraic properties of the elementary functions of analysis" (1979)** is in
  `sources/`. It is the source of Thm 9.3.1, which I read only through Bronstein's account.
- **Raab, Lemma 4.13 (p.78):** how the element-form set `Λ` is computed from radical-form
  output (see the caveat above).

## Relevance to the project (for the lead; no decision made)

1. A complete PLD procedure is in the literature: Raab's thesis Thm 4.21, with the structure
   theorems as an older route. "Bronstein's §7.3 is only a heuristic" is true of the *book*, not
   of the field. The `unknown` exit on exp towers is a choice of algorithm, not a mathematical
   necessity.
2. Raab's procedure needs **irreducible factorization in `K[t]`** at each level (Lemma 4.23).
   The project's pipeline deliberately avoids that, using Rothstein–Trager, `dynGcd` and splitting
   factorization. Raab's p.81 says factorization is required in "admissible" *because of* this lemma.
   A route without factorization (for example, residues via resultants, as in Lazard–Rioboo–Trager)
   might exist, but I found no source for it.
3. The element form (`k = 1`) that the project's statements use needs the extra step flagged
   above.

## Sources (web)

- Raab thesis PDF: https://www3.risc.jku.at/people/ppaule/theses/phd_raab.pdf
  (BibTeX: https://www3.risc.jku.at/publications/utilities/show-bib.php?activity_id=4583)
- Raab poster: http://www.mmrc.iss.ac.cn/~dart4/posters/Raab.pdf
- Chen et al. 2026: https://arxiv.org/abs/2602.03592
- Du–Gao–Li–Li: https://arxiv.org/pdf/2510.13456
- Raab 2013: https://arxiv.org/pdf/1305.1481

Page numbers are printed pages. For the Raab thesis, printed = PDF − 10. For Raab–Singer,
printed = PDF − 8.

---

## Follow-ups (2026-11-05, overnight queue item 2)

Read-only research by an agent; page images were checked where the report says so. Summary:
- **Raab 2012 §4.3.1 decides the radical form, not the element form as stated.** It returns a
  ℚ-basis of radical solutions (Problem 4.20, Thm 4.21, p.81). The element-form set `Λ` of
  Lemma 4.13 (p.78) is only bounded by a finite superset, never computed. Deciding the element
  form would also need log-derivative recognition of *elements* (Bronstein §5.12, p.176), which is
  the element form one level down. A recursive argument is plausible but is the agent's own,
  unverified. Consequence for the pre-exit option (a): "Raab gives a complete procedure" holds for
  the radical form only; the project's element-form statements would need an extra step.
- **Gao 2024 (Y. Gao, thesis, KLMM/AMSS, in Chinese): text not found.** The citing papers use it
  only for complete reductions and additive decompositions on exponential towers. Gao's 2026
  preprint takes PLD from Raab. Whether the thesis treats PLD is unverified; nothing found
  suggests it does.

The agent's report, verbatim:

# R1b: Raab §4.3.1 (element vs radical form) and Gao's 2024 thesis

Read-only. No file under /home/claude/risch was changed. Page numbers are as printed
(Raab thesis: printed = PDF − 10; Chen et al. arXiv:2602.03592v3: no printed numbers, so these
are PDF pages; Bronstein, 2nd ed.: printed pages).

## Verdicts

**Q1 (Raab 2012, §4.3.1).** Does it decide the element form? **No, not as stated. Yes given X**,
where X = deciding whether a given f ∈ K is the logarithmic derivative of an *element* of K
("log-derivative recognition", Bronstein §5.12). The thesis does not supply X.
- Problem 4.20 and Theorem 4.21 are radical-form statements. The output is a **ℚ-vector-space
  basis** of the c with Dg/(kg) = c·f for *some* k ≠ 0, together with one witness pair (g_j, k_j)
  per basis vector.
- No ℤ-module or lattice of element-form (k = 1) solutions is computed. I found no step that
  intersects the output with n = 1. Every linear-algebra step is "ℚ-solutions of a linear
  system" (Problem 2.27, p.16); a search of the text layer finds no lattice, ℤ-module or root
  extraction.
- Lemma 4.13 (p.78) does *define* an element-form set Λ, but Problem 4.12 only asks for a finite
  **superset** of the attainable n. The proof shows only that every attainable n lies in Λ and
  that Λ is finite. It does not say how Λ is computed from the radical solutions.
- **My own reasoning, in no source** (flagged as unverified). A finite superset is readable from
  the radical output. By Thm 2.51, Dt/t is not the log-derivative of a K-radical, so for each u_j
  at most one rational c can occur. That is enough for Problem 4.12 and does not settle n = 1.

**Q2 (Gao 2024 thesis).** **Thesis text not found.** It is cited as: Y. Gao, *Additive
Decomposition and Elementary Integration over Exponential Extensions*, Ph.D. thesis, KLMM, AMSS,
Chinese Academy of Sciences, Beijing, 2024 (in Chinese). Whether it treats PLD is **unverified**.
The citing papers I read say only this much about it:
- They use it for complete reductions and additive decompositions on exponential towers
  (Chen et al. pp.3, 4, 7, 27).
- Du–Gao–Li–Li say their approach "is likely applicable to other cases (see [10, 21])". [21] is
  the thesis.
- The author's own later preprint (Chen, Du, **Gao**, Huang, Li, Li 2026) takes PLD and
  log-derivative recognition from Raab §4.3.1, not from the thesis. It uses an **element-form**
  instance (see the evidence). That suggests, but does not prove, that the thesis has no
  independent PLD algorithm.
- A related published paper by the same group (Chen–Du–Gao–Li, JSSC 2025, arXiv:2310.01194)
  works on *rationally* hyperexponential towers (t_i′/t_i ∈ C(x)). It decides elementary
  integrability by residues, with **no PLD** (the word "parametric" does not occur in it).

## Evidence

### Q1: Raab thesis (PDF checked against page images for pp.78, 81, 84)

- **Problem 4.20 (p.81):** "Given: f0,…,fm ∈ F. Find: c1,…,cn ∈ ℚ^{m+1} and corresponding
  g1,…,gn ∈ F* and k1,…,kn ∈ ℤ∖{0} such that Dg_j/(k_j g_j) = (f0,…,fm)·c_j and {c_j} is a basis
  of the ℚ-vector space of all c = (c0,…,cm) ∈ ℚ^{m+1} for which ∃g ∈ F* ∃k ∈ ℤ∖{0}:
  Dg/(kg) = Σ c_i f_i."
  - Section opening (p.81): the integrals "are required to be expressible as logarithms of
    radicals of elements from F".
  - The ℚ-space property is proved via (4.6), with g := ∏ g_j^{c_j k/k_j} and k chosen so that
    c_j k/k_j ∈ ℤ. This is the radical form: the denominator k is unconstrained.
- **Theorem 4.21 (p.81):** "Let (F, D) = (C(t1,…,tn), D) be an admissible differential field.
  Then we can solve the parametric logarithmic derivative problem over (F, D)." Base case n = 0:
  "set g_j := 1 and k_j := 1".
- **Lemma 4.22 (p.82):** the conclusion is "c ∈ span_ℚ{c1,…,cn}" for any c with a *radical*
  solution ("there exist g ∈ K(t)* and k ∈ ℤ∖{0}"). The computation is "a ℚ-vector space basis …
  of ker(A) ∩ ℚ^{m+1}".
- **Lemma 4.23 (pp.83–84):** "compute a ℚ-vector space basis (c1,r1),…,(cn,rn) ∈ ℚ^{m+1}×ℚ^l of
  ker(A) ∩ ℚ^{m+1+l}". Then "write r_j = −(1/k_j) r̃_j for some k_j ∈ ℤ∖{0} and r̃_j ∈ ℤ^l, and …
  set g_j := (p1,…,pl)^{r̃_j}". Here k_j is a common denominator of the rational residues. The
  element form would need integer residues, which is an integrality (lattice) condition the lemma
  does not impose.
- **Lemma 4.24.2 (p.84, image checked):** hyperexponential t: "f ∈ K and Dg̃/(kg̃) = f − c Dt/t
  with c := ν_{1/t}(g)/k ∈ ℚ and g̃ := g t^{ck} ∈ K*". The OCR text reads ν_t; the image reads
  ν_{1/t}. Again a rational, not an integer, parameter.
- **Theorem 4.25 (p.84):** given radical PLD in (K, D), ℚ-solutions of linear systems over K, and
  factorization in K[t], "we can solve the parametric logarithmic derivative problem in (K(t), D)
  as well". The proof is omitted ("completely analogous to the proofs of Theorems 3.16 through
  3.19 so we omit it. We just refer to (4.6) for the necessary bookkeeping").
- **Remark after Thm 4.25 (p.84):** a C-coefficient variant, Σ r_j Dg_j/g_j = (a0,…,am)·c/b with
  r_j ∈ C. This is not the element form either.
- **Problem 4.12 (p.78):** "Find: a finite set Λ ⊂ ℤ such that n ∈ Λ for all (y, n) ∈ K*×ℤ with
  L(y tⁿ) = 0." This asks for a superset only.
- **Lemma 4.13, proof (p.78, image checked):**
  - "For each of the u_j we solve the parametric logarithmic derivative problem
    Dg/(kg) = −u_j + c Dt/t in (K, D). Finally, based on the solutions (g_j, k_j, c_j) ∈ K*×ℤ×ℚ
    obtained we set Λ := {n ∈ ℤ | ∃j ∈ {1,…,m} ∃g ∈ K : Dg/g = −u_j + n Dt/t}."
  - "Since t satisfies the properties given in Theorem 2.51 the set Λ is finite."
  - The rest of the proof shows only that an attainable n lies in Λ. Nothing in the proof turns
    (g_j, k_j, c_j) into a decision of "∃g: Dg/g = −u_j + n Dt/t" (k = 1).
- **Thm 2.51 (p.25, from the text layer; image not checked; Bronstein Thm 5.1.2):** for hyperexponential t, "If Dt/t
  is not the logarithmic derivative of a K-radical then t is transcendental …". This is the
  property that makes the candidate set finite.
- **Definition 2.2 (p.8):** Raab separates "logarithmic derivative of an element of F" (k = 1)
  from "logarithmic derivative of an F-radical". §4.3.1 uses only the second.
- **Where the thesis needs PLD:**
  - RDE bounds in hyperexponential extensions (p.72: "the procedure for solving the parametric
    logarithmic derivative problem (used for bounding the solutions in hyperexponential
    extensions) is not complete, we will complete this in Section 4.3.1").
  - Lemma 4.13.
  - Checking the condition of Thm 2.51 (p.71: "The algorithm presented in Section 4.3.1 can also
    be used for checking the condition given in Theorem 2.51"). That condition is itself a
    radical-form condition.
  - So the thesis never needs the element form. That is consistent with it never computing it.
- **The missing X is itself an element-form PLD one level down.** Bronstein §5.12, "Recognizing
  Logarithmic Derivatives" (p.176):
  - In a hyperexponential t over k, deciding whether p = Du/u "reduce[s] to deciding whether p ∈ k
    can be written as p = Dv/v + e Dt/t for v ∈ k* and e ∈ ℤ. This is a special case of the
    parametric logarithmic derivative problem … discussed in Chap. 7."
  - The radical counterpart (p.177–178) is "p = (1/n) Dv/v + (e/n) Dt/t … This is the
    parametric logarithmic derivative problem."
- **My reasoning, in no source; unverified, for the lead to check.** Element form could be
  decided recursively from Raab's radical output:
  - At each hyperexponential level, the radical output gives at most one rational candidate
    exponent (by Thm 2.51).
  - Test it for integrality, then recurse into element recognition one level down (integer
    residues via the Rothstein–Trager resultant, as in Bronstein p.176).
  - If η itself is a radical log-derivative with witness kη = Dg/g, then only m mod k matters,
    which leaves finitely many element recognitions.
  - Neither Raab nor Bronstein states this as a theorem.
- **Independent reading (citation, not proof):** Chen, Du, Gao, Huang, Li, Li,
  arXiv:2602.03592v3.
  - They use an element-form instance. Their H_k(α) = b_m α′ + (a_m + k b_m t′/t) α (eq. (24),
    p.27). Remark 6.1(ii): H_k = R_{λ_k} with λ_k = a_m + k t′/t. And ker R_h ≠ 0 iff
    h = −u′/u (Lemma 4.3 proof, p.15). So "ker(H_k) ≠ {0} for some k ∈ ℕ₀" is an element-form
    PLD question.
  - About it they write: "The type of J_h can be computed by an algorithm for solving the
    parametric logarithmic derivative problem in F" (PDF p.30).
  - On p.15 they pair two algorithms "presented in [32, §4.3.1]: one is to recognize logarithmic
    derivatives in F (see [10, §5.12]); the other is to find parametric logarithmic derivatives
    in F". [32] is Raab and [10] is Bronstein.
  - I found no element-log-derivative recognition algorithm in Raab §4.3.1 itself. Their
    attribution is broader than the thesis text I read, and they give no proof of the element
    step.

### Q2: Gao thesis

- **Citation [24] in Chen et al. (PDF p.49 bibliography):** "Y. Gao. Additive Decomposition and
  Elementary Integration over Exponential Extensions. Ph.D. Thesis, KLMM, AMSS, Chinese Academy
  of Sciences, Beijing, China, 2024 (in Chinese)."
- **How Chen et al. use it:**
  - p.3: complete reductions exist for "exponential towers [24]".
  - p.4: their result "also includes … that on exponential towers in [24] as special cases".
  - p.7: "related ideas have appeared in … [24, Chapter 4]".
  - p.27: "The results in this section generalize those in [24, Chapter 4] for the exponential
    case".
  - None of these says anything about PLD in [24].
- **Du–Gao–Li–Li, ISSAC'25 (local copy in sources/):**
  - Cites the thesis as [21]: "Yiman Gao. 2024. … Ph.D. Dissertation. Chinese Academy of
    Sciences".
  - Only in "our approach is likely applicable to other cases (see [10, 21])" (p.2).
  - The same page says the Risch approach needs "the parametric logarithmic derivative problem
    [8, §7.3]" (Bronstein).
- **Chen–Du–Gao–Li, arXiv:2310.01194 (JSSC 38 (2025) 1206–1225):**
  - Rationally hyperexponential towers.
  - Theorem 4.10 (p.17): f has an elementary integral iff π₀(r) is x-simple and each π_i(r) is
    t_i-simple with residues in the algebraic closure of C. This decides elementary
    integrability, not in-field log-derivatives, and needs no PLD.
  - Prop. 4.9 (p.16): residues of log-derivative projections are integers.
- **Searches that did not find the thesis text:** web searches (English and Chinese), Gao's JKU
  research portal page (lists 5 publications, no thesis). No CAS/UCAS repository or CNKI entry
  was found. CNKI was not accessed.

## URLs used

- https://www3.risc.jku.at/people/ppaule/theses/phd_raab.pdf (Raab thesis, 139 PDF pages)
- https://arxiv.org/pdf/2602.03592v3 (Chen, Du, Gao, Huang, Li, Li)
- https://arxiv.org/pdf/2310.01194 (Chen, Du, Gao, Li)
- https://research.jku.at/en/persons/yiman-gao/ (WebFetch summary; no thesis listed)
- Web searches: "Yiman Gao thesis 'Additive Decomposition and Elementary Integration over
  Exponential Extensions'"; a Chinese-language query; two follow-up queries. None found the text.
- Local: /home/claude/risch/sources/du-gao-li-li-complete-reduction-for-derivatives-in-a-primitive-tower.pdf,
  /home/claude/risch/sources/bronstein-symbolic-integration-i.pdf (read only).

## Commands run (all in ~/scratch/r1b)

- `curl -sSL -o dl/raab/raab.pdf <Raab URL>`; `pdftotext -layout dl/raab/raab.pdf raab.txt`
- `grep -n` for Lemma 4.13, Problem 4.20, Thm 4.21–4.25, "radical", "lattice", "Z-module",
  "th root" (no hits for the last three)
- `sed -n` ranges 560–600, 995–1015, 1470–1490, 4155–4330, 4540–4640, 4720–4996, 5545–5575 of
  raab.txt
- `pdftoppm -f {88,91,93,94} -r 110 -png` to render printed pp.78, 81, 83, 84 and check the
  formulas against the images
- `curl` for arXiv 2602.03592v3 and 2310.01194 into separate dirs under dl/; `pdftotext`; `grep`
  for Gao/[24]/parametric/logarithmic derivative; a form-feed count to map lines to PDF pages
- `pdftotext` on the local Du–Gao–Li–Li and Bronstein PDFs; `sed -n 8316,8470p bron.txt`
  (§5.12, pp.175–178)
- No Python was run on the downloaded files.

## Follow-ups 2 (2026-11-05): Bronstein 1990 and Bronstein 2007

Both papers are now local (`sources/bronstein-1990.pdf`, `sources/bronstein-2007-parallel.pdf`;
`sources/SOURCES.md`). This section supersedes the first bullet of "Not obtained or not checked"
above. Page numbers are the journals' printed pages.

**Bronstein 2007, "Structure theorems for parallel integration"** (*JSC* 42, 757–769; received
2004): **does not address PLD.**
- Read in full (typeset text). A search of the text layer for "parametric", "logarithmic
  derivative", "radical" and "Risch differential" finds no PLD question. "Logarithmic
  derivative" occurs only as the identity `D(∏pᵢ^{eᵢ})/∏pᵢ^{eᵢ} = Σ eᵢ Dpᵢ/pᵢ` (pp.761, 768).
- Its integration method is Risch–Norman. It solves for the constants of a guessed ansatz by
  linear algebra (pp.758, 762–763), so it never meets the RDE that produces PLD.
- It calls that method "currently heuristic" (p.758). It does not mention §7.3 or close it.
- See `structure-theorems-scope.md` §5.

**Bronstein 1990, "Integration of elementary functions"** (*JSC* 9, 117–173): **asks PLD with
`v ∈ k̄` (equivalent to the radical form with an integer `m`) and claims it is decidable, with no
proof.**
- **Definition 3.2 (p.160; checked against the page image).**
  - Setting: `θ` exponentially primitive over `k` and `u ∈ k̄`.
  - "If `∫u` is elementary over `k`, and `exp(∫u) = vθ^m` where `m ∈ ℤ` and `v ∈ k̄`, then let
    `μ(u) = m`. Otherwise, `μ(u)` is undefined."
  - Next sentence: "`μ(u)` is uniquely determined in both cases since `θ` is a monomial over
    `k`. It can be computed by integrating `u`."
  - That is: decide whether `u = m·Dθ/θ + Dv/v` with `m ∈ ℤ`, `v ∈ k̄*`. Here `k̄` is the
    algebraic closure of `k` (p.119 fixes `k̄` as "an algebraic closure of k").
  - **Corrected 2026-11-05:** this is not the element form. For `u ∈ k` it is equivalent to the **radical form with an integer `m`**: `N·(u − m·η) = Dw/w` for some `N ≥ 1`, `w ∈ k*`.
    - If `v ∈ k̄*` works, take norms from `k(v)`: `N·(u − m·η) = D(N(v))/N(v)` with
      `N = [k(v):k]`. Conversely, an `N`-th root of `w` lies in `k̄`.
    - The element form (`v ∈ k`) and the radical form coincide only over `k̄`.
    - It is still stronger than the book's (7.37), `n·u = Dv/v + m·η`, where only `m/n` needs to
      be rational. The ADR 0005 §10 control `exp(x/2 + e^{−x})` (`u = −1/2`, `η = 1`, `k = C(x)`)
      separates the two: (7.37) holds with `n = 2`, `m = −1`, but no integer `m` works, since a
      constant log-derivative in `C(x)` is 0. So Def. 3.2's `μ` is undefined there.
    - The earlier reading of this paragraph as the element form was wrong.
- **Where it is used.** Prop. 3.4 (iii) (p.161) is the lower bound for `ν_p(z)` at a special
  place, θ = 0 or ∞, in the Risch equation `z' + fz = Σ cᵢgᵢ` (R₁, p.160): "either
  `α_p ≥ min(0, γ_p)`, or `μ(v_p(f))` is defined and `α_p = −ε μ(v_p(f))`".
  - This is the counterpart, on curves, of RdeBoundDegreeExp (book p.200). It is the
    degree-bound site where the project's run cites its question (`askAt … .degreeBound`).
- **No proof of computability.** The quoted sentence is the whole argument.
  - Pp.160–163 were read.
  - The OCR of pp.160–173 was searched for "integrat" and for the OCR renderings of `μ(`. The
    only later use of `μ` is Prop. 3.4 (iii), which applies it and does not explain how it is
    computed.
  - Pp.164–170 were skimmed in OCR only.
- **Our assessment** (*not in the source*): "by integrating `u`" is not enough as stated.
  - Integrating `u` over `k̄` gives *some* Liouville form `u = Dw + Σ cᵢDuᵢ/uᵢ`, which is not
    unique.
  - Whether *some* form equals `m·Dθ/θ + Dv/v` is exactly the question that book §7.3 calls
    hard: Lemma 7.3.1 "may fail to determine `m/n`" (p.251), and its algorithm is titled a
    "Heuristic" (p.253).
- **Bronstein's own later view.** The 1990 claim is decidability. The 2005 book downgrades the
  same step to a heuristic and points to structure theorems "in practice" (p.253; rows above).
  We found no text in which Bronstein comments on the change. That the book's heuristic is his
  revision of Def. 3.2 is our **inference**.
- **The other two "computed by integrating" claims** in the paper concern constant
  coefficients, not integer ones:
  - Def. 3.1 (p.160), primitive `θ`: `u = v' + cθ'` with `c ∈ ℚ`.
    - Its uniqueness follows from `θ` being a monomial, as stated.
    - Our assessment (*not in the source*): it is decidable by limited integration, since `c` is
      unique.
  - Def. 2.21 (p.153), exp case of the integration problem: `v_p(f) − v_p̄(f) = cη' + Σ cᵢdᵢ'/dᵢ`
    with constants `c`, `cᵢ`.
    - It assumes that "`η` is not a linear combination of logarithms with constant
      coefficients" (p.153).
    - It handles the excluded case by "a technique described by Risch (1969a)" (p.155).
    - The paper does not say how that assumption is tested (*unverified* whether Risch 1969a
      does).
- **Relevance to the project.**
  - It does **not** confirm the element form, as previously stated here (corrected
    2026-11-05). Def. 3.2 uses the radical form with an integer `m`, which is enough for the
    paper's bound (`m` is unique). The project keeps the element form (ADR 0005, P7.5 §10–11);
    see `structure-theorems-scope.md` §6 for why.
  - It gives no algorithm that the project could use in place of `undecided`.
