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
