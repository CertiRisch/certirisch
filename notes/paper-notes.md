# Notes on the sources (for the paper)

Points where a source is imprecise, or where the formalization had to make an implicit
assumption explicit. Citations use the printed page numbers of the edition listed in
`sources/SOURCES.md`.

## Bronstein, *Symbolic Integration I* (2nd ed.)

- **Lemma 5.6.2 (p.148) silently identifies `Const(k(t))` with `Const(k)`.** The lemma
  assumes that `Const(k)` is algebraically closed and concludes `residue_p(f) ∈ Const(k)`.
  Its proof applies Thm 5.5.1 to `k(t)`, which gives constants of `k(t)`. The two fields
  agree only when `t` adds no new constants, and §5.6 assumes only that `t` is a monomial
  (p.147; Def. 3.4.1 says nothing about constants). Thm 5.7.1 (p.155), by contrast, works
  with `Const(k(t))` explicitly. The formalization makes the identification a hypothesis,
  `ModelNoNewConstants η`, on `residue_criterion` and `reduced_integral_form` (ADR 0005,
  "P5 status"). It holds in every regular tower.
- **Thm 5.6.1(ii) (p.149) relies on the constant extension of p.146.** The proof of (ii)
  passes from `k` to its algebraic closure and uses Lemma 5.6.2 there. In the form that
  allows new constants, the elementary integral must first be carried from `K` to `C̄K`.
  That is done on p.146, in the corollary of Thm 5.5.2 ("`g ∈ C̄E`, which is an elementary
  extension of `C̄K`"). The formalization proves (ii) with algebraically closed constants
  (`residue_criterion`, hypothesis `ConstantsAlgClosed k`, ADR 0005 decision A). The
  general form, which needs this constant-extension step, is an optional later task.
- Thm 5.3.1 (pp.138–139): the formalization drops the clause `μ(g) < μ(f)` (not used
  later) and keeps the polynomial part in `h` (ADR 0005, "P4 status").
- **Degree bound in the exponential case asks for an element, not a radical.**
  RdeBoundDegreeExp (p.200) needs to know whether `α = m·Dθ/θ + Dz/z` with `z ∈ k*` (element
  form). The parametric logarithmic derivative problem of §7.3 ((7.37), p.250) allows any
  nonzero integer multiple, i.e. logarithmic derivatives of radicals. That is the form the
  heuristic (p.253) addresses: its specification is `nf = Dv/v + m·Dθ/θ` with `n ≠ 0`. The
  two differ: for `f = exp(x/2 + e⁻ˣ)` the (7.37) radical form is solvable (with `n = 2`), the
  element form is not, and `∫ f` is not elementary. So "∫ f elementary iff the cited instance is
  solvable" is false with the radical form. This is machine-checked in
  `Test/UnknownIffControl.lean`. The formalization states the `unknown` guarantee with the
  element form (ADR 0005, P7.5 §10–11).
  - Bronstein (1990) asks the question at the same site in a third form (Def. 3.2, p.160, image
    checked): "If `∫u` is elementary over `k`, and `exp(∫u) = vθ^m` where `m ∈ ℤ` and `v ∈ k̄`",
    for the special-place bound of the Risch equation on curves (Prop. 3.4 (iii), p.161). Since
    `v ∈ k̄`, this is the **integer-`m` radical form** `N·(u − m·η) = Dz/z`, `z ∈ k*`. It coincides
    with the element form only over `k̄`. On `exp(x/2 + e⁻ˣ)` it is unsolvable, like the element
    form (`integer_m_radical_unsolvable`); `structure-theorems-scope.md` §6 compares the three
    forms. [Source: `sources/bronstein-1990.pdf`.]
- **§7.3's parametric logarithmic derivative algorithm is a heuristic.** Bronstein titles it
  "Heuristic" (p.253) and says the method "is not a complete algorithm" (p.251). The
  exponential case of the Risch differential equation needs it. So the formalization claims
  totality only for logarithmic towers, and on exponential towers it returns `unknown`, with a
  precise guarantee, when the heuristic fails.
  - **Bronstein's earlier view was stronger.** In 1990 he claimed the question, in the integer-`m`
    radical form of Def. 3.2, "can be computed by integrating `u`" (p.160), with no further
    argument. The 2005 book calls its method a heuristic (pp.251, 253). That the book revises the
    1990 claim is our inference; no text by Bronstein comments on the change. [Source: `sources/bronstein-1990.pdf`
    p.160; `r1-parametric-logderiv.md`, Follow-ups 2.]
  - Bronstein (2007, *JSC* 42) does not return to it: its parallel method never meets the RDE, and
    the paper calls parallel integration "currently heuristic" (p.758). [Source:
    `sources/bronstein-2007-parallel.pdf`.]
- **Thm 5.5.2's proof (p.145) asserts that `Const(E)` is finitely generated without proof**
  ("Write … `Const(E) = C(a₁, …, a_m)` for some constants"). This is an omitted standard
  argument, not a gap; an independent review sketched it. The formalization avoids it by
  rebasing at `F⟮Const(L)⟯` (ADR 0004, "Departures"). The theorem is stated on p.144.
- **Lemma 7.1.2 (ConstantSystem, pp.224–225): termination is asserted, not proved.** The
  proof says "Repeating this, we eventually obtain a matrix `B` …" (p.225). The formalization
  proves it via the invariant that the columns up to `j` are constant (`csStep_colsConst`,
  `Risch/Linear/ConstantSystem.lean`).
- Minor: p.145 writes `u₁, …, u_m ∈ F*` (next to `c₁, …, c_n`) where `u_n` is meant.

- **PolyRischDENoCancel2 (p.209) is incomplete when `δ(t) ≥ 2`** *(pending independent check)*. Both cases were found while
  proving its completeness (P8); neither arises on log/exp towers (`δ ≤ 1`).
  1. In the degree-0 step, "if `deg(b) ≠ deg(c)` then no solution" is wrong for `b = 0`,
     `deg c = 0`. `Dq = c` may have a solution `q ∈ k`: for example `Dt = t²` over `ℚ(x)` and
     `c = 1`, solved by `q = x`. The text before the algorithm covers only `b ∈ k*` and
     `deg b > 0`.
  2. For `n > 0`, `m = deg(c) − δ(t) + 1 < 0` returns "no solution", though a solution in `k` may
     exist: for example `δ = 3`, `b = t`, `c = t`, `q = 1`. The text does treat `q ∈ k`
     separately.

  The formalization sends every `m ≤ 0` case to the degree-0 branch and hands a constant
  remainder back to `k` (with `b₀ = 0` when `b = 0`). `noCancel2_spec` is proved for the
  corrected version (`Risch/Rde/NoCancel.lean`).

  Bronstein (2007) does not discuss the RDE or NoCancel2. It does use a natural nonlinear monomial
  with `δ(t) = 2` and no special polynomials: `Dt = x − t²` over `ℚ(x)` (Example 2, p.766, via
  "Bronstein, 1997, Theorem 3.4.3", the first edition as cited there). Our observation: that field is a candidate for further `δ ≥ 2` tests if
  any are wanted. [Source: `sources/bronstein-2007-parallel.pdf` p.766.]

  **Comparison with FriCAS** (side check, 2026-11-02; `~/scratch/fricas-nc2/REPORT.md`):
  - **Current FriCAS (1.3.11)** integrates the corner inputs correctly, but this says nothing about
    p.209. It never treats `tan` as a monomial: `tan u` is rewritten through `exp(2iu)`, so the
    tower has `δ ≤ 1`, and its RDE code has no NoCancel2 counterpart.
  - **Bronstein's Axiom code** `RDETR` `SPDEnocancel2` (`rderf.spad`, dated 2 November 1995; shipped
    in FriCAS ≤ 1.2.3) has the corner-2 exit too, and its degree-0 branch is unreachable. It was
    never called on a nonlinear monomial, since `polyRDE`'s callers have `deg Dt ≤ 1`.
  - **Caveats.**
    - The old FriCAS behaviour comes from a literal transcription of that source, which was **not
      executed** (old FriCAS was not run).
    - That the p.209 box derives from the 1995 code (it adds `if n = 0 then m ← 0`) is an
      **inference**, not stated by any source.

  Machine-checked:
  - `Test/RdeExec.lean` transcribes the p.209 pseudo-code faithfully (`bronsteinNoCancel2`;
    control: it reproduces Example 6.5.2) and traces it to "no" on both inputs;
  - `Test/Rde.lean` proves that solutions exist (`q = x` and `q = 1`) and that both inputs lie in
    the algorithm's domain.

- **The `unknown` exit on exp towers is a design choice, not a mathematical limit.** Bronstein's
  §7.3 gives only a heuristic (pp.251, 253), but complete procedures for the parametric logarithmic
  derivative problem exist: Raab's thesis (2012, Thm 4.21, p.81; admissible towers, with
  factorization) and the structure theorems (Bronstein Ch. 9). See
  `notes/research/r1-parametric-logderiv.md` and the pre-exit decision item in `PLAN.md`.

## Other systems (cross-checks)

- **SymPy 1.14.0 answers `NonElementaryIntegral` for two elementary integrals:**
  - `∫ e^{x+eˣ} = e^{eˣ}`;
  - `∫ e^{x+eˣ+e^{eˣ}} = e^{e^{eˣ}}`.

  The exp/log corpus found both (`corpus/EXPLOG_TRIAGE.md`, R-exp-1197 and R-exp-1198, from Rubi's
  test suite). Our answers are checked certificates.
  - **A third instance** came with the hyperbolic inputs added after the exit review (L-1):
    `∫ log(cosh²x)·sinh x = cosh x·log(cosh²x) − 2 cosh x` (R-log-423, written with `eˣ`). The
    cause is the same, at `α = η = −1` (`m = 1`).
  - **The cause is one defect.** `parametric_log_deriv_heu` returns `None` ("proven no solution")
    when Bronstein's heuristic *fails*, i.e. when the residue equations are vacuous because
    `z ∈ k` (p.253). On `α = −1`, `η = 1` over `ℚ(x)` this loses Bronstein's Example 6.2.1
    (p.190, `m = −1`). `special_denom` then misses the denominator `eˣ`, and the RDE's false "no"
    becomes a definite non-elementarity claim.
  - **The nested integral** reaches the same call one level down: the exp case of
    `is_log_deriv_k_t_radical_in_field` recurses into it.
  - **Upstream:** SymPy fixed this defect on 2026-08-04 (commit 5418d73; issue #28407 is the
    first integral). **Checked on SymPy master at `be1150c`** (2026-11-10, which contains
    5418d73), with `risch_integrate` and a numerical check of the derivative:
    - R-exp-1197 and R-exp-1198 are answered correctly.
    - **R-log-423 is still called non-elementary**, in four equivalent spellings. The heuristic
      now succeeds there, but a second, independent defect gives the wrong answer:
      `prde_cancel_liouvillian` (`prde.py:480`) computes `Dt/t` inside `DecrementLevel`, so for
      `t = eˣ` it uses `Dx/x = 1/x` instead of `1`, and `limited_integrate` misses
      `v = cosh x`.
    - Moving that computation out of the `DecrementLevel` block fixes R-log-423, keeps
      `e^{−x²}`, `eˣ/x` and `e^{eˣ}` non-elementary, and passes SymPy's risch, prde and rde
      tests (64 passed). This was tested on a scratch clone only; there is no upstream fix yet.
    - A bug report is drafted for the lead to file. No existing issue or PR covers it (searched
      2026-11-10).
  - **For the paper:** this is the failure the project's `unknown` exists to avoid. A heuristic's
    failure is reported as `unknown` with its cited question (`risch_unknown_sound`,
    `risch_cited_undecided`), never as "not elementary". Since ADR 0007's switch, `unknown` needs
    both the heuristic and B1 (integration one level down) to leave the question undecided.
    Since its D3-branch change, B1 also answers `no` when root extraction finds no root (root
    extraction proved complete, `nthRootC_complete`; R2 `noRoot_no`), which decides the corpus's
    last `unknown`, `H-unknown-T4` (`notElementary`; machine-checked independently in
    `Test/UnknownIffExample.lean`, `cited_unsolvable`).
  - Reproduction and a draft (not posted): `~/scratch/sympy-nc2/ISSUE2.md`, `repro2.py`.

## Proof-route departures

Where the formalization proves a source result by a different route. Details are in the
ADRs' "Departures" and status sections.

- **Cor. 3.3.2 (p.89) without the Wronskian.** Lemma 3.3.5 (pp.88–89) is not formalized.
  `exists_const_dependence` proves the corollary by induction on the support of a dependence
  (ADR 0004).
- **Lemma 3.3.6 only in the form used.** The formalization covers one equation and one
  inequation, via `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` over `Const(F)`
  (ADR 0004).
- **Thm 5.5.2 (p.145)** by rebasing at `F⟮Const(L)⟯`, as above. H8 adjoins `log uᵢ` only when
  `uᵢ′/uᵢ` has no antiderivative yet (ADR 0004).
- **Thm 5.6.1(ii) (p.149)** with algebraically closed constants, avoiding the p.146
  constant extension; no-new-constants is an explicit hypothesis (above; ADR 0005, P5).
- **Thm 5.3.1 (pp.138–139)** without the `μ(g) < μ(f)` clause (above; ADR 0005, P4).
- **Lemma 7.1.2** via a column-constancy invariant (above; ADR 0005, P6).
- **Ch. 6 stages in witness-passing form** (ADR 0005, P8; CLAUDE.md rule 9c). Each stage checks
  supplied gcds, splittings and Bézout identities instead of computing them. Weak normality is
  certified via the constants: a positive-integer root of `r` is also a root of `κ_D r`, after
  taking `r`'s squarefree part. Thm 6.1.2 is proved locally with `p`-adic valuations, with `gcd`
  taken against `D` instead of `d/dt` (they agree for normal factors). SPDE's degree-bounded step
  is stated as "bounded ⇒ bounded" plus unbounded recovery, since the bounded `⇔` is false.
- **Negative answers of the transcendental algorithm** are proved about the reference
  algorithm's run, not checked by a certificate. Certificates follow after Phase 3, and the
  algorithm's stages carry only checkable witnesses (ADR 0005, P7.5 §8–9).

- **p.252's descent, extended (proved 2026-11-04).** In the parametric logarithmic derivative
  heuristic (p.253), Bronstein descends to `k` when the top monomial `t` is primitive and both
  `f` and `Dθ/θ` lie in `k`; then any `v` lies in `k*`. `expLogDerivX` (ADR 0005 "P11a status 3")
  also descends when only `η = Dθ/θ` lies in `k`. With `Dt ∈ k`, every `z ∈ k(t)*` is `c·∏ pᵢ^eᵢ`,
  so `α − m·η` and `α` have the same part proper in `t`. That part must be `Σ eᵢ·Dpᵢ/pᵢ`, with
  integer residues (`stripG`), and the rest is `m·η + Dc/c` in `k`: the question one level down.
  Proved as the log-top case of `Risch.Exp.OracleSpec.expLogDerivX_no` (`stripG_add_C`,
  `polyLogDeriv_prim`; ADR 0005 "P11a status 4").
- **Lemma 7.3.1's deflation against `D`.** `candG` (p.253's `z = l_s·gcd(l_n, dl_n/dt)`) takes
  `gcd(l_n, D l_n)`; on normal factors both have order `ord − 1` (`valuation_implicitDeriv_poly`),
  as in the Thm 6.1.2 departure. At `ℚ(x)` the polynomial parts are compared exactly (`Dv/v` has
  none there), which decides some inputs Lemma 7.3.1 alone leaves open.

## Mathlib and dependencies

- **Pinned:** Lean 4.35, Mathlib v4.35.0, CompPoly `9be21b0` (computable polynomials with a
  proved correspondence to `Polynomial`; ADR 0003).
- **Derivations** are Mathlib's `Differential` (`Derivation ℤ R R`). Mathlib's Liouville
  development (`IsLiouville`) is extended, not duplicated. Mathlib has no derivation on
  `RatFunc`; the project builds one (`Risch/Rational/Derivation.lean`).
- **Instance diamonds** (`notes/mathlib-diamond.md`):
  - `Algebra ℤ (RatFunc K)`: Mathlib's instance is not definitionally `Ring.toIntAlgebra`,
    which `Differential` bakes in. It is worked around by the scoped instance
    `Risch.ratFuncIntAlgebra`, and is a candidate upstream report.
  - `Algebra ℚ (RatFunc ℚ)`, `Algebra ℚ (MonomialExt K η)` and `Algebra ℚ (MO ℚ n)`: these
    agree only propositionally. They are accepted by test policy (ADR 0003 §4) and pinned by
    regression tests (`Test/ModelOverDiamond.lean`).

## Candidate firsts (each to be confirmed)

From the literature check (`notes/research/literature-check-2026-11.md`, 2026-11-06, unreviewed):
it found no formalization, in any proof assistant, of the classical Liouville theorem, of any
non-elementarity proof, or of the Risch structure theorems. A null search result is evidence, not
proof. **Each item needs confirming before a paper claims it**, e.g. by a reviewed search or by
asking the Lean, Isabelle and Rocq communities.

1. **The classical Liouville theorem** (`Risch.liouville`, `Risch/DifferentialAlgebra/Elementary.lean`).
   - **Prior work:** Mathlib has only the core for algebraic extensions (`IsLiouville`,
     `isLiouville_of_finiteDimensional`; Weber 2024), which the proof uses.
   - **Compared with Bronstein Thm 5.5.1** (p.142, read from the PDF's text layer for this note):

     | | Bronstein Thm 5.5.1 | `Risch.liouville` |
     |---|---|---|
     | base | a differential field `K` (the book works in characteristic 0; *page not checked*) | `F` with `[CharZero F]` |
     | extension | an elementary extension `E` of `K` with `Const(E) = Const(K)`, `g ∈ E`, `Dg = f` | `HasElementaryIntegral F f`: some `L` with `Differential.ContainConstants F L`, an `ElementaryTower F L` (finitely many generators, each algebraic, a log `t′ = u′/u` with `u ≠ 0`, or an exp `t ≠ 0`, `t′/t = u′`, over the field generated so far; `L` generated by them), `g ∈ L`, `g′ = f` |
     | conclusion | `v ∈ K`, `uᵢ ∈ K*`, `cᵢ ∈ Const(K)`, `f = Dv + Σ cᵢ·Duᵢ/uᵢ` | a finite `ι`, `cᵢ ∈ F` with `cᵢ′ = 0`, `uᵢ ∈ F`, `v ∈ F`, `f = Σ cᵢ·logDeriv uᵢ + v′` |

   - **Differences to settle:**
     - **Universe.** `L` lives in `F`'s universe. Harmless for any `L` generated over `F`, but
       worth saying.
     - **`uᵢ ≠ 0` is not required.** `logDeriv 0 = 0`, so such terms vanish and can be dropped; the
       two conclusions are equivalent.
     - **Definition of an elementary extension.** Compare `IsElementaryOver` with Bronstein's
       Def. 5.1.3/5.1.4 (p.133): exp written as `logDeriv t = u′`, `t ≠ 0`.
     - The **strong version** (Thm 5.5.3, new constants allowed) is not stated as a theorem in this
       form. The project handles new constants per example (`HasElementaryIntegralAnyConstants`)
       and through `risch_sound`.
2. **Non-elementarity proofs.**
   - **The Gaussian:** `gaussian_not_elementary_algebraicClosure` (H6c), `∫ e^{−x²}` over
     `ℚ̄(x)(e^{−x²})`, new constants allowed, a closed statement.
   - **`li`:** `li_not_elementary`, `∫ 1/log x` over `ℚ̄(x)(log x)`, new constants allowed, in the
     model form.
   - Also through the algorithm: the kernel-computed `risch` answers on `e^{−x²}` and `eˣ/x`
     (`Test/Kernel/ExitExamples.lean`).
   - The check found no non-elementarity proof in any system: earlier verified integration
     certifies supplied antiderivatives only.
3. **The Risch structure theorems** (ADR 0006 Part A, on `structure-descent` until it merges).
   - Thm 9.3.1 in radical form for constants `ℚ`, proved by tower descent (`structure_radical`,
     S1).
   - Cor. 9.3.1 (`logDeriv_isDeriv_iff`, `deriv_isLogDerivRadical_iff`).
   - The tower check, proved correct (`checkTower_regular_iff`, `checkTower_ne_failed`).
   - Scope to state with them: constants `ℚ`, towers of transcendental log and exp steps over
     `ℚ(x)`, no algebraic steps. Bronstein's Thm 9.3.1 is over any constant field `C`.
4. **Non-elementarity of algebraic integrals** (ADR 0011, stage 2a; on main from `f0382c8`).
   - **Machine-checked proofs that 410 algebraic integrals are not elementary**, new constants
     allowed. They include `∫ dx/√(x³ + 1)` (Rubi `1.1.3.2 …`, line 709), `∫ dx/√(1 − x³)` and
     `∫ dx/√(x⁴ + 1)`. They are the 410 entries of Rubi's algebraic-function test files whose
     Rubi answer uses a special function (`EllipticF`, `EllipticE`, `EllipticPi`,
     `Hypergeometric2F1`). List: `corpus/HYP_RESULTS.md`; Lean checks: `Test/HypCorpus1–5.lean`.
   - **The theorem behind them:** `rischHyp_sound` (every answer holds in every realization with
     algebraically closed constants of characteristic 0). Its core is residue-free Liouville on
     `y² = P` (`residueFree_algebraic`; Trager 1984, pp.54–55), proved with explicit places and
     Laurent series.
   - **Scope to state with them:** one quadratic radical `y² = P`, `P ∈ ℚ[x]` squarefree of
     degree `≥ 3`; residue-free odd parts only. The answer is per entry, with a checked
     certificate, not a decision procedure for all algebraic integrands. The front end is
     untrusted, guarded by a numerical cross-check.
5. **A complete, verified decision procedure for elementary integration on exp/log towers**
   (ADR 0007 K1-H, 2026-11-10; on main from `4034c74`).
   - **The claim:** `Risch.risch T f` answers `integral`, `notElementary` or `invalidTower`, and
     each answer is proved. It never answers `unknown` (`risch_ne_unknown`), `notYetImplemented`
     or `internalError` (`risch_ne_internal`). `integral` and `notElementary` hold in every
     realization (`risch_sound`; `notElementary` even with new constants). `invalidTower` holds
     exactly on irregular towers (`rischW_invalidTower_iff`), and regular towers have realizations
     (`risch_correct`).
   - **With expressions** (ADR 0008): `integrateExpr_sound`, under its definedness (positivity)
     conditions, with sound reports for constants beyond `ℚ` and the relations the builder does
     not handle.
   - **Scope to state with it:** constants `ℚ`, base field `ℚ(x)`, towers of transcendental log
     and exp steps; no algebraic steps; realizations over an algebraically closed `C` of
     characteristic 0. No running-time bound: some inputs covered by the theorem cannot be
     evaluated in practice (`α_P`, ADR 0007; `notes/p14-slow-inputs.md`).
   - **To confirm:** the literature check found no verified Risch component at all (item 3's
     search). Implementations (SymPy, FriCAS, Maple, Mathematica) implement the transcendental
     case but carry no proof. SymPy 1.14.0 answers three corpus entries wrongly ("Other systems",
     above).
6. **A proof of Bronstein's claim on p.255 (§7.3): the provenance of the oracle questions.**
   - **The claim** (§7.3, the paragraph before the exercises, checked against the PDF for ADR
     0007): the parametric logarithmic-derivative problem can assume that `f` has an elementary
     integral, "which turns out always to be the case in the parametric logarithmic problems that
     arise from the integration of elementary functions". The book gives no proof. The scope note
     `notes/research/structure-theorems-scope.md` (component 7) rates it "unproved in the
     literature; may fail at some site" (our search, unreviewed).
   - **What is proved:** every question `risch`'s run leaves to its oracles has `α` of ℚ-log form
     `Dc + Σ qᵢ·Dhᵢ/hᵢ` with `qᵢ ∈ ℚ`, so `∫α` is elementary with rational log coefficients. This
     holds site by site and stage by stage (K1-S1–S6, K1-L1–L7; `runUW_qlog`, `Risch/QLog/`). It
     is stronger than the claim (rational, not merely constant, coefficients), and it is what
     lets B1 decide every such question (`b1At_qlog`).
   - **The ingredients to describe:**
     - descent through log levels (`qlog_log_descent`) and exp levels (`qlog_laurent_coeff0`);
     - a ℚ-refinement of the residue lemma, so the Rothstein–Trager resultant splits over `ℚ`
       (`exists_rat_residue`, `monoRTResultant_monic_rat`);
     - the complete rational-root finder (`mem_fastRationalRoots_of_eval_eq_zero`).
   - **Scope to state with it:** the run of this implementation (Bronstein's algorithm as
     implemented, with its sites), towers over `ℚ(x)` with constants `ℚ`. The book states the
     claim for any constant field.
7. **The constant-coefficient structure theorem in its general parametric form** (`CC_9_3_1`,
   ADR 0007; `Risch.CC.cc_tower`, on main with the `cc931` merge).
   - **The statement:** in a differential field `L` with constants exactly `C` (any field of
     characteristic 0, not necessarily algebraically closed), generated by `x` (`Dx = 1`) and
     transcendental log/exp monomials `θᵢ`, suppose `Dv = Σₖ γₖ·DUₖ/Uₖ` with the `γₖ ∈ C` linearly
     independent over `ℚ`. Then each `DUₖ/Uₖ` is a `ℚ`-combination of the `wᵢ` (`Daᵢ/aᵢ` or `Daᵢ`),
     and `v` is the matching `C`-combination of the `ϑᵢ` (`θᵢ` or `aᵢ`) plus a constant.
   - **Against the literature (our reading):**
     - Bronstein's Thm 9.3.1 (p.283) is its `s = 1`, `γ₁ = 1` case.
     - Rosenlicht 1976, Thm 2 (p.490; `notes/research/rosenlicht-1976-read.md`) is a one-step
       version.
     - No source we have states the general form. The literature check did not search for this
       statement specifically, so this is to confirm.
   - **Proof shape to describe:**
     - a one-step lemma on the model `K(t)` that tracks every `Uₖ`, with `γₖ ∈ K` (CC-1);
     - the bridge from levels of `L` to models;
     - an induction whose log case splits on whether the new coefficient lies in the `ℚ`-span of
       the `γₖ` (independent ⇒ contradiction with transcendence).
   - **Scope to state with it:** transcendental log/exp towers over `C(x)`, no algebraic steps.
8. **Non-elementarity proofs that require torsion in the Jacobian** (ADR 0020 milestone 1,
   stage 2b-3; on main from `efd1d8b`).
   - **The claim:** machine-checked proofs that 8 algebraic integrals on genus-1 cubics are not
     elementary, new constants allowed, where the residues are nonzero and lie in `ℚ(√d)`. Here
     the obstruction is that the residue divisor's point `S` has infinite order on the Jacobian
     (the elliptic curve). For example `∫ dx/((x + 3)·√(x³ + 1))` (Rubi `1.3.2 Algebraic
     functions.m`, line 44). The entries are lines 44–47 and 311–314 of that file
     (`Test/TorCorpus.lean`).
   - **The theorem behind them:** `rischTor_sound` (U7). It rests on:
     - Trager's step with nonzero residues (`trager_step`);
     - one direction of Abel–Jacobi (`abel_jacobi`), proved by line functions and `L(O) = C`;
     - infinite order from a single odd prime (`checkTor_infinite_order`). This goes through an
       elementary proof that `E₁(ℚ_p)` is torsion-free for `p` odd (`kernel_torsion_free`,
       Silverman AEC VII.3.4), with no formal groups.
   - **Scope to state with it:** `y² = P`, `deg P = 3`, residues in one quadratic field and of
     rank 1. The answer is per entry, with a checked certificate. The producer is untrusted.
   - **To confirm:** the literature check (item 2) found no non-elementarity proof in any system.
     This item adds the torsion case, which the residue-free proofs of item 4 do not need. It is
     the classical obstruction of Risch 1970 and Davenport 1981 for algebraic functions (*those
     sources not re-read for this note*).
9. **Torsion-based non-elementarity on hyperelliptic curves of every genus** (ADR 0023; on main
   from `b27a030`, 2026-11-13).
   - **The claim:** machine-checked proofs of non-elementarity, new constants allowed, for
     integrands on `y² = P`, `deg P` odd and `≥ 5` (genus `g ≥ 2`), whose residue divisor `D` has
     infinite order on the Jacobian. Residues are nonzero, in one quadratic field `ℚ(√d)` and of
     rank 1, or rational. The inputs so far are synthetic (`Test/JacCorpus.lean`, 4 inputs, one of
     genus 3): no Rubi entry is a genus `≥ 2` hyperelliptic integrand needing this refutation (ADR
     0023, "Corpus impact").
   - **The theorem behind them:** ADR 0023's statements V1–V21 (all proved, standard axioms;
     checked by `Test/Adr23Statements.lean`). Infinite order comes from a **tiny Abel theorem**:
     `p`-adic integration within residue discs, no Jacobian or formal group in Lean (`tiny_abel`,
     `kernel_padic`). Divisor classes are Mumford pairs with Cantor's algorithm, its reduction and
     composition identities proved (V2, V3), and a descent from `ℚ(√d)` (V6, odd degree).
   - **Scope to state with it:** odd `deg P` (one place at `∞`; even degree is a recorded
     follow-up), residues in one quadratic field of rank 1, per-entry answers with a checked
     search; the residue-witness producer is untrusted.
   - **To confirm:** besides item 2's search, compare with Coleman 1985 (*Torsion points on curves
     and p-adic Abelian integrals*, Thm 2.9 / Prop. 3.1, and *Effective Chabauty*, Lemma 2 and
     Prop. 5), whose statements ours resembles ("cf." rows in `notes/lemma-map.md`); ours assumes
     no good reduction and works within residue discs only (*the papers not re-read for this
     note*). The genus-1 case is item 8.
10. **A machine-checked decision procedure for a mixed class: an algebraic step over a
    transcendental one** (ADR 0028; on main from `d46507b`, 2026-11-15).
   - **The claim:** `Risch.NLM.runG0X` decides elementary integrability, new constants allowed,
     for integrands over `ℚ(x)(θ, y)` with `θ = e^{qx}` and `yⁿ = a·θ + b` (`a, b ∈ ℚ(x)`, `b` not a
     `d`-th power for any prime `d ∣ n`; `n = 2` or odd), `x` anywhere, Laurent in `t = y⁻¹` (the
     first input type). The radical sits **over** the exponential, and `x` occurs outside it: the
     integrand lies in no exp/log tower over `ℚ(x)` that the earlier entry points accept, nor in a
     constant-coefficient curve. Every answer is sound (`runG0X_sound`), the run never refuses on
     the class (`runG0X_total`), and `notElementary` is exact (`chain_notElementary`); all of ADR
     0028's statements are proved (standard axioms; checked by `Test/Adr28Statements.lean`).
   - **The six non-elementarity proofs Rubi cannot settle** (Rubi returns no result; Rubi test
     suite, `2.3 Exponential functions.m`), all `notElementary` here (`corpus/G0X_RESULTS.md`):

     | entry | integrand |
     |---|---|
     | R-exp-1246 (line 1246) | `x·(eˣ + 1)/√(x + eˣ)` |
     | R-exp-1247 (line 1247) | `x·eˣ/√(x + eˣ) + x/√(x + eˣ)` |
     | R-exp-1248 (line 1248) | `x·eˣ/√(x + eˣ)` |
     | R-exp-1251 (line 1251) | `x²·eˣ/√(x³ + 5eˣ)` |
     | R-exp-1255 (line 1255) | `x/(x + eˣ)^{1/3}` |
     | R-exp-1266 (line 1266) | `x²/√(x + eˣ)` |

     The class's other 10 corpus entries are `integral`, as Rubi, each with a certificate the run
     checks exactly.
   - **How:** `ℚ(x)(θ, y) = ℚ(x)(t)` with `t = y⁻¹` a **nonlinear** (Bernoulli) monomial,
     `Dt = αt + βtⁿ⁺¹` (`β ≠ 0`). Bronstein SI-I leaves the nonlinear case with special polynomials
     incomplete (p.136). Here the specials are classified (the factors of `1 − b·tⁿ`, a proved lemma
     per family) and the reduced part is decided by an explicit coefficient chain with rational
     RDEs over `ℚ(x)`. Soundness over any realization with algebraically closed constants goes
     through `C(X)` and a descent from `C(x)` to `ℚ(x)` (a pole lemma and a ℚ-linear functional on
     the constants).
   - **Scope to state with it:** one radicand, linear in `e^{qx}`; Laurent integrands in `t`
     (normal places and poles at `θ = 0` are follow-ups X5b/X5c); `n = 2` or odd; standalone run
     (routing into `routeExpr3` is a pending amendment).
   - **To confirm:**
     - item 2's search (no non-elementarity proof in any system), and whether any system decides
       this class at all;
     - **"genuinely mixed" is our wording, not a theorem.** The algebraic step becomes
       transcendental by a change of generator (`t = y⁻¹`), but only to a nonlinear monomial. Whether
       some other generator makes `ℚ(x)(θ, y)` an exp/log (linear-monomial) tower over `ℚ(x)` is not
       proved here; a paper must either prove that it is not or drop the word;
     - Rubi's "no result" is not a proof of non-elementarity; the claim is ours, Rubi's is only the
       comparison.
11. **A complete, machine-checked decision procedure for torsion of divisor classes on
    hyperelliptic curves of genus 2 and 3, from one good prime** (ADR 0027, Theorem K; K0–K5 on main
    from the soundness milestone, K6 from `4dc4c7e`, 2026-11-15).
   - **The claim:** for `y² = P`, `P ∈ ℚ[x]` squarefree of odd degree 5 or 7 (genus 2 or 3), and the
     residue divisor class `D` of an integrand with checked residue witnesses (ADR 0020; `D` over
     `ℚ(√d)`, rank 1, or rational), `rischK` decides whether `D` is torsion:
     - **soundness** (T9–T16): `torsionK m` means `m·D` is principal (T15); `notElementaryK` means
       `D` has infinite order (T10), hence no elementary integral, new constants allowed (T11);
     - **completeness** (T19–T21): at every eligible prime (odd, `p > g`, good reduction, split in
       `ℚ(√d)` or rational data, `D` integral) the step finds a certificate once the precision bound
       is large (T19); eligible primes exist (T20); so for large enough bounds the run never answers
       `noPrime` (T21).
     All of ADR 0027's statements are proved (standard axioms; checked by
     `Test/Adr27Statements.lean`).
   - **One prime decides.** Theorem K (T8): at one odd good prime `p`, with `X = red(m·D)` and `m`
     the order of `D̄` in `J(F_p)`, the disc pattern of `X` over `ℚ̄_p` plus the kernel criterion
     `kcheck` (a Bézout witness and traces `≡ 0 mod 𝔭`) proves that no multiple of `X` is principal.
     Completeness is the converse at the same prime: the reduction homomorphism gives the pattern
     (F8) and the pattern makes the producer's witnesses pass (F9).
   - **How (the ingredients to describe):**
     - Theorem K by residue discs: a `p`-adic logarithm congruence (T1, T2), power sums as residues
       (T3, T4) and a Hermite-interpolation rank argument (T5, T6); no formal groups.
     - The reduction homomorphism without a divisor theory over `F_p`: functions `A + B·y` with orders
       through the norm (F1–F4), Cantor's identities over `F̄_p` (F5, F6), and Lemma S in general
       form per residue disc over unramified `ℤ_p[θ]` with Mathlib's Weierstrass preparation (F7).
       The pattern of `X` comes from comparing the reduced function's orders with F6's function for
       `m·D̄` (F8). `ordMod`'s search terminates by pigeonhole plus uniqueness of reduced
       representatives (F4).
     - Genus `≤ 3` gives `F_p`-rational centres (THEOREM-K Remark 1.3: every centre carries two
       roots of `u`, so there is one, and `ū_fin = (x − ξ)^n` with `n < p` puts `ξ ∈ F_p`).
     - Rational data at non-split primes: Cantor's algorithm commutes with field embeddings
       (`CantorMap.lean`), so the char-0 argument runs over `ℚ`.
   - **Scope to state with it:** odd degree 5 or 7; residue divisors of the ADR 0020 form (one
     quadratic field, rank 1, or rational); the residue-witness producer is untrusted. Completeness
     is existential in the bounds: T21 gives bounds `(p, k₀)` without computing them, so the
     decision procedure is "run with increasing bounds" (it terminates by T21); no running-time
     bound.
   - **Follow-up: genus `≥ 4`.** There a kernel element at an eligible prime may have `x̄`-centres of
     degree `> 1` (in `F_{p²}` or beyond), which `kcheck` cannot certify (it reads `F_p`-rational
     centres only); the run answers `outOfScope` (`inScopeK`). The ADR 0027 review found 7 of 32
     such cases at `p = 3` (where `p ≤ g`, so not eligible); an eligible example was not
     constructed. Extending `kcheck` and F9 to centres of degree `> 1` (unramified discs of residue
     degree `r`, which F7 already handles) is the follow-up. Even degree is a separate follow-up
     (as item 9).
   - **To confirm:**
     - item 2's search, and whether any system has a verified torsion test for Jacobians at all
       (implementations such as Magma's compute torsion by reduction modulo primes but carry no
       proof; *not checked for this note*);
     - against the literature: reduction modulo a good prime is injective on prime-to-`p` torsion
       (classical); Theorem K's one-prime criterion resembles Coleman 1985 (Lemma 3.2, p.131, the
       formal-group logarithm on the kernel of reduction), which ours replaces by residue discs
       (*the paper not re-read for this note*).
